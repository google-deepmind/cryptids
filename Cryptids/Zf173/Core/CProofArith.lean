/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.ArithInterface

/-!
# Arithmetic Internalization of `C_NEQ + G_B2`, `CertC`, Proof Compilation, and `CEnumHalts`

Lifts the 5-axiom `{→, ∀, ∉, ≠}` coded Hilbert calculus `C_NEQ + G_B2` (used by the 173-state
`zf_173` machine),
Hilbert proof certificates `CertC`, proof-word compiler `exists_cCompileProof`, and the 3-command
enumerator (`SHIFT`/`MP`/`AX`) into **any** first-order model `A ⊨ PA` (including nonstandard models
and `ω^M` inside any `M ⊨ ZF`).
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open FirstOrder FirstOrder.Language

/-! ## 1. Additional `PA` Order, Pairing (`pairC`), and Definability Helpers -/

section ExtraPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
theorem pa_lt_funs_definable {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => ltA A (f x) (g x)) :=
  Definable1.comp2 Definable2.lt hf hg

omit hPA in
theorem DefinableFun2.swap_args {g : A → A → A} (hg : DefinableFun2 A g) :
    DefinableFun2 A (fun x y => g y x) :=
  DefinableFun2.app2 hg DefinableFun2.snd DefinableFun2.fst

theorem pa_definable1_ex {R : A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cSndA A w))) :
    Definable1 A (fun x => ∃ y : A, R x y) :=
  Definable1.ex (Definable2.of_pair hPA h)

theorem pa_ofNat_le_iff {m n : ℕ} : leA A (ofNatA A m) (ofNatA A n) ↔ m ≤ n := by
  constructor
  · intro h
    by_cases heq : ofNatA A m = ofNatA A n
    · exact Nat.le_of_eq (pa_ofNat_inj hPA heq)
    · exact Nat.le_of_lt ((pa_ofNat_lt_iff hPA).mp ((pa_lt_iff_le_and_ne hPA).mpr ⟨h, heq⟩))
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨ofNatA A d, pa_ofNat_add hPA m d⟩

theorem pa_lt_of_lt_of_le' {x y z : A} (h1 : ltA A x y) (h2 : leA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, pa_succ_add hPA]⟩

theorem pa_lt_of_le_of_lt' {x y z : A} (h1 : leA A x y) (h2 : ltA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, ← pa_add_succ hPA]⟩

omit hPA in
theorem pa_le_add_self_right (x y : A) : leA A x (addA A x y) := ⟨y, rfl⟩

theorem pa_le_add_self_left (x y : A) : leA A y (addA A x y) := ⟨x, pa_add_comm hPA y x⟩

theorem pa_le_tri (n : A) : leA A n (triA A n) := by
  refine pa_induction hPA
    (Definable1.comp2 Definable2.le DefinableFun1.id (pa_definableFun1_tri hPA))
    (pa_zero_le hPA _) ?_ n
  intro m hm
  rw [pa_tri_succ hPA]
  rcases hm with ⟨d, hd⟩
  refine ⟨addA A d m, ?_⟩
  calc addA A (succA A m) (addA A d m)
      = addA A (addA A (succA A m) d) m := (pa_add_assoc hPA _ _ _).symm
    _ = addA A (succA A (addA A m d)) m := by rw [pa_succ_add hPA]
    _ = addA A (succA A (triA A m)) m := by rw [hd]
    _ = addA A (triA A m) (succA A m) := by rw [pa_succ_add hPA, ← pa_add_succ hPA]

theorem pa_left_le_cPair (x y : A) : leA A x (cPairA A x y) :=
  ⟨triA A (addA A x y), pa_add_comm hPA x _⟩

theorem pa_right_le_cPair (x y : A) : leA A y (cPairA A x y) := by
  have h1 : leA A y (addA A x y) := pa_le_add_self_left hPA x y
  have h2 : leA A (addA A x y) (triA A (addA A x y)) := pa_le_tri hPA _
  have h3 : leA A (triA A (addA A x y)) (cPairA A x y) := pa_le_add_self_right _ x
  exact pa_le_trans hPA h1 (pa_le_trans hPA h2 h3)

theorem pa_cPair_eq_zero_iff (x y : A) :
    cPairA A x y = zeroA A ↔ x = zeroA A ∧ y = zeroA A := by
  constructor
  · intro h
    have hx := pa_le_antisymm hPA (by rw [← h]; exact pa_left_le_cPair hPA x y) (pa_zero_le hPA x)
    have hy := pa_le_antisymm hPA (by rw [← h]; exact pa_right_le_cPair hPA x y) (pa_zero_le hPA y)
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    simp [cPairA, pa_add_zero hPA, pa_tri_zero hPA]

theorem pa_le_mul_self_left (k x : A) (hk : ltA A (zeroA A) k) : leA A x (mulA A k x) := by
  rcases hk with ⟨k', hk'⟩
  have hk_eq : k = succA A k' := by rw [← hk', pa_zero_add hPA]
  rw [hk_eq, pa_succ_mul hPA]
  exact pa_le_add_self_left hPA _ _

end ExtraPA

/-! ### `CGB2Calc.cPair` Convention (`tri (x + y) + y`) in `A ⊨ PA` -/

section PairC

/-- Cantor pairing matching `CGB2Calc.cPair x y = tri (x + y) + y`. -/
noncomputable def pairC (A : Type) [L_arith.Structure A] (x y : A) : A :=
  cPairA A y x

/-- Cantor unpairing inverse to `pairC`. -/
noncomputable def unpairC (A : Type) [L_arith.Structure A] (z : A) : A × A :=
  (cSndA A z, cFstA A z)

noncomputable def fstC (A : Type) [L_arith.Structure A] (z : A) : A := (unpairC A z).1
noncomputable def sndC (A : Type) [L_arith.Structure A] (z : A) : A := (unpairC A z).2

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun2_pairC : DefinableFun2 A (pairC A) :=
  DefinableFun2.swap_args (pa_definableFun2_cPair hPA)

theorem pa_definableFun1_fstC : DefinableFun1 A (fstC A) :=
  pa_definableFun1_cSnd hPA

theorem pa_definableFun1_sndC : DefinableFun1 A (sndC A) :=
  pa_definableFun1_cFst hPA

theorem pa_unpairC_pairC (x y : A) : unpairC A (pairC A x y) = (x, y) := by
  simp only [unpairC, pairC, cSndA, cFstA, pa_cUnpair_cPair hPA]

theorem pa_fstC_pairC (x y : A) : fstC A (pairC A x y) = x :=
  (Prod.ext_iff.mp (pa_unpairC_pairC hPA x y)).1

theorem pa_sndC_pairC (x y : A) : sndC A (pairC A x y) = y :=
  (Prod.ext_iff.mp (pa_unpairC_pairC hPA x y)).2

theorem pa_pairC_unpairC (z : A) : pairC A (fstC A z) (sndC A z) = z :=
  pa_cPair_cUnpair hPA z

theorem pa_pairC_inj {x₁ y₁ x₂ y₂ : A} (h : pairC A x₁ y₁ = pairC A x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := pa_cPair_inj hPA h
  exact ⟨h1.2, h1.1⟩

theorem pa_left_le_pairC (x y : A) : leA A x (pairC A x y) :=
  pa_right_le_cPair hPA y x

theorem pa_right_le_pairC (x y : A) : leA A y (pairC A x y) :=
  pa_left_le_cPair hPA y x

theorem pa_fstC_le (z : A) : leA A (fstC A z) z :=
  pa_cSnd_le hPA z

theorem pa_sndC_le (z : A) : leA A (sndC A z) z :=
  pa_cFst_le hPA z

theorem pa_pairC_eq_zero_iff (x y : A) :
    pairC A x y = zeroA A ↔ x = zeroA A ∧ y = zeroA A :=
  (pa_cPair_eq_zero_iff hPA y x).trans and_comm

theorem pa_sndC_lt_of_pos {n : A} (hn : ltA A (zeroA A) n) : ltA A (sndC A n) n := by
  have hre : pairC A (fstC A n) (sndC A n) = n := pa_pairC_unpairC hPA n
  set x := fstC A n
  set y := sndC A n
  set s := addA A y x
  have hs_ne : s ≠ zeroA A := by
    intro hs0
    have hyx := (pa_add_eq_zero_iff hPA).mp hs0
    have h0 : pairC A x y = zeroA A := (pa_pairC_eq_zero_iff hPA x y).mpr ⟨hyx.2, hyx.1⟩
    rw [hre] at h0
    exact pa_not_lt_zero hPA (zeroA A) (h0 ▸ hn)
  rcases pa_cases hPA s with hs0 | ⟨s', hs'⟩
  · exact False.elim (hs_ne hs0)
  · have htri_pos : ltA A (zeroA A) (triA A s) := by
      have hlt := pa_lt_tri_succ hPA s'
      rw [← hs'] at hlt
      exact pa_lt_of_le_of_lt' hPA (pa_zero_le hPA s') hlt
    rcases htri_pos with ⟨t', ht'⟩
    have htri_eq : triA A s = succA A t' := by rw [← ht', pa_zero_add hPA]
    refine ⟨t', ?_⟩
    rw [← hre]
    change addA A y (succA A t') = addA A (triA A s) y
    rw [htri_eq, pa_add_comm hPA]

end PairC

/-! ## 2. 4-Tag Coded Calculus `C_NEQ + G_B2` and Bounded Proof Certificates `CertC` -/

section CodedCalculusA

noncomputable def cFA (A : Type) [L_arith.Structure A] : A := ofNatA A 2

noncomputable def cIA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A a b)) (ofNatA A 4)

noncomputable def cQA (A : Type) [L_arith.Structure A] (x a : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A a x)) (ofNatA A 5)

noncomputable def cMA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 6)

noncomputable def cEA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 7)

noncomputable def cEStarA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  cIA A (cEA A x y) (cFA A)

noncomputable def cAxA16A (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cQA A h (cIA A (cIA A (cQA A h a) (cFA A)) d))
    (cIA A (cIA A (cQA A h d) (cFA A)) a)

noncomputable def cAxA5'A (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cQA A d (cQA A a h)) (cQA A a (cQA A d h))

noncomputable def cAxA2A (A : Type) [L_arith.Structure A] (d h : A) : A :=
  cIA A (cQA A h (cEA A d h)) (cFA A)

noncomputable def cAxA7A (A : Type) [L_arith.Structure A] (a d h u : A) : A :=
  cIA A (cIA A (cIA A a u) d) (cIA A (cIA A d a) (cIA A h a))

noncomputable def cVMQA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cMA A d h) (cQA A a (cMA A d h))

noncomputable def cA34QA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cIA A (cQA A a (cIA A (cMA A a h) (cMA A a d)))
    (cIA A (cQA A a (cIA A (cMA A h a) (cMA A d a))) (cFA A))) (cEA A d h)

noncomputable def cHBA (A : Type) [L_arith.Structure A] (a h : A) : A :=
  cQA A h (cIA A a (cIA A (cQA A h (cIA A a (cMA A a h))) (cFA A)))

noncomputable def cSubQA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A a (cIA A (cMA A h a) (cMA A d a))

noncomputable def cHSA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A d (cIA A a (cIA A (cQA A d (cIA A (cSubQA A a d h) (cHBA A a h))) (cFA A)))

noncomputable def cHPA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A h (cIA A (cHSA A a d h) (cMA A a h))

noncomputable def cCoreQA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQA A a (cIA A (cHBA A a h) (cIA A (cHPA A a d h) (cFA A)))

noncomputable def cAxGA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cIA A (cIA A (cVMQA A a d h) (cIA A (cA34QA A a d h) (cCoreQA A a d h))) (cFA A)

section CodecPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun2_cIA : DefinableFun2 A (cIA A) := by
  unfold cIA
  exact DefinableFun2.app2 DefinableFun2.add
    (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 4))
      (pa_definableFun2_pairC hPA))
    (DefinableFun2.const (ofNatA A 4))

theorem pa_definableFun2_cQA : DefinableFun2 A (cQA A) := by
  unfold cQA
  exact DefinableFun2.app2 DefinableFun2.add
    (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 4))
      (DefinableFun2.swap_args (pa_definableFun2_pairC hPA)))
    (DefinableFun2.const (ofNatA A 5))

theorem pa_definableFun2_cMA : DefinableFun2 A (cMA A) := by
  unfold cMA
  exact DefinableFun2.app2 DefinableFun2.add
    (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 4))
      (pa_definableFun2_pairC hPA))
    (DefinableFun2.const (ofNatA A 6))

theorem pa_definableFun2_cEA : DefinableFun2 A (cEA A) := by
  unfold cEA
  exact DefinableFun2.app2 DefinableFun2.add
    (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 4))
      (pa_definableFun2_pairC hPA))
    (DefinableFun2.const (ofNatA A 7))

theorem pa_definableFun1_cIA {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cIA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cIA hPA) hf hg

theorem pa_definableFun1_cQA {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cQA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cQA hPA) hf hg

theorem pa_definableFun1_cMA {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cMA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cMA hPA) hf hg

theorem pa_definableFun1_cEA {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cEA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cEA hPA) hf hg

theorem pa_definableFun1_cAxA16 {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA16A A (fa x) (fd x) (fh x)) := by
  have hcF : DefinableFun1 A (fun _ => cFA A) := DefinableFun1.const (cFA A)
  exact pa_definableFun1_cIA hPA
    (pa_definableFun1_cQA hPA hfh (pa_definableFun1_cIA hPA (pa_definableFun1_cIA hPA
      (pa_definableFun1_cQA hPA hfh hfa) hcF) hfd))
    (pa_definableFun1_cIA hPA (pa_definableFun1_cIA hPA (pa_definableFun1_cQA hPA hfh hfd) hcF) hfa)

theorem pa_definableFun1_cAxA2 {fd fh : A → A}
    (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA2A A (fd x) (fh x)) :=
  pa_definableFun1_cIA hPA (pa_definableFun1_cQA hPA hfh (pa_definableFun1_cEA hPA hfd hfh))
    (DefinableFun1.const (cFA A))

theorem pa_definableFun1_cAxA5' {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA5'A A (fa x) (fd x) (fh x)) :=
  pa_definableFun1_cIA hPA (pa_definableFun1_cQA hPA hfd (pa_definableFun1_cQA hPA hfa hfh))
    (pa_definableFun1_cQA hPA hfa (pa_definableFun1_cQA hPA hfd hfh))

theorem pa_definableFun1_cAxA7 {fa fd fh fu : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh)
    (hfu : DefinableFun1 A fu) :
    DefinableFun1 A (fun x => cAxA7A A (fa x) (fd x) (fh x) (fu x)) :=
  pa_definableFun1_cIA hPA (pa_definableFun1_cIA hPA (pa_definableFun1_cIA hPA hfa hfu) hfd)
    (pa_definableFun1_cIA hPA (pa_definableFun1_cIA hPA hfd hfa) (pa_definableFun1_cIA hPA hfh hfa))

theorem pa_definableFun1_cAxG {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxGA A (fa x) (fd x) (fh x)) := by
  have hcF : DefinableFun1 A (fun _ => cFA A) := DefinableFun1.const (cFA A)
  have hvm := pa_definableFun1_cIA hPA (pa_definableFun1_cMA hPA hfd hfh)
    (pa_definableFun1_cQA hPA hfa (pa_definableFun1_cMA hPA hfd hfh))
  have ha34 := pa_definableFun1_cIA hPA
    (pa_definableFun1_cIA hPA
      (pa_definableFun1_cQA hPA hfa (pa_definableFun1_cIA hPA (pa_definableFun1_cMA hPA hfa hfh)
        (pa_definableFun1_cMA hPA hfa hfd)))
      (pa_definableFun1_cIA hPA
        (pa_definableFun1_cQA hPA hfa (pa_definableFun1_cIA hPA (pa_definableFun1_cMA hPA hfh hfa)
          (pa_definableFun1_cMA hPA hfd hfa))) hcF))
    (pa_definableFun1_cEA hPA hfd hfh)
  have hhb := pa_definableFun1_cQA hPA hfh
    (pa_definableFun1_cIA hPA hfa
      (pa_definableFun1_cIA hPA (pa_definableFun1_cQA hPA hfh (pa_definableFun1_cIA hPA hfa
        (pa_definableFun1_cMA hPA hfa hfh))) hcF))
  have hsub :=
    pa_definableFun1_cQA hPA hfa (pa_definableFun1_cIA hPA (pa_definableFun1_cMA hPA hfh hfa)
    (pa_definableFun1_cMA hPA hfd hfa))
  have hhs := pa_definableFun1_cQA hPA hfd
    (pa_definableFun1_cIA hPA hfa (pa_definableFun1_cIA hPA (pa_definableFun1_cQA hPA hfd
      (pa_definableFun1_cIA hPA hsub hhb)) hcF))
  have hhp :=
    pa_definableFun1_cQA hPA hfh (pa_definableFun1_cIA hPA hhs (pa_definableFun1_cMA hPA hfa hfh))
  have hcore :=
    pa_definableFun1_cQA hPA hfa (pa_definableFun1_cIA hPA hhb (pa_definableFun1_cIA hPA hhp hcF))
  exact pa_definableFun1_cIA hPA (pa_definableFun1_cIA hPA hvm
    (pa_definableFun1_cIA hPA ha34 hcore)) hcF

theorem pa_left_le_cI (a b : A) : leA A a (cIA A a b) :=
  pa_le_trans hPA (pa_left_le_pairC hPA a b)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cI (a b : A) : leA A b (cIA A a b) :=
  pa_le_trans hPA (pa_right_le_pairC hPA a b)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_left_le_cQ (d a : A) : leA A d (cQA A d a) :=
  pa_le_trans hPA (pa_right_le_pairC hPA a d)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cQ (d a : A) : leA A a (cQA A d a) :=
  pa_le_trans hPA (pa_left_le_pairC hPA a d)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_cI_ge_four (a b : A) : leA A (ofNatA A 4) (cIA A a b) :=
  pa_le_add_self_left hPA _ _

theorem pa_cQ_ge_two (x a : A) : leA A (ofNatA A 2) (cQA A x a) :=
  pa_le_trans hPA ⟨ofNatA A 3, pa_ofNat_add hPA 2 3⟩ (pa_le_add_self_left hPA _ _)

theorem pa_cE_ge_three (x y : A) : leA A (ofNatA A 3) (cEA A x y) :=
  pa_le_trans hPA ⟨ofNatA A 4, pa_ofNat_add hPA 3 4⟩ (pa_le_add_self_left hPA _ _)

theorem pa_cF_pos : ltA A (zeroA A) (cFA A) :=
  (pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 2)

theorem pa_cQ_ne_cI (x a u v : A) : cQA A x a ≠ cIA A u v := by
  intro heq
  unfold cQA cIA at heq
  have hmod := congrArg (fun t => modA A t (ofNatA A 4)) heq
  have hL : modA A (addA A (mulA A (ofNatA A 4) (pairC A a x)) (ofNatA A 5)) (ofNatA A 4) =
      ofNatA A 1 := by
    have h5 : ofNatA A 5 = addA A (ofNatA A 4) (ofNatA A 1) := (pa_ofNat_add hPA 4 1).symm
    rw [h5, ← pa_add_assoc hPA, ← pa_mul_succ hPA, pa_add_comm hPA, pa_mul_comm hPA (ofNatA A 4),
      pa_mod_add_mul_right hPA]
    exact pa_mod_eq_of_lt hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))
  have hR : modA A (addA A (mulA A (ofNatA A 4) (pairC A u v)) (ofNatA A 4)) (ofNatA A 4) =
    zeroA A := by
    rw [← pa_mul_succ hPA, ← pa_zero_add hPA (mulA A (ofNatA A 4) _),
      pa_mul_comm hPA (ofNatA A 4), pa_mod_add_mul_right hPA, ← pa_ofNat_zero]
    exact pa_mod_eq_of_lt hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  rw [hL, hR] at hmod
  exact absurd (pa_ofNat_inj hPA (hmod.trans (pa_ofNat_zero (A := A)).symm)) (by decide)

theorem pa_ge_four_ne_one {x : A} (hx : leA A (ofNatA A 4) x) : x ≠ ofNatA A 1 := by
  intro h1
  rw [h1] at hx
  exact absurd ((pa_ofNat_le_iff hPA).mp hx) (by decide)

theorem pa_ge_two_ne_one {x : A} (hx : leA A (ofNatA A 2) x) : x ≠ ofNatA A 1 := by
  intro h1
  rw [h1] at hx
  exact absurd ((pa_ofNat_le_iff hPA).mp hx) (by decide)

end CodecPA

/-! ### `β`-Coded Hilbert Proof Certificates (`CertC` & `CProofA`) -/

/-- Valid single step at index `i` of a `β`-coded `C_NEQ + G_B2` derivation `(a, b)`. -/
noncomputable def IsCProofStepA (A : Type) [L_arith.Structure A] (a b i : A) : Prop :=
  let s := betaA A a b i
  s = zeroA A ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA16A A a₀ d₀ h₀) ∨
  (∃ d₀ h₀ : A, leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA2A A d₀ h₀) ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA5'A A a₀ d₀ h₀) ∨
  (∃ a₀ d₀ h₀ u₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ leA A u₀ d₀ ∧
    s = cAxA7A A a₀ d₀ h₀ u₀) ∨
  (∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ a₀ ≠ d₀ ∧ a₀ ≠ h₀ ∧
    s = cAxGA A a₀ d₀ h₀) ∨
  (∃ j₁ j₂ : A, ltA A j₁ i ∧ ltA A j₂ i ∧ betaA A a b j₁ = cIA A (betaA A a b j₂) s) ∨
  (∃ j d₀ : A, ltA A j i ∧ leA A d₀ s ∧ s = cQA A d₀ (betaA A a b j))

/-- Bounded `C_NEQ + G_B2` proof certificate `CertC A n φ`: `n` encodes `(len, a, b)` proving `φ`.
-/
noncomputable def CertC (A : Type) [L_arith.Structure A] (n φ : A) : Prop :=
  let len := cFstA A n
  let a := cFstA A (cSndA A n)
  let b := cSndA A (cSndA A n)
  (∀ i : A, leA A i len → IsCProofStepA A a b i) ∧ betaA A a b len = φ

/-- Internal provability in `C_NEQ + G_B2` inside `A`: `∃ n, CertC A n φ`. -/
def CProofA (A : Type) [L_arith.Structure A] (φ : A) : Prop :=
  ∃ n : A, CertC A n φ

/-- Internal inconsistency of `C_NEQ + G_B2` inside `A`: `CProofA A (cFA A)`. -/
def CInconsistentA (A : Type) [L_arith.Structure A] : Prop :=
  CProofA A (ofNatA A 1)

section CertCPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun1_beta {fa fb fi : A → A}
    (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb) (hfi : DefinableFun1 A fi) :
    DefinableFun1 A (fun x => betaA A (fa x) (fb x) (fi x)) := by
  have heq : (fun x => betaA A (fa x) (fb x) (fi x)) =
      (fun x => modA A (fa x) (succA A (mulA A (succA A (fi x)) (fb x)))) := rfl
  rw [heq]
  exact DefinableFun1.app2 (pa_definableFun2_mod hPA) hfa
    (DefinableFun1.comp DefinableFun1.succ
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.comp DefinableFun1.succ hfi) hfb))

private theorem pa_definable_triple_ax {g : A → A → A → A}
    (hg : ∀ {fa fd fh : A → A}, DefinableFun1 A fa → DefinableFun1 A fd → DefinableFun1 A fh →
      DefinableFun1 A (fun x => g (fa x) (fd x) (fh x)))
    {fa fb fi : A → A} (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb)
    (hfi : DefinableFun1 A fi) :
    Definable1 A (fun x =>
      let s := betaA A (fa x) (fb x) (fi x)
      ∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ s = g a₀ d₀ h₀) := by
  have hfs := pa_definableFun1_beta hPA hfa hfb hfi
  have h1 : Definable1 A (fun x => ∃ p : A,
      leA A (cFstA A p) (betaA A (fa x) (fb x) (fi x)) ∧
      leA A (cFstA A (cSndA A p)) (betaA A (fa x) (fb x) (fi x)) ∧
      leA A (cSndA A (cSndA A p)) (betaA A (fa x) (fb x) (fi x)) ∧
      betaA A (fa x) (fb x) (fi x) = g (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))) :=
        by
    have hpx : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
    have hpa0 : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hpd0 : DefinableFun1 A (fun w => cFstA A (cSndA A (cSndA A w))) :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hph0 : DefinableFun1 A (fun w => cSndA A (cSndA A (cSndA A w))) :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hsw := hfs.comp hpx
    exact pa_definable1_ex hPA
      (R := fun x p =>
        leA A (cFstA A p) (betaA A (fa x) (fb x) (fi x)) ∧
        leA A (cFstA A (cSndA A p)) (betaA A (fa x) (fb x) (fi x)) ∧
        leA A (cSndA A (cSndA A p)) (betaA A (fa x) (fb x) (fi x)) ∧
        betaA A (fa x) (fb x) (fi x) = g (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p)))
      ((Definable1.le_funs hpa0 hsw).and
        ((Definable1.le_funs hpd0 hsw).and
          ((Definable1.le_funs hph0 hsw).and
            (Definable1.eq_funs hsw (hg hpa0 hpd0 hph0)))))
  refine Definable1.equiv (fun x => ?_) h1
  constructor
  · rintro ⟨a₀, d₀, h₀, hp⟩
    refine ⟨cPairA A a₀ (cPairA A d₀ h₀), ?_⟩
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact hp
  · rintro ⟨p, hp⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p), hp⟩

theorem pa_definable1_isCProofStep {fa fb fi : A → A}
    (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb) (hfi : DefinableFun1 A fi) :
    Definable1 A (fun x => IsCProofStepA A (fa x) (fb x) (fi x)) := by
  have hfs := pa_definableFun1_beta hPA hfa hfb hfi
  have h0 : Definable1 A (fun x => betaA A (fa x) (fb x) (fi x) = zeroA A) :=
    Definable1.eq_const_right (c := zeroA A) hfs
  have h126 := pa_definable_triple_ax hPA (pa_definableFun1_cAxA16 hPA) hfa hfb hfi
  have h34 : Definable1 A (fun x =>
      let s := betaA A (fa x) (fb x) (fi x)
      ∃ d₀ h₀ : A, leA A d₀ s ∧ leA A h₀ s ∧ s = cAxA2A A d₀ h₀) := by
    have hpx := pa_definableFun1_cFst hPA
    have hpd0 : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hph0 : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hsw := hfs.comp hpx
    exact Definable1.ex_pair hPA
      ((Definable1.le_funs hpd0 hsw).and
        ((Definable1.le_funs hph0 hsw).and
          (Definable1.eq_funs hsw (pa_definableFun1_cAxA2 hPA hpd0 hph0))))
  have h5 := pa_definable_triple_ax hPA (pa_definableFun1_cAxA5' hPA) hfa hfb hfi
  have h7 : Definable1 A (fun x =>
      let s := betaA A (fa x) (fb x) (fi x)
      ∃ a₀ d₀ h₀ u₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ leA A u₀ d₀ ∧
        s = cAxA7A A a₀ d₀ h₀ u₀) := by
    have hpx := pa_definableFun1_cFst hPA
    have hpa0 : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hpd0 : DefinableFun1 A (fun w => cFstA A (cSndA A (cSndA A w))) :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hph0 : DefinableFun1 A (fun w => cFstA A (cSndA A (cSndA A (cSndA A w)))) :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp
        ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)))
    have hpu0 : DefinableFun1 A (fun w => cSndA A (cSndA A (cSndA A (cSndA A w)))) :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp
        ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)))
    have hsw := hfs.comp hpx
    have hex := pa_definable1_ex hPA
      (R := fun x p =>
        leA A (cFstA A p) (betaA A (fa x) (fb x) (fi x)) ∧
        leA A (cFstA A (cSndA A p)) (betaA A (fa x) (fb x) (fi x)) ∧
        leA A (cFstA A (cSndA A (cSndA A p))) (betaA A (fa x) (fb x) (fi x)) ∧
        leA A (cSndA A (cSndA A (cSndA A p))) (cFstA A (cSndA A p)) ∧
        betaA A (fa x) (fb x) (fi x) =
          cAxA7A A (cFstA A p) (cFstA A (cSndA A p))
            (cFstA A (cSndA A (cSndA A p))) (cSndA A (cSndA A (cSndA A p))))
      ((Definable1.le_funs hpa0 hsw).and
        ((Definable1.le_funs hpd0 hsw).and
          ((Definable1.le_funs hph0 hsw).and
            ((Definable1.le_funs hpu0 hpd0).and
              (Definable1.eq_funs hsw (pa_definableFun1_cAxA7 hPA hpa0 hpd0 hph0 hpu0))))))
    refine Definable1.equiv (fun x => ?_) hex
    constructor
    · rintro ⟨a₀, d₀, h₀, u₀, hp⟩
      refine ⟨cPairA A a₀ (cPairA A d₀ (cPairA A h₀ u₀)), ?_⟩
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
      exact hp
    · rintro ⟨p, hp⟩
      exact ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
        cSndA A (cSndA A (cSndA A p)), hp⟩
  have hG : Definable1 A (fun x =>
      let s := betaA A (fa x) (fb x) (fi x)
      ∃ a₀ d₀ h₀ : A, leA A a₀ s ∧ leA A d₀ s ∧ leA A h₀ s ∧ a₀ ≠ d₀ ∧ a₀ ≠ h₀ ∧
        s = cAxGA A a₀ d₀ h₀) := by
    have hpx := pa_definableFun1_cFst hPA
    have hpa0 : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hpd0 : DefinableFun1 A (fun w => cFstA A (cSndA A (cSndA A w))) :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hph0 : DefinableFun1 A (fun w => cSndA A (cSndA A (cSndA A w))) :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hsw := hfs.comp hpx
    have hex := pa_definable1_ex hPA
      (R := fun x p =>
        leA A (cFstA A p) (betaA A (fa x) (fb x) (fi x)) ∧
        leA A (cFstA A (cSndA A p)) (betaA A (fa x) (fb x) (fi x)) ∧
        leA A (cSndA A (cSndA A p)) (betaA A (fa x) (fb x) (fi x)) ∧
        cFstA A p ≠ cFstA A (cSndA A p) ∧
        cFstA A p ≠ cSndA A (cSndA A p) ∧
        betaA A (fa x) (fb x) (fi x) =
          cAxGA A (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p)))
      ((Definable1.le_funs hpa0 hsw).and
        ((Definable1.le_funs hpd0 hsw).and
          ((Definable1.le_funs hph0 hsw).and
            ((Definable1.eq_funs hpa0 hpd0).not.and
              ((Definable1.eq_funs hpa0 hph0).not.and
                (Definable1.eq_funs hsw (pa_definableFun1_cAxG hPA hpa0 hpd0 hph0)))))))
    refine Definable1.equiv (fun x => ?_) hex
    constructor
    · rintro ⟨a₀, d₀, h₀, hp⟩
      refine ⟨cPairA A a₀ (cPairA A d₀ h₀), ?_⟩
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
      exact hp
    · rintro ⟨p, hp⟩; exact ⟨cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p), hp⟩
  have hmp : Definable1 A (fun x =>
      ∃ j₁ j₂ : A, ltA A j₁ (fi x) ∧ ltA A j₂ (fi x) ∧
        betaA A (fa x) (fb x) j₁ =
          cIA A (betaA A (fa x) (fb x) j₂) (betaA A (fa x) (fb x) (fi x))) := by
    have hpx := pa_definableFun1_cFst hPA
    have hpj1 : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hpj2 : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbj1 := pa_definableFun1_beta hPA (hfa.comp hpx) (hfb.comp hpx) hpj1
    have hbj2 := pa_definableFun1_beta hPA (hfa.comp hpx) (hfb.comp hpx) hpj2
    have hsw := hfs.comp hpx
    exact Definable1.ex_pair hPA
      ((pa_lt_funs_definable hpj1 (hfi.comp hpx)).and
        ((pa_lt_funs_definable hpj2 (hfi.comp hpx)).and
          (Definable1.eq_funs hbj1 (pa_definableFun1_cIA hPA hbj2 hsw))))
  have hgen : Definable1 A (fun x =>
      ∃ j d₀ : A, ltA A j (fi x) ∧ leA A d₀ (betaA A (fa x) (fb x) (fi x)) ∧
        betaA A (fa x) (fb x) (fi x) = cQA A d₀ (betaA A (fa x) (fb x) j)) := by
    have hpx := pa_definableFun1_cFst hPA
    have hpj : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hpd0 : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbj := pa_definableFun1_beta hPA (hfa.comp hpx) (hfb.comp hpx) hpj
    have hsw := hfs.comp hpx
    exact Definable1.ex_pair hPA
      ((pa_lt_funs_definable hpj (hfi.comp hpx)).and
        ((Definable1.le_funs hpd0 hsw).and
          (Definable1.eq_funs hsw (pa_definableFun1_cQA hPA hpd0 hbj))))
  exact h0.or (h126.or (h34.or (h5.or (h7.or (hG.or (hmp.or hgen))))))

theorem pa_definable2_certC : Definable2 A (CertC A) := by
  refine Definable2.of_pair hPA ?_
  have hfn : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
  have hfphi : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
  have hflen : DefinableFun1 A (fun w => cFstA A (cFstA A w)) :=
    (pa_definableFun1_cFst hPA).comp hfn
  have hfa : DefinableFun1 A (fun w => cFstA A (cSndA A (cFstA A w))) :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hfn)
  have hfb : DefinableFun1 A (fun w => cSndA A (cSndA A (cFstA A w))) :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hfn)
  have hall : Definable1 A (fun w => ∀ i : A, leA A i (cFstA A (cFstA A w)) →
      IsCProofStepA A (cFstA A (cSndA A (cFstA A w))) (cSndA A (cSndA A (cFstA A w))) i) :=
    Definable1.all
      ((Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.comp_left hflen)).imp
        (Definable2.of_pair hPA (pa_definable1_isCProofStep hPA
          (hfa.comp (pa_definableFun1_cFst hPA))
          (hfb.comp (pa_definableFun1_cFst hPA))
          (pa_definableFun1_cSnd hPA))))
  have heq : Definable1 A (fun w =>
      betaA A (cFstA A (cSndA A (cFstA A w))) (cSndA A (cSndA A (cFstA A w)))
        (cFstA A (cFstA A w)) = cSndA A w) :=
    Definable1.eq_funs (pa_definableFun1_beta hPA hfa hfb hflen) hfphi
  exact hall.and heq

end CertCPA

end CodedCalculusA

/-! ## 3. 3-Command Proof-Word Enumerator (`SHIFT`, `MP`, `AX`) and Proof Compilation in `A ⊨ PA` -/


section SwInvolutionPA

noncomputable def cISwA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A b a)) (ofNatA A 4)

noncomputable def cQSwA (A : Type) [L_arith.Structure A] (x a : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A x a)) (ofNatA A 5)

noncomputable def cMSwA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A y x)) (ofNatA A 6)

noncomputable def cESwA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (mulA A (ofNatA A 4) (pairC A y x)) (ofNatA A 7)

noncomputable def cAxA16SwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cQSwA A h (cISwA A (cISwA A (cQSwA A h a) (cFA A)) d))
    (cISwA A (cISwA A (cQSwA A h d) (cFA A)) a)

noncomputable def cAxA5'SwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cQSwA A d (cQSwA A a h)) (cQSwA A a (cQSwA A d h))

noncomputable def cAxA2SwA (A : Type) [L_arith.Structure A] (d h : A) : A :=
  cISwA A (cQSwA A h (cESwA A d h)) (cFA A)

noncomputable def cAxA7SwA (A : Type) [L_arith.Structure A] (a d h u : A) : A :=
  cISwA A (cISwA A (cISwA A a u) d) (cISwA A (cISwA A d a) (cISwA A h a))

noncomputable def cVMQSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cMSwA A d h) (cQSwA A a (cMSwA A d h))

noncomputable def cA34QSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cISwA A (cQSwA A a (cISwA A (cMSwA A a h) (cMSwA A a d)))
    (cISwA A (cQSwA A a (cISwA A (cMSwA A h a) (cMSwA A d a))) (cFA A))) (cESwA A d h)

noncomputable def cHBSwA (A : Type) [L_arith.Structure A] (a h : A) : A :=
  cQSwA A h (cISwA A a (cISwA A (cQSwA A h (cISwA A a (cMSwA A a h))) (cFA A)))

noncomputable def cSubQSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A a (cISwA A (cMSwA A h a) (cMSwA A d a))

noncomputable def cHSSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A d (cISwA A a (cISwA A (cQSwA A d (cISwA A (cSubQSwA A a d h) (cHBSwA A a h))) (cFA A)))

noncomputable def cHPSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A h (cISwA A (cHSSwA A a d h) (cMSwA A a h))

noncomputable def cCoreQSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cQSwA A a (cISwA A (cHBSwA A a h) (cISwA A (cHPSwA A a d h) (cFA A)))

noncomputable def cAxGSwA (A : Type) [L_arith.Structure A] (a d h : A) : A :=
  cISwA A (cISwA A (cVMQSwA A a d h) (cISwA A (cA34QSwA A a d h) (cCoreQSwA A a d h))) (cFA A)

/-- `β`-coded prefix table of `+4`-shifted `MUL4P4` `sw` on `{0, ..., x}` inside `A ⊨ PA`. -/
noncomputable def SwTableA (A : Type) [L_arith.Structure A] (x a b : A) : Prop :=
  ∀ m : A, leA A m x →
    (ltA A m (ofNatA A 4) → betaA A a b m = m) ∧
    (leA A (ofNatA A 4) m →
      betaA A a b m =
        addA A (addA A (mulA A (ofNatA A 4)
          (pairC A (betaA A a b (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                   (betaA A a b (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
          (ofNatA A 4))
          (modA A (subA A m (ofNatA A 4)) (ofNatA A 4)))

section SwPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_not_lt_of_le {x y : A} (hle : leA A x y) (hlt : ltA A y x) : False :=
  pa_lt_irrefl hPA y (pa_lt_of_lt_of_le' hPA hlt hle)

private theorem pa_lt_or_ge (x y : A) : ltA A x y ∨ leA A y x := by
  rcases pa_le_total hPA x y with hxy | hyx
  · by_cases h : x = y
    · exact Or.inr (h ▸ pa_le_refl hPA x)
    · exact Or.inl ((pa_lt_iff_le_and_ne hPA).mpr ⟨hxy, h⟩)
  · exact Or.inr hyx

private theorem pa_four_ne_zero : (ofNatA A 4 : A) ≠ zeroA A := by
  intro h
  exact absurd (pa_ofNat_inj hPA (h.trans (pa_ofNat_zero (A := A)).symm)) (by decide)

private theorem pa_div4_sub4_lt_of_ge4 {m : A} (hm : leA A (ofNatA A 4) m) :
    ltA A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4)) m := by
  set m' := subA A m (ofNatA A 4)
  have hsub_lt : ltA A m' m := pa_sub_lt_self hPA hm ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  have hdm := pa_div_add_mod hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)
  have hq_le : leA A (divA A m' (ofNatA A 4)) m' := by
    have h1 := pa_le_trans hPA
      (pa_le_mul_self_left hPA (ofNatA A 4) (divA A m' (ofNatA A 4)) ((pa_ofNat_lt_iff hPA).mpr
        (by decide : 0 < 4)))
      (pa_le_add_self_right _ (modA A m' (ofNatA A 4)))
    rwa [← hdm] at h1
  exact pa_lt_of_le_of_lt' hPA hq_le hsub_lt

private theorem pa_sub4_add4 (p r : A) :
    subA A (addA A (addA A p (ofNatA A 4)) r) (ofNatA A 4) = addA A p r :=
  pa_sub_eq_of_add_eq hPA (by
    rw [pa_add_comm hPA (ofNatA A 4), pa_add_assoc hPA, pa_add_comm hPA r (ofNatA A 4),
      ← pa_add_assoc hPA])

private theorem pa_definable1_swTable_packed :
    Definable1 A (fun u => SwTableA A (cFstA A u) (cFstA A (cSndA A u)) (cSndA A (cSndA A u))) := by
  let fx : A → A := cFstA A
  let fa : A → A := fun u => cFstA A (cSndA A u)
  let fb : A → A := fun u => cSndA A (cSndA A u)
  have hfx : DefinableFun1 A fx := pa_definableFun1_cFst hPA
  have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  have h_sub2 : DefinableFun2 A (subA A) := pa_definableFun2_sub hPA
  have h_mod2 : DefinableFun2 A (modA A) := pa_definableFun2_mod hPA
  have h_div2 : DefinableFun2 A (divA A) := pa_definableFun2_div hPA
  have h_beta_of : ∀ {g : A → A → A}, DefinableFun2 A g →
      DefinableFun2 A (fun u m => betaA A (fa u) (fb u) (g u m)) := by
    intro g hg
    have heq : (fun u m => betaA A (fa u) (fb u) (g u m)) =
        (fun u m => modA A (fa u) (addA A (ofNatA A 1) (mulA A (addA A (ofNatA A 1) (g u m))
          (fb u)))) := by
      funext u m; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    rw [heq]
    exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1)) hg)
          (DefinableFun2.comp_left hfb)))
  have h_m4 : DefinableFun1 A (fun m => subA A m (ofNatA A 4)) :=
    DefinableFun1.app2 h_sub2 DefinableFun1.id (DefinableFun1.const (ofNatA A 4))
  have h_q1 : DefinableFun1 A (fun m => divA A (subA A m (ofNatA A 4)) (ofNatA A 4)) :=
    DefinableFun1.app2 h_div2 h_m4 (DefinableFun1.const (ofNatA A 4))
  have h_r : DefinableFun2 A (fun _ m => modA A (subA A m (ofNatA A 4)) (ofNatA A 4)) :=
    DefinableFun2.comp_right (DefinableFun1.app2 h_mod2 h_m4 (DefinableFun1.const (ofNatA A 4)))
  have h_sndq : DefinableFun2 A (fun _ m => sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) :=
    DefinableFun2.comp_right ((pa_definableFun1_sndC hPA).comp h_q1)
  have h_fstq : DefinableFun2 A (fun _ m => fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) :=
    DefinableFun2.comp_right ((pa_definableFun1_fstC hPA).comp h_q1)
  have h_bm : DefinableFun2 A (fun u m => betaA A (fa u) (fb u) m) :=
    h_beta_of DefinableFun2.snd
  have h_bs := h_beta_of h_sndq
  have h_bf := h_beta_of h_fstq
  have h_rhs : DefinableFun2 A (fun u m =>
      addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (betaA A (fa u) (fb u) (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                 (betaA A (fa u) (fb u) (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A m (ofNatA A 4)) (ofNatA A 4))) :=
    DefinableFun2.app2 DefinableFun2.add
      (DefinableFun2.app2 DefinableFun2.add
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 4))
          (DefinableFun2.app2 (pa_definableFun2_pairC hPA) h_bs h_bf))
        (DefinableFun2.const (ofNatA A 4)))
      h_r
  have h_lt4 : Definable2 A (fun _ m => ltA A m (ofNatA A 4)) :=
    Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.const (ofNatA A 4))
  have h_ge4 : Definable2 A (fun _ m => leA A (ofNatA A 4) m) :=
    Definable2.app2 Definable2.le (DefinableFun2.const (ofNatA A 4)) DefinableFun2.snd
  have h_le : Definable2 A (fun u m => leA A m (fx u)) :=
    Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.comp_left hfx)
  exact Definable1.all (h_le.imp
    ((h_lt4.imp (Definable2.eq_fun2 h_bm DefinableFun2.snd)).and
     (h_ge4.imp (Definable2.eq_fun2 h_bm h_rhs))))

theorem pa_swTable_exists (x : A) : ∃ a b : A, SwTableA A x a b := by
  have hP : Definable1 A (fun n => ∃ a b : A, SwTableA A n a b) :=
    Definable1.ex_pair hPA (R := fun n a b => SwTableA A n a b) (pa_definable1_swTable_packed hPA)
  refine pa_induction hPA hP ?_ ?_ x
  · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A) with ⟨a, b, _, h0⟩
    refine ⟨a, b, fun m hm => ?_⟩
    have hm0 : m = zeroA A := pa_le_antisymm hPA hm (pa_zero_le hPA m)
    subst hm0
    refine ⟨fun _ => h0, fun hge => ?_⟩
    exact False.elim (pa_not_lt_of_le hPA hge ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4)))
  · rintro n ⟨a, b, htab⟩
    let _ := Classical.propDecidable (ltA A (succA A n) (ofNatA A 4))
    let val : A :=
      if ltA A (succA A n) (ofNatA A 4) then succA A n
      else addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (betaA A a b (sndC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))))
                 (betaA A a b (fstC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))
    rcases pa_beta_extend hPA a b (succA A n) val with ⟨a', b', hagree, hs⟩
    refine ⟨a', b', fun m hm => ?_⟩
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hm with hmn | rfl
    · have hmlt : ltA A m (succA A n) := by
        rcases hmn with ⟨d, hd⟩
        exact ⟨d, by rw [pa_add_succ hPA, hd]⟩
      have hm_tab := htab m hmn
      refine ⟨fun hlt4 => by rw [hagree m hmlt, hm_tab.1 hlt4], fun hge4 => ?_⟩
      have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
      have hs_lt : ltA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) (pa_lt_trans hPA hqlt hmlt)
      have hf_lt : ltA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) (pa_lt_trans hPA hqlt hmlt)
      rw [hagree m hmlt, hagree _ hs_lt, hagree _ hf_lt]
      exact hm_tab.2 hge4
    · refine ⟨fun hlt4 => by rw [hs]; simp [val, hlt4], fun hge4 => ?_⟩
      have hnotlt : ¬ ltA A (succA A n) (ofNatA A 4) := pa_not_lt_of_le hPA hge4
      have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
      have hs_lt :
        ltA A (sndC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) hqlt
      have hf_lt :
        ltA A (fstC A (divA A (subA A (succA A n) (ofNatA A 4)) (ofNatA A 4))) (succA A n) :=
        pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) hqlt
      rw [hs, hagree _ hs_lt, hagree _ hf_lt]
      simp [val, hnotlt]

theorem pa_swTable_uniq {x₁ a₁ b₁ x₂ a₂ b₂ : A}
    (h1 : SwTableA A x₁ a₁ b₁) (h2 : SwTableA A x₂ a₂ b₂) :
    ∀ m : A, leA A m x₁ → leA A m x₂ → betaA A a₁ b₁ m = betaA A a₂ b₂ m := by
  have hP : Definable1 A (fun m => leA A m x₁ → leA A m x₂ → betaA A a₁ b₁ m = betaA A a₂ b₂ m) :=
    (Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const x₁)).imp
      ((Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const x₂)).imp
        (Definable1.eq_funs
          (pa_definableFun1_beta hPA (DefinableFun1.const a₁)
            (DefinableFun1.const b₁) DefinableFun1.id)
          (pa_definableFun1_beta hPA (DefinableFun1.const a₂)
            (DefinableFun1.const b₂) DefinableFun1.id)))
  refine pa_strong_induction hPA hP ?_
  intro m ih hm1 hm2
  rcases pa_lt_or_ge hPA m (ofNatA A 4) with hlt4 | hge4
  · rw [(h1 m hm1).1 hlt4, (h2 m hm2).1 hlt4]
  · rw [(h1 m hm1).2 hge4, (h2 m hm2).2 hge4]
    have hqlt := pa_div4_sub4_lt_of_ge4 hPA hge4
    have hs_lt : ltA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) hqlt
    have hf_lt : ltA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) hqlt
    have hs_le : leA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      ((pa_lt_iff_le_and_ne hPA).mp hs_lt).1
    have hf_le : leA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
      ((pa_lt_iff_le_and_ne hPA).mp hf_lt).1
    rw [ih _ hs_lt (pa_le_trans hPA hs_le hm1) (pa_le_trans hPA hs_le hm2),
        ih _ hf_lt (pa_le_trans hPA hf_le hm1) (pa_le_trans hPA hf_le hm2)]

/-- `PA`-internal self-inverse `+4`-shifted `MUL4P4` involution `swA : A → A`. -/
noncomputable def swA (A : Type) [L_arith.Structure A] (hPA : A ⊨ PA) (x : A) : A :=
  let a := Classical.choose (pa_swTable_exists hPA x)
  let b := Classical.choose (Classical.choose_spec (pa_swTable_exists hPA x))
  betaA A a b x

theorem pa_swA_eq_of_table {x a b m : A} (ht : SwTableA A x a b) (hm : leA A m x) :
    swA A hPA m = betaA A a b m := by
  unfold swA
  have ht_m := Classical.choose_spec (Classical.choose_spec (pa_swTable_exists hPA m))
  exact pa_swTable_uniq hPA ht_m ht m (pa_le_refl hPA m) hm

theorem pa_swA_eq_iff (x y : A) :
    swA A hPA x = y ↔ ∃ a b : A, SwTableA A x a b ∧ betaA A a b x = y := by
  constructor
  · intro h
    rcases pa_swTable_exists hPA x with ⟨a, b, ht⟩
    exact ⟨a, b, ht, (pa_swA_eq_of_table hPA ht (pa_le_refl hPA x)).symm.trans h⟩
  · rintro ⟨a, b, ht, hb⟩
    exact (pa_swA_eq_of_table hPA ht (pa_le_refl hPA x)).trans hb

theorem pa_definableFun1_swA : DefinableFun1 A (swA A hPA) := by
  refine Definable2.equiv (fun x y => pa_swA_eq_iff hPA x y) ?_
  refine Definable2.of_pair hPA ?_
  let fx : A → A := fun u => cFstA A (cFstA A u)
  let fy : A → A := fun u => cSndA A (cFstA A u)
  let fa : A → A := fun u => cFstA A (cSndA A u)
  let fb : A → A := fun u => cSndA A (cSndA A u)
  have hfx : DefinableFun1 A fx := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cFst hPA)
  have hfy : DefinableFun1 A fy := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cFst hPA)
  have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  have htab : Definable1 A (fun u => SwTableA A (fx u) (fa u) (fb u)) := by
    have hcomp := (pa_definable1_swTable_packed hPA).comp_fun
      (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hfx
        (DefinableFun1.app2 (pa_definableFun2_cPair hPA) hfa hfb))
    refine Definable1.equiv (fun u => ?_) hcomp
    simp [cFstA, cSndA, pa_cUnpair_cPair hPA]
  have heq : Definable1 A (fun u => betaA A (fa u) (fb u) (fx u) = fy u) :=
    Definable1.eq_funs (pa_definableFun1_beta hPA hfa hfb hfx) hfy
  exact Definable1.ex_pair hPA
    (R := fun p a b => SwTableA A (cFstA A p) a b ∧ betaA A a b (cFstA A p) = cSndA A p)
    (htab.and heq)

theorem pa_swA_lt4 {m : A} (hm : ltA A m (ofNatA A 4)) : swA A hPA m = m := by
  rcases pa_swTable_exists hPA m with ⟨a, b, ht⟩
  rw [pa_swA_eq_of_table hPA ht (pa_le_refl hPA m), (ht m (pa_le_refl hPA m)).1 hm]

theorem pa_swA_ge4 {m : A} (hm : leA A (ofNatA A 4) m) :
    swA A hPA m =
      addA A (addA A (mulA A (ofNatA A 4)
        (pairC A (swA A hPA (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))
                 (swA A hPA (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))))))
        (ofNatA A 4))
        (modA A (subA A m (ofNatA A 4)) (ofNatA A 4)) := by
  rcases pa_swTable_exists hPA m with ⟨a, b, ht⟩
  have hqlt := pa_div4_sub4_lt_of_ge4 hPA hm
  have hs_le : leA A (sndC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
    ((pa_lt_iff_le_and_ne hPA).mp (pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA _) hqlt)).1
  have hf_le : leA A (fstC A (divA A (subA A m (ofNatA A 4)) (ofNatA A 4))) m :=
    ((pa_lt_iff_le_and_ne hPA).mp (pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA _) hqlt)).1
  rw [pa_swA_eq_of_table hPA ht (pa_le_refl hPA m),
      pa_swA_eq_of_table hPA ht hs_le,
      pa_swA_eq_of_table hPA ht hf_le]
  exact (ht m (pa_le_refl hPA m)).2 hm

theorem pa_swA_zero : swA A hPA (zeroA A) = zeroA A :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))

theorem pa_swA_one : swA A hPA (ofNatA A 1) = ofNatA A 1 :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))

theorem pa_swA_two : swA A hPA (ofNatA A 2) = ofNatA A 2 :=
  pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 2 < 4))

private theorem pa_div_mod_four_pair (q r : A) (hr : ltA A r (ofNatA A 4)) :
    divA A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) = q ∧
    modA A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) = r := by
  have hspec : divModSpec A (addA A (mulA A (ofNatA A 4) q) r) (ofNatA A 4) q r :=
    Or.inr ⟨pa_four_ne_zero hPA, rfl, hr⟩
  exact pa_divMod_of_spec hPA hspec

theorem pa_swA_invol : ∀ n : A, swA A hPA (swA A hPA n) = n := by
  have hP : Definable1 A (fun n => swA A hPA (swA A hPA n) = n) :=
    Definable1.eq_funs ((pa_definableFun1_swA hPA).comp (pa_definableFun1_swA hPA)) DefinableFun1.id
  refine pa_strong_induction hPA hP ?_
  intro n ih
  rcases pa_lt_or_ge hPA n (ofNatA A 4) with hlt4 | hge4
  · rw [pa_swA_lt4 hPA hlt4, pa_swA_lt4 hPA hlt4]
  · rw [pa_swA_ge4 hPA hge4]
    set m' := subA A n (ofNatA A 4)
    set q := divA A m' (ofNatA A 4)
    set r := modA A m' (ofNatA A 4)
    have hr : ltA A r (ofNatA A 4) := pa_mod_lt hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)
    have hqlt : ltA A q n := pa_div4_sub4_lt_of_ge4 hPA hge4
    have hge4' : leA A (ofNatA A 4)
        (addA A (addA A (mulA A (ofNatA A 4) (pairC A (swA A hPA (sndC A q)) (swA A hPA
          (fstC A q)))) (ofNatA A 4)) r) :=
      pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_right _ r)
    rw [pa_swA_ge4 hPA hge4', pa_sub4_add4 hPA]
    have hdm :=
      pa_div_mod_four_pair hPA (pairC A (swA A hPA (sndC A q)) (swA A hPA (fstC A q))) r hr
    rw [hdm.1, hdm.2, pa_sndC_pairC hPA, pa_fstC_pairC hPA]
    rw [ih (fstC A q) (pa_lt_of_le_of_lt' hPA (pa_fstC_le hPA q) hqlt),
        ih (sndC A q) (pa_lt_of_le_of_lt' hPA (pa_sndC_le hPA q) hqlt),
        pa_pairC_unpairC hPA q]
    have h4m' : addA A (ofNatA A 4) m' = n := by
      rcases hge4 with ⟨d, hd⟩
      have hm' : m' = d := pa_sub_eq_of_add_eq hPA hd
      rw [hm', hd]
    have hqrm : addA A (mulA A (ofNatA A 4) q) r = m' :=
      (pa_div_add_mod hPA m' (ofNatA A 4) (pa_four_ne_zero hPA)).symm
    calc addA A (addA A (mulA A (ofNatA A 4) q) (ofNatA A 4)) r
        = addA A (addA A (ofNatA A 4) (mulA A (ofNatA A 4) q)) r := by
          rw [pa_add_comm hPA (mulA A (ofNatA A 4) q) (ofNatA A 4)]
      _ = addA A (ofNatA A 4) (addA A (mulA A (ofNatA A 4) q) r) := pa_add_assoc hPA _ _ _
      _ = addA A (ofNatA A 4) m' := by rw [hqrm]
      _ = n := h4m'

theorem pa_swA_inj {x y : A} (h : swA A hPA x = swA A hPA y) : x = y := by
  have h1 := congrArg (swA A hPA) h
  rwa [pa_swA_invol hPA, pa_swA_invol hPA] at h1

private theorem pa_swA_tag (x y t : A) (ht : ltA A t (ofNatA A 4)) :
    swA A hPA (addA A (addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 4)) t) =
      addA A (addA A (mulA A (ofNatA A 4) (pairC A (swA A hPA y) (swA A hPA x))) (ofNatA A 4)) t :=
        by
  have hge4 :
    leA A (ofNatA A 4) (addA A (addA A (mulA A (ofNatA A 4) (pairC A x y)) (ofNatA A 4)) t) :=
    pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_right _ t)
  rw [pa_swA_ge4 hPA hge4, pa_sub4_add4 hPA]
  have hdm := pa_div_mod_four_pair hPA (pairC A x y) t ht
  rw [hdm.1, hdm.2, pa_sndC_pairC hPA, pa_fstC_pairC hPA]

theorem pa_swA_cIA (a b : A) : swA A hPA (cIA A a b) = cISwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  simpa only [cIA, cISwA, pa_add_zero hPA] using h

theorem pa_swA_cQA (x a : A) : swA A hPA (cQA A x a) = cQSwA A (swA A hPA x) (swA A hPA a) := by
  have h := pa_swA_tag hPA a x (ofNatA A 1) ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))
  simpa only [cQA, cQSwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cMA (a b : A) : swA A hPA (cMA A a b) = cMSwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (ofNatA A 2) ((pa_ofNat_lt_iff hPA).mpr (by decide : 2 < 4))
  simpa only [cMA, cMSwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cEA (a b : A) : swA A hPA (cEA A a b) = cESwA A (swA A hPA a) (swA A hPA b) := by
  have h := pa_swA_tag hPA a b (ofNatA A 3) ((pa_ofNat_lt_iff hPA).mpr (by decide : 3 < 4))
  simpa only [cEA, cESwA, pa_add_assoc hPA, pa_ofNat_add hPA] using h

theorem pa_swA_cAxA16A (a d h : A) :
    swA A hPA (cAxA16A A a d h) = cAxA16SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA16A, cAxA16SwA, cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_two hPA]

theorem pa_swA_cAxA2A (d h : A) :
    swA A hPA (cAxA2A A d h) = cAxA2SwA A (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA2A, cAxA2SwA, cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_cEA hPA, pa_swA_two hPA]

theorem pa_swA_cAxA5'A (a d h : A) :
    swA A hPA (cAxA5'A A a d h) = cAxA5'SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxA5'A, cAxA5'SwA, pa_swA_cIA hPA, pa_swA_cQA hPA]

theorem pa_swA_cAxA7A (a d h u : A) :
    swA A hPA (cAxA7A A a d h u) =
      cAxA7SwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u) := by
  simp only [cAxA7A, cAxA7SwA, pa_swA_cIA hPA]

theorem pa_swA_cAxGA (a d h : A) :
    swA A hPA (cAxGA A a d h) = cAxGSwA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  simp only [cAxGA, cAxGSwA, cVMQA, cVMQSwA, cA34QA, cA34QSwA, cCoreQA, cCoreQSwA,
    cHPA, cHPSwA, cHSA, cHSSwA, cSubQA, cSubQSwA, cHBA, cHBSwA,
    cFA, pa_swA_cIA hPA, pa_swA_cQA hPA, pa_swA_cMA hPA, pa_swA_cEA hPA, pa_swA_two hPA]

end SwPA

end SwInvolutionPA

section SwExtraPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun1_cISwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cISwA A (f x) (g x)) := by
  unfold cISwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hg hf))
    (DefinableFun1.const (ofNatA A 4))

theorem pa_definableFun1_cQSwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cQSwA A (f x) (g x)) := by
  unfold cQSwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hf hg))
    (DefinableFun1.const (ofNatA A 5))

theorem pa_definableFun1_cMSwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cMSwA A (f x) (g x)) := by
  unfold cMSwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hg hf))
    (DefinableFun1.const (ofNatA A 6))

theorem pa_definableFun1_cESwA {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cESwA A (f x) (g x)) := by
  unfold cESwA
  exact DefinableFun1.app2 DefinableFun2.add
    (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 4))
      (DefinableFun1.app2 (pa_definableFun2_pairC hPA) hg hf))
    (DefinableFun1.const (ofNatA A 7))

theorem pa_definableFun1_cAxA16Sw {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA16SwA A (fa x) (fd x) (fh x)) := by
  have hcF : DefinableFun1 A (fun _ => cFA A) := DefinableFun1.const (cFA A)
  exact pa_definableFun1_cISwA hPA
    (pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA
      (pa_definableFun1_cQSwA hPA hfh hfa) hcF) hfd))
    (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfh hfd)
      hcF) hfa)

theorem pa_definableFun1_cAxA2Sw {fd fh : A → A}
    (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA2SwA A (fd x) (fh x)) :=
  pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cESwA hPA hfd hfh))
    (DefinableFun1.const (cFA A))

theorem pa_definableFun1_cAxA5'Sw {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxA5'SwA A (fa x) (fd x) (fh x)) :=
  pa_definableFun1_cISwA hPA
    (pa_definableFun1_cQSwA hPA hfd (pa_definableFun1_cQSwA hPA hfa hfh))
    (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cQSwA hPA hfd hfh))

theorem pa_definableFun1_cAxA7Sw {fa fd fh fu : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd)
    (hfh : DefinableFun1 A fh) (hfu : DefinableFun1 A fu) :
    DefinableFun1 A (fun x => cAxA7SwA A (fa x) (fd x) (fh x) (fu x)) :=
  pa_definableFun1_cISwA hPA
    (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA hfa hfu) hfd)
    (pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA hfd hfa)
      (pa_definableFun1_cISwA hPA hfh hfa))

theorem pa_definableFun1_cAxGSw {fa fd fh : A → A}
    (hfa : DefinableFun1 A fa) (hfd : DefinableFun1 A fd) (hfh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => cAxGSwA A (fa x) (fd x) (fh x)) := by
  have hcF : DefinableFun1 A (fun _ => cFA A) := DefinableFun1.const (cFA A)
  have hvm := pa_definableFun1_cISwA hPA (pa_definableFun1_cMSwA hPA hfd hfh)
    (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cMSwA hPA hfd hfh))
  have ha34 := pa_definableFun1_cISwA hPA
    (pa_definableFun1_cISwA hPA
      (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA
        (pa_definableFun1_cMSwA hPA hfa hfh) (pa_definableFun1_cMSwA hPA hfa hfd)))
      (pa_definableFun1_cISwA hPA
        (pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA
          (pa_definableFun1_cMSwA hPA hfh hfa) (pa_definableFun1_cMSwA hPA hfd hfa))) hcF))
    (pa_definableFun1_cESwA hPA hfd hfh)
  have hhb := pa_definableFun1_cQSwA hPA hfh
    (pa_definableFun1_cISwA hPA hfa
      (pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cISwA hPA hfa
        (pa_definableFun1_cMSwA hPA hfa hfh))) hcF))
  have hsub :=
    pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA (pa_definableFun1_cMSwA hPA hfh hfa)
    (pa_definableFun1_cMSwA hPA hfd hfa))
  have hhs := pa_definableFun1_cQSwA hPA hfd
    (pa_definableFun1_cISwA hPA hfa (pa_definableFun1_cISwA hPA (pa_definableFun1_cQSwA hPA hfd
      (pa_definableFun1_cISwA hPA hsub hhb)) hcF))
  have hhp :=
    pa_definableFun1_cQSwA hPA hfh (pa_definableFun1_cISwA hPA hhs
    (pa_definableFun1_cMSwA hPA hfa hfh))
  have hcore :=
    pa_definableFun1_cQSwA hPA hfa (pa_definableFun1_cISwA hPA hhb
    (pa_definableFun1_cISwA hPA hhp hcF))
  exact pa_definableFun1_cISwA hPA (pa_definableFun1_cISwA hPA hvm
    (pa_definableFun1_cISwA hPA ha34 hcore)) hcF

theorem pa_cQSw_ne_cISw (x a u v : A) : cQSwA A x a ≠ cISwA A u v := by
  intro heq
  unfold cQSwA cISwA at heq
  have hmod := congrArg (fun t => modA A t (ofNatA A 4)) heq
  have hL : modA A (addA A (mulA A (ofNatA A 4) (pairC A x a)) (ofNatA A 5)) (ofNatA A 4) =
      ofNatA A 1 := by
    have h5 : ofNatA A 5 = addA A (ofNatA A 4) (ofNatA A 1) := (pa_ofNat_add hPA 4 1).symm
    rw [h5, ← pa_add_assoc hPA, ← pa_mul_succ hPA, pa_add_comm hPA, pa_mul_comm hPA (ofNatA A 4),
      pa_mod_add_mul_right hPA]
    exact pa_mod_eq_of_lt hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 4))
  have hR : modA A (addA A (mulA A (ofNatA A 4) (pairC A v u)) (ofNatA A 4)) (ofNatA A 4) =
    zeroA A := by
    rw [← pa_mul_succ hPA, ← pa_zero_add hPA (mulA A (ofNatA A 4) _),
      pa_mul_comm hPA (ofNatA A 4), pa_mod_add_mul_right hPA, ← pa_ofNat_zero]
    exact pa_mod_eq_of_lt hPA ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4))
  rw [hL, hR] at hmod
  exact absurd (pa_ofNat_inj hPA (hmod.trans (pa_ofNat_zero (A := A)).symm)) (by decide)

theorem pa_left_le_cISw (a b : A) : leA A a (cISwA A a b) :=
  pa_le_trans hPA (pa_right_le_pairC hPA b a)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cISw (a b : A) : leA A b (cISwA A a b) :=
  pa_le_trans hPA (pa_left_le_pairC hPA b a)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ ((pa_ofNat_lt_iff hPA).mpr
      (by decide : 0 < 4)))
      (pa_le_add_self_right _ _))

end SwExtraPA

section EnumeratorArith


/-- 4-register memory of the 3-command enumerator `(t, w, d, h)` over `A`. -/
structure CMemA (A : Type) where
  t : A
  w : A
  d : A
  h : A

/-- Full 6-register enumerator store `(np, pl, t, w, d, h)` over `A`. -/
structure CStoreA (A : Type) where
  np : A
  pl : A
  mem : CMemA A

/-- Initial enumerator store `(np = 2, pl = 0, mem = 0)` over `A`. -/
noncomputable def cInitStoreA (A : Type) [L_arith.Structure A] : CStoreA A :=
  ⟨ofNatA A 2, zeroA A, ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩⟩

/-- Encode `CMemA A` into `A` using nested `cPairA`. -/
noncomputable def encodeCMemA (A : Type) [L_arith.Structure A] (m : CMemA A) : A :=
  cPairA A m.t (cPairA A m.w (cPairA A m.d m.h))

noncomputable def decodeCMemA (A : Type) [L_arith.Structure A] (z : A) : CMemA A :=
  ⟨cFstA A z, cFstA A (cSndA A z), cFstA A (cSndA A (cSndA A z)), cSndA A (cSndA A (cSndA A z))⟩

/-- Encode `CStoreA A` into `A` using nested `cPairA`. -/
noncomputable def encodeCStoreA (A : Type) [L_arith.Structure A] (st : CStoreA A) : A :=
  cPairA A st.np (cPairA A st.pl (encodeCMemA A st.mem))

noncomputable def decodeCStoreA (A : Type) [L_arith.Structure A] (z : A) : CStoreA A :=
  ⟨cFstA A z, cFstA A (cSndA A z), decodeCMemA A (cSndA A (cSndA A z))⟩

section StoreEncodingPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_decodeCMemA_encode (m : CMemA A) : decodeCMemA A (encodeCMemA A m) = m := by
  cases m
  simp only [decodeCMemA, encodeCMemA, cFstA, cSndA, pa_cUnpair_cPair hPA]

theorem pa_encodeCMemA_decode (z : A) : encodeCMemA A (decodeCMemA A z) = z := by
  simp only [encodeCMemA, decodeCMemA, pa_cPair_cUnpair hPA]

theorem pa_encodeCMemA_inj {m₁ m₂ : CMemA A} (h : encodeCMemA A m₁ = encodeCMemA A m₂) :
    m₁ = m₂ := by
  have h' := congrArg (decodeCMemA A) h
  simpa only [pa_decodeCMemA_encode hPA] using h'

theorem pa_decodeCStoreA_encode (st : CStoreA A) : decodeCStoreA A (encodeCStoreA A st) = st := by
  cases st
  simp only [decodeCStoreA, encodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
    pa_decodeCMemA_encode hPA]

theorem pa_encodeCStoreA_decode (z : A) : encodeCStoreA A (decodeCStoreA A z) = z := by
  simp only [encodeCStoreA, decodeCStoreA, pa_encodeCMemA_decode hPA, pa_cPair_cUnpair hPA]

theorem pa_encodeCStoreA_inj {st₁ st₂ : CStoreA A}
    (h : encodeCStoreA A st₁ = encodeCStoreA A st₂) : st₁ = st₂ := by
  have h' := congrArg (decodeCStoreA A) h
  simpa only [pa_decodeCStoreA_encode hPA] using h'

end StoreEncodingPA

/-- Proof-word commands over `A`. -/
inductive CCmdA (A : Type)
  | shift : CCmdA A
  | mp (x : A) : CCmdA A
  | ax (a x y : A) : CCmdA A

open Classical in
noncomputable def cDecodeStepA (A : Type) [L_arith.Structure A] (code : A) : CCmdA A × A :=
  let tag := fstC A code
  let rest := sndC A code
  if tag = zeroA A then (.shift, rest)
  else if tag = ofNatA A 1 then (.mp (fstC A rest), sndC A rest)
  else
    let a := subA A tag (ofNatA A 2)
    let y := fstC A rest
    let p2 := sndC A rest
    (.ax a (fstC A p2) y, sndC A p2)

open Classical in
noncomputable def cStepCmdA (A : Type) [L_arith.Structure A] (cmd : CCmdA A) (m : CMemA A) :
    Option (CMemA A) :=
  match cmd with
  | .shift =>
    if addA A m.t m.h = ofNatA A 1 then none
    else some ⟨m.h, sndC A m.w, m.d, fstC A m.w⟩
  | .mp x =>
    let v := addA A m.d x
    if m.h = cISwA A m.t v then some ⟨v, pairC A (zeroA A) m.w, v, zeroA A⟩
    else some ⟨zeroA A, m.w, v, zeroA A⟩
  | .ax a x y =>
    let u := m.d
    let d2 := addA A m.d x
    let h2 := addA A m.h y
    let w0 := pairC A m.t m.w
    let w1 := pairC A (cQSwA A m.d m.h) w0
    let w2 := pairC A (cAxA7SwA A a d2 h2 u) w1
    let w3 := pairC A (cAxA2SwA A d2 h2) w2
    let w4 := pairC A (cAxA5'SwA A a d2 h2) w3
    let w5 := pairC A (cAxA16SwA A a d2 h2) w4
    let t' := if a ≠ d2 ∧ a ≠ h2 then cAxGSwA A a d2 h2 else zeroA A
    some ⟨t', w5, zeroA A, zeroA A⟩

open Classical in
noncomputable def cStepPlA (A : Type) [L_arith.Structure A] (code : A) (m : CMemA A) :
    Option (A × CMemA A) :=
  let dc := cDecodeStepA A code
  match dc.1 with
  | .ax a x y =>
    match cStepCmdA A (.ax a x y) m with
    | none => none
    | some mem' =>
      if a = addA A m.d x then
        some (sndC A dc.2, ⟨zeroA A, mem'.w, fstC A dc.2, zeroA A⟩)
      else
        some (dc.2, mem')
  | cmd =>
    match cStepCmdA A cmd m with
    | none => none
    | some mem' => some (dc.2, mem')

open Classical in
noncomputable def cEnumStepA (A : Type) [L_arith.Structure A] (st : CStoreA A) :
    Option (CStoreA A) :=
  let np' := if st.pl = zeroA A then succA A st.np else st.np
  let code := if st.pl = zeroA A then st.np else subA A st.pl (ofNatA A 1)
  match cStepPlA A code st.mem with
  | none => none
  | some (pl', mem') => some ⟨np', pl', mem'⟩

/-- Word constructors matching `CGB2Calc` proof-word / tail encodings. -/
noncomputable def cWordShiftA (A : Type) [L_arith.Structure A] (tail : A) : A :=
  pairC A (zeroA A) tail

noncomputable def cWordMpA (A : Type) [L_arith.Structure A] (x tail : A) : A :=
  pairC A (ofNatA A 1) (pairC A x tail)

noncomputable def cWordAxA (A : Type) [L_arith.Structure A] (a x y tail : A) : A :=
  pairC A (addA A a (ofNatA A 2)) (pairC A y (pairC A x tail))

/-- Single-step coded transitions on `CStoreA A` codes in `A`. -/
noncomputable def ArithCEnumStepCode (A : Type) [L_arith.Structure A] (z z' : A) : Prop :=
  cEnumStepA A (decodeCStoreA A z) = some (decodeCStoreA A z')

/-- `k`-step `β`-sequence reachability for `cEnumStepA` from `st₀` to `stₖ`. -/
noncomputable def ArithCEnumReaches (A : Type) [L_arith.Structure A]
    (k a b : A) (st₀ stₖ : CStoreA A) : Prop :=
  betaA A a b (zeroA A) = encodeCStoreA A st₀ ∧
  (∀ i : A, ltA A i k → ArithCEnumStepCode A (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b k = encodeCStoreA A stₖ

/-- `cEnumStepA` reaches a halting state (`cEnumStepA stₖ = none`) from `cInitStoreA A`. -/
def ArithCEnumHalts (A : Type) [L_arith.Structure A] : Prop :=
  ∃ (k a b : A) (stₖ : CStoreA A),
    ArithCEnumReaches A k a b (cInitStoreA A) stₖ ∧ cEnumStepA A stₖ = none

section EnumStepPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_cDecodeStepA_snd_le (code : A) : leA A (cDecodeStepA A code).2 code := by
  unfold cDecodeStepA
  dsimp only
  split_ifs
  · exact pa_sndC_le hPA code
  · exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_sndC_le hPA code)
  · exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_le_trans hPA (pa_sndC_le hPA _)
      (pa_sndC_le hPA code))

theorem pa_cStepPlA_snd_le {code pl' : A} {m m' : CMemA A}
    (h : cStepPlA A code m = some (pl', m')) : leA A pl' code := by
  unfold cStepPlA at h
  dsimp only at h
  cases hd : (cDecodeStepA A code).1 with
  | shift =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A .shift m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact pa_cDecodeStepA_snd_le hPA code
  | mp x =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A (.mp x) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact pa_cDecodeStepA_snd_le hPA code
  | ax a x y =>
    rw [hd] at h; dsimp only at h
    cases hc : cStepCmdA A (.ax a x y) m with
    | none => rw [hc] at h; cases h
    | some _ =>
      rw [hc] at h; dsimp only at h
      by_cases had : a = addA A m.d x
      · rw [ite_eq_left had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact pa_le_trans hPA (pa_sndC_le hPA _) (pa_cDecodeStepA_snd_le hPA code)
      · rw [ite_eq_right had] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; exact pa_cDecodeStepA_snd_le hPA code

omit hPA in
theorem pa_cStepPlA_none_iff (code : A) (m : CMemA A) :
    (cStepPlA A code m = none) ↔ (fstC A code = zeroA A ∧ addA A m.t m.h = ofNatA A 1) := by
  unfold cStepPlA cDecodeStepA cStepCmdA
  by_cases ht0 : fstC A code = zeroA A
  · rw [ite_eq_left ht0]; dsimp only
    by_cases hsum : addA A m.t m.h = ofNatA A 1
    · simp [ht0, hsum]
    · simp [ht0, hsum]
  · by_cases ht1 : fstC A code = ofNatA A 1
    · rw [ite_eq_right ht0, ite_eq_left ht1]; dsimp only
      split_ifs <;> simp [ht0]
    · rw [ite_eq_right ht0, ite_eq_right ht1]; dsimp only
      split_ifs <;> simp [ht0]

theorem pa_cDecodeStepA_wordShift (tail : A) :
    cDecodeStepA A (cWordShiftA A tail) = (.shift, tail) := by
  unfold cDecodeStepA cWordShiftA
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem pa_cDecodeStepA_wordMp (x tail : A) :
    cDecodeStepA A (cWordMpA A x tail) = (.mp x, tail) := by
  unfold cDecodeStepA cWordMpA
  have h10 : ofNatA A 1 ≠ zeroA A := pa_succ_ne_zero hPA _
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA, h10]

theorem pa_cDecodeStepA_wordAx (a x y tail : A) :
    cDecodeStepA A (cWordAxA A a x y tail) = (.ax a x y, tail) := by
  unfold cDecodeStepA cWordAxA
  have hne0 : addA A a (ofNatA A 2) ≠ zeroA A := fun h => by
    have := (pa_add_eq_zero_iff hPA).mp h
    exact pa_succ_ne_zero hPA _ this.2
  have hne1 : addA A a (ofNatA A 2) ≠ ofNatA A 1 := fun h => by
    have hge : leA A (ofNatA A 2) (addA A a (ofNatA A 2)) := pa_le_add_self_left hPA a _
    rw [h] at hge
    exact absurd ((pa_ofNat_le_iff hPA).mp hge) (by decide)
  have hsub : subA A (addA A a (ofNatA A 2)) (ofNatA A 2) = a :=
    pa_sub_eq_of_add_eq hPA (pa_add_comm hPA (ofNatA A 2) a)
  simp [pa_fstC_pairC hPA, pa_sndC_pairC hPA, hne0, hne1, hsub]

private theorem pa_definableFun1_fstC_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => fstC A (f x)) :=
  (pa_definableFun1_fstC hPA).comp hf

private theorem pa_definableFun1_sndC_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => sndC A (f x)) :=
  (pa_definableFun1_sndC hPA).comp hf

private theorem pa_definableFun1_pairC_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => pairC A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_pairC hPA) hf hg

private theorem pa_definableFun1_cFstA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cFstA A (f x)) :=
  (pa_definableFun1_cFst hPA).comp hf

private theorem pa_definableFun1_cSndA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cSndA A (f x)) :=
  (pa_definableFun1_cSnd hPA).comp hf

private theorem pa_definableFun1_cPairA_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf hg

private theorem pa_definableFun1_sub_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => subA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_sub hPA) hf hg

omit hPA in
private theorem pa_definableFun1_add_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => addA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.add hf hg

private theorem pa_definable_stepPlRel {fc fpl' fmt fmw fmd fmh fmt' fmw' fmd' fmh' : A → A}
    (hfc : DefinableFun1 A fc) (hfpl' : DefinableFun1 A fpl')
    (hfmt : DefinableFun1 A fmt) (hfmw : DefinableFun1 A fmw)
    (hfmd : DefinableFun1 A fmd) (hfmh : DefinableFun1 A fmh)
    (hfmt' : DefinableFun1 A fmt') (hfmw' : DefinableFun1 A fmw')
    (hfmd' : DefinableFun1 A fmd') (hfmh' : DefinableFun1 A fmh') :
    Definable1 A (fun z =>
      cStepPlA A (fc z) ⟨fmt z, fmw z, fmd z, fmh z⟩ =
        some (fpl' z, ⟨fmt' z, fmw' z, fmd' z, fmh' z⟩)) := by
  have htag := pa_definableFun1_fstC_f hPA hfc
  have hrest := pa_definableFun1_sndC_f hPA hfc
  have h0 : Definable1 A (fun z => fstC A (fc z) = zeroA A ∧
      addA A (fmt z) (fmh z) ≠ ofNatA A 1 ∧
      fpl' z = sndC A (fc z) ∧
      fmt' z = fmh z ∧ fmw' z = sndC A (fmw z) ∧ fmd' z = fmd z ∧ fmh' z = fstC A (fmw z)) :=
    (Definable1.eq_const_right (c := zeroA A) htag).and
      ((Definable1.eq_const_right (c := ofNatA A 1) (pa_definableFun1_add_f hfmt hfmh)).not.and
        ((Definable1.eq_funs hfpl' hrest).and
          ((Definable1.eq_funs hfmt' hfmh).and
            ((Definable1.eq_funs hfmw' (pa_definableFun1_sndC_f hPA hfmw)).and
              ((Definable1.eq_funs hfmd' hfmd).and
                (Definable1.eq_funs hfmh' (pa_definableFun1_fstC_f hPA hfmw)))))))
  have hv := pa_definableFun1_add_f hfmd (pa_definableFun1_fstC_f hPA hrest)
  have hiv := pa_definableFun1_cISwA hPA hfmt hv
  have hrest1 := pa_definableFun1_sndC_f hPA hrest
  have h1 : Definable1 A (fun z => fstC A (fc z) = ofNatA A 1 ∧
      fpl' z = sndC A (sndC A (fc z)) ∧
      ((fmh z = cISwA A (fmt z) (addA A (fmd z) (fstC A (sndC A (fc z)))) ∧
        fmt' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧
        fmw' z = pairC A (zeroA A) (fmw z) ∧
        fmd' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧ fmh' z = zeroA A) ∨
       (fmh z ≠ cISwA A (fmt z) (addA A (fmd z) (fstC A (sndC A (fc z)))) ∧
        fmt' z = zeroA A ∧ fmw' z = fmw z ∧
        fmd' z = addA A (fmd z) (fstC A (sndC A (fc z))) ∧ fmh' z = zeroA A))) :=
    (Definable1.eq_const_right (c := ofNatA A 1) htag).and
      ((Definable1.eq_funs hfpl' hrest1).and
        (((Definable1.eq_funs hfmh hiv).and
          ((Definable1.eq_funs hfmt' hv).and
            ((Definable1.eq_funs hfmw' (pa_definableFun1_pairC_f hPA (DefinableFun1.const
              (zeroA A)) hfmw)).and
              ((Definable1.eq_funs hfmd' hv).and (Definable1.eq_const_right
                (c := zeroA A) hfmh'))))).or
         ((Definable1.eq_funs hfmh hiv).not.and
          ((Definable1.eq_const_right (c := zeroA A) hfmt').and
            ((Definable1.eq_funs hfmw' hfmw).and
              ((Definable1.eq_funs hfmd' hv).and (Definable1.eq_const_right
                (c := zeroA A) hfmh')))))))
  have ha := pa_definableFun1_sub_f hPA htag (DefinableFun1.const (ofNatA A 2))
  have hy := pa_definableFun1_fstC_f hPA hrest
  have hx := pa_definableFun1_fstC_f hPA hrest1
  have hrest2 := pa_definableFun1_sndC_f hPA hrest1
  have hd2 := pa_definableFun1_add_f hfmd hx
  have hh2 := pa_definableFun1_add_f hfmh hy
  have hw0 := pa_definableFun1_pairC_f hPA hfmt hfmw
  have hw1 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cQSwA hPA hfmd hfmh) hw0
  have hw2 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA7Sw hPA ha hd2 hh2 hfmd) hw1
  have hw3 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA2Sw hPA hd2 hh2) hw2
  have hw4 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA5'Sw hPA ha hd2 hh2) hw3
  have hw5 := pa_definableFun1_pairC_f hPA (pa_definableFun1_cAxA16Sw hPA ha hd2 hh2) hw4
  have hG := pa_definableFun1_cAxGSw hPA ha hd2 hh2
  have h2_fall :=
    (Definable1.eq_funs ha hd2).and
      ((Definable1.eq_funs hfpl' (pa_definableFun1_sndC_f hPA hrest2)).and
        ((Definable1.eq_const_right (c := zeroA A) hfmt').and
          ((Definable1.eq_funs hfmw' hw5).and
            ((Definable1.eq_funs hfmd' (pa_definableFun1_fstC_f hPA hrest2)).and
              (Definable1.eq_const_right (c := zeroA A) hfmh')))))
  have h2_nofall :=
    (Definable1.eq_funs ha hd2).not.and
      ((Definable1.eq_funs hfpl' hrest2).and
        ((((Definable1.eq_funs ha hh2).not.and (Definable1.eq_funs hfmt' hG)).or
          ((Definable1.eq_funs ha hh2).and (Definable1.eq_const_right (c := zeroA A) hfmt'))).and
          ((Definable1.eq_funs hfmw' hw5).and
            ((Definable1.eq_const_right (c := zeroA A) hfmd').and
              (Definable1.eq_const_right (c := zeroA A) hfmh')))))
  have h2 :=
    (Definable1.eq_const_right (c := zeroA A) htag).not.and
      ((Definable1.eq_const_right (c := ofNatA A 1) htag).not.and
        (h2_fall.or h2_nofall))
  refine Definable1.equiv (fun z => ?_) (h0.or (h1.or h2))
  dsimp only [cStepPlA, cDecodeStepA, cStepCmdA]
  by_cases ht0 : fstC A (fc z) = zeroA A
  · rw [ite_eq_left ht0]
    dsimp only
    constructor
    · intro hs
      left
      by_cases hsum : addA A (fmt z) (fmh z) = ofNatA A 1
      · rw [ite_eq_left hsum] at hs; cases hs
      · rw [ite_eq_right hsum] at hs
        have hmk := Option.some.inj hs
        have hpl := (congrArg Prod.fst hmk).symm
        have hm := congrArg Prod.snd hmk
        exact ⟨ht0, hsum, hpl, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
          (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩
    · rintro (⟨_, hsum, hpl, hmt, hmw, hmd, hmh⟩ | ⟨h01, _⟩ | ⟨h00, _⟩)
      · simp only [ite_eq_right hsum, hpl, hmt, hmw, hmd, hmh]
      · exact False.elim (pa_succ_ne_zero hPA _ (ht0.symm.trans h01).symm)
      · exact False.elim (h00 ht0)
  · by_cases ht1 : fstC A (fc z) = ofNatA A 1
    · rw [ite_eq_right ht0, ite_eq_left ht1]
      dsimp only
      constructor
      · intro hs
        right; left
        split_ifs at hs with heq
        · have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact ⟨ht1, hpl, Or.inl ⟨heq, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩⟩
        · have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact ⟨ht1, hpl, Or.inr ⟨heq, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩⟩
      · rintro (⟨hz, _⟩ | ⟨_, hpl, (⟨heq, ht, hw, hd, hh⟩ | ⟨hne, ht, hw, hd, hh⟩)⟩ | ⟨_, hne1, _⟩)
        · exact False.elim (ht0 hz)
        · simp only [ite_eq_left heq, hpl, ht, hw, hd, hh]
        · simp only [ite_eq_right hne, hpl, ht, hw, hd, hh]
        · exact False.elim (hne1 ht1)
    · rw [ite_eq_right ht0, ite_eq_right ht1]
      dsimp only
      constructor
      · intro hs
        right; right
        refine ⟨ht0, ht1, ?_⟩
        by_cases had : subA A (fstC A (fc z)) (ofNatA A 2) =
          addA A (fmd z) (fstC A (sndC A (sndC A (fc z))))
        · rw [ite_eq_left had] at hs
          have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          exact Or.inl ⟨had, hpl, (congrArg CMemA.t hm).symm, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩
        · rw [ite_eq_right had] at hs
          have hmk := Option.some.inj hs
          have hpl := (congrArg Prod.fst hmk).symm
          have hm := congrArg Prod.snd hmk
          refine Or.inr ⟨had, hpl, ?_, (congrArg CMemA.w hm).symm,
            (congrArg CMemA.d hm).symm, (congrArg CMemA.h hm).symm⟩
          by_cases hah : subA A (fstC A (fc z)) (ofNatA A 2) =
            addA A (fmh z) (fstC A (sndC A (fc z)))
          · right; refine ⟨hah, ?_⟩
            have ht' := (congrArg CMemA.t hm).symm
            simpa [had, hah] using ht'
          · left; refine ⟨hah, ?_⟩
            have ht' := (congrArg CMemA.t hm).symm
            simpa [had, hah] using ht'
      · rintro (⟨hz, _⟩ | ⟨h01, _⟩ | ⟨_, _, htr⟩)
        · exact False.elim (ht0 hz)
        · exact False.elim (ht1 h01)
        · rcases htr with ⟨had, hpl, ht, hw, hd, hh⟩ | ⟨had, hpl, hgh, hw, hd, hh⟩
          · simp only [ite_eq_left had, hpl, ht, hw, hd, hh]
          · rcases hgh with ⟨hah, ht⟩ | ⟨hah, ht⟩
            · simp only [ite_eq_right had, ite_eq_left (And.intro had hah), hpl, ht, hw, hd, hh]
            · have hnot :
                ¬ (subA A (fstC A (fc z)) (ofNatA A 2) ≠
                addA A (fmd z) (fstC A (sndC A (sndC A (fc z)))) ∧
                subA A (fstC A (fc z)) (ofNatA A 2) ≠ addA A (fmh z) (fstC A (sndC A (fc z)))) :=
                fun h => h.2 hah
              simp only [ite_eq_right had, ite_eq_right hnot, hpl, ht, hw, hd, hh]

theorem pa_definable2_arithCEnumStepCode : Definable2 A (ArithCEnumStepCode A) := by
  refine Definable2.of_pair hPA ?_
  have hz : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
  have hz' : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
  have hnp := pa_definableFun1_cFstA_f hPA hz
  have hpl := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hz)
  have hm := pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hz)
  have hmt := pa_definableFun1_cFstA_f hPA hm
  have hmw := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hm)
  have hmd :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm))
  have hmh :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm))
  have hnp' := pa_definableFun1_cFstA_f hPA hz'
  have hpl' := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hz')
  have hm' := pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hz')
  have hmt' := pa_definableFun1_cFstA_f hPA hm'
  have hmw' := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hm')
  have hmd' :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm'))
  have hmh' :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm'))
  have hbr0 := (Definable1.eq_const_right (c := zeroA A) hpl).and
    ((Definable1.eq_funs hnp' (DefinableFun1.succ.comp hnp)).and
      (pa_definable_stepPlRel hPA hnp hpl' hmt hmw hmd hmh hmt' hmw' hmd' hmh'))
  have hc1 := pa_definableFun1_sub_f hPA hpl (DefinableFun1.const (ofNatA A 1))
  have hbr1 := (Definable1.eq_const_right (c := zeroA A) hpl).not.and
    ((Definable1.eq_funs hnp' hnp).and
      (pa_definable_stepPlRel hPA hc1 hpl' hmt hmw hmd hmh hmt' hmw' hmd' hmh'))
  refine Definable1.equiv (fun w => ?_) (hbr0.or hbr1)
  show ArithCEnumStepCode A (cFstA A w) (cSndA A w) ↔ _
  unfold ArithCEnumStepCode cEnumStepA decodeCStoreA decodeCMemA
  by_cases hpl0 : cFstA A (cSndA A (cFstA A w)) = zeroA A
  · simp only [ite_eq_left hpl0]
    constructor
    · intro h
      left
      cases hcmd : cStepPlA A (cFstA A (cFstA A w)) _ with
      | none => rw [hcmd] at h; cases h
      | some res =>
        rcases res with ⟨pl1, m1⟩
        rw [hcmd] at h
        have hst := Option.some.inj h
        have hnp_eq := (congrArg CStoreA.np hst).symm
        have hpl_eq : pl1 = _ := congrArg CStoreA.pl hst
        have hm_eq : m1 = _ := congrArg CStoreA.mem hst
        refine ⟨hpl0, hnp_eq, ?_⟩
        exact congrArg some (Prod.ext hpl_eq hm_eq)
    · rintro (⟨_, hnp_eq, hplm⟩ | ⟨hne, _⟩)
      · rw [hplm]; dsimp only; rw [← hnp_eq]
      · exact False.elim (hne hpl0)
  · simp only [ite_eq_right hpl0]
    constructor
    · intro h
      right
      cases hcmd : cStepPlA A (subA A (cFstA A (cSndA A (cFstA A w))) (ofNatA A 1)) _ with
      | none => rw [hcmd] at h; cases h
      | some res =>
        rcases res with ⟨pl1, m1⟩
        rw [hcmd] at h
        have hst := Option.some.inj h
        have hnp_eq := (congrArg CStoreA.np hst).symm
        have hpl_eq : pl1 = _ := congrArg CStoreA.pl hst
        have hm_eq : m1 = _ := congrArg CStoreA.mem hst
        refine ⟨hpl0, hnp_eq, ?_⟩
        exact congrArg some (Prod.ext hpl_eq hm_eq)
    · rintro (⟨h0, _⟩ | ⟨_, hnp_eq, hplm⟩)
      · exact False.elim (hpl0 h0)
      · rw [hplm]; dsimp only; rw [← hnp_eq]

theorem arithCEnumStep_single_step {st₀ st₁ : CStoreA A} (h : cEnumStepA A st₀ = some st₁) :
    ∃ a b : A, ArithCEnumReaches A (ofNatA A 1) a b st₀ st₁ := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (encodeCStoreA A st₀) with ⟨a₀, b₀, _, h0⟩
  rcases pa_beta_extend hPA a₀ b₀ (ofNatA A 1) (encodeCStoreA A st₁) with ⟨a, b, hagree, h1⟩
  refine ⟨a, b, ?_, ?_, h1⟩
  · have hlt : ltA A (zeroA A) (ofNatA A 1) :=
      (pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1)
    rw [hagree (zeroA A) hlt, h0]
  · intro i hi
    rcases pa_lt_ofNat_cases hPA hi with ⟨k, hk, rfl⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [pa_ofNat_zero, hagree (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1)),
      h0, show succA A (zeroA A) = ofNatA A 1 from rfl, h1]
    unfold ArithCEnumStepCode
    simpa only [pa_decodeCStoreA_encode hPA] using h

theorem arithCEnumReaches_trans {k₁ a₁ b₁ k₂ a₂ b₂ : A} {st₀ st₁ st₂ : CStoreA A}
    (h1 : ArithCEnumReaches A k₁ a₁ b₁ st₀ st₁)
    (h2 : ArithCEnumReaches A k₂ a₂ b₂ st₁ st₂) :
    ∃ a b : A, ArithCEnumReaches A (addA A k₁ k₂) a b st₀ st₂ := by
  have hP : Definable1 A (fun m => ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j)) := by
    have h_b1 : DefinableFun1 A (betaA A a₁ b₁) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₁) (DefinableFun1.const b₁) DefinableFun1.id
    have h_b2 : DefinableFun1 A (betaA A a₂ b₂) :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₂) (DefinableFun1.const b₂) DefinableFun1.id
    have h_mod2 : DefinableFun2 A (modA A) := pa_definableFun2_mod hPA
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

theorem arithCEnumHalts_of_reach {k a b : A} {st₁ : CStoreA A}
    (h1 : ArithCEnumReaches A k a b (cInitStoreA A) st₁)
    (h2 : ∃ k' a' b' stₖ, ArithCEnumReaches A k' a' b' st₁ stₖ ∧ cEnumStepA A stₖ = none) :
    ArithCEnumHalts A := by
  rcases h2 with ⟨k', a', b', stₖ, hk', hnone⟩
  rcases arithCEnumReaches_trans hPA h1 hk' with ⟨aa, bb, hreach⟩
  exact ⟨addA A k k', aa, bb, stₖ, hreach, hnone⟩

private theorem pa_sub_succ_one (w : A) : subA A (succA A w) (ofNatA A 1) = w := by
  exact pa_sub_eq_of_add_eq hPA (by
    rw [pa_add_comm hPA, pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA])

private theorem pa_definableFun2_beta {fa fb : A → A} {fi : A → A}
    (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb) (hfi : DefinableFun1 A fi) :
    DefinableFun2 A (fun x y => betaA A (fa x) (fb x) (fi y)) := by
  have heq : (fun x y => betaA A (fa x) (fb x) (fi y)) =
      (fun x y => modA A (fa x) (addA A (ofNatA A 1) (mulA A (succA A (fi y)) (fb x)))) := by
    funext x y; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  rw [heq]
  exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
    (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
      (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right (DefinableFun1.succ.comp hfi))
        (DefinableFun2.comp_left hfb)))

theorem pa_definable1_cEnumStepNone {fst : A → A} (hfst : DefinableFun1 A fst) :
    Definable1 A (fun x => cEnumStepA A (decodeCStoreA A (fst x)) = none) := by
  have hnp := pa_definableFun1_cFstA_f hPA hfst
  have hpl := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hfst)
  have hm := pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hfst)
  have hmt := pa_definableFun1_cFstA_f hPA hm
  have hmh :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm))
  have hc0 := hnp
  have hc1 := pa_definableFun1_sub_f hPA hpl (DefinableFun1.const (ofNatA A 1))
  have hnone_of : ∀ {fc : A → A}, DefinableFun1 A fc →
      Definable1 A (fun x =>
        fstC A (fc x) = zeroA A ∧
        addA A (decodeCMemA A (cSndA A (cSndA A (fst x)))).t
          (decodeCMemA A (cSndA A (cSndA A (fst x)))).h = ofNatA A 1) := by
    intro fc hfc
    exact (Definable1.eq_const_right (c := zeroA A) (pa_definableFun1_fstC_f hPA hfc)).and
      (Definable1.eq_const_right (c := ofNatA A 1) (pa_definableFun1_add_f hmt hmh))
  have hdef :=
    ((Definable1.eq_const_right (c := zeroA A) hpl).and (hnone_of hc0)).or
    ((Definable1.eq_const_right (c := zeroA A) hpl).not.and (hnone_of hc1))
  refine Definable1.equiv (fun x => ?_) hdef
  unfold cEnumStepA decodeCStoreA
  set mx := decodeCMemA A (cSndA A (cSndA A (fst x)))
  by_cases hpl0 : cFstA A (cSndA A (fst x)) = zeroA A
  · constructor
    · intro h
      dsimp only at h; rw [ite_eq_left hpl0] at h
      left
      cases hcmd : cStepPlA A (cFstA A (fst x)) mx with
      | none => exact ⟨hpl0, (pa_cStepPlA_none_iff _ mx).mp hcmd⟩
      | some res => rcases res with ⟨_, _⟩; rw [hcmd] at h; cases h
    · rintro (⟨_, hc⟩ | ⟨hne, _⟩)
      · dsimp only; rw [ite_eq_left hpl0, (pa_cStepPlA_none_iff _ mx).mpr hc]
      · exact False.elim (hne hpl0)
  · constructor
    · intro h
      dsimp only at h; rw [ite_eq_right hpl0] at h
      right
      cases hcmd : cStepPlA A (subA A (cFstA A (cSndA A (fst x))) (ofNatA A 1)) mx with
      | none => exact ⟨hpl0, (pa_cStepPlA_none_iff _ mx).mp hcmd⟩
      | some res => rcases res with ⟨_, _⟩; rw [hcmd] at h; cases h
    · rintro (⟨h0, _⟩ | ⟨_, hc⟩)
      · exact False.elim (hpl0 h0)
      · dsimp only; rw [ite_eq_right hpl0, (pa_cStepPlA_none_iff _ mx).mpr hc]

theorem pa_definable1_arithCEnumReaches {fk fa fb fst0 fstk : A → A}
    (hfk : DefinableFun1 A fk) (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb)
    (hfst0 : DefinableFun1 A fst0) (hfstk : DefinableFun1 A fstk) :
    Definable1 A (fun x => ArithCEnumReaches A (fk x) (fa x) (fb x)
      (decodeCStoreA A (fst0 x)) (decodeCStoreA A (fstk x))) := by
  have hb0 := pa_definableFun1_beta hPA hfa hfb (DefinableFun1.const (zeroA A))
  have hbk := pa_definableFun1_beta hPA hfa hfb hfk
  have hbi2 := pa_definableFun2_beta hPA hfa hfb DefinableFun1.id
  have hbsi2 := pa_definableFun2_beta hPA hfa hfb DefinableFun1.succ
  have hstep2 := Definable2.app2 (pa_definable2_arithCEnumStepCode hPA) hbi2 hbsi2
  have hall := Definable1.all
    ((Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)).imp hstep2)
  refine Definable1.equiv (fun x => ?_)
    ((Definable1.eq_funs hb0 hfst0).and (hall.and (Definable1.eq_funs hbk hfstk)))
  simp only [ArithCEnumReaches, pa_encodeCStoreA_decode hPA]

theorem pa_definable1_arithCEnumHaltsFrom {fst0 : A → A} (hfst0 : DefinableFun1 A fst0) :
    Definable1 A (fun x => ∃ k a b stₖ,
      ArithCEnumReaches A k a b (decodeCStoreA A (fst0 x)) stₖ ∧ cEnumStepA A stₖ = none) := by
  have hx := pa_definableFun1_cFst hPA
  have hkp := pa_definableFun1_cSnd hPA
  have hk := pa_definableFun1_cFstA_f hPA hkp
  have ha := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hkp)
  have hb :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hkp))
  have hstk :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hkp))
  have hex := pa_definable1_ex hPA
    (R := fun x p =>
      ArithCEnumReaches A (cFstA A p) (cFstA A (cSndA A p))
        (cFstA A (cSndA A (cSndA A p)))
        (decodeCStoreA A (fst0 x))
        (decodeCStoreA A (cSndA A (cSndA A (cSndA A p)))) ∧
      cEnumStepA A (decodeCStoreA A (cSndA A (cSndA A (cSndA A p)))) = none)
    ((pa_definable1_arithCEnumReaches hPA hk ha hb (hfst0.comp hx) hstk).and
      (pa_definable1_cEnumStepNone hPA hstk))
  refine Definable1.equiv (fun x => ?_) hex
  constructor
  · rintro ⟨k, a, b, stₖ, hr, hn⟩
    refine ⟨cPairA A k (cPairA A a (cPairA A b (encodeCStoreA A stₖ))), ?_⟩
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCStoreA_encode hPA]
    exact ⟨hr, hn⟩
  · rintro ⟨p, hr, hn⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
      decodeCStoreA A (cSndA A (cSndA A (cSndA A p))), hr, hn⟩

/-- Any positive pointer `pl` strictly decreases until either halting or reaching `pl = 0`. -/
theorem pa_cEnumRunA_drain_pl :
    ∀ (pl : A) (np : A) (m : CMemA A),
      (∃ k a b stₖ, ArithCEnumReaches A k a b ⟨np, pl, m⟩ stₖ ∧ cEnumStepA A stₖ = none) ∨
      (∃ k a b : A, ∃ m' : CMemA A, ArithCEnumReaches A k a b ⟨np, pl, m⟩ ⟨np, zeroA A, m'⟩) := by
  have hP : Definable1 A (fun pl => ∀ np zm : A,
      (∃ k a b stₖ, ArithCEnumReaches A k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm))) stₖ ∧ cEnumStepA A stₖ = none) ∨
      (∃ k a b zm' : A, ArithCEnumReaches A k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm)))
        (decodeCStoreA A (cPairA A np (cPairA A (zeroA A) zm'))))) := by
    refine Definable1.all_pair hPA ?_
    have hpl := pa_definableFun1_cFst hPA
    have hnp := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA DefinableFun1.id)
    have hzm := pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA DefinableFun1.id)
    have hst0 := pa_definableFun1_cPairA_f hPA hnp (pa_definableFun1_cPairA_f hPA hpl hzm)
    have hL := pa_definable1_arithCEnumHaltsFrom hPA hst0
    have hpx := pa_definableFun1_cFst hPA
    have hpkp := pa_definableFun1_cSnd hPA
    have hk := pa_definableFun1_cFstA_f hPA hpkp
    have ha := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hpkp)
    have hb :=
      pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA
      (pa_definableFun1_cSndA_f hPA hpkp))
    have hzm' :=
      pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA
      (pa_definableFun1_cSndA_f hPA hpkp))
    have hstk := pa_definableFun1_cPairA_f hPA (hnp.comp hpx)
      (pa_definableFun1_cPairA_f hPA (DefinableFun1.const (zeroA A)) hzm')
    have hR := pa_definable1_ex hPA
      (R := fun x p => ArithCEnumReaches A (cFstA A p) (cFstA A (cSndA A p))
        (cFstA A (cSndA A (cSndA A p)))
        (decodeCStoreA A (cPairA A (cFstA A (cSndA A x)) (cPairA A (cFstA A x) (cSndA A
          (cSndA A x)))))
        (decodeCStoreA A (cPairA A (cFstA A (cSndA A x))
          (cPairA A (zeroA A) (cSndA A (cSndA A (cSndA A p)))))))
      (pa_definable1_arithCEnumReaches hPA hk ha hb (hst0.comp hpx) hstk)
    have hR' : Definable1 A (fun x => ∃ k a b zm' : A,
        ArithCEnumReaches A k a b
          (decodeCStoreA A (cPairA A (cFstA A (cSndA A x)) (cPairA A (cFstA A x)
            (cSndA A (cSndA A x)))))
          (decodeCStoreA A (cPairA A (cFstA A (cSndA A x)) (cPairA A (zeroA A) zm')))) := by
      refine Definable1.equiv (fun x => ?_) hR
      constructor
      · rintro ⟨k, a, b, zm', hr⟩
        refine ⟨cPairA A k (cPairA A a (cPairA A b zm')), ?_⟩
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
        exact hr
      · rintro ⟨p, hr⟩
        exact ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
          cSndA A (cSndA A (cSndA A p)), hr⟩
    exact hL.or hR'
  have hall : ∀ (pl np zm : A),
      (∃ k a b stₖ, ArithCEnumReaches A k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm))) stₖ ∧ cEnumStepA A stₖ = none) ∨
      (∃ k a b zm' : A, ArithCEnumReaches A k a b
        (decodeCStoreA A (cPairA A np (cPairA A pl zm)))
        (decodeCStoreA A (cPairA A np (cPairA A (zeroA A) zm')))) := by
    refine pa_strong_induction hPA hP ?_
    intro pl ih np zm
    set m := decodeCMemA A zm
    have hst_eq : decodeCStoreA A (cPairA A np (cPairA A pl zm)) = ⟨np, pl, m⟩ := by
      simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA, m]
    rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
    · right
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeCStoreA A ⟨np, zeroA A, m⟩) with ⟨a, b, _, h0⟩
      refine ⟨zeroA A, a, b, encodeCMemA A m, ?_⟩
      rw [hst_eq]
      refine ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), ?_⟩
      simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
        pa_decodeCMemA_encode hPA] using h0
    · have hp1 : succA A p ≠ zeroA A := pa_succ_ne_zero hPA p
      have hsub : subA A (succA A p) (ofNatA A 1) = p := pa_sub_succ_one hPA p
      cases hc : cStepPlA A p m with
      | none =>
        left
        rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
            (encodeCStoreA A ⟨np, succA A p, m⟩) with ⟨a, b, _, h0⟩
        refine ⟨zeroA A, a, b, ⟨np, succA A p, m⟩, ?_, ?_⟩
        · rw [hst_eq]; exact ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
        · simp [cEnumStepA, hp1, hsub, hc]
      | some res =>
        rcases res with ⟨pl', mem'⟩
        have hstep : cEnumStepA A ⟨np, succA A p, m⟩ =
            some ⟨np, pl', mem'⟩ := by
          simp [cEnumStepA, hp1, hsub, hc]
        rcases arithCEnumStep_single_step hPA hstep with ⟨a₁, b₁, hr1⟩
        have hlt_pl : ltA A pl' (succA A p) :=
          (pa_lt_succ_iff_le hPA).mpr (pa_cStepPlA_snd_le hPA hc)
        rcases ih pl' hlt_pl np (encodeCMemA A mem') with
          ⟨k₂, a₂, b₂, stₖ, hr2, hn⟩ | ⟨k₂, a₂, b₂, zm', hr2⟩
        · left
          have hr2' : ArithCEnumReaches A k₂ a₂ b₂ ⟨np, pl', mem'⟩ stₖ := by
            simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
              pa_decodeCMemA_encode hPA] using hr2
          rcases arithCEnumReaches_trans hPA hr1 hr2' with ⟨a, b, hr⟩
          rw [hst_eq]
          exact ⟨addA A (ofNatA A 1) k₂, a, b, stₖ, hr, hn⟩
        · right
          have hr2' : ArithCEnumReaches A k₂ a₂ b₂ ⟨np, pl', mem'⟩
              (decodeCStoreA A (cPairA A np (cPairA A (zeroA A) zm'))) := by
            simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
              pa_decodeCMemA_encode hPA] using hr2
          rcases arithCEnumReaches_trans hPA hr1 hr2' with ⟨a, b, hr⟩
          rw [hst_eq]
          exact ⟨addA A (ofNatA A 1) k₂, a, b, zm', hr⟩
  intro pl np m
  rcases hall pl np (encodeCMemA A m) with hhalt | ⟨k, a, b, zm', hr⟩
  · left
    simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
      pa_decodeCMemA_encode hPA] using hhalt
  · right
    refine ⟨k, a, b, decodeCMemA A zm', ?_⟩
    simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
      pa_decodeCMemA_encode hPA] using hr

/-- Starting from `cInitStoreA A`, for every target candidate `N ≥ 2`, either the search halts
earlier or reaches candidate `N` with `pl = 0`. -/
theorem pa_cEnumRunA_reaches_or_halts (N : A) (hN : leA A (ofNatA A 2) N) :
    ArithCEnumHalts A ∨
    ∃ (k a b : A) (m : CMemA A), ArithCEnumReaches A k a b (cInitStoreA A) ⟨N, zeroA A, m⟩ := by
  have hP : Definable1 A (fun d => ArithCEnumHalts A ∨
      ∃ k a b zm : A, ArithCEnumReaches A k a b (cInitStoreA A)
        (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm)))) := by
    have hc := Definable1.const (A := A) (ArithCEnumHalts A)
    have hpx := pa_definableFun1_cFst hPA
    have hpkp := pa_definableFun1_cSnd hPA
    have hk := pa_definableFun1_cFstA_f hPA hpkp
    have ha := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hpkp)
    have hb :=
      pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA
      (pa_definableFun1_cSndA_f hPA hpkp))
    have hzm :=
      pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA
      (pa_definableFun1_cSndA_f hPA hpkp))
    have hstk := pa_definableFun1_cPairA_f hPA
      (pa_definableFun1_add_f (DefinableFun1.const (ofNatA A 2)) hpx)
      (pa_definableFun1_cPairA_f hPA (DefinableFun1.const (zeroA A)) hzm)
    have hex := pa_definable1_ex hPA
      (R := fun d p => ArithCEnumReaches A (cFstA A p) (cFstA A (cSndA A p))
        (cFstA A (cSndA A (cSndA A p)))
        (decodeCStoreA A (encodeCStoreA A (cInitStoreA A)))
        (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d)
          (cPairA A (zeroA A) (cSndA A (cSndA A (cSndA A p)))))))
      (pa_definable1_arithCEnumReaches hPA hk ha hb
        (DefinableFun1.const (encodeCStoreA A (cInitStoreA A))) hstk)
    have hr : Definable1 A (fun d => ∃ k a b zm : A,
        ArithCEnumReaches A k a b (cInitStoreA A)
          (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm)))) := by
      refine Definable1.equiv (fun d => ?_) hex
      constructor
      · rintro ⟨k, a, b, zm, h⟩
        refine ⟨cPairA A k (cPairA A a (cPairA A b zm)), ?_⟩
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCStoreA_encode hPA]
        exact h
      · rintro ⟨p, h⟩
        refine ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
          cSndA A (cSndA A (cSndA A p)), ?_⟩
        simpa only [pa_decodeCStoreA_encode hPA] using h
    exact hc.or hr
  have hall : ∀ d : A,
      ArithCEnumHalts A ∨
      ∃ k a b zm : A, ArithCEnumReaches A k a b (cInitStoreA A)
        (decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm))) := by
    refine pa_induction hPA hP ?_ ?_
    · right
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeCStoreA A (cInitStoreA A)) with ⟨a, b, _, h0⟩
      refine ⟨zeroA A, a, b, zeroA A, ?_⟩
      have h00 : cPairA A (zeroA A) (zeroA A) = zeroA A := (pa_cPair_eq_zero_iff hPA _ _).mpr ⟨rfl,
        rfl⟩
      have h0u : cUnpairA A (zeroA A) = (zeroA A, zeroA A) := by
        conv_lhs => rw [← h00]
        rw [pa_cUnpair_cPair hPA]
      have hst :
        decodeCStoreA A (cPairA A (addA A (ofNatA A 2) (zeroA A)) (cPairA A (zeroA A) (zeroA A))) =
          cInitStoreA A := by
        simp only [decodeCStoreA, decodeCMemA, cInitStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
          pa_add_zero hPA, h0u]
      rw [hst]
      exact ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
    · intro d ih
      rcases ih with hhalt | ⟨k₁, a₁, b₁, zm₁, hr1⟩
      · exact Or.inl hhalt
      · set m₁ := decodeCMemA A zm₁
        have hst1 : decodeCStoreA A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm₁)) =
            ⟨addA A (ofNatA A 2) d, zeroA A, m₁⟩ := by
          simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA, m₁]
        rw [hst1] at hr1
        set n := addA A (ofNatA A 2) d
        cases hc : cStepPlA A n m₁ with
        | none =>
          left
          refine ⟨k₁, a₁, b₁, ⟨n, zeroA A, m₁⟩, hr1, ?_⟩
          simp [cEnumStepA, hc]
        | some res =>
          rcases res with ⟨pl₁, mem₁⟩
          have hstep : cEnumStepA A ⟨n, zeroA A, m₁⟩ =
              some ⟨succA A n, pl₁, mem₁⟩ := by
            simp [cEnumStepA, hc]
          rcases arithCEnumStep_single_step hPA hstep with ⟨a₂, b₂, hr2⟩
          rcases pa_cEnumRunA_drain_pl hPA pl₁ (succA A n) mem₁ with
            ⟨k₃, a₃, b₃, stₖ, hr3, hn3⟩ | ⟨k₃, a₃, b₃, m₂, hr3⟩
          · left
            rcases arithCEnumReaches_trans hPA hr1 hr2 with ⟨a12, b12, hr12⟩
            rcases arithCEnumReaches_trans hPA hr12 hr3 with ⟨a, b, hr⟩
            exact ⟨addA A (addA A k₁ (ofNatA A 1)) k₃, a, b, stₖ, hr, hn3⟩
          · right
            rcases arithCEnumReaches_trans hPA hr1 hr2 with ⟨a12, b12, hr12⟩
            rcases arithCEnumReaches_trans hPA hr12 hr3 with ⟨a, b, hr⟩
            refine ⟨addA A (addA A k₁ (ofNatA A 1)) k₃, a, b, encodeCMemA A m₂, ?_⟩
            have hst_succ : decodeCStoreA A (cPairA A (addA A (ofNatA A 2) (succA A d))
                (cPairA A (zeroA A) (encodeCMemA A m₂))) = ⟨succA A n, zeroA A, m₂⟩ := by
              simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA,
                pa_decodeCMemA_encode hPA,
                pa_add_succ hPA, n]
            rw [hst_succ]
            exact hr
  rcases hN with ⟨d, rfl⟩
  rcases hall d with hhalt | ⟨k, a, b, zm, hr⟩
  · exact Or.inl hhalt
  · right
    refine ⟨k, a, b, decodeCMemA A zm, ?_⟩
    simpa only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA] using hr

/-! ### Coded Command-Tail Execution & Concatenation -/

/-- One step of executing a coded command tail `tail : A` on memory `m : CMemA A`. -/
noncomputable def cTailStepCode (A : Type) [L_arith.Structure A] (z z' : A) : Prop :=
  let t₁ := cFstA A z
  let m₁ := decodeCMemA A (cSndA A z)
  let t₂ := cFstA A z'
  let m₂ := decodeCMemA A (cSndA A z')
  ∃ w : A, t₁ = succA A w ∧ cStepPlA A w m₁ = some (t₂, m₂)

noncomputable def TailReaches (A : Type) [L_arith.Structure A]
    (k a b t₀ m₀ tₖ mₖ : A) : Prop :=
  betaA A a b (zeroA A) = cPairA A t₀ m₀ ∧
  (∀ i : A, ltA A i k → cTailStepCode A (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b k = cPairA A tₖ mₖ

def TailExecSome (A : Type) [L_arith.Structure A] (tail : A) (m₀ m₁ : CMemA A) : Prop :=
  ∃ k a b : A, TailReaches A k a b tail (encodeCMemA A m₀) (zeroA A) (encodeCMemA A m₁)

def TailExecNone (A : Type) [L_arith.Structure A] (tail : A) (m₀ : CMemA A) : Prop :=
  ∃ k a b w mk : A,
    TailReaches A k a b tail (encodeCMemA A m₀) (succA A w) mk ∧
    cStepPlA A w (decodeCMemA A mk) = none

theorem pa_definable2_cTailStepCode : Definable2 A (cTailStepCode A) := by
  refine Definable2.of_pair hPA ?_
  have hz := pa_definableFun1_cFst hPA
  have hz' := pa_definableFun1_cSnd hPA
  have ht₁ := pa_definableFun1_cFstA_f hPA hz
  have hm₁ := pa_definableFun1_cSndA_f hPA hz
  have ht₂ := pa_definableFun1_cFstA_f hPA hz'
  have hm₂ := pa_definableFun1_cSndA_f hPA hz'
  have hw := pa_definableFun1_sub_f hPA ht₁ (DefinableFun1.const (ofNatA A 1))
  have hmt₁ := pa_definableFun1_cFstA_f hPA hm₁
  have hmw₁ := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hm₁)
  have hmd₁ :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₁))
  have hmh₁ :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₁))
  have hmt₂ := pa_definableFun1_cFstA_f hPA hm₂
  have hmw₂ := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hm₂)
  have hmd₂ :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₂))
  have hmh₂ :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hm₂))
  have hdef := (Definable1.eq_const_right (c := zeroA A) ht₁).not.and
    (pa_definable_stepPlRel hPA hw ht₂ hmt₁ hmw₁ hmd₁ hmh₁ hmt₂ hmw₂ hmd₂ hmh₂)
  refine Definable1.equiv (fun x => ?_) hdef
  show cTailStepCode A (cFstA A x) (cSndA A x) ↔ _
  unfold cTailStepCode
  constructor
  · rintro ⟨w, ht1eq, hcmd⟩
    have hw_sub : subA A (cFstA A (cFstA A x)) (ofNatA A 1) = w := by
      rw [ht1eq]; exact pa_sub_succ_one hPA w
    refine ⟨by rw [ht1eq]; exact pa_succ_ne_zero hPA w, ?_⟩
    rw [hw_sub]; exact hcmd
  · rintro ⟨hne, hcmd⟩
    rcases pa_cases hPA (cFstA A (cFstA A x)) with h0 | ⟨w, hw⟩
    · exact False.elim (hne h0)
    · have hw_sub : subA A (cFstA A (cFstA A x)) (ofNatA A 1) = w := by
        rw [hw]; exact pa_sub_succ_one hPA w
      refine ⟨w, hw, ?_⟩
      rwa [← hw_sub]

theorem pa_definable1_tailReaches {fk fa fb ft0 fm0 ftk fmk : A → A}
    (hfk : DefinableFun1 A fk) (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb)
    (hft0 : DefinableFun1 A ft0) (hfm0 : DefinableFun1 A fm0)
    (hftk : DefinableFun1 A ftk) (hfmk : DefinableFun1 A fmk) :
    Definable1 A (fun x => TailReaches A (fk x) (fa x) (fb x) (ft0 x) (fm0 x) (ftk x) (fmk x)) := by
  have hb0 := pa_definableFun1_beta hPA hfa hfb (DefinableFun1.const (zeroA A))
  have hbk := pa_definableFun1_beta hPA hfa hfb hfk
  have hbi2 := pa_definableFun2_beta hPA hfa hfb DefinableFun1.id
  have hbsi2 := pa_definableFun2_beta hPA hfa hfb DefinableFun1.succ
  have hstep2 := Definable2.app2 (pa_definable2_cTailStepCode hPA) hbi2 hbsi2
  have hall := Definable1.all
    ((Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)).imp hstep2)
  refine Definable1.equiv (fun x => ?_)
    ((Definable1.eq_funs hb0 (pa_definableFun1_cPairA_f hPA hft0 hfm0)).and
      (hall.and (Definable1.eq_funs hbk (pa_definableFun1_cPairA_f hPA hftk hfmk))))
  rfl

theorem pa_definable1_tailExecSome {ftail fm0 fm1 : A → A}
    (hft : DefinableFun1 A ftail) (hfm0 : DefinableFun1 A fm0) (hfm1 : DefinableFun1 A fm1) :
    Definable1 A (fun x => TailExecSome A (ftail x) (decodeCMemA A (fm0 x)) (decodeCMemA A
      (fm1 x))) := by
  have hpx := pa_definableFun1_cFst hPA
  have hkp := pa_definableFun1_cSnd hPA
  have hk := pa_definableFun1_cFstA_f hPA hkp
  have ha := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hkp)
  have hb := pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hkp)
  have hex := pa_definable1_ex hPA
    (R := fun x p => TailReaches A (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))
      (ftail x) (fm0 x) (zeroA A) (fm1 x))
    (pa_definable1_tailReaches hPA hk ha hb (hft.comp hpx) (hfm0.comp hpx)
      (DefinableFun1.const (zeroA A)) (hfm1.comp hpx))
  refine Definable1.equiv (fun x => ?_) hex
  simp only [TailExecSome, pa_encodeCMemA_decode hPA]
  constructor
  · rintro ⟨k, a, b, h⟩
    exact ⟨cPairA A k (cPairA A a b), by simp [cFstA, cSndA, pa_cUnpair_cPair hPA, h]⟩
  · rintro ⟨p, h⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p), h⟩

theorem pa_definable1_tailExecNone {ftail fm0 : A → A}
    (hft : DefinableFun1 A ftail) (hfm0 : DefinableFun1 A fm0) :
    Definable1 A (fun x => TailExecNone A (ftail x) (decodeCMemA A (fm0 x))) := by
  have hpx := pa_definableFun1_cFst hPA
  have hkp := pa_definableFun1_cSnd hPA
  have hk := pa_definableFun1_cFstA_f hPA hkp
  have ha := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hkp)
  have hb :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hkp))
  have hw :=
    pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA
    (pa_definableFun1_cSndA_f hPA hkp)))
  have hmk :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA
    (pa_definableFun1_cSndA_f hPA hkp)))
  have hmt := pa_definableFun1_cFstA_f hPA hmk
  have hmh :=
    pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hmk))
  have hnone := (Definable1.eq_const_right (c := zeroA A) (pa_definableFun1_fstC_f hPA hw)).and
    (Definable1.eq_const_right (c := ofNatA A 1) (pa_definableFun1_add_f hmt hmh))
  have hex := pa_definable1_ex hPA
    (R := fun x p => TailReaches A (cFstA A p) (cFstA A (cSndA A p))
      (cFstA A (cSndA A (cSndA A p))) (ftail x) (fm0 x)
      (succA A (cFstA A (cSndA A (cSndA A (cSndA A p)))))
      (cSndA A (cSndA A (cSndA A (cSndA A p)))) ∧
      (fstC A (cFstA A (cSndA A (cSndA A (cSndA A p)))) = zeroA A ∧
       addA A (decodeCMemA A (cSndA A (cSndA A (cSndA A (cSndA A p))))).t
         (decodeCMemA A (cSndA A (cSndA A (cSndA A (cSndA A p))))).h = ofNatA A 1))
    ((pa_definable1_tailReaches hPA hk ha hb (hft.comp hpx) (hfm0.comp hpx)
      (DefinableFun1.succ.comp hw) hmk).and hnone)
  refine Definable1.equiv (fun x => ?_) hex
  simp only [TailExecNone, pa_encodeCMemA_decode hPA]
  have hnone_iff : ∀ (w mk : A),
      (cStepPlA A w (decodeCMemA A mk) = none) ↔
        (fstC A w = zeroA A ∧ addA A (decodeCMemA A mk).t (decodeCMemA A mk).h = ofNatA A 1) :=
    fun w mk => pa_cStepPlA_none_iff w (decodeCMemA A mk)
  constructor
  · rintro ⟨k, a, b, w, mk, hr, hc⟩
    refine ⟨cPairA A k (cPairA A a (cPairA A b (cPairA A w mk))), ?_⟩
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact ⟨hr, (hnone_iff w mk).mp hc⟩
  · rintro ⟨p, hr, hc⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
      cFstA A (cSndA A (cSndA A (cSndA A p))),
      cSndA A (cSndA A (cSndA A (cSndA A p))), hr, (hnone_iff _ _).mpr hc⟩

theorem pa_tailReaches_trans {k₁ a₁ b₁ k₂ a₂ b₂ t₀ m₀ t₁ m₁ t₂ m₂ : A}
    (h1 : TailReaches A k₁ a₁ b₁ t₀ m₀ t₁ m₁)
    (h2 : TailReaches A k₂ a₂ b₂ t₁ m₁ t₂ m₂) :
    ∃ a b : A, TailReaches A (addA A k₁ k₂) a b t₀ m₀ t₂ m₂ := by
  have hP : Definable1 A (fun m => ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j)) := by
    have h_b1 :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₁) (DefinableFun1.const b₁) DefinableFun1.id
    have h_b2 :=
      pa_definableFun1_beta hPA (DefinableFun1.const a₂) (DefinableFun1.const b₂) DefinableFun1.id
    have h_mod2 := pa_definableFun2_mod hPA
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
    have hc1 :=
      Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.const k₁)).imp
      (Definable2.eq_fun2 hbeta_u_i (DefinableFun2.comp_right h_b1)))
    have hc2 :=
      Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
      (DefinableFun2.comp_left hfm)).imp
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
          exact ⟨addA A d m, by rw [← pa_add_succ hPA, ← pa_add_assoc hPA, hd, pa_add_succ hPA]⟩
        rw [hagree i hilt, ha1 i hi]
      · rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjm | rfl
        · have hjlt : ltA A (addA A k₁ j) (addA A k₁ (succA A m)) := by
            rcases hjm with ⟨d, hd⟩
            exact ⟨d, by rw [← hd, pa_add_succ hPA, pa_add_assoc hPA, pa_add_succ hPA]⟩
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
        exact ⟨d, by rw [pa_add_assoc hPA] at hd; exact pa_add_left_cancel hPA hd⟩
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
          exact ⟨d, by rw [pa_zero_add hPA]; exact pa_add_left_cancel hPA hd⟩
        have h1_le_k2 : leA A (ofNatA A 1) k₂ := by
          rcases hk2_pos with ⟨d₀, hd₀⟩
          exact ⟨d₀, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, ← pa_add_succ hPA, ← hd₀,
            pa_zero_add hPA]⟩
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

theorem pa_tailReaches_zero (t m : A) :
    ∃ a b : A, TailReaches A (zeroA A) a b t m t m := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (cPairA A t m) with ⟨a, b, _, h0⟩
  exact ⟨a, b, h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩

theorem pa_tailExecSome_zero (m : CMemA A) : TailExecSome A (zeroA A) m m := by
  rcases pa_tailReaches_zero hPA (zeroA A) (encodeCMemA A m) with ⟨a, b, h⟩
  exact ⟨zeroA A, a, b, h⟩

theorem pa_tailExecSome_single {w pl₁ : A} {m₀ m₁ : CMemA A}
    (hc : cStepPlA A w m₀ = some (pl₁, m₁)) :
    ∃ k a b : A, TailReaches A k a b (succA A w) (encodeCMemA A m₀)
      pl₁ (encodeCMemA A m₁) := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
      (cPairA A (succA A w) (encodeCMemA A m₀)) with ⟨a₀, b₀, _, h0⟩
  rcases pa_beta_extend hPA a₀ b₀ (ofNatA A 1)
      (cPairA A pl₁ (encodeCMemA A m₁)) with ⟨a, b, hagree, h1⟩
  refine ⟨ofNatA A 1, a, b, ?_, ?_, h1⟩
  · exact (hagree (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1))).trans h0
  · intro i hi
    rcases pa_lt_ofNat_cases hPA hi with ⟨j, hj, rfl⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [pa_ofNat_zero, hagree (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1)),
      h0, show succA A (zeroA A) = ofNatA A 1 from rfl, h1]
    unfold cTailStepCode
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCMemA_encode hPA]
    exact ⟨w, rfl, hc⟩

theorem pa_tailExecSome_cons {w pl₁ : A} {m₀ m₁ m₂ : CMemA A}
    (hc : cStepPlA A w m₀ = some (pl₁, m₁))
    (ht : TailExecSome A pl₁ m₁ m₂) :
    TailExecSome A (succA A w) m₀ m₂ := by
  rcases pa_tailExecSome_single hPA hc with ⟨k₁, a₁, b₁, h1⟩
  rcases ht with ⟨k₂, a₂, b₂, h2⟩
  rcases pa_tailReaches_trans hPA h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A k₁ k₂, a, b, h⟩

theorem pa_tailExecNone_cons_none {w : A} {m : CMemA A}
    (hc : cStepPlA A w m = none) :
    TailExecNone A (succA A w) m := by
  rcases pa_tailReaches_zero hPA (succA A w) (encodeCMemA A m) with ⟨a, b, h⟩
  refine ⟨zeroA A, a, b, w, encodeCMemA A m, h, ?_⟩
  simpa only [pa_decodeCMemA_encode hPA] using hc

theorem pa_tailExecNone_cons_some {w pl₁ : A} {m₀ m₁ : CMemA A}
    (hc : cStepPlA A w m₀ = some (pl₁, m₁))
    (ht : TailExecNone A pl₁ m₁) :
    TailExecNone A (succA A w) m₀ := by
  rcases pa_tailExecSome_single hPA hc with ⟨k₁, a₁, b₁, h1⟩
  rcases ht with ⟨k₂, a₂, b₂, wf, mk, h2, hnone⟩
  rcases pa_tailReaches_trans hPA h1 h2 with ⟨a, b, h⟩
  exact ⟨addA A k₁ k₂, a, b, wf, mk, h, hnone⟩

/-- Convert a `TailReaches` trace into an `ArithCEnumReaches` trace keeping `np` constant. -/
theorem pa_cEnumReaches_of_tailReaches {k a b t₀ m₀ tₖ mₖ : A}
    (htr : TailReaches A k a b t₀ m₀ tₖ mₖ) (np : A) :
    ∃ a' b' : A, ArithCEnumReaches A k a' b' ⟨np, t₀, decodeCMemA A m₀⟩ ⟨np, tₖ,
      decodeCMemA A mₖ⟩ := by
  let st0Enc := encodeCStoreA A ⟨np, t₀, decodeCMemA A m₀⟩
  have hP : Definable1 A (fun j => leA A j k → ∃ a' b' : A,
      ArithCEnumReaches A j a' b'
        (decodeCStoreA A st0Enc)
        (decodeCStoreA A (cPairA A np (betaA A a b j)))) := by
    have hpx := pa_definableFun1_cFst hPA
    have hpp := pa_definableFun1_cSnd hPA
    have hpa' := pa_definableFun1_cFstA_f hPA hpp
    have hpb' := pa_definableFun1_cSndA_f hPA hpp
    have hb_orig := pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b) hpx
    have hstk := pa_definableFun1_cPairA_f hPA (DefinableFun1.const np) hb_orig
    have hex := pa_definable1_ex hPA
      (R := fun j p => ArithCEnumReaches A j (cFstA A p) (cSndA A p)
        (decodeCStoreA A st0Enc)
        (decodeCStoreA A (cPairA A np (betaA A a b j))))
      (pa_definable1_arithCEnumReaches hPA hpx hpa' hpb' (DefinableFun1.const st0Enc) hstk)
    have hex' : Definable1 A (fun j => ∃ a' b' : A,
        ArithCEnumReaches A j a' b'
          (decodeCStoreA A st0Enc)
          (decodeCStoreA A (cPairA A np (betaA A a b j)))) := by
      refine Definable1.equiv (fun j => ?_) hex
      constructor
      · rintro ⟨a', b', hr⟩
        exact ⟨cPairA A a' b', by simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hr⟩
      · rintro ⟨p, hr⟩
        exact ⟨cFstA A p, cSndA A p, hr⟩
    exact (Definable1.le_funs DefinableFun1.id (DefinableFun1.const k)).imp hex'
  have hall : ∀ j : A, leA A j k → ∃ a' b' : A,
      ArithCEnumReaches A j a' b'
        (decodeCStoreA A st0Enc)
        (decodeCStoreA A (cPairA A np (betaA A a b j))) := by
    refine pa_induction hPA hP ?_ ?_
    · intro _
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) st0Enc with ⟨a', b', _, h0⟩
      refine ⟨a', b', ?_, fun i hi => False.elim (pa_not_lt_zero hPA i hi), ?_⟩
      · simpa only [pa_encodeCStoreA_decode hPA] using h0
      · rw [h0, htr.1]
        simp only [st0Enc, encodeCStoreA, encodeCMemA, decodeCStoreA, decodeCMemA, cFstA, cSndA,
          pa_cUnpair_cPair hPA]
    · intro j ih hsj_le
      have hj_lt : ltA A j k := by
        rcases hsj_le with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
      have hj_le : leA A j k := ((pa_lt_iff_le_and_ne hPA).mp hj_lt).1
      rcases ih hj_le with ⟨a1, b1, hr1⟩
      have hstep_tail := htr.2.1 j hj_lt
      rcases hstep_tail with ⟨w, hw1, hcmd⟩
      have hdec_j : decodeCStoreA A (cPairA A np (betaA A a b j)) =
          ⟨np, succA A w, decodeCMemA A (cSndA A (betaA A a b j))⟩ := by
        simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA]
        exact congrArg (fun t => CStoreA.mk np t _) hw1
      have hdec_sj : decodeCStoreA A (cPairA A np (betaA A a b (succA A j))) =
          ⟨np, cFstA A (betaA A a b (succA A j)),
            decodeCMemA A (cSndA A (betaA A a b (succA A j)))⟩ := by
        simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA]
      have henum : cEnumStepA A (decodeCStoreA A (cPairA A np (betaA A a b j))) =
          some (decodeCStoreA A (cPairA A np (betaA A a b (succA A j)))) := by
        rw [hdec_j, hdec_sj]
        unfold cEnumStepA
        dsimp only
        simp only [ite_eq_right (pa_succ_ne_zero hPA w), pa_sub_succ_one hPA w, hcmd]
      rcases arithCEnumStep_single_step hPA henum with ⟨a2, b2, hr2⟩
      rcases arithCEnumReaches_trans hPA hr1 hr2 with ⟨a', b', hr'⟩
      refine ⟨a', b', ?_⟩
      simpa only [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA] using hr'
  rcases hall k (pa_le_refl hPA k) with ⟨a', b', hr⟩
  rw [pa_decodeCStoreA_encode hPA, htr.2.2] at hr
  simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA] at hr
  exact ⟨a', b', hr⟩

/-! ### Proof Compiler Helpers, `cWord*` Gadgets & `cEnumHaltsA_of_cInconsistentA` -/

noncomputable def cWrapCmdA (A : Type) [L_arith.Structure A] (cmd : CCmdA A) (tail : A) : A :=
  match cmd with
  | .shift => cWordShiftA A tail
  | .mp x => cWordMpA A x tail
  | .ax a x y => cWordAxA A a x y tail

noncomputable def cConsCmdA (A : Type) [L_arith.Structure A] (cmd : CCmdA A) (tail : A) : A :=
  succA A (cWrapCmdA A cmd tail)

theorem pa_cDecodeStepA_wrapCmd (cmd : CCmdA A) (tail : A) :
    cDecodeStepA A (cWrapCmdA A cmd tail) = (cmd, tail) := by
  cases cmd with
  | shift => exact pa_cDecodeStepA_wordShift hPA tail
  | mp x => exact pa_cDecodeStepA_wordMp hPA x tail
  | ax a x y => exact pa_cDecodeStepA_wordAx hPA a x y tail

theorem pa_cWordAxA_ge_two (a x y tail : A) :
    leA A (ofNatA A 2) (cWordAxA A a x y tail) :=
  pa_le_trans hPA ⟨a, pa_add_comm hPA _ _⟩ (pa_left_le_pairC hPA _ _)

private theorem pa_zero_lt_succ (k : A) : ltA A (zeroA A) (succA A k) :=
  ⟨k, pa_zero_add hPA (succA A k)⟩

private theorem pa_definable1_all {P : A → A → Prop}
    (hP : Definable1 A (fun p => P (cFstA A p) (cSndA A p))) :
    Definable1 A (fun x => ∀ y : A, P x y) :=
  Definable1.all (Definable2.of_pair hPA hP)

def TailRunsTo (A : Type) [L_arith.Structure A] (t : A) (m₀ m₁ : CMemA A) : Prop :=
  TailExecSome A t m₀ m₁ ∨ TailExecNone A t m₀

def TailAppendSpec (A : Type) [L_arith.Structure A] (d₀ t₁ t₂ t₃ : A) : Prop :=
  (∀ t w h : A, ∀ m₁ : CMemA A, TailExecSome A t₁ ⟨t, w, d₀, h⟩ m₁ →
    ∀ m₂ : CMemA A, TailExecSome A t₂ m₁ m₂ → TailExecSome A t₃ ⟨t, w, d₀, h⟩ m₂) ∧
  (∀ t w h : A, ∀ m₁ : CMemA A, TailExecSome A t₁ ⟨t, w, d₀, h⟩ m₁ →
    TailExecNone A t₂ m₁ → TailExecNone A t₃ ⟨t, w, d₀, h⟩) ∧
  (∀ t w h : A, TailExecNone A t₁ ⟨t, w, d₀, h⟩ → TailExecNone A t₃ ⟨t, w, d₀, h⟩)

omit hPA in
theorem pa_tailRunsTo_of_tailAppend {d₀ t₁ t₂ t₃ t w h : A} {m₁ m₂ : CMemA A}
    (hs : TailAppendSpec A d₀ t₁ t₂ t₃)
    (h1 : TailRunsTo A t₁ ⟨t, w, d₀, h⟩ m₁) (h2 : TailRunsTo A t₂ m₁ m₂) :
    TailRunsTo A t₃ ⟨t, w, d₀, h⟩ m₂ := by
  rcases h1 with h1s | h1n
  · rcases h2 with h2s | h2n
    · exact Or.inl (hs.1 t w h m₁ h1s m₂ h2s)
    · exact Or.inr (hs.2.1 t w h m₁ h1s h2n)
  · exact Or.inr (hs.2.2 t w h h1n)

theorem pa_tailReaches_zero_inv {k a b m₀ tₖ mₖ : A}
    (h : TailReaches A k a b (zeroA A) m₀ tₖ mₖ) :
    k = zeroA A ∧ tₖ = zeroA A ∧ mₖ = m₀ := by
  rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
  · have heq := h.1.symm.trans h.2.2
    have h1 := congrArg (cFstA A) heq
    have h2 := congrArg (cSndA A) heq
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at h1 h2
    exact ⟨rfl, h1.symm, h2.symm⟩
  · have hstep := h.2.1 (zeroA A) (pa_zero_lt_succ hPA k')
    rcases hstep with ⟨w, hw, _⟩
    rw [h.1, cFstA, pa_cUnpair_cPair hPA] at hw
    exact False.elim (pa_succ_ne_zero hPA w hw.symm)

theorem pa_tailReaches_succ_inv {k' a b w m₀ tₖ mₖ : A}
    (h : TailReaches A (succA A k') a b (succA A w) m₀ tₖ mₖ) :
    ∃ (pl₁ m₁ a' b' : A),
      cStepPlA A w (decodeCMemA A m₀) = some (pl₁, decodeCMemA A m₁) ∧
      TailReaches A k' a' b' pl₁ m₁ tₖ mₖ := by
  have h0lt : ltA A (zeroA A) (succA A k') := pa_zero_lt_succ hPA k'
  rcases h.2.1 (zeroA A) h0lt with ⟨w0, hw0, hcmd⟩
  rw [h.1] at hw0 hcmd
  simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hw0 hcmd
  have hw_eq : w0 = w := pa_succ_inj hPA hw0.symm
  subst w0
  set pl₁ := cFstA A (betaA A a b (ofNatA A 1))
  set m₁ := cSndA A (betaA A a b (ofNatA A 1))
  have hb1 : betaA A a b (ofNatA A 1) = cPairA A pl₁ m₁ :=
    (pa_cPair_cUnpair hPA _).symm
  have hP : Definable1 A (fun j => ∃ a' b' : A,
      ∀ i : A, leA A i j → betaA A a' b' i = betaA A a b (succA A i)) := by
    have h_b :=
      pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b) DefinableFun1.succ
    have h_mod2 := pa_definableFun2_mod hPA
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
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
    exact Definable1.ex_pair hPA
      (R := fun j a' b' => ∀ i : A, leA A i j → betaA A a' b' i = betaA A a b (succA A i))
      (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))).imp
        (Definable2.eq_fun2 hbeta_u_i (DefinableFun2.comp_right h_b))))
  have hall : ∀ j : A, ∃ a' b' : A,
      ∀ i : A, leA A i j → betaA A a' b' i = betaA A a b (succA A i) := by
    refine pa_induction hPA hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b (ofNatA A 1)) with ⟨a',
        b', _, h0⟩
      refine ⟨a', b', fun i hi => ?_⟩
      rw [pa_le_antisymm hPA hi (pa_zero_le hPA i), h0]; rfl
    · rintro j ⟨a', b', ha'⟩
      rcases pa_beta_extend hPA a' b' (succA A j) (betaA A a b (succA A (succA A j))) with
        ⟨a'', b'', hagree, hs⟩
      refine ⟨a'', b'', fun i hi => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with hij | rfl
      · have hilt : ltA A i (succA A j) := (pa_lt_succ_iff_le hPA).mpr hij
        rw [hagree i hilt, ha' i hij]
      · exact hs
  rcases hall k' with ⟨a', b', ha'⟩
  refine ⟨pl₁, m₁, a', b', hcmd, ?_, ?_, ?_⟩
  · rw [ha' (zeroA A) (pa_zero_le hPA k')]; exact hb1
  · intro i hi
    have hsi_le : leA A (succA A i) k' := by
      rcases hi with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
    have hi_le : leA A i k' := ((pa_lt_iff_le_and_ne hPA).mp hi).1
    rw [ha' i hi_le, ha' (succA A i) hsi_le]
    refine h.2.1 (succA A i) ?_
    rcases hi with ⟨d, hd⟩
    exact ⟨d, by rw [← hd, pa_succ_add hPA]⟩
  · rw [ha' k' (pa_le_refl hPA k'), h.2.2]

theorem pa_definable1_tailAppendSpec {fd0 ft1 ft2 ft3 : A → A}
    (hd0 : DefinableFun1 A fd0) (h1 : DefinableFun1 A ft1)
    (h2 : DefinableFun1 A ft2) (h3 : DefinableFun1 A ft3) :
    Definable1 A (fun u => TailAppendSpec A (fd0 u) (ft1 u) (ft2 u) (ft3 u)) := by
  have hpx := pa_definableFun1_cFst hPA
  have hpp := pa_definableFun1_cSnd hPA
  have hzm0_of : DefinableFun1 A (fun u => cPairA A (cFstA A (cFstA A (cSndA A u)))
      (cPairA A (cFstA A (cSndA A (cFstA A (cSndA A u))))
        (cPairA A (fd0 (cFstA A u)) (cSndA A (cSndA A (cFstA A (cSndA A u))))))) :=
    pa_definableFun1_cPairA_f hPA
      (pa_definableFun1_cFstA_f hPA (pa_definableFun1_cFstA_f hPA hpp))
      (pa_definableFun1_cPairA_f hPA
        (pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA
          (pa_definableFun1_cFstA_f hPA hpp)))
        (pa_definableFun1_cPairA_f hPA (hd0.comp hpx)
          (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA
            (pa_definableFun1_cFstA_f hPA hpp)))))
  have hzm1 := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hpp)
  have hzm2 := pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hpp)
  have hc1p := Definable1.all (Definable2.of_pair hPA
    (R := fun u p =>
      TailExecSome A (ft1 u) ⟨cFstA A (cFstA A p), cFstA A (cSndA A (cFstA A p)), fd0 u,
        cSndA A (cSndA A (cFstA A p))⟩
        (decodeCMemA A (cFstA A (cSndA A p))) →
      TailExecSome A (ft2 u) (decodeCMemA A (cFstA A (cSndA A p))) (decodeCMemA A
        (cSndA A (cSndA A p))) →
      TailExecSome A (ft3 u) ⟨cFstA A (cFstA A p), cFstA A (cSndA A (cFstA A p)), fd0 u,
        cSndA A (cSndA A (cFstA A p))⟩
        (decodeCMemA A (cSndA A (cSndA A p))))
    (Definable1.equiv (fun x => by
        simp only [decodeCMemA, cFstA, cSndA, pa_cUnpair_cPair hPA])
      ((pa_definable1_tailExecSome hPA (h1.comp hpx) hzm0_of hzm1).imp
        ((pa_definable1_tailExecSome hPA (h2.comp hpx) hzm1 hzm2).imp
          (pa_definable1_tailExecSome hPA (h3.comp hpx) hzm0_of hzm2)))))
  have hzm1_2 := pa_definableFun1_cSndA_f hPA hpp
  have hc2p := Definable1.all (Definable2.of_pair hPA
    (R := fun u p =>
      TailExecSome A (ft1 u) ⟨cFstA A (cFstA A p), cFstA A (cSndA A (cFstA A p)), fd0 u,
        cSndA A (cSndA A (cFstA A p))⟩
        (decodeCMemA A (cSndA A p)) →
      TailExecNone A (ft2 u) (decodeCMemA A (cSndA A p)) →
      TailExecNone A (ft3 u) ⟨cFstA A (cFstA A p), cFstA A (cSndA A (cFstA A p)), fd0 u,
        cSndA A (cSndA A (cFstA A p))⟩)
    (Definable1.equiv (fun x => by
        simp only [decodeCMemA, cFstA, cSndA, pa_cUnpair_cPair hPA])
      ((pa_definable1_tailExecSome hPA (h1.comp hpx) hzm0_of hzm1_2).imp
        ((pa_definable1_tailExecNone hPA (h2.comp hpx) hzm1_2).imp
          (pa_definable1_tailExecNone hPA (h3.comp hpx) hzm0_of)))))
  have hzm0_3 : DefinableFun1 A (fun u => cPairA A (cFstA A (cSndA A u))
      (cPairA A (cFstA A (cSndA A (cSndA A u)))
        (cPairA A (fd0 (cFstA A u)) (cSndA A (cSndA A (cSndA A u)))))) :=
    pa_definableFun1_cPairA_f hPA
      (pa_definableFun1_cFstA_f hPA hpp)
      (pa_definableFun1_cPairA_f hPA
        (pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hpp))
        (pa_definableFun1_cPairA_f hPA (hd0.comp hpx)
          (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hpp))))
  have hc3p := Definable1.all (Definable2.of_pair hPA
    (R := fun u p =>
      TailExecNone A (ft1 u) ⟨cFstA A p, cFstA A (cSndA A p), fd0 u, cSndA A (cSndA A p)⟩ →
      TailExecNone A (ft3 u) ⟨cFstA A p, cFstA A (cSndA A p), fd0 u, cSndA A (cSndA A p)⟩)
    (Definable1.equiv (fun x => by
        simp only [decodeCMemA, cFstA, cSndA, pa_cUnpair_cPair hPA])
      ((pa_definable1_tailExecNone hPA (h1.comp hpx) hzm0_3).imp
        (pa_definable1_tailExecNone hPA (h3.comp hpx) hzm0_3))))
  refine Definable1.equiv (fun u => ?_) (hc1p.and (hc2p.and hc3p))
  unfold TailAppendSpec
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h p h1s h2s
      exact h _ _ _ _ h1s _ h2s
    · intro h t w h0 m1 h1s m2 h2s
      have hp :=
        h (cPairA A (cPairA A t (cPairA A w h0)) (cPairA A (encodeCMemA A m1) (encodeCMemA A m2)))
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCMemA_encode hPA] at hp
      exact hp h1s h2s
  · constructor
    · intro h p h1s h2n
      exact h _ _ _ _ h1s h2n
    · intro h t w h0 m1 h1s h2n
      have hp := h (cPairA A (cPairA A t (cPairA A w h0)) (encodeCMemA A m1))
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCMemA_encode hPA] at hp
      exact hp h1s h2n
  · constructor
    · intro h p hn
      exact h _ _ _ hn
    · intro h t w h0 hn
      have hp := h (cPairA A t (cPairA A w h0))
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hp
      exact hp hn

open Classical in
theorem pa_tail_append (d₀ t₁ t₂ : A) : ∃ t₃ : A, TailAppendSpec A d₀ t₁ t₂ t₃ := by
  have hP : Definable1 A (fun t₁ => ∀ d₀ t₂ : A, ∃ t₃ : A, TailAppendSpec A d₀ t₁ t₂ t₃) := by
    refine Definable1.all_pair hPA (pa_definable1_ex hPA ?_)
    have hx := pa_definableFun1_cFst hPA
    have hdt := pa_definableFun1_cSndA_f hPA hx
    exact pa_definable1_tailAppendSpec hPA
      (pa_definableFun1_cFstA_f hPA hdt)
      (pa_definableFun1_cFstA_f hPA hx)
      (pa_definableFun1_cSndA_f hPA hdt)
      (pa_definableFun1_cSnd hPA)
  have hall : ∀ t₁ d₀ t₂ : A, ∃ t₃ : A, TailAppendSpec A d₀ t₁ t₂ t₃ := by
    refine pa_strong_induction hPA hP ?_
    intro t₁ ih d₀ t₂
    rcases pa_cases hPA t₁ with rfl | ⟨w, rfl⟩
    · refine ⟨t₂, ?_, ?_, ?_⟩
      · rintro t w0 h0 m₁ ⟨k, a, b, htr⟩ m₂ h2
        rcases pa_tailReaches_zero_inv hPA htr with ⟨_, _, heqm⟩
        have hm01 : ⟨t, w0, d₀, h0⟩ = m₁ := by
          rw [← pa_decodeCMemA_encode hPA ⟨t, w0, d₀, h0⟩, ← heqm, pa_decodeCMemA_encode hPA]
        subst hm01; exact h2
      · rintro t w0 h0 m₁ ⟨k, a, b, htr⟩ h2
        rcases pa_tailReaches_zero_inv hPA htr with ⟨_, _, heqm⟩
        have hm01 : ⟨t, w0, d₀, h0⟩ = m₁ := by
          rw [← pa_decodeCMemA_encode hPA ⟨t, w0, d₀, h0⟩, ← heqm, pa_decodeCMemA_encode hPA]
        subst hm01; exact h2
      · rintro t w0 h0 ⟨k, a, b, wf, mk, htr, _⟩
        rcases pa_tailReaches_zero_inv hPA htr with ⟨_, h0s, _⟩
        exact False.elim (pa_succ_ne_zero hPA wf h0s)
    · have hstep_of : ∀ (d_next pl_next w_new : A),
          ltA A pl_next (succA A w) →
          (∀ t w0 h0 pl_mid m_mid, cStepPlA A w ⟨t, w0, d₀, h0⟩ = some (pl_mid, m_mid) →
            pl_mid = pl_next ∧ m_mid.d = d_next ∧
            ∀ t₃',
              cStepPlA A (cWrapCmdA A (cDecodeStepA A w).1 (if w_new =
              zeroA A then t₃' else pairC A d_next t₃')) ⟨t, w0, d₀, h0⟩ = some (t₃', m_mid)) →
          ∃ t₃ : A, TailAppendSpec A d₀ (succA A w) t₂ t₃ := by
        intro d_next pl_next w_new hlt hrel
        rcases ih pl_next hlt d_next t₂ with ⟨t₃', ht3'⟩
        set w_out :=
          cWrapCmdA A (cDecodeStepA A w).1 (if w_new = zeroA A then t₃' else pairC A d_next t₃')
        refine ⟨succA A w_out, ?_, ?_, ?_⟩
        · rintro t w0 h0 m₁ ⟨k, a, b, htr⟩ m₂ h2
          rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
          · have heq := congrArg (cFstA A) (htr.1.symm.trans htr.2.2)
            simp only [cFstA, pa_cUnpair_cPair hPA] at heq
            exact False.elim (pa_succ_ne_zero hPA w heq)
          · rcases pa_tailReaches_succ_inv hPA htr with ⟨pl_mid, zm_mid, a', b', hcmd, hrest⟩
            rw [pa_decodeCMemA_encode hPA] at hcmd
            rcases hrel t w0 h0 pl_mid (decodeCMemA A zm_mid) hcmd with ⟨rfl, hd_mid, hnew⟩
            have ht1'_some : TailExecSome A pl_mid (decodeCMemA A zm_mid) m₁ :=
              ⟨k', a', b', by simpa only [pa_encodeCMemA_decode hPA] using hrest⟩
            cases hm : decodeCMemA A zm_mid with
            | mk mt mw md mh =>
              rw [hm] at hd_mid ht1'_some hnew
              dsimp only at hd_mid; subst hd_mid
              exact pa_tailExecSome_cons hPA (hnew t₃') (ht3'.1 mt mw mh m₁ ht1'_some m₂ h2)
        · rintro t w0 h0 m₁ ⟨k, a, b, htr⟩ h2
          rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
          · have heq := congrArg (cFstA A) (htr.1.symm.trans htr.2.2)
            simp only [cFstA, pa_cUnpair_cPair hPA] at heq
            exact False.elim (pa_succ_ne_zero hPA w heq)
          · rcases pa_tailReaches_succ_inv hPA htr with ⟨pl_mid, zm_mid, a', b', hcmd, hrest⟩
            rw [pa_decodeCMemA_encode hPA] at hcmd
            rcases hrel t w0 h0 pl_mid (decodeCMemA A zm_mid) hcmd with ⟨rfl, hd_mid, hnew⟩
            have ht1'_some : TailExecSome A pl_mid (decodeCMemA A zm_mid) m₁ :=
              ⟨k', a', b', by simpa only [pa_encodeCMemA_decode hPA] using hrest⟩
            cases hm : decodeCMemA A zm_mid with
            | mk mt mw md mh =>
              rw [hm] at hd_mid ht1'_some hnew
              dsimp only at hd_mid; subst hd_mid
              exact pa_tailExecNone_cons_some hPA (hnew t₃') (ht3'.2.1 mt mw mh m₁ ht1'_some h2)
        · rintro t w0 h0 ⟨k, a, b, wf, mk, htr, hnone⟩
          rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
          · have heq := htr.1.symm.trans htr.2.2
            have hf := congrArg (cFstA A) heq
            have hs := congrArg (cSndA A) heq
            simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hf hs
            have hwf : wf = w := pa_succ_inj hPA hf.symm
            subst wf
            have hnone0 : cStepPlA A w ⟨t, w0, d₀, h0⟩ = none := by
              simpa only [← hs, pa_decodeCMemA_encode hPA] using hnone
            have hnone_out : cStepPlA A w_out ⟨t, w0, d₀, h0⟩ = none := by
              rw [pa_cStepPlA_none_iff] at hnone0 ⊢
              rcases hnone0 with ⟨hf0, hsum⟩
              have hdec_s : (cDecodeStepA A w).1 = .shift := by
                unfold cDecodeStepA; rw [ite_eq_left hf0]
              refine ⟨?_, hsum⟩
              dsimp only [w_out]; rw [hdec_s]; unfold cWrapCmdA cWordShiftA
              exact pa_fstC_pairC hPA _ _
            exact pa_tailExecNone_cons_none hPA hnone_out
          · rcases pa_tailReaches_succ_inv hPA htr with ⟨pl_mid, zm_mid, a', b', hcmd, hrest⟩
            rw [pa_decodeCMemA_encode hPA] at hcmd
            rcases hrel t w0 h0 pl_mid (decodeCMemA A zm_mid) hcmd with ⟨rfl, hd_mid, hnew⟩
            have ht1'_none : TailExecNone A pl_mid (decodeCMemA A zm_mid) :=
              ⟨k', a', b', wf, mk, by simpa only [pa_encodeCMemA_decode hPA] using hrest, hnone⟩
            cases hm : decodeCMemA A zm_mid with
            | mk mt mw md mh =>
              rw [hm] at hd_mid ht1'_none hnew
              dsimp only at hd_mid; subst hd_mid
              exact pa_tailExecNone_cons_some hPA (hnew t₃') (ht3'.2.2 mt mw mh ht1'_none)
      have hdec_le : ltA A (cDecodeStepA A w).2 (succA A w) :=
        (pa_lt_succ_iff_le hPA).mpr (pa_cDecodeStepA_snd_le hPA w)
      cases hdc : (cDecodeStepA A w).1 with
      | shift =>
        refine hstep_of d₀ (cDecodeStepA A w).2 (zeroA A) hdec_le
          (fun t w0 h0 pl_mid m_mid hcmd => ?_)
        unfold cStepPlA at hcmd; dsimp only at hcmd; rw [hdc] at hcmd; dsimp only at hcmd
        cases hc : cStepCmdA A .shift ⟨t, w0, d₀, h0⟩ with
        | none => rw [hc] at hcmd; cases hcmd
        | some m' =>
          rw [hc] at hcmd; dsimp only at hcmd; simp only [Option.some.injEq, Prod.mk.injEq] at hcmd
          rcases hcmd with ⟨rfl, rfl⟩
          have hd_eq : m'.d = d₀ := by
            unfold cStepCmdA at hc; dsimp only at hc
            by_cases hsum : addA A t h0 = ofNatA A 1
            · rw [ite_eq_left hsum] at hc; cases hc
            · rw [ite_eq_right hsum] at hc; simp only [Option.some.injEq] at hc; subst hc; rfl
          refine ⟨rfl, hd_eq, fun t₃' => ?_⟩
          unfold cStepPlA; dsimp only; rw [hdc, ite_eq_left rfl, pa_cDecodeStepA_wrapCmd hPA]
          dsimp only; simp [hc]
      | mp x =>
        refine hstep_of (addA A d₀ x) (cDecodeStepA A w).2 (zeroA A) hdec_le
          (fun t w0 h0 pl_mid m_mid hcmd => ?_)
        unfold cStepPlA at hcmd; dsimp only at hcmd; rw [hdc] at hcmd; dsimp only at hcmd
        cases hc : cStepCmdA A (.mp x) ⟨t, w0, d₀, h0⟩ with
        | none => rw [hc] at hcmd; cases hcmd
        | some m' =>
          rw [hc] at hcmd; dsimp only at hcmd; simp only [Option.some.injEq, Prod.mk.injEq] at hcmd
          rcases hcmd with ⟨rfl, rfl⟩
          have hd_eq : m'.d = addA A d₀ x := by
            unfold cStepCmdA at hc; dsimp only at hc
            by_cases hq : h0 = cISwA A t (addA A d₀ x)
            · rw [ite_eq_left hq] at hc; cases hc; rfl
            · rw [ite_eq_right hq] at hc; cases hc; rfl
          refine ⟨rfl, hd_eq, fun t₃' => ?_⟩
          unfold cStepPlA; dsimp only; rw [hdc, ite_eq_left rfl, pa_cDecodeStepA_wrapCmd hPA]
          dsimp only; simp [hc]
      | ax a x y =>
        by_cases had : a = addA A d₀ x
        · have hlt2 : ltA A (sndC A (cDecodeStepA A w).2) (succA A w) :=
            (pa_lt_succ_iff_le hPA).mpr
              (pa_le_trans hPA (pa_sndC_le hPA _) (pa_cDecodeStepA_snd_le hPA w))
          refine hstep_of (fstC A (cDecodeStepA A w).2) (sndC A (cDecodeStepA A w).2)
            (ofNatA A 1) hlt2
            (fun t w0 h0 pl_mid m_mid hcmd => ?_)
          unfold cStepPlA at hcmd; dsimp only at hcmd; rw [hdc] at hcmd; dsimp only at hcmd
          cases hc : cStepCmdA A (.ax a x y) ⟨t, w0, d₀, h0⟩ with
          | none => rw [hc] at hcmd; dsimp only at hcmd; cases hcmd
          | some m' =>
            rw [hc] at hcmd; dsimp only at hcmd; rw [ite_eq_left had] at hcmd
            simp only [Option.some.injEq, Prod.mk.injEq] at hcmd
            rcases hcmd with ⟨rfl, rfl⟩
            refine ⟨rfl, rfl, fun t₃' => ?_⟩
            have h10 : ofNatA A 1 ≠ zeroA A := pa_succ_ne_zero hPA _
            unfold cStepPlA; dsimp only
            rw [hdc, ite_eq_right h10, pa_cDecodeStepA_wrapCmd hPA]
            dsimp only; rw [hc]; dsimp only
            rw [ite_eq_left had, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
        · refine hstep_of (zeroA A) (cDecodeStepA A w).2 (zeroA A) hdec_le
            (fun t w0 h0 pl_mid m_mid hcmd => ?_)
          unfold cStepPlA at hcmd; dsimp only at hcmd; rw [hdc] at hcmd; dsimp only at hcmd
          cases hc : cStepCmdA A (.ax a x y) ⟨t, w0, d₀, h0⟩ with
          | none => rw [hc] at hcmd; dsimp only at hcmd; cases hcmd
          | some m' =>
            rw [hc] at hcmd; dsimp only at hcmd; rw [ite_eq_right had] at hcmd
            simp only [Option.some.injEq, Prod.mk.injEq] at hcmd
            rcases hcmd with ⟨rfl, rfl⟩
            have hd_eq : m'.d = zeroA A := by
              unfold cStepCmdA at hc; dsimp only at hc; cases hc; rfl
            refine ⟨rfl, hd_eq, fun t₃' => ?_⟩
            unfold cStepPlA; dsimp only; rw [hdc, ite_eq_left rfl, pa_cDecodeStepA_wrapCmd hPA]
            dsimp only; rw [hc]; dsimp only; rw [ite_eq_right had]
  exact hall t₁ d₀ t₂

theorem pa_tailRunsTo_zero (m : CMemA A) : TailRunsTo A (zeroA A) m m :=
  Or.inl (pa_tailExecSome_zero hPA m)

theorem pa_tailRunsTo_step_pl_some {w pl₁ : A} {m₀ m₁ m₂ : CMemA A}
    (hc : cStepPlA A w m₀ = some (pl₁, m₁)) (ht : TailRunsTo A pl₁ m₁ m₂) :
    TailRunsTo A (succA A w) m₀ m₂ := by
  rcases ht with hts | htn
  · exact Or.inl (pa_tailExecSome_cons hPA hc hts)
  · exact Or.inr (pa_tailExecNone_cons_some hPA hc htn)

theorem pa_tailRunsTo_step_some {cmd : CCmdA A} {tail : A} {m₀ m₁ m₂ : CMemA A}
    (hguard : ∀ a x y, cmd = .ax a x y → a ≠ addA A m₀.d x)
    (hc : cStepCmdA A cmd m₀ = some m₁) (ht : TailRunsTo A tail m₁ m₂) :
    TailRunsTo A (cConsCmdA A cmd tail) m₀ m₂ := by
  have hc' : cStepPlA A (cWrapCmdA A cmd tail) m₀ = some (tail, m₁) := by
    unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]; dsimp only
    cases cmd with
    | shift => dsimp only; rw [hc]
    | mp x => dsimp only; rw [hc]
    | ax a x y => dsimp only; rw [hc]; dsimp only; rw [ite_eq_right (hguard a x y rfl)]
  exact pa_tailRunsTo_step_pl_some hPA hc' ht

theorem pa_tailRunsTo_shift_step {t x w d h : A} {tail : A} {m₂ : CMemA A}
    (ht : TailRunsTo A tail ⟨h, w, d, x⟩ m₂) :
    TailRunsTo A (cConsCmdA A .shift tail) ⟨t, pairC A x w, d, h⟩ m₂ := by
  by_cases hth : addA A t h = ofNatA A 1
  · refine Or.inr (pa_tailExecNone_cons_none hPA ?_)
    unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]
    simp [cStepCmdA, hth]
  · refine pa_tailRunsTo_step_some hPA (fun _ _ _ hc => by cases hc) ?_ ht
    simp [cStepCmdA, hth, pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem pa_tailRunsTo_shift_halt {t w d h : A} {tail : A}
    (hth : addA A t h = ofNatA A 1) :
    TailRunsTo A (cConsCmdA A .shift tail) ⟨t, w, d, h⟩ ⟨t, w, d, h⟩ := by
  refine Or.inr (pa_tailExecNone_cons_none hPA ?_)
  unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]
  simp [cStepCmdA, hth]

theorem pa_tailRunsTo_mp_eq {t w d x : A} {tail : A} {m₂ : CMemA A}
    (ht : TailRunsTo A tail ⟨addA A d x, pairC A (zeroA A) w, addA A d x, zeroA A⟩ m₂) :
    TailRunsTo A (cConsCmdA A (.mp x) tail) ⟨t, w, d, cISwA A t (addA A d x)⟩ m₂ := by
  refine pa_tailRunsTo_step_some hPA (fun _ _ _ hc => by cases hc) ?_ ht
  simp [cStepCmdA]

theorem pa_tailRunsTo_mp_ne {t w d h x : A} {tail : A} {m₂ : CMemA A}
    (hne : h ≠ cISwA A t (addA A d x))
    (ht : TailRunsTo A tail ⟨zeroA A, w, addA A d x, zeroA A⟩ m₂) :
    TailRunsTo A (cConsCmdA A (.mp x) tail) ⟨t, w, d, h⟩ m₂ := by
  refine pa_tailRunsTo_step_some hPA (fun _ _ _ hc => by cases hc) ?_ ht
  simp [cStepCmdA, hne]

/-! ### Explicit `cWord*` Gadgets & Compilation of `CProofA` -/

noncomputable def cWordShiftRepA (A : Type) [L_arith.Structure A] : ℕ → A → A
  | 0, tail => tail
  | n + 1, tail => cConsCmdA A .shift (cWordShiftRepA A n tail)

noncomputable def cWordPA (A : Type) [L_arith.Structure A] : A :=
  cConsCmdA A (.ax (zeroA A) (ofNatA A 1) (zeroA A))
    (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) (zeroA A)))

noncomputable def cWordLA (A : Type) [L_arith.Structure A] : A :=
  cConsCmdA A (.ax (zeroA A) (ofNatA A 1) (zeroA A)) (cWordShiftRepA A 7 (zeroA A))

noncomputable def cWordResetA (A : Type) [L_arith.Structure A] (tail : A) : A :=
  cWordAxA A (zeroA A) (ofNatA A 1) (zeroA A)
    (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) tail))

private theorem pa_zero_ne_add_one (d : A) : zeroA A ≠ addA A d (ofNatA A 1) := by
  rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA, pa_add_zero hPA]
  exact (pa_succ_ne_zero hPA d).symm

open Classical in
theorem pa_cWordPA_runs (x w d h : A) :
    TailRunsTo A (cWordPA A) ⟨x, w, d, h⟩ ⟨zeroA A, pairC A x w, zeroA A, zeroA A⟩ := by
  unfold cWordPA cWordShiftRepA
  let t' := if zeroA A ≠ addA A d (ofNatA A 1) ∧ zeroA A ≠ addA A h (zeroA A)
    then cAxGSwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) else zeroA A
  refine pa_tailRunsTo_step_some hPA (cmd := .ax (zeroA A) (ofNatA A 1) (zeroA A))
    (fun a' x' _ hc => by
      injection hc with ha hx _; subst ha; subst hx; exact pa_zero_ne_add_one hPA d)
    (m₁ := ⟨t', pairC A (cAxA16SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)))
      (pairC A (cAxA5'SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)))
      (pairC A (cAxA2SwA A (addA A d (ofNatA A 1)) (addA A h (zeroA A)))
      (pairC A (cAxA7SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) d)
      (pairC A (cQSwA A d h) (pairC A x w))))), zeroA A, zeroA A⟩) ?_ ?_
  · simp [cStepCmdA, t']
  · refine pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
      (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
      (pa_tailRunsTo_shift_step hPA ?_))))
    refine pa_tailRunsTo_mp_ne hPA (pa_cQSw_ne_cISw hPA _ _ _ _) ?_
    rw [pa_add_zero hPA]
    exact pa_tailRunsTo_zero hPA _

open Classical in
theorem pa_cWordLA_runs (t x w d h : A) :
    TailRunsTo A (cWordLA A) ⟨t, pairC A x w, d, h⟩ ⟨t, w, zeroA A, x⟩ := by
  unfold cWordLA cWordShiftRepA
  let t' := if zeroA A ≠ addA A d (ofNatA A 1) ∧ zeroA A ≠ addA A h (zeroA A)
    then cAxGSwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) else zeroA A
  refine pa_tailRunsTo_step_some hPA (cmd := .ax (zeroA A) (ofNatA A 1) (zeroA A))
    (fun a' x' _ hc => by
      injection hc with ha hx _; subst ha; subst hx; exact pa_zero_ne_add_one hPA d)
    (m₁ := ⟨t', pairC A (cAxA16SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)))
      (pairC A (cAxA5'SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)))
      (pairC A (cAxA2SwA A (addA A d (ofNatA A 1)) (addA A h (zeroA A)))
      (pairC A (cAxA7SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) d)
      (pairC A (cQSwA A d h) (pairC A t (pairC A x w)))))), zeroA A, zeroA A⟩) ?_ ?_
  · simp [cStepCmdA, t']
  · exact pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
      (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
      (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
      (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_zero hPA _)))))))

noncomputable def IsStackExt (A : Type) [L_arith.Structure A] (k W' W : A) : Prop :=
  ∃ c d : A, betaA A c d (zeroA A) = W' ∧
    (∀ m : A, ltA A m k → betaA A c d (succA A m) = sndC A (betaA A c d m)) ∧
    betaA A c d k = W

theorem pa_definable1_isStackExt {fk fW' fW : A → A}
    (hfk : DefinableFun1 A fk) (hfW' : DefinableFun1 A fW') (hfW : DefinableFun1 A fW) :
    Definable1 A (fun x => IsStackExt A (fk x) (fW' x) (fW x)) := by
  have hpx := pa_definableFun1_cFst hPA
  have hpp := pa_definableFun1_cSnd hPA
  have hc := pa_definableFun1_cFstA_f hPA hpp
  have hd := pa_definableFun1_cSndA_f hPA hpp
  have hb0 := pa_definableFun1_beta hPA hc hd (DefinableFun1.const (zeroA A))
  have hbk := pa_definableFun1_beta hPA hc hd (hfk.comp hpx)
  have hbi2 := pa_definableFun2_beta hPA hc hd DefinableFun1.id
  have hbsi2 := pa_definableFun2_beta hPA hc hd DefinableFun1.succ
  have hsnd : Definable2 A (fun x y => x = sndC A y) :=
    Definable2.of_pair hPA
      (Definable1.eq_funs (pa_definableFun1_cFst hPA)
        (pa_definableFun1_sndC_f hPA (pa_definableFun1_cSnd hPA)))
  have hstep := Definable2.app2 hsnd hbsi2 hbi2
  have hall := Definable1.all
    ((Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left
      (hfk.comp hpx))).imp hstep)
  have hex := pa_definable1_ex hPA
    (R := fun x p =>
      betaA A (cFstA A p) (cSndA A p) (zeroA A) = fW' x ∧
      (∀ m : A, ltA A m (fk x) →
        betaA A (cFstA A p) (cSndA A p) (succA A m) = sndC A (betaA A (cFstA A p) (cSndA A p) m)) ∧
      betaA A (cFstA A p) (cSndA A p) (fk x) = fW x)
    ((Definable1.eq_funs hb0 (hfW'.comp hpx)).and (hall.and (Definable1.eq_funs hbk
      (hfW.comp hpx))))
  refine Definable1.equiv (fun x => ?_) hex
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨cPairA A c d, by simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h⟩
  · rintro ⟨p, h⟩
    exact ⟨cFstA A p, cSndA A p, h⟩

theorem pa_isStackExt_zero (W : A) : IsStackExt A (zeroA A) W W := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) W with ⟨c, d, _, h0⟩
  exact ⟨c, d, h0, fun m hm => False.elim (pa_not_lt_zero hPA m hm), h0⟩

theorem pa_isStackExt_cons {k W' W : A} (x : A) (h : IsStackExt A k W' W) :
    IsStackExt A (succA A k) (pairC A x W') W := by
  rcases h with ⟨c, d, h0, hstep, hk⟩
  have hP : Definable1 A (fun m => ∃ c' d' : A,
      betaA A c' d' (zeroA A) = pairC A x W' ∧
      ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i) := by
    have hb :=
      pa_definableFun1_beta hPA (DefinableFun1.const c) (DefinableFun1.const d) DefinableFun1.id
    have hc' := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hd' := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hb0 := pa_definableFun1_beta hPA hc' hd' (DefinableFun1.const (zeroA A))
    have hbs := pa_definableFun2_beta hPA hc' hd' DefinableFun1.succ
    exact Definable1.ex_pair hPA
      (R := fun m c' d' => betaA A c' d' (zeroA A) = pairC A x W' ∧
        ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i)
      ((Definable1.eq_funs hb0 (DefinableFun1.const (pairC A x W'))).and
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
            (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))).imp
          (Definable2.eq_fun2 hbs (DefinableFun2.comp_right hb)))))
  have hex : ∀ m : A, ∃ c' d' : A,
      betaA A c' d' (zeroA A) = pairC A x W' ∧
      ∀ i : A, leA A i m → betaA A c' d' (succA A i) = betaA A c d i := by
    refine pa_induction hPA hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (pairC A x W') with ⟨c0, d0, _, hc0⟩
      rcases pa_beta_extend hPA c0 d0 (ofNatA A 1) (betaA A c d (zeroA A)) with ⟨c', d', hagree, h1⟩
      refine ⟨c', d', (hagree (zeroA A) ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1))).trans hc0,
        fun i hi => ?_⟩
      rw [pa_le_antisymm hPA hi (pa_zero_le hPA i)]
      exact h1
    · rintro m ⟨c', d', hc'0, hc'i⟩
      rcases pa_beta_extend hPA c' d' (succA A (succA A m)) (betaA A c d (succA A m)) with
        ⟨c'', d'', hagree, hs⟩
      refine ⟨c'', d'', (hagree (zeroA A) (pa_zero_lt_succ hPA _)).trans hc'0, fun i hi => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with him | rfl
      · have hilt : ltA A (succA A i) (succA A (succA A m)) := by
          rcases him with ⟨u, hu⟩
          exact ⟨u, by rw [← hu, pa_succ_add hPA, pa_add_succ hPA]⟩
        rw [hagree _ hilt, hc'i i him]
      · exact hs
  rcases hex k with ⟨c', d', hc'0, hc'i⟩
  refine ⟨c', d', hc'0, fun m hm => ?_, ?_⟩
  · rcases pa_cases hPA m with rfl | ⟨m', rfl⟩
    · rw [hc'i (zeroA A) (pa_zero_le hPA k), hc'0, h0, pa_sndC_pairC hPA]
    · have hm'_lt : ltA A m' k := by
        rcases hm with ⟨u, hu⟩
        rw [pa_succ_add hPA] at hu
        exact ⟨u, pa_succ_inj hPA hu⟩
      have hm'_le : leA A m' k := ((pa_lt_iff_le_and_ne hPA).mp hm'_lt).1
      have hsm'_le : leA A (succA A m') k := (pa_lt_succ_iff_le hPA).mp hm
      rw [hc'i (succA A m') hsm'_le, hc'i m' hm'_le, hstep m' hm'_lt]
  · rw [hc'i k (pa_le_refl hPA k), hk]

theorem pa_cWordLRep_exists (k : A) :
    ∃ word : A, ∀ (W' W t h : A), IsStackExt A k W' W →
      ∃ h' : A, TailRunsTo A word ⟨t, W', zeroA A, h⟩ ⟨t, W, zeroA A, h'⟩ := by
  have hP : Definable1 A (fun k => ∃ word : A, ∀ (W' W t h : A), IsStackExt A k W' W →
      ∃ h' : A, TailRunsTo A word ⟨t, W', zeroA A, h⟩ ⟨t, W, zeroA A, h'⟩) := by
    let fk : A → A := cFstA A
    let fword : A → A := cSndA A
    let fouter : A → A := cFstA A
    let fq : A → A := cSndA A
    let fW' : A → A := fun u => cFstA A (fq u)
    let fW : A → A := fun u => cFstA A (cSndA A (fq u))
    let ft : A → A := fun u => cFstA A (cSndA A (cSndA A (fq u)))
    let fh : A → A := fun u => cSndA A (cSndA A (cSndA A (fq u)))
    have hk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
    have hword : DefinableFun1 A fword := pa_definableFun1_cSnd hPA
    have houter : DefinableFun1 A fouter := pa_definableFun1_cFst hPA
    have hq : DefinableFun1 A fq := pa_definableFun1_cSnd hPA
    have hW' := pa_definableFun1_cFstA_f hPA hq
    have hW := pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA hq)
    have ht :=
      pa_definableFun1_cFstA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hq))
    have hh :=
      pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA (pa_definableFun1_cSndA_f hPA hq))
    have hex := pa_definable1_isStackExt hPA (hk.comp houter) hW' hW
    have hm0 := pa_definableFun1_cPairA_f hPA (ht.comp houter)
      (pa_definableFun1_cPairA_f hPA (hW'.comp houter)
        (pa_definableFun1_cPairA_f hPA (DefinableFun1.const (zeroA A)) (hh.comp houter)))
    have hm1 := pa_definableFun1_cPairA_f hPA (ht.comp houter)
      (pa_definableFun1_cPairA_f hPA (hW.comp houter)
        (pa_definableFun1_cPairA_f hPA (DefinableFun1.const (zeroA A)) hq))
    have htrun :=
      (pa_definable1_tailExecSome hPA ((hword.comp houter).comp houter) hm0 hm1).or
      (pa_definable1_tailExecNone hPA ((hword.comp houter).comp houter) hm0)
    have htrun' : Definable1 A (fun x => TailRunsTo A (fword (fouter (fouter x)))
        ⟨ft (fouter x), fW' (fouter x), zeroA A, fh (fouter x)⟩
        ⟨ft (fouter x), fW (fouter x), zeroA A, fq x⟩) := by
      refine Definable1.equiv (fun x => ?_) htrun
      simp only [TailRunsTo, decodeCMemA, cFstA, cSndA, pa_cUnpair_cPair hPA]
      rfl
    have hex_h : Definable1 A (fun u => ∃ h' : A, TailRunsTo A (fword (fouter u))
        ⟨ft u, fW' u, zeroA A, fh u⟩
        ⟨ft u, fW u, zeroA A, h'⟩) :=
      pa_definable1_ex hPA
        (R := fun u h' => TailRunsTo A (fword (fouter u))
          ⟨ft u, fW' u, zeroA A, fh u⟩
          ⟨ft u, fW u, zeroA A, h'⟩)
        htrun'
    have hall : Definable1 A (fun x => ∀ q : A,
        IsStackExt A (fk x) (fW' (cPairA A x q)) (fW (cPairA A x q)) →
        ∃ h' : A, TailRunsTo A (fword x)
          ⟨ft (cPairA A x q), fW' (cPairA A x q), zeroA A, fh (cPairA A x q)⟩
          ⟨ft (cPairA A x q), fW (cPairA A x q), zeroA A, h'⟩) := by
      refine pa_definable1_all hPA (Definable1.equiv (fun u => ?_) (hex.imp hex_h))
      have hpx : cPairA A (fouter u) (fq u) = u := pa_cPair_cUnpair hPA u
      rw [hpx]
    refine pa_definable1_ex hPA (Definable1.equiv (fun x => ?_) hall)
    constructor
    · intro h q he
      exact h _ _ _ _ he
    · intro h W' W t h_ext he
      have hq := h (cPairA A W' (cPairA A W (cPairA A t h_ext)))
      simp only [fW', fW, ft, fh, fq, cFstA, cSndA, pa_cUnpair_cPair hPA] at hq
      exact hq he
  refine (pa_induction hPA hP ?_ ?_) k
  · refine ⟨zeroA A, fun W' W t h he => ?_⟩
    rcases he with ⟨c, d0, h0, _, hk0⟩
    have heq : W' = W := h0.symm.trans hk0
    subst heq
    exact ⟨h, pa_tailRunsTo_zero hPA _⟩
  · rintro m ⟨wm, ihm⟩
    rcases pa_tail_append hPA (zeroA A) wm (cWordLA A) with ⟨w', hspec⟩
    refine ⟨w', fun W' W t h ⟨c, d0, hc0, hstep, hck⟩ => ?_⟩
    set W_mid := betaA A c d0 m
    have hlt_m : ltA A m (succA A m) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
    have hmid_ext : IsStackExt A m W' W_mid :=
      ⟨c, d0, hc0, fun j hj => hstep j (pa_lt_trans hPA hj hlt_m), rfl⟩
    have hW_eq : W = sndC A W_mid := by
      rw [← hck, hstep m hlt_m]
    rcases ihm W' W_mid t h hmid_ext with ⟨h', hrun1⟩
    have hrun2 : TailRunsTo A (cWordLA A) ⟨t, W_mid, zeroA A, h'⟩ ⟨t, W, zeroA A, fstC A W_mid⟩ :=
      by
      conv_lhs => rw [← pa_pairC_unpairC hPA W_mid, ← hW_eq]
      exact pa_cWordLA_runs hPA t (fstC A W_mid) W (zeroA A) h'
    exact ⟨fstC A W_mid, pa_tailRunsTo_of_tailAppend hspec hrun1 hrun2⟩

theorem pa_cWordLRep_runs (k : A) :
    ∃ word : A, ∀ (W' x W t h : A), IsStackExt A k W' (pairC A x W) →
      TailRunsTo A word ⟨t, W', zeroA A, h⟩ ⟨t, W, zeroA A, x⟩ := by
  rcases pa_cWordLRep_exists hPA k with ⟨wk, hwk⟩
  rcases pa_tail_append hPA (zeroA A) wk (cWordLA A) with ⟨word, hspec⟩
  refine ⟨word, fun W' x W t h he => ?_⟩
  rcases hwk W' (pairC A x W) t h he with ⟨h', hrun1⟩
  exact pa_tailRunsTo_of_tailAppend hspec hrun1 (pa_cWordLA_runs hPA t x W (zeroA A) h')

open Classical in
private theorem pa_cWordAx_runs (a d₀ h₀ u₀ : A) (hu : leA A u₀ d₀) :
    ∃ word : A, ∀ W : A,
      let d_val := d₀
      let w0 := pairC A (zeroA A) W
      let w1 := pairC A (cQSwA A u₀ (zeroA A)) w0
      let w2 := pairC A (cAxA7SwA A a d_val h₀ u₀) w1
      let w3 := pairC A (cAxA2SwA A d_val h₀) w2
      let w4 := pairC A (cAxA5'SwA A a d_val h₀) w3
      let w5 := pairC A (cAxA16SwA A a d_val h₀) w4
      let t' := if a ≠ d_val ∧ a ≠ h₀ then cAxGSwA A a d_val h₀ else zeroA A
      TailRunsTo A word ⟨zeroA A, W, zeroA A, zeroA A⟩ ⟨t', w5, zeroA A, zeroA A⟩ := by
  rcases hu with ⟨delta, hdelta⟩
  have h0u : fstC A (zeroA A) = zeroA A ∧ sndC A (zeroA A) = zeroA A := by
    have h00 : pairC A (zeroA A) (zeroA A) = zeroA A :=
      (pa_pairC_eq_zero_iff hPA _ _).mpr ⟨rfl, rfl⟩
    exact ⟨by conv_lhs => rw [← h00]; exact pa_fstC_pairC hPA _ _,
           by conv_lhs => rw [← h00]; exact pa_sndC_pairC hPA _ _⟩
  by_cases hu0 : u₀ = zeroA A
  · subst hu0
    refine ⟨cConsCmdA A (.ax a d₀ h₀) (zeroA A), fun W => ?_⟩
    refine pa_tailRunsTo_step_pl_some hPA ?_ (pa_tailRunsTo_zero hPA _)
    unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]; dsimp only
    by_cases had : a = d₀
    · simp [cStepCmdA, pa_zero_add hPA, had, h0u.1, h0u.2]
    · simp [cStepCmdA, pa_zero_add hPA, had]
  · have hc0ne : zeroA A ≠ cISwA A (zeroA A) (addA A (zeroA A) u₀) := by
      rw [pa_zero_add hPA]
      intro heq
      unfold cISwA at heq
      have h4s : ofNatA A 4 = succA A (ofNatA A 3) := rfl
      rw [h4s, pa_add_succ hPA] at heq
      exact pa_succ_ne_zero hPA _ heq.symm
    refine ⟨cConsCmdA A (.mp u₀) (cConsCmdA A (.ax a delta h₀) (zeroA A)), fun W => ?_⟩
    refine pa_tailRunsTo_mp_ne hPA hc0ne ?_
    rw [pa_zero_add hPA]
    refine pa_tailRunsTo_step_pl_some hPA ?_ (pa_tailRunsTo_zero hPA _)
    unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]; dsimp only
    by_cases had : a = d₀
    · simp [cStepCmdA, hdelta, pa_zero_add hPA, had, h0u.1, h0u.2]
    · simp [cStepCmdA, hdelta, pa_zero_add hPA, had]



private def HasSwWord (A : Type) [L_arith.Structure A] (φ : A) : Prop :=
  ∃ word k : A, ∀ W : A, ∃ W' h' : A,
    IsStackExt A k W' W ∧
    TailRunsTo A word ⟨zeroA A, W, zeroA A, zeroA A⟩ ⟨φ, W', zeroA A, h'⟩

private theorem hasSwWord_zero : HasSwWord A (zeroA A) :=
  ⟨zeroA A, zeroA A, fun W => ⟨W, zeroA A, pa_isStackExt_zero hPA W, pa_tailRunsTo_zero hPA _⟩⟩

open Classical in
private theorem hasSwWord_a7 (a d h u : A) (hu : leA A u d) :
    HasSwWord A (cAxA7SwA A a d h u) := by
  rcases pa_cWordAx_runs hPA a d h u hu with ⟨wax, hwax⟩
  rcases pa_tail_append hPA (zeroA A) wax (cWordShiftRepA A 5 (zeroA A)) with ⟨word, hspec⟩
  refine ⟨word, ofNatA A 1, fun W => ?_⟩
  set w0 := pairC A (zeroA A) W
  set w1 := pairC A (cQSwA A u (zeroA A)) w0
  set w2 := pairC A (cAxA7SwA A a d h u) w1
  set w3 := pairC A (cAxA2SwA A d h) w2
  set w4 := pairC A (cAxA5'SwA A a d h) w3
  set w5 := pairC A (cAxA16SwA A a d h) w4
  refine ⟨w0, cQSwA A u (zeroA A), pa_isStackExt_cons hPA _ (pa_isStackExt_zero hPA W), ?_⟩
  have hw' := hwax W
  dsimp only at hw'
  have hsh : TailRunsTo A (cWordShiftRepA A 5 (zeroA A))
      ⟨if a ≠ d ∧ a ≠ h then cAxGSwA A a d h else zeroA A, w5, zeroA A, zeroA A⟩
      ⟨cAxA7SwA A a d h u, w0, zeroA A, cQSwA A u (zeroA A)⟩ :=
    pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
      (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_zero hPA _)))))
  exact pa_tailRunsTo_of_tailAppend hspec hw' hsh

private theorem hasSwWord_mp {a b : A}
    (h1 : HasSwWord A (cISwA A a b)) (h2 : HasSwWord A a) : HasSwWord A b := by
  rcases h1 with ⟨w₁, k₁, hw1⟩
  rcases h2 with ⟨w₂, k₂, hw2⟩
  rcases pa_cWordLRep_runs hPA k₂ with ⟨wl2, hwl2⟩
  set wtail : A := cConsCmdA A (.mp b) (zeroA A)
  rcases pa_tail_append hPA (zeroA A) (cWordPA A) w₂ with ⟨w_p2, hsp_p2⟩
  rcases pa_tail_append hPA (zeroA A) w_p2 wl2 with ⟨w_p2l, hsp_p2l⟩
  rcases pa_tail_append hPA (zeroA A) w₁ w_p2l with ⟨w_left, hsp_left⟩
  rcases pa_tail_append hPA (zeroA A) wtail (cWordPA A) with ⟨w_mp, hsp_mp⟩
  rcases pa_tail_append hPA (zeroA A) w_mp (cWordShiftRepA A 2 (zeroA A)) with ⟨w_right, hsp_right⟩
  rcases pa_tail_append hPA (zeroA A) w_left w_right with ⟨word, hsp_all⟩
  refine ⟨word, k₁, fun W => ?_⟩
  rcases hw1 W with ⟨W₁, h₁, hext1, hrun1⟩
  rcases hw2 (pairC A (cISwA A a b) W₁) with ⟨W₂, h₂, hext2, hrun2⟩
  refine ⟨W₁, zeroA A, hext1, ?_⟩
  have hrunP1 : TailRunsTo A (cWordPA A) ⟨cISwA A a b, W₁, zeroA A, h₁⟩
      ⟨zeroA A, pairC A (cISwA A a b) W₁, zeroA A, zeroA A⟩ := pa_cWordPA_runs hPA _ _ _ _
  have hrunL : TailRunsTo A wl2 ⟨a, W₂, zeroA A, h₂⟩
      ⟨a, W₁, zeroA A, cISwA A a b⟩ := hwl2 W₂ (cISwA A a b) W₁ _ _ hext2
  have hrun_mp : TailRunsTo A wtail ⟨a, W₁, zeroA A, cISwA A a b⟩
      ⟨b, pairC A (zeroA A) W₁, b, zeroA A⟩ := by
    have h0b : addA A (zeroA A) b = b := pa_zero_add hPA b
    simpa only [h0b] using pa_tailRunsTo_mp_eq hPA (t := a) (d := zeroA A) (x := b)
      (w := W₁) (pa_tailRunsTo_zero hPA _)
  have hrunP2 : TailRunsTo A (cWordPA A) ⟨b, pairC A (zeroA A) W₁, b, zeroA A⟩
      ⟨zeroA A, pairC A b (pairC A (zeroA A) W₁), zeroA A, zeroA A⟩ := pa_cWordPA_runs hPA _ _ _ _
  have hrunSh : TailRunsTo A (cWordShiftRepA A 2 (zeroA A))
      ⟨zeroA A, pairC A b (pairC A (zeroA A) W₁), zeroA A, zeroA A⟩
      ⟨b, W₁, zeroA A, zeroA A⟩ :=
    pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_zero hPA _))
  have hr_p2 := pa_tailRunsTo_of_tailAppend hsp_p2 hrunP1 hrun2
  have hr_p2l := pa_tailRunsTo_of_tailAppend hsp_p2l hr_p2 hrunL
  have hr_left := pa_tailRunsTo_of_tailAppend hsp_left hrun1 hr_p2l
  have hr_mp := pa_tailRunsTo_of_tailAppend hsp_mp hrun_mp hrunP2
  have hr_right := pa_tailRunsTo_of_tailAppend hsp_right hr_mp hrunSh
  exact pa_tailRunsTo_of_tailAppend hsp_all hr_left hr_right

private theorem swA_luk1 (v0 v1 v2 v3 : A) (h0 : leA A v1 v2) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) v2) (cISwA A (cISwA A v2 v0) (cISwA A v3 v0))) :=
  hasSwWord_a7 hPA v0 v2 v3 v1 h0

private theorem swA_luk2 (v0 v1 v2 v3 v4 : A) (h0 : leA A v3 v0) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) (cISwA A v2 v1)) (cISwA A v1 v3))
      (cISwA A v4 (cISwA A v1 v3))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A v1 v3) v0 (cISwA A (cISwA A v0 v1) (cISwA A v2 v1)) v4
    (pa_le_trans hPA (pa_left_le_cISw hPA v0 v1) (pa_left_le_cISw hPA _ _)))
      (swA_luk1 hPA v1 v3 v0 v2 h0)

private theorem swA_luk3 (v0 v1 v2 v3 v4 v5 : A) (h0 : leA A v2 v3) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 (cISwA A v1 v2)) (cISwA A (cISwA A v3 v1)
      (cISwA A v4 v1))) (cISwA A v5 (cISwA A (cISwA A v3 v1) (cISwA A v4 v1)))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A (cISwA A v3 v1) (cISwA A v4 v1)) (cISwA A v1 v2)
    (cISwA A v0 (cISwA A v1 v2)) v5
    (pa_right_le_cISw hPA v0 (cISwA A v1 v2))) (swA_luk2 hPA v3 v1 v4 v2 v0 h0)

private theorem swA_luk4 (v0 v1 v2 v3 : A) :
    HasSwWord A (cISwA A v0 (cISwA A (cISwA A (cISwA A v1 v2) v1) (cISwA A v3 v1))) :=
  hasSwWord_mp hPA (swA_luk3 hPA (cISwA A v1 (zeroA A)) v1 v2 (cISwA A v1 v2) v3 v0
    (pa_right_le_cISw hPA v1 v2))
    (swA_luk1 hPA v1 (zeroA A) (cISwA A v1 v2) v3 (pa_zero_le hPA _))

private theorem swA_luk5 (v0 v1 v2 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) v0) (cISwA A v2 v0)) :=
  hasSwWord_mp hPA (swA_luk4 hPA (zeroA A) v0 v1 v2) (hasSwWord_zero hPA)

private theorem swA_luk6 (v0 v1 v2 v3 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) (cISwA A v1 v2)) (cISwA A v3 (cISwA A v1 v2))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A v1 v2) v1 (cISwA A v0 v1) v3 (pa_right_le_cISw hPA v0 v1))
    (swA_luk5 hPA v1 v2 v0)

private theorem swA_luk7 (v0 v1 v2 v3 v4 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 (cISwA A v1 v2)) (cISwA A v3 v1)) (cISwA A v4
      (cISwA A v3 v1))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A v3 v1) (cISwA A v1 v2) (cISwA A v0 (cISwA A v1 v2)) v4
    (pa_right_le_cISw hPA v0 (cISwA A v1 v2))) (swA_luk6 hPA v3 v1 v2 v0)

private theorem swA_luk8 (v0 v1 v2 v3 v4 v5 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 (cISwA A v1 v2)) (cISwA A v3 (cISwA A v2 v4)))
      (cISwA A v5 (cISwA A v3 (cISwA A v2 v4)))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A v3 (cISwA A v2 v4)) (cISwA A v1 v2) (cISwA A v0
    (cISwA A v1 v2)) v5
    (pa_right_le_cISw hPA v0 (cISwA A v1 v2))) (swA_luk7 hPA v3 v2 v4 v1 v0)

private theorem swA_luk9 (v0 v1 v2 v3 : A) :
    HasSwWord A (cISwA A v0 (cISwA A (cISwA A (cISwA A v1 v2) v3) (cISwA A v2 v3))) :=
  hasSwWord_mp hPA (swA_luk8 hPA (cISwA A v3 (zeroA A)) v1 v2 (cISwA A (cISwA A v1 v2) v3) v3 v0)
    (swA_luk1 hPA v3 (zeroA A) (cISwA A v1 v2) v2 (pa_zero_le hPA _))

private theorem swA_luk10 (v0 v1 v2 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) v2) (cISwA A v1 v2)) :=
  hasSwWord_mp hPA (swA_luk9 hPA (zeroA A) v0 v1 v2) (hasSwWord_zero hPA)

private theorem swA_luk11 (v0 v1 v2 : A) :
    HasSwWord A (cISwA A v0 (cISwA A (cISwA A v0 v1) (cISwA A v2 v1))) :=
  hasSwWord_mp hPA (swA_luk10 hPA (cISwA A v1 (zeroA A)) v0 (cISwA A (cISwA A v0 v1)
    (cISwA A v2 v1)))
    (swA_luk1 hPA v1 (zeroA A) v0 v2 (pa_zero_le hPA _))

private theorem swA_luk12 (v0 v1 v2 v3 v4 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) v2) (cISwA A v3 v2)) v0)
      (cISwA A v4 v0)) :=
  hasSwWord_mp hPA (swA_luk1 hPA v0 v1 (cISwA A (cISwA A (cISwA A v0 v1) v2) (cISwA A v3 v2)) v4
    (pa_le_trans hPA (pa_le_trans hPA (pa_right_le_cISw hPA v0 v1) (pa_left_le_cISw hPA _ _))
      (pa_left_le_cISw hPA _ _)))
    (swA_luk11 hPA (cISwA A v0 v1) v2 v3)

private theorem swA_luk13 (v0 v1 v2 v3 v4 v5 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) (cISwA A (cISwA A (cISwA A v1 v2) v3)
      (cISwA A v4 v3))) (cISwA A v5 (cISwA A (cISwA A (cISwA A v1 v2) v3) (cISwA A v4 v3)))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A (cISwA A (cISwA A v1 v2) v3) (cISwA A v4 v3)) v1
    (cISwA A v0 v1) v5
    (pa_right_le_cISw hPA v0 v1)) (swA_luk12 hPA v1 v2 v3 v4 v0)

private theorem swA_luk14 (v0 v1 v2 v3 v4 v5 v6 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 (cISwA A (cISwA A (cISwA A v1 v2) v3)
      (cISwA A v4 v3))) (cISwA A v5 v1)) (cISwA A v6 (cISwA A v5 v1))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A v5 v1) (cISwA A (cISwA A (cISwA A v1 v2) v3)
    (cISwA A v4 v3))
    (cISwA A v0 (cISwA A (cISwA A (cISwA A v1 v2) v3) (cISwA A v4 v3))) v6
    (pa_right_le_cISw hPA v0 _)) (swA_luk13 hPA v5 v1 v2 v3 v4 v0)

private theorem swA_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 (cISwA A v1 v2)) (cISwA A v3
      (cISwA A (cISwA A (cISwA A v2 v4) v5) (cISwA A v6 v5))))
      (cISwA A v7 (cISwA A v3 (cISwA A (cISwA A (cISwA A v2 v4) v5) (cISwA A v6 v5))))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A v3 (cISwA A (cISwA A (cISwA A v2 v4) v5) (cISwA A v6 v5)))
    (cISwA A v1 v2)
    (cISwA A v0 (cISwA A v1 v2)) v7 (pa_right_le_cISw hPA v0 (cISwA A v1 v2)))
      (swA_luk14 hPA v3 v2 v4 v5 v6 v1 v0)

private theorem swA_luk16 (v0 v1 v2 v3 v4 v5 : A) :
    HasSwWord A (cISwA A v0 (cISwA A (cISwA A (cISwA A v1 v2) (cISwA A v3 v4)) (cISwA A
      (cISwA A (cISwA A v2 v5) v4) (cISwA A v3 v4)))) :=
  hasSwWord_mp hPA (swA_luk15 hPA (cISwA A (cISwA A v3 v4) (zeroA A)) v1 v2 (cISwA A (cISwA A v1 v2)
    (cISwA A v3 v4)) v5 v4 v3 v0)
    (swA_luk1 hPA (cISwA A v3 v4) (zeroA A) (cISwA A v1 v2) (cISwA A (cISwA A v2 v5) v4)
      (pa_zero_le hPA _))

private theorem swA_luk17 (v0 v1 v2 v3 v4 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) (cISwA A v2 v3)) (cISwA A
      (cISwA A (cISwA A v1 v4) v3) (cISwA A v2 v3))) :=
  hasSwWord_mp hPA (swA_luk16 hPA (zeroA A) v0 v1 v2 v3 v4) (hasSwWord_zero hPA)

private theorem swA_luk18 (v0 v1 v2 v3 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) (cISwA A v2 v3)) (cISwA A (cISwA A v0 v3)
      (cISwA A v2 v3))) :=
  hasSwWord_mp hPA (swA_luk17 hPA (cISwA A v3 (zeroA A)) v0 (cISwA A v0 v3) (cISwA A v2 v3) v1)
    (swA_luk1 hPA v3 (zeroA A) v0 v2 (pa_zero_le hPA _))

private theorem swA_luk19 (v0 v1 v2 v3 : A) :
    HasSwWord A (cISwA A (cISwA A v0 (cISwA A v1 v2)) (cISwA A (cISwA A (cISwA A v0 v3) v2)
      (cISwA A v1 v2))) :=
  hasSwWord_mp hPA (swA_luk18 hPA v0 v3 (cISwA A (cISwA A v0 v3) v2) (cISwA A v1 v2)) (swA_luk11 hPA
    (cISwA A v0 v3) v2 v1)

private theorem swA_luk20 (v0 v1 v2 v3 v4 : A) (h0 : leA A v1 v2) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) v2) v3) (cISwA A v4 v0))
      (cISwA A (cISwA A v2 v0) (cISwA A v4 v0))) :=
  hasSwWord_mp hPA (swA_luk19 hPA (cISwA A (cISwA A v0 v1) v2) (cISwA A v2 v0) (cISwA A v4 v0) v3)
    (swA_luk1 hPA v0 v1 v2 v4 h0)

private theorem swA_luk21 (v0 v1 v2 v3 v4 v5 : A) (h0 : leA A v3 v0) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) (cISwA A v2 v1))
      (cISwA A (cISwA A (cISwA A v1 v3) v0) v4))
      (cISwA A v5 (cISwA A (cISwA A (cISwA A v1 v3) v0) v4))) :=
  hasSwWord_mp hPA (swA_luk1 hPA (cISwA A (cISwA A (cISwA A v1 v3) v0) v4) (cISwA A v2 v1)
    (cISwA A (cISwA A v0 v1) (cISwA A v2 v1)) v5
    (pa_right_le_cISw hPA (cISwA A v0 v1) (cISwA A v2 v1))) (swA_luk20 hPA v1 v3 v0 v4 v2 h0)

private theorem swA_luk22 (v0 v1 v2 v3 v4 v5 : A) (h0 : leA A v3 (cISwA A v4 v2))
    (h1 : leA A v5 v4) :
    HasSwWord A (cISwA A v0 (cISwA A (cISwA A (cISwA A (cISwA A v1 v2) v3) (cISwA A v4 v2)) (cISwA A
      (cISwA A (cISwA A v2 v5) v4) (cISwA A v1 v2)))) :=
  hasSwWord_mp hPA (swA_luk21 hPA (cISwA A v4 v2) (cISwA A v1 v2) (cISwA A (cISwA A v2 v5) v4) v3
    (cISwA A (cISwA A (cISwA A v2 v5) v4) (cISwA A v1 v2)) v0 h0)
    (swA_luk21 hPA v4 v2 v1 v5 (cISwA A v1 v2) (cISwA A (cISwA A (cISwA A v1 v2) v3)
      (cISwA A v4 v2)) h1)

private theorem swA_luk23 (v0 v1 v2 v3 v4 : A) (h0 : leA A v2 (cISwA A v3 v1)) (h1 : leA A v4 v3) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) v2) (cISwA A v3 v1)) (cISwA A
      (cISwA A (cISwA A v1 v4) v3) (cISwA A v0 v1))) :=
  hasSwWord_mp hPA (swA_luk22 hPA (zeroA A) v0 v1 v2 v3 v4 h0 h1) (hasSwWord_zero hPA)

private theorem swA_luk24 (v0 v1 v2 v3 v4 : A) (h0 : leA A v4 v0) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) v2) (cISwA A v3 v1)) (cISwA A
      (cISwA A (cISwA A v1 v4) v0) (cISwA A v3 v1))) :=
  hasSwWord_mp hPA (swA_luk17 hPA (cISwA A (cISwA A v3 v1) (zeroA A)) (cISwA A v0 v1) (cISwA A
    (cISwA A v1 v4) v0) (cISwA A v3 v1) v2)
    (swA_luk23 hPA v3 v1 (zeroA A) v0 v4 (pa_zero_le hPA _) h0)

private theorem swA_luk25 (v0 v1 v2 v3 : A) (h0 : leA A v2 v3) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) v2) v3) (cISwA A (cISwA A v3 v1)
      (cISwA A v0 v1))) :=
  hasSwWord_mp hPA (swA_luk24 hPA v3 (cISwA A v0 v1) (cISwA A v0 v1) (cISwA A v3 v1) v2 h0)
    (swA_luk18 hPA v3 (cISwA A v0 v1) v0 v1)

private theorem swA_luk26 (v0 v1 : A) : HasSwWord A (cISwA A v0 (cISwA A v1 v1)) :=
  hasSwWord_mp hPA (swA_luk6 hPA (cISwA A v1 (zeroA A)) v1 v1 v0) (swA_luk5 hPA v1 (zeroA A) v1)

private theorem swA_cId (a : A) : HasSwWord A (cISwA A a a) :=
  hasSwWord_mp hPA (swA_luk26 hPA (zeroA A) a) (hasSwWord_zero hPA)

private theorem swA_luk28 (v0 v1 v2 : A) (h0 : leA A v1 v2) :
    HasSwWord A (cISwA A (cISwA A (cISwA A v0 v1) v2) (cISwA A (cISwA A v2 v0) v0)) :=
  hasSwWord_mp hPA (swA_luk24 hPA v2 v0 v0 (cISwA A v2 v0) v1 h0) (swA_cId hPA (cISwA A
    (cISwA A v2 v0) v0))

private theorem swA_luk29 (v0 v1 : A) : HasSwWord A (cISwA A v0 (cISwA A (cISwA A v0 v1) v1)) :=
  hasSwWord_mp hPA (swA_luk10 hPA (cISwA A v1 (zeroA A)) v0 (cISwA A (cISwA A v0 v1) v1))
    (swA_luk28 hPA v1 (zeroA A) v0 (pa_zero_le hPA _))

private theorem swA_luk30 (v0 v1 v2 : A) :
    HasSwWord A (cISwA A (cISwA A v0 v1) (cISwA A (cISwA A (cISwA A v0 v2) v1) v1)) :=
  hasSwWord_mp hPA (swA_luk18 hPA v0 v2 (cISwA A (cISwA A v0 v2) v1) v1) (swA_luk29 hPA
    (cISwA A v0 v2) v1)

private theorem swA_luk31 (v0 v1 v2 v3 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) v2)
      (cISwA A (cISwA A (cISwA A v0 v3) v1) v1)) (cISwA A (cISwA A (cISwA A v0 v3) v1) v1)) :=
  hasSwWord_mp hPA (swA_luk30 hPA (cISwA A v0 v1) (cISwA A (cISwA A (cISwA A v0 v3) v1) v1) v2)
    (swA_luk30 hPA v0 v1 v3)

private theorem swA_luk32 (v0 v1 v2 v3 : A) :
    HasSwWord A (cISwA A (cISwA A (cISwA A (cISwA A (cISwA A v0 v1) v2) v2) v3) (cISwA A
      (cISwA A v0 v2) v3)) :=
  hasSwWord_mp hPA (swA_luk25 hPA (cISwA A v0 v2) v3 (cISwA A (cISwA A (cISwA A v0 v1) v2) v2)
    (cISwA A (cISwA A (cISwA A v0 v1) v2) v2) (pa_le_refl hPA _)) (swA_luk31 hPA v0 v2 v3 v1)

private theorem swA_cB (a b c : A) :
    HasSwWord A (cISwA A (cISwA A a b) (cISwA A (cISwA A b c) (cISwA A a c))) :=
  hasSwWord_mp hPA (swA_luk32 hPA a c b (cISwA A (cISwA A b c) (cISwA A a c)))
    (swA_luk25 hPA a c b b (pa_le_refl hPA _))

private theorem swA_cPeirce (a b : A) : HasSwWord A (cISwA A (cISwA A (cISwA A a b) a) a) :=
  hasSwWord_mp hPA (swA_luk30 hPA a a b) (swA_cId hPA a)

private theorem swA_cK (a b : A) : HasSwWord A (cISwA A a (cISwA A b a)) :=
  hasSwWord_mp hPA (swA_luk10 hPA (cISwA A (zeroA A) b) a (cISwA A b a)) (swA_luk10 hPA
    (zeroA A) b a)

private theorem swA_cComp {a b c : A} (hab : HasSwWord A (cISwA A a b)) (hbc : HasSwWord A
    (cISwA A b c)) :
    HasSwWord A (cISwA A a c) :=
  hasSwWord_mp hPA (hasSwWord_mp hPA (swA_cB hPA a b c) hab) hbc

private theorem swA_cSwap (a b c : A) :
    HasSwWord A (cISwA A (cISwA A a (cISwA A b c)) (cISwA A b (cISwA A a c))) :=
  swA_cComp hPA (swA_cB hPA a (cISwA A b c) c) (hasSwWord_mp hPA (swA_cB hPA b (cISwA A
    (cISwA A b c) c) (cISwA A a c)) (swA_luk29 hPA b c))

private theorem swA_cB' (a b c : A) :
    HasSwWord A (cISwA A (cISwA A b c) (cISwA A (cISwA A a b) (cISwA A a c))) :=
  hasSwWord_mp hPA (swA_cSwap hPA (cISwA A a b) (cISwA A b c) (cISwA A a c)) (swA_cB hPA a b c)

private theorem hasSwWord_axA7_any (a d h u : A) : HasSwWord A (cAxA7SwA A a d h u) := by
  unfold cAxA7SwA
  have hpeirK : HasSwWord A (cISwA A (cISwA A (cISwA A a u) a) (cISwA A h a)) :=
    swA_cComp hPA (swA_cPeirce hPA a u) (swA_cK hPA a h)
  have hstep :
    HasSwWord A (cISwA A (cISwA A (cISwA A d a) (cISwA A (cISwA A a u) a)) (cISwA A (cISwA A d a)
    (cISwA A h a))) :=
    hasSwWord_mp hPA (swA_cB' hPA (cISwA A d a) (cISwA A (cISwA A a u) a) (cISwA A h a)) hpeirK
  exact swA_cComp hPA (swA_cB hPA (cISwA A a u) d a) hstep

open Classical in
/-- Compile any prefix `0..i` (`i ≤ len`) of an unswapped `CertC` proof into a swapped-`OP_4P`
enumerator tail `word` producing `swA (betaA a b i)`. -/
theorem pa_exists_cCompileProofA {len a b : A}
    (hstep : ∀ i : A, leA A i len → IsCProofStepA A a b i) :
    ∀ i : A, leA A i len → ∃ word k : A, ∀ W : A, ∃ W' h' : A,
      IsStackExt A k W' W ∧
      TailRunsTo A word ⟨zeroA A, W, zeroA A, zeroA A⟩ ⟨swA A hPA (betaA A a b i), W', zeroA A,
        h'⟩ := by
  have hP : Definable1 A (fun i => leA A i len → ∃ word k : A, ∀ W : A, ∃ W' h' : A,
      IsStackExt A k W' W ∧
      TailRunsTo A word ⟨zeroA A, W, zeroA A, zeroA A⟩ ⟨swA A hPA (betaA A a b i), W', zeroA A,
        h'⟩) := by
    let fi : A → A := cFstA A
    let fwk : A → A := cSndA A
    let fword : A → A := fun x => cFstA A (fwk x)
    let fk : A → A := fun x => cSndA A (fwk x)
    let fouter : A → A := cFstA A
    let fW : A → A := cSndA A
    let finner : A → A := cFstA A
    let fwh : A → A := cSndA A
    let fW' : A → A := fun u => cFstA A (fwh u)
    let fh' : A → A := fun u => cSndA A (fwh u)
    have hi : DefinableFun1 A fi := pa_definableFun1_cFst hPA
    have hwk : DefinableFun1 A fwk := pa_definableFun1_cSnd hPA
    have hword := pa_definableFun1_cFstA_f hPA hwk
    have hk := pa_definableFun1_cSndA_f hPA hwk
    have houter : DefinableFun1 A fouter := pa_definableFun1_cFst hPA
    have hW : DefinableFun1 A fW := pa_definableFun1_cSnd hPA
    have hinner : DefinableFun1 A finner := pa_definableFun1_cFst hPA
    have hwh : DefinableFun1 A fwh := pa_definableFun1_cSnd hPA
    have hW' := pa_definableFun1_cFstA_f hPA hwh
    have hh' := pa_definableFun1_cSndA_f hPA hwh
    have hbi := (pa_definableFun1_swA hPA).comp
      (pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b)
        (hi.comp (houter.comp hinner)))
    have hext := pa_definable1_isStackExt hPA ((hk.comp houter).comp hinner) hW' (hW.comp hinner)
    have hm0 := pa_definableFun1_cPairA_f hPA (DefinableFun1.const (zeroA A))
      (pa_definableFun1_cPairA_f hPA (hW.comp hinner)
        (pa_definableFun1_cPairA_f hPA (DefinableFun1.const (zeroA A)) (DefinableFun1.const
          (zeroA A))))
    have hm1 := pa_definableFun1_cPairA_f hPA hbi
      (pa_definableFun1_cPairA_f hPA hW' (pa_definableFun1_cPairA_f hPA (DefinableFun1.const
        (zeroA A)) hh'))
    have htrun :=
      (pa_definable1_tailExecSome hPA ((hword.comp houter).comp hinner) hm0 hm1).or
      (pa_definable1_tailExecNone hPA ((hword.comp houter).comp hinner) hm0)
    have htrun' : Definable1 A (fun x => TailRunsTo A (fword (fouter (finner x)))
        ⟨zeroA A, fW (finner x), zeroA A, zeroA A⟩
        ⟨swA A hPA (betaA A a b (fi (fouter (finner x)))), fW' x, zeroA A, fh' x⟩) := by
      refine Definable1.equiv (fun x => ?_) htrun
      simp only [TailRunsTo, decodeCMemA, cFstA, cSndA, pa_cUnpair_cPair hPA]
      rfl
    have hex_W'h' : Definable1 A (fun xW => ∃ W' h' : A,
        IsStackExt A (fk (fouter xW)) W' (fW xW) ∧
        TailRunsTo A (fword (fouter xW))
          ⟨zeroA A, fW xW, zeroA A, zeroA A⟩
          ⟨swA A hPA (betaA A a b (fi (fouter xW))), W', zeroA A, h'⟩) := by
      refine Definable1.equiv (fun xW => ?_) (pa_definable1_ex hPA
        (R := fun xW p =>
          IsStackExt A (fk (fouter xW)) (cFstA A p) (fW xW) ∧
          TailRunsTo A (fword (fouter xW))
            ⟨zeroA A, fW xW, zeroA A, zeroA A⟩
            ⟨swA A hPA (betaA A a b (fi (fouter xW))), cFstA A p, zeroA A, cSndA A p⟩)
        (hext.and htrun'))
      simp only [cFstA, cSndA]
      constructor
      · rintro ⟨W', h', h⟩
        exact ⟨cPairA A W' h', by simpa only [pa_cUnpair_cPair hPA] using h⟩
      · rintro ⟨p, h⟩
        exact ⟨cFstA A p, cSndA A p, h⟩
    have hall_W : Definable1 A (fun x => ∀ W : A, ∃ W' h' : A,
        IsStackExt A (fk x) W' W ∧
        TailRunsTo A (fword x) ⟨zeroA A, W, zeroA A, zeroA A⟩
          ⟨swA A hPA (betaA A a b (fi x)), W', zeroA A, h'⟩) :=
      pa_definable1_all hPA (P := fun x W => ∃ W' h' : A,
        IsStackExt A (fk x) W' W ∧
        TailRunsTo A (fword x) ⟨zeroA A, W, zeroA A, zeroA A⟩
          ⟨swA A hPA (betaA A a b (fi x)), W', zeroA A, h'⟩) hex_W'h'
    have hex_wk := pa_definable1_ex hPA
      (R := fun i wk => ∀ W : A, ∃ W' h' : A,
        IsStackExt A (cSndA A wk) W' W ∧
        TailRunsTo A (cFstA A wk) ⟨zeroA A, W, zeroA A, zeroA A⟩
          ⟨swA A hPA (betaA A a b i), W', zeroA A, h'⟩) hall_W
    have hex_wk' : Definable1 A (fun i => ∃ word k : A, ∀ W : A, ∃ W' h' : A,
        IsStackExt A k W' W ∧
        TailRunsTo A word ⟨zeroA A, W, zeroA A, zeroA A⟩
          ⟨swA A hPA (betaA A a b i), W', zeroA A, h'⟩) := by
      refine Definable1.equiv (fun i => ?_) hex_wk
      constructor
      · rintro ⟨word, k, h⟩
        exact ⟨cPairA A word k, by
          simpa only [fi, fword, fk, fwk, cFstA, cSndA, pa_cUnpair_cPair hPA] using h⟩
      · rintro ⟨wk, h⟩
        exact ⟨cFstA A wk, cSndA A wk, h⟩
    exact (Definable1.le_funs DefinableFun1.id (DefinableFun1.const len)).imp hex_wk'
  refine pa_strong_induction hPA hP ?_
  intro i ih hi_le
  rcases hstep i hi_le with h0 | ⟨a₀, d₀, h₀, _, _, _, hax⟩ | ⟨d₀, h₀, _, _, hax⟩ |
      ⟨a₀, d₀, h₀, _, _, _, hax⟩ |
      ⟨a₀, d₀, h₀, u₀, _, _, _, _, hax⟩ | ⟨a₀, d₀, h₀, _, _, _, hne1, hne2, hax⟩ |
      ⟨j₁, j₂, hj1, hj2, hmp⟩ | ⟨j, d₀, hj, _, hq⟩
  · -- Case 0: `betaA a b i = 0`
    rw [h0, pa_swA_zero hPA]
    exact hasSwWord_zero hPA
  · -- Case 1: `cAxA16A a₀ d₀ h₀` (`ax` + 2 shifts)
    set sa := swA A hPA a₀; set sd := swA A hPA d₀; set sh := swA A hPA h₀
    rcases pa_cWordAx_runs hPA sa sd sh (zeroA A) (pa_zero_le hPA sd) with ⟨wax, hwax⟩
    rcases pa_tail_append hPA (zeroA A) wax (cWordShiftRepA A 2 (zeroA A)) with ⟨word, hspec⟩
    refine ⟨word, ofNatA A 4, fun W => ?_⟩
    set w0 := pairC A (zeroA A) W
    set w1 := pairC A (cQSwA A (zeroA A) (zeroA A)) w0
    set w2 := pairC A (cAxA7SwA A sa sd sh (zeroA A)) w1
    set w3 := pairC A (cAxA2SwA A sd sh) w2
    set w4 := pairC A (cAxA5'SwA A sa sd sh) w3
    set w5 := pairC A (cAxA16SwA A sa sd sh) w4
    refine ⟨w3, cAxA5'SwA A sa sd sh, ?_, ?_⟩
    · have he0 : IsStackExt A (ofNatA A 0) W W := pa_isStackExt_zero hPA W
      have he1 := pa_isStackExt_cons hPA (zeroA A) he0
      have he2 := pa_isStackExt_cons hPA (cQSwA A (zeroA A) (zeroA A)) he1
      have he3 := pa_isStackExt_cons hPA (cAxA7SwA A sa sd sh (zeroA A)) he2
      exact pa_isStackExt_cons hPA (cAxA2SwA A sd sh) he3
    · rw [hax, pa_swA_cAxA16A hPA]
      have hw' := hwax W
      dsimp only at hw'
      have hsh : TailRunsTo A (cWordShiftRepA A 2 (zeroA A))
          ⟨if sa ≠ sd ∧ sa ≠ sh then cAxGSwA A sa sd sh else zeroA A, w5, zeroA A, zeroA A⟩
          ⟨cAxA16SwA A sa sd sh, w3, zeroA A, cAxA5'SwA A sa sd sh⟩ :=
        pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_zero hPA _))
      exact pa_tailRunsTo_of_tailAppend hspec hw' hsh
  · -- Case 2: `cAxA2A d₀ h₀` (`ax` + 4 shifts)
    set sd := swA A hPA d₀; set sh := swA A hPA h₀
    rcases pa_cWordAx_runs hPA (zeroA A) sd sh (zeroA A) (pa_zero_le hPA sd) with ⟨wax, hwax⟩
    rcases pa_tail_append hPA (zeroA A) wax (cWordShiftRepA A 4 (zeroA A)) with ⟨word, hspec⟩
    refine ⟨word, ofNatA A 2, fun W => ?_⟩
    set w0 := pairC A (zeroA A) W
    set w1 := pairC A (cQSwA A (zeroA A) (zeroA A)) w0
    set w2 := pairC A (cAxA7SwA A (zeroA A) sd sh (zeroA A)) w1
    set w3 := pairC A (cAxA2SwA A sd sh) w2
    set w4 := pairC A (cAxA5'SwA A (zeroA A) sd sh) w3
    set w5 := pairC A (cAxA16SwA A (zeroA A) sd sh) w4
    refine ⟨w1, cAxA7SwA A (zeroA A) sd sh (zeroA A), ?_, ?_⟩
    · exact pa_isStackExt_cons hPA _ (pa_isStackExt_cons hPA _ (pa_isStackExt_zero hPA W))
    · rw [hax, pa_swA_cAxA2A hPA]
      have hw' := hwax W
      dsimp only at hw'
      have hsh : TailRunsTo A (cWordShiftRepA A 4 (zeroA A))
          ⟨if zeroA A ≠ sd ∧ zeroA A ≠ sh then cAxGSwA A (zeroA A) sd sh else zeroA A, w5, zeroA A,
            zeroA A⟩
          ⟨cAxA2SwA A sd sh, w1, zeroA A, cAxA7SwA A (zeroA A) sd sh (zeroA A)⟩ :=
        pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
          (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_zero hPA _))))
      exact pa_tailRunsTo_of_tailAppend hspec hw' hsh
  · -- Case 3: `cAxA5'A a₀ d₀ h₀` (`ax` + 3 shifts)
    set sa := swA A hPA a₀; set sd := swA A hPA d₀; set sh := swA A hPA h₀
    rcases pa_cWordAx_runs hPA sa sd sh (zeroA A) (pa_zero_le hPA sd) with ⟨wax, hwax⟩
    rcases pa_tail_append hPA (zeroA A) wax (cWordShiftRepA A 3 (zeroA A)) with ⟨word, hspec⟩
    refine ⟨word, ofNatA A 3, fun W => ?_⟩
    set w0 := pairC A (zeroA A) W
    set w1 := pairC A (cQSwA A (zeroA A) (zeroA A)) w0
    set w2 := pairC A (cAxA7SwA A sa sd sh (zeroA A)) w1
    set w3 := pairC A (cAxA2SwA A sd sh) w2
    set w4 := pairC A (cAxA5'SwA A sa sd sh) w3
    set w5 := pairC A (cAxA16SwA A sa sd sh) w4
    refine ⟨w2, cAxA2SwA A sd sh, ?_, ?_⟩
    · exact pa_isStackExt_cons hPA _ (pa_isStackExt_cons hPA _
        (pa_isStackExt_cons hPA _ (pa_isStackExt_zero hPA W)))
    · rw [hax, pa_swA_cAxA5'A hPA]
      have hw' := hwax W
      dsimp only at hw'
      have hsh : TailRunsTo A (cWordShiftRepA A 3 (zeroA A))
          ⟨if sa ≠ sd ∧ sa ≠ sh then cAxGSwA A sa sd sh else zeroA A, w5, zeroA A, zeroA A⟩
          ⟨cAxA5'SwA A sa sd sh, w2, zeroA A, cAxA2SwA A sd sh⟩ :=
        pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
          (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_zero hPA _)))
      exact pa_tailRunsTo_of_tailAppend hspec hw' hsh
  · -- Case 4: `cAxA7A a₀ d₀ h₀ u₀` (unconstrained via `hasSwWord_axA7_any`!)
    rw [hax, pa_swA_cAxA7A hPA]
    exact hasSwWord_axA7_any hPA (swA A hPA a₀) (swA A hPA d₀) (swA A hPA h₀) (swA A hPA u₀)
  · -- Case 5: `cAxG'A a₀ d₀ h₀` (`ax` + 0 shifts, distinctness preserved by `pa_swA_inj`)
    set sa := swA A hPA a₀; set sd := swA A hPA d₀; set sh := swA A hPA h₀
    have hne1' : sa ≠ sd := fun heq => hne1 (pa_swA_inj hPA heq)
    have hne2' : sa ≠ sh := fun heq => hne2 (pa_swA_inj hPA heq)
    rcases pa_cWordAx_runs hPA sa sd sh (zeroA A) (pa_zero_le hPA sd) with ⟨wax, hwax⟩
    refine ⟨wax, ofNatA A 6, fun W => ?_⟩
    set w0 := pairC A (zeroA A) W
    set w1 := pairC A (cQSwA A (zeroA A) (zeroA A)) w0
    set w2 := pairC A (cAxA7SwA A sa sd sh (zeroA A)) w1
    set w3 := pairC A (cAxA2SwA A sd sh) w2
    set w4 := pairC A (cAxA5'SwA A sa sd sh) w3
    set w5 := pairC A (cAxA16SwA A sa sd sh) w4
    refine ⟨w5, zeroA A, ?_, ?_⟩
    · exact pa_isStackExt_cons hPA _ (pa_isStackExt_cons hPA _ (pa_isStackExt_cons hPA _
        (pa_isStackExt_cons hPA _ (pa_isStackExt_cons hPA _ (pa_isStackExt_cons hPA _
          (pa_isStackExt_zero hPA W))))))
    · rw [hax, pa_swA_cAxGA hPA]
      have hw' := hwax W
      dsimp only at hw'
      rw [ite_eq_left ⟨hne1', hne2'⟩] at hw'
      exact hw'
  · -- Case 7: `MP(j₁, j₂)`
    have hw1 : HasSwWord A (swA A hPA (betaA A a b j₁)) :=
      ih j₁ hj1 (pa_le_trans hPA ((pa_lt_iff_le_and_ne hPA).mp hj1).1 hi_le)
    have hw2 : HasSwWord A (swA A hPA (betaA A a b j₂)) :=
      ih j₂ hj2 (pa_le_trans hPA ((pa_lt_iff_le_and_ne hPA).mp hj2).1 hi_le)
    have hmp' :
      swA A hPA (betaA A a b j₁) =
      cISwA A (swA A hPA (betaA A a b j₂)) (swA A hPA (betaA A a b i)) := by
      rw [hmp, pa_swA_cIA hPA]
    rw [hmp'] at hw1
    exact hasSwWord_mp hPA hw1 hw2
  · -- Case 8: `Q(j, d₀)` (`swA (beta i) = cQSwA (swA d₀) (swA (beta j))`)
    rcases ih j hj (pa_le_trans hPA ((pa_lt_iff_le_and_ne hPA).mp hj).1 hi_le) with ⟨wj, kj, hwj⟩
    set sd := swA A hPA d₀
    set sj := swA A hPA (betaA A a b j)
    set a_gen : A := if sd = zeroA A then ofNatA A 1 else zeroA A
    have ha_ne_sd : a_gen ≠ addA A sd (zeroA A) := by
      rw [pa_add_zero hPA]
      by_cases hsd : sd = zeroA A
      · simp only [a_gen, hsd, ↓reduceIte]; exact pa_succ_ne_zero hPA _
      · simp only [a_gen, hsd, ↓reduceIte]; exact Ne.symm hsd
    set w_q : A := cConsCmdA A .shift (cConsCmdA A (.ax a_gen (zeroA A) (zeroA A))
      (cWordShiftRepA A 6 (zeroA A)))
    set w_pre : A := if sd = zeroA A then w_q else cConsCmdA A (.mp sd) w_q
    rcases pa_tail_append hPA (zeroA A) wj (cWordPA A) with ⟨w_jp, hsp_jp⟩
    rcases pa_tail_append hPA (zeroA A) w_jp w_pre with ⟨word, hsp_all⟩
    refine ⟨word, kj, fun W => ?_⟩
    rcases hwj W with ⟨W₁, h₁, hext1, hrun1⟩
    refine ⟨W₁, zeroA A, hext1, ?_⟩
    have hrunP := pa_cWordPA_runs hPA sj W₁ (zeroA A) h₁
    have hrun_q : TailRunsTo A w_q ⟨zeroA A, pairC A sj W₁, sd, zeroA A⟩
        ⟨cQSwA A sd sj, W₁, zeroA A, zeroA A⟩ := by
      refine pa_tailRunsTo_shift_step hPA ?_
      let t_q := if a_gen ≠ addA A sd (zeroA A) ∧ a_gen ≠ addA A sj (zeroA A)
        then cAxGSwA A a_gen (addA A sd (zeroA A)) (addA A sj (zeroA A)) else zeroA A
      refine pa_tailRunsTo_step_some hPA (cmd := .ax a_gen (zeroA A) (zeroA A))
        (fun a' x' _ hc => by injection hc with ha hx _; subst ha; subst hx; exact ha_ne_sd)
        (m₁ := ⟨t_q, pairC A (cAxA16SwA A a_gen (addA A sd (zeroA A)) (addA A sj (zeroA A)))
          (pairC A (cAxA5'SwA A a_gen (addA A sd (zeroA A)) (addA A sj (zeroA A)))
          (pairC A (cAxA2SwA A (addA A sd (zeroA A)) (addA A sj (zeroA A)))
          (pairC A (cAxA7SwA A a_gen (addA A sd (zeroA A)) (addA A sj (zeroA A)) sd)
          (pairC A (cQSwA A sd sj) (pairC A (zeroA A) W₁))))), zeroA A, zeroA A⟩)
        (by simp [cStepCmdA, t_q]) ?_
      exact pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
        (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA (pa_tailRunsTo_shift_step hPA
          (pa_tailRunsTo_zero hPA _))))))
    have hrun_pre : TailRunsTo A w_pre ⟨zeroA A, pairC A sj W₁, zeroA A, zeroA A⟩
        ⟨swA A hPA (betaA A a b i), W₁, zeroA A, zeroA A⟩ := by
      rw [hq, pa_swA_cQA hPA]
      by_cases hd0 : sd = zeroA A
      · have hq' := hrun_q
        rw [hd0] at hq'
        rw [show w_pre = w_q from ite_eq_left hd0]
        change TailRunsTo A w_q ⟨zeroA A, pairC A sj W₁, zeroA A, zeroA A⟩
          ⟨cQSwA A sd sj, W₁, zeroA A, zeroA A⟩
        rw [hd0]
        exact hq'
      · have hc0ne : zeroA A ≠ cISwA A (zeroA A) (addA A (zeroA A) sd) := by
          rw [pa_zero_add hPA]
          intro heq
          unfold cISwA at heq
          rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, pa_add_succ hPA] at heq
          exact pa_succ_ne_zero hPA _ heq.symm
        simp only [w_pre, ite_eq_right hd0]
        refine pa_tailRunsTo_mp_ne hPA hc0ne ?_
        rw [pa_zero_add hPA]
        exact hrun_q
    exact pa_tailRunsTo_of_tailAppend hsp_all
      (pa_tailRunsTo_of_tailAppend hsp_jp hrun1 hrunP) hrun_pre

omit hPA in
theorem pa_tailExecNone_of_tailAppend {d₀ t₁ t₂ t₃ t w h : A} {m₁ : CMemA A}
    (hs : TailAppendSpec A d₀ t₁ t₂ t₃)
    (h1 : TailRunsTo A t₁ ⟨t, w, d₀, h⟩ m₁) (h2 : TailExecNone A t₂ m₁) :
    TailExecNone A t₃ ⟨t, w, d₀, h⟩ := by
  rcases h1 with h1s | h1n
  · exact hs.2.1 t w h m₁ h1s h2
  · exact hs.2.2 t w h h1n

theorem pa_tailExecNone_shift_step {t x w d h : A} {tail : A}
    (ht : TailExecNone A tail ⟨h, w, d, x⟩) :
    TailExecNone A (cConsCmdA A .shift tail) ⟨t, pairC A x w, d, h⟩ := by
  by_cases hth : addA A t h = ofNatA A 1
  · refine pa_tailExecNone_cons_none hPA ?_
    unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]
    simp [cStepCmdA, hth]
  · have hc : cStepPlA A (cWrapCmdA A .shift tail) ⟨t, pairC A x w, d, h⟩ =
        some (tail, ⟨h, w, d, x⟩) := by
      unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]
      simp [cStepCmdA, hth, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    exact pa_tailExecNone_cons_some hPA hc ht

theorem pa_tailExecNone_mp_ne {t w d h x : A} {tail : A}
    (hne : h ≠ cISwA A t (addA A d x))
    (ht : TailExecNone A tail ⟨zeroA A, w, addA A d x, zeroA A⟩) :
    TailExecNone A (cConsCmdA A (.mp x) tail) ⟨t, w, d, h⟩ := by
  have hc : cStepPlA A (cWrapCmdA A (.mp x) tail) ⟨t, w, d, h⟩ =
      some (tail, ⟨zeroA A, w, addA A d x, zeroA A⟩) := by
    unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]
    simp [cStepCmdA, hne]
  exact pa_tailExecNone_cons_some hPA hc ht

open Classical in
/-- **Main Bridge (`CInconsistentA A → ArithCEnumHalts A`)** inside any model `A ⊨ PA`. -/
theorem cEnumHaltsA_of_cInconsistentA (hinc : CInconsistentA A) : ArithCEnumHalts A := by
  rcases hinc with ⟨n, hcert⟩
  set len := cFstA A n
  set a := cFstA A (cSndA A n)
  set b := cSndA A (cSndA A n)
  rcases hcert with ⟨hstep, hfinal⟩
  rcases pa_exists_cCompileProofA hPA hstep len (pa_le_refl hPA len) with ⟨wproof, _, hrun_proof⟩
  set w_halt_end : A := cWordShiftRepA A 2 (zeroA A)
  rcases pa_tail_append hPA (zeroA A) (cWordPA A) w_halt_end with ⟨w_end, hsp_end⟩
  rcases pa_tail_append hPA (zeroA A) wproof w_end with ⟨w_main, hsp_main⟩
  set N : A := cWordResetA A w_main
  have hN_ge : leA A (ofNatA A 2) N := by
    -- `cWordResetA w_main = pairC 2 (pairC 0 (pairC 0 (cWordShiftRepA 5 ...)))`
    -- Since `cWordShiftRepA 5 ... = succA ... ≥ 1`, `pairC 0 (≥1) ≥ 1`, `pairC 0 (≥1) ≥ 1`,
    -- `pairC 2 (≥1) = tri(2 + k) + k ≥ tri 3 + 1 = 7 ≥ 2`!
    have hs5 : leA A (ofNatA A 1) (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main)) := by
      change leA A (succA A (zeroA A)) (succA A _)
      rcases pa_zero_le hPA (cWrapCmdA A .shift (cWordShiftRepA A 4 (cConsCmdA A (.mp
        (zeroA A)) w_main))) with ⟨d, hd⟩
      exact ⟨d, by rw [pa_succ_add hPA, hd]⟩
    have hp1 : leA A (ofNatA A 1) (pairC A (ofNatA A 1) (cWordShiftRepA A 5 (cConsCmdA A (.mp
      (zeroA A)) w_main))) :=
      pa_le_trans hPA hs5 (pa_right_le_pairC hPA _ _)
    have hp2 :
      leA A (ofNatA A 1) (pairC A (zeroA A) (pairC A (ofNatA A 1) (cWordShiftRepA A 5 (cConsCmdA A
      (.mp (zeroA A)) w_main)))) :=
      pa_le_trans hPA hp1 (pa_right_le_pairC hPA _ _)
    set r :=
      pairC A (zeroA A) (pairC A (ofNatA A 1) (cWordShiftRepA A 5 (cConsCmdA A (.mp
      (zeroA A)) w_main)))
    have hsum : leA A (ofNatA A 3) (addA A r (ofNatA A 2)) := by
      rcases hp2 with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      have h3 : ofNatA A 3 = addA A (ofNatA A 1) (ofNatA A 2) := (pa_ofNat_add hPA 1 2).symm
      rw [h3, pa_add_assoc hPA, pa_add_comm hPA (ofNatA A 2) d, ← pa_add_assoc hPA, hd]
    have htri3 : triA A (ofNatA A 3) = ofNatA A 6 := by
      rw [show ofNatA A 3 = succA A (ofNatA A 2) from rfl, pa_tri_succ hPA,
          show ofNatA A 2 = succA A (ofNatA A 1) from rfl, pa_tri_succ hPA,
          show ofNatA A 1 = succA A (zeroA A) from rfl, pa_tri_succ hPA, pa_tri_zero hPA,
          pa_zero_add hPA]
      have h12 : addA A (ofNatA A 1) (ofNatA A 2) = ofNatA A 3 := pa_ofNat_add hPA 1 2
      have h33 : addA A (ofNatA A 3) (ofNatA A 3) = ofNatA A 6 := pa_ofNat_add hPA 3 3
      rw [show succA A (zeroA A) = ofNatA A 1 from rfl,
          show succA A (ofNatA A 1) = ofNatA A 2 from rfl,
          show succA A (ofNatA A 2) = ofNatA A 3 from rfl, h12, h33]
    have htri_mono : ∀ x y : A, leA A x y → leA A (triA A x) (triA A y) := by
      intro x y ⟨d, hd⟩
      subst hd
      have hP_m : Definable1 A (fun m => leA A (triA A x) (triA A (addA A x m))) :=
        Definable1.le_funs (DefinableFun1.const (triA A x))
          ((pa_definableFun1_tri hPA).comp (DefinableFun1.app2 DefinableFun2.add
            (DefinableFun1.const x) DefinableFun1.id))
      refine pa_induction hPA hP_m (by rw [pa_add_zero hPA]; exact pa_le_refl hPA _)
        (fun m hm => ?_) d
      rw [pa_add_succ hPA, pa_tri_succ hPA]
      exact pa_le_trans hPA hm (pa_le_add_self_right _ _)
    have h6 : leA A (ofNatA A 6) (triA A (addA A r (ofNatA A 2))) := by
      rw [← htri3]; exact htri_mono _ _ hsum
    have hN_eq : N = addA A (triA A (addA A r (ofNatA A 2))) r := by
      change pairC A (addA A (zeroA A) (ofNatA A 2)) r = _
      rw [pa_zero_add hPA]; rfl
    have h7 : leA A (ofNatA A 7) N := by
      rw [hN_eq]
      rcases h6 with ⟨d1, hd1⟩
      rcases hp2 with ⟨d2, hd2⟩
      refine ⟨addA A d1 d2, ?_⟩
      have h61 : ofNatA A 7 = addA A (ofNatA A 6) (ofNatA A 1) := (pa_ofNat_add hPA 6 1).symm
      rw [h61, ← hd1, ← hd2]
      calc addA A (addA A (ofNatA A 6) (ofNatA A 1)) (addA A d1 d2)
          = addA A (addA A (addA A (ofNatA A 6) (ofNatA A 1)) d1) d2 :=
            (pa_add_assoc hPA _ _ _).symm
        _ = addA A (addA A (ofNatA A 6) (addA A (ofNatA A 1) d1)) d2 :=
            congrArg (fun z => addA A z d2) (pa_add_assoc hPA _ _ _)
        _ = addA A (addA A (ofNatA A 6) (addA A d1 (ofNatA A 1))) d2 :=
            congrArg (fun z => addA A (addA A (ofNatA A 6) z) d2) (pa_add_comm hPA (ofNatA A 1) d1)
        _ = addA A (addA A (addA A (ofNatA A 6) d1) (ofNatA A 1)) d2 :=
            congrArg (fun z => addA A z d2) (pa_add_assoc hPA _ _ _).symm
        _ = addA A (addA A (ofNatA A 6) d1) (addA A (ofNatA A 1) d2) := pa_add_assoc hPA _ _ _
    exact pa_le_trans hPA ⟨ofNatA A 5, pa_ofNat_add hPA 2 5⟩ h7
  rcases pa_cEnumRunA_reaches_or_halts hPA N hN_ge with hhalt | ⟨k₁, a₁, b₁, m₀, hr1⟩
  · exact hhalt
  · set t_ax : A := if zeroA A ≠ addA A m₀.d (ofNatA A 1) ∧ zeroA A ≠ addA A m₀.h (zeroA A)
      then cAxGSwA A (zeroA A) (addA A m₀.d (ofNatA A 1)) (addA A m₀.h (zeroA A)) else zeroA A
    set m_ax : CMemA A :=
      ⟨t_ax, pairC A (cAxA16SwA A (zeroA A) (addA A m₀.d (ofNatA A 1)) (addA A m₀.h (zeroA A)))
        (pairC A (cAxA5'SwA A (zeroA A) (addA A m₀.d (ofNatA A 1)) (addA A m₀.h (zeroA A)))
        (pairC A (cAxA2SwA A (addA A m₀.d (ofNatA A 1)) (addA A m₀.h (zeroA A)))
        (pairC A (cAxA7SwA A (zeroA A) (addA A m₀.d (ofNatA A 1)) (addA A m₀.h (zeroA A)) m₀.d)
        (pairC A (cQSwA A m₀.d m₀.h) (pairC A m₀.t m₀.w))))), zeroA A, zeroA A⟩
    have h_step0 : cEnumStepA A ⟨N, zeroA A, m₀⟩ =
        some ⟨succA A N, cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main), m_ax⟩ := by
      have hpl0 : cStepPlA A N m₀ =
          some (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main), m_ax) := by
        unfold cStepPlA; dsimp only
        change (match (cDecodeStepA A (cWordAxA A (zeroA A) (ofNatA A 1) (zeroA A)
            (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main)))).1 with
          | .ax a x y =>
            match cStepCmdA A (.ax a x y) m₀ with
            | none => none
            | some mem' =>
              if a = addA A m₀.d x then
                some (sndC A (cDecodeStepA A (cWordAxA A (zeroA A) (ofNatA A 1) (zeroA A)
                  (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main)))).2,
                  (⟨zeroA A, mem'.w,
                    fstC A (cDecodeStepA A (cWordAxA A (zeroA A) (ofNatA A 1) (zeroA A)
                  (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main)))).2,
                    zeroA A⟩ : CMemA A))
              else
                some ((cDecodeStepA A (cWordAxA A (zeroA A) (ofNatA A 1) (zeroA A)
                  (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main)))).2, mem')
          | cmd =>
            match cStepCmdA A cmd m₀ with
            | none => none
            | some mem' => some ((cDecodeStepA A (cWordAxA A (zeroA A) (ofNatA A 1) (zeroA A)
                (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main)))).2, mem')) = _
        rw [pa_cDecodeStepA_wordAx hPA]
        dsimp only
        simp [cStepCmdA, ite_eq_right (pa_zero_ne_add_one hPA m₀.d), m_ax, t_ax]
      unfold cEnumStepA; dsimp only
      rw [ite_eq_left rfl, ite_eq_left rfl, hpl0]
    rcases hrun_proof (pairC A m₀.t m₀.w) with ⟨W', h', _, hrun_pr⟩
    rw [hfinal, pa_swA_one hPA] at hrun_pr
    have hrun_halt : TailExecNone A w_halt_end ⟨zeroA A, pairC A (ofNatA A 1) W', zeroA A,
      zeroA A⟩ := by
      refine pa_tailExecNone_shift_step hPA ?_
      refine pa_tailExecNone_cons_none hPA ?_
      unfold cStepPlA; dsimp only; rw [pa_cDecodeStepA_wrapCmd hPA]
      have h1 : addA A (zeroA A) (ofNatA A 1) = ofNatA A 1 := pa_zero_add hPA (ofNatA A 1)
      simp [cStepCmdA, h1]
    have hrun_end : TailExecNone A w_end ⟨ofNatA A 1, W', zeroA A, h'⟩ :=
      pa_tailExecNone_of_tailAppend hsp_end (pa_cWordPA_runs hPA _ _ _ _) hrun_halt
    have hrun_main : TailExecNone A w_main ⟨zeroA A, pairC A m₀.t m₀.w, zeroA A, zeroA A⟩ :=
      pa_tailExecNone_of_tailAppend hsp_main hrun_pr hrun_end
    have h_reset : TailExecNone A (cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main)) m_ax :=
      by
      refine pa_tailExecNone_shift_step hPA (pa_tailExecNone_shift_step hPA
        (pa_tailExecNone_shift_step hPA (pa_tailExecNone_shift_step hPA
        (pa_tailExecNone_shift_step hPA ?_))))
      refine pa_tailExecNone_mp_ne hPA (pa_cQSw_ne_cISw hPA _ _ _ _) ?_
      rw [pa_add_zero hPA]
      exact hrun_main
    rcases h_reset with ⟨k₂, a₂, b₂, wf, mk, htr, hn⟩
    rcases pa_cEnumReaches_of_tailReaches hPA htr (succA A N) with ⟨a₂', b₂', hr2⟩
    have hr2' : ArithCEnumReaches A k₂ a₂' b₂'
        ⟨succA A N, cWordShiftRepA A 5 (cConsCmdA A (.mp (zeroA A)) w_main), m_ax⟩
        ⟨succA A N, succA A wf, decodeCMemA A mk⟩ := by
      simpa only [pa_decodeCMemA_encode hPA] using hr2
    rcases arithCEnumStep_single_step hPA h_step0 with ⟨a_s, b_s, hr_s⟩
    rcases arithCEnumReaches_trans hPA hr1 hr_s with ⟨a12, b12, hr12⟩
    rcases arithCEnumReaches_trans hPA hr12 hr2' with ⟨aa, bb, hr_all⟩
    refine ⟨addA A (addA A k₁ (ofNatA A 1)) k₂, aa, bb, ⟨succA A N, succA A wf, decodeCMemA A mk⟩,
      hr_all, ?_⟩
    unfold cEnumStepA
    dsimp only
    rw [ite_eq_right (pa_succ_ne_zero hPA wf), ite_eq_right (pa_succ_ne_zero hPA wf),
      pa_sub_succ_one hPA wf]
    simp [hn]

end EnumStepPA

end EnumeratorArith

end ZfcIndependentTm.Sigma1
