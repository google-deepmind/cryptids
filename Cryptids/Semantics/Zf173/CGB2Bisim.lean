/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2SKit


/-!
# Aczel bisimulation: syntactic infrastructure (`Cryptids.Semantics.Zf173.CGB2Bisim`)

Axiom-set-generic (`ND Ax`) intro / elim / Leibniz-congruence / `hasFree` / alpha-renaming lemmas
for
`foPairIn`, `foIsBisimV`, `foIsBisim`, `foBisim`, `foMemQ`. Constructive (no `Classical.choice` or
`sorry`).
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-! ## 0. Freshness & renaming helpers -/

theorem hfNil {v : Nat} : ∀ χ ∈ ([] : List FOFormula), χ.hasFree v = false :=
  fun _ h => by cases h

theorem hfCons {Γ : List FOFormula} {φ : FOFormula} {v : Nat} (h1 : φ.hasFree v = false)
    (h2 : ∀ χ ∈ Γ, χ.hasFree v = false) : ∀ χ ∈ φ :: Γ, χ.hasFree v = false := fun χ hχ => by
  cases hχ with
  | head => exact h1
  | tail _ ht => exact h2 χ ht

theorem hfΓ {Γ : List FOFormula} {v : Nat} (hv : FOFormula.freshVarList Γ ≤ v) :
    ∀ χ ∈ Γ, χ.hasFree v = false := fun χ hχ =>
  FOFormula.hasFree_eq_false_of_usesVar (FOFormula.usesVar_mem_of_ge_freshVarList hv χ hχ)

namespace ND

variable {Ax : FOFormula → Prop}

theorem allRename {Γ : List FOFormula} {u u' : Nat} {φ φ' : FOFormula}
    (heq : ND Ax [] (.imp (.eq u u') (.iff φ φ')))
    (hΓ : ∀ χ ∈ Γ, χ.hasFree u' = false) (hφ' : φ'.hasFree u = false)
    (h : ND Ax Γ (.all u φ)) : ND Ax Γ (.all u' φ') :=
  allI_free hΓ (allE_via_eq heq hφ' h)

theorem exRename {Γ : List FOFormula} {v v' : Nat} {φ φ' : FOFormula}
    (heq : ND Ax [] (.imp (.eq v' v) (.iff φ' φ)))
    (hΓ : ∀ χ ∈ Γ, χ.hasFree v = false) (hfr : (FOFormula.ex v' φ').hasFree v = false)
    (hφ : φ.hasFree v' = false)
    (h : ND Ax Γ (.ex v φ)) : ND Ax Γ (.ex v' φ') :=
  exE_free hΓ hfr h (exI_via_eq heq hφ hyp0)

theorem hyp5 {Γ : List FOFormula} {a b c d e φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: φ :: Γ) φ :=
  weaken1 hyp4

theorem hyp6 {Γ : List FOFormula} {a b c d e f φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: φ :: Γ) φ :=
  weaken1 hyp5

theorem hyp7 {Γ : List FOFormula} {a b c d e f g φ : FOFormula} :
    ND Ax (a :: b :: c :: d :: e :: f :: g :: φ :: Γ) φ :=
  weaken1 hyp6

/-- Weaken under the head hypothesis. -/
theorem weakenUnder {Γ : List FOFormula} {ψ χ φ : FOFormula} (d : ND Ax (ψ :: Γ) φ) :
    ND Ax (ψ :: χ :: Γ) φ :=
  .weaken (fun _ h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail _ (List.Mem.tail _ ht)) d

end ND

section BisimBase

variable {Ax : FOFormula → Prop}

/-! ## 1. `foPairIn` -/

@[simp] theorem hasFree_foPairIn (w r a b : Nat) :
    (foPairIn r a b).hasFree w = (natEq w r || (natEq w a || natEq w b)) := by
  simp only [foPairIn, FOFormula.hasFree, hasFree_foKPairM, hasFree_foMemS]
  if hw : w = max r (max a b) + 1 then
    subst hw
    simp [natEq_false_of_ne (show max r (max a b) + 1 ≠ r by omega),
      natEq_false_of_ne (show max r (max a b) + 1 ≠ a by omega),
      natEq_false_of_ne (show max r (max a b) + 1 ≠ b by omega)]
  else
    simp [natEq_false_of_ne hw] <;> cases natEq w r <;> cases natEq w a <;> cases natEq w b <;> simp

theorem foPairIn_intro {Γ : List FOFormula} {r a b q : Nat}
    (hk : ND Ax Γ (foKPairM q a b)) (hm : ND Ax Γ (foMemS q r)) : ND Ax Γ (foPairIn r a b) := by
  let q' := max r (max a b) + 1
  show ND Ax Γ (.ex q' (.and (foKPairM q' a b) (foMemS q' r)))
  exact ND.exI_any (x := q') (y := q)
    (.impI (ND.andCongr (foKPairM_congr ND.hyp0 (.eqRefl a) (.eqRefl b))
      (foMemS_congr ND.hyp0 (.eqRefl r))))
    (fun h => by subst h; rfl)
    (fun hne => by simp [FOFormula.hasFree, natEq_false_of_ne hne,
      natEq_false_of_ne (show q' ≠ r by omega), natEq_false_of_ne (show q' ≠ a by omega),
      natEq_false_of_ne (show q' ≠ b by omega)])
    (ND.andI hk hm)

theorem foPairIn_elim {Γ : List FOFormula} {r a b q : Nat} {θ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree q = false) (hθ : θ.hasFree q = false)
    (hqr : q ≠ r) (hqa : q ≠ a) (hqb : q ≠ b)
    (hp : ND Ax Γ (foPairIn r a b))
    (hbody : ND Ax ((.and (foKPairM q a b) (foMemS q r)) :: Γ) θ) : ND Ax Γ θ := by
  let q' := max r (max a b) + 1
  have h1 : ND Ax [foPairIn r a b] (.ex q (.and (foKPairM q a b) (foMemS q r))) := by
    if hqq : q' = q then
      subst hqq; exact ND.hyp0
    else
      have h0 : ND Ax [foPairIn r a b] (.ex q' (.and (foKPairM q' a b) (foMemS q' r))) := ND.hyp0
      refine ND.exE_free (hfCons (by simp [natEq_false_of_ne (show q' ≠ r by omega),
          natEq_false_of_ne (show q' ≠ a by omega),
            natEq_false_of_ne (show q' ≠ b by omega)]) hfNil)
        (by
          simp [FOFormula.hasFree, natEq_false_of_ne hqq, natEq_false_of_ne (show q' ≠ r by omega),
          natEq_false_of_ne (show q' ≠ a by omega), natEq_false_of_ne (show q' ≠ b by omega)]) h0 ?_
      exact ND.exI_via_eq (x := q) (y := q')
        (.impI (ND.andCongr (foKPairM_congr ND.hyp0 (.eqRefl a) (.eqRefl b))
          (foMemS_congr ND.hyp0 (.eqRefl r))))
        (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hqq), natEq_false_of_ne hqr,
          natEq_false_of_ne hqa, natEq_false_of_ne hqb])
        ND.hyp0
  exact ND.exE_free hΓ hθ (.impE (ND.weakenNil (.impI h1)) hp) hbody

theorem foPairIn_congr {Γ : List FOFormula} {r₁ r₂ a₁ a₂ b₁ b₂ : Nat}
    (hr : ND Ax Γ (.eq r₁ r₂)) (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (foPairIn r₁ a₁ b₁) (foPairIn r₂ a₂ b₂)) := by
  let q := max (max (max r₁ r₂) (max a₁ a₂)) (max (max b₁ b₂) (FOFormula.freshVarList Γ)) + 1
  have hqΓ : ∀ χ ∈ Γ, χ.hasFree q = false := hfΓ (by omega)
  refine ND.iffI (.impI ?_) (.impI ?_)
  · refine foPairIn_elim (q := q) (hfCons (by simp [natEq_false_of_ne (show q ≠ r₁ by omega),
        natEq_false_of_ne (show q ≠ a₁ by omega), natEq_false_of_ne (show q ≠ b₁ by omega)]) hqΓ)
      (by simp [natEq_false_of_ne (show q ≠ r₂ by omega),
        natEq_false_of_ne (show q ≠ a₂ by omega), natEq_false_of_ne (show q ≠ b₂ by omega)])
      (by omega) (by omega) (by omega) ND.hyp0 ?_
    exact foPairIn_intro (q := q)
      (.impE (ND.iffEL (foKPairM_congr (.eqRefl q) (ND.weaken1 (ND.weaken1 ha))
        (ND.weaken1 (ND.weaken1 hb)))) (ND.andEL ND.hyp0))
      (.impE (ND.iffEL (foMemS_congr (.eqRefl q) (ND.weaken1 (ND.weaken1 hr)))) (ND.andER ND.hyp0))
  · refine foPairIn_elim (q := q) (hfCons (by simp [natEq_false_of_ne (show q ≠ r₂ by omega),
        natEq_false_of_ne (show q ≠ a₂ by omega), natEq_false_of_ne (show q ≠ b₂ by omega)]) hqΓ)
      (by simp [natEq_false_of_ne (show q ≠ r₁ by omega),
        natEq_false_of_ne (show q ≠ a₁ by omega), natEq_false_of_ne (show q ≠ b₁ by omega)])
      (by omega) (by omega) (by omega) ND.hyp0 ?_
    exact foPairIn_intro (q := q)
      (.impE (ND.iffER (foKPairM_congr (.eqRefl q) (ND.weaken1 (ND.weaken1 ha))
        (ND.weaken1 (ND.weaken1 hb)))) (ND.andEL ND.hyp0))
      (.impE (ND.iffER (foMemS_congr (.eqRefl q) (ND.weaken1 (ND.weaken1 hr)))) (ND.andER ND.hyp0))

/-! ## 2. Bisimulation clauses `fwdF` / `bwdF` and `foIsBisimV` -/

/-- Forth clause: `∀ u ∈_S a, ∃ v ∈_S b, (u, v) ∈ r`. -/
def fwdF (r a b u v : Nat) : FOFormula :=
  .all u (.imp (foMemS u a) (.ex v (.and (foMemS v b) (foPairIn r u v))))

/-- Back clause: `∀ v ∈_S b, ∃ u ∈_S a, (u, v) ∈ r`. -/
def bwdF (r a b u v : Nat) : FOFormula :=
  .all v (.imp (foMemS v b) (.ex u (.and (foMemS u a) (foPairIn r u v))))

theorem foIsBisimV_eq (r a b u v : Nat) :
    foIsBisimV r a b u v =
      .all a (.all b (.imp (foPairIn r a b) (.and (fwdF r a b u v) (bwdF r a b u v)))) := rfl

theorem foIsBisim_eq (r : Nat) : foIsBisim r = foIsBisimV r (r + 1) (r + 2) (r + 3) (r + 4) := rfl

theorem fwdF_congr {Γ : List FOFormula} {r₁ r₂ a₁ a₂ b₁ b₂ u v : Nat}
    (hΓu : ∀ χ ∈ Γ, χ.hasFree u = false) (hΓv : ∀ χ ∈ Γ, χ.hasFree v = false)
    (hr : ND Ax Γ (.eq r₁ r₂)) (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (fwdF r₁ a₁ b₁ u v) (fwdF r₂ a₂ b₂ u v)) :=
  ND.allCongr_free hΓu (ND.impCongr (foMemS_congr (.eqRefl u) ha)
    (ND.exCongr_free hΓv (ND.andCongr (foMemS_congr (.eqRefl v) hb)
      (foPairIn_congr hr (.eqRefl u) (.eqRefl v)))))

theorem bwdF_congr {Γ : List FOFormula} {r₁ r₂ a₁ a₂ b₁ b₂ u v : Nat}
    (hΓu : ∀ χ ∈ Γ, χ.hasFree u = false) (hΓv : ∀ χ ∈ Γ, χ.hasFree v = false)
    (hr : ND Ax Γ (.eq r₁ r₂)) (ha : ND Ax Γ (.eq a₁ a₂)) (hb : ND Ax Γ (.eq b₁ b₂)) :
    ND Ax Γ (.iff (bwdF r₁ a₁ b₁ u v) (bwdF r₂ a₂ b₂ u v)) :=
  ND.allCongr_free hΓv (ND.impCongr (foMemS_congr (.eqRefl v) hb)
    (ND.exCongr_free hΓu (ND.andCongr (foMemS_congr (.eqRefl u) ha)
      (foPairIn_congr hr (.eqRefl u) (.eqRefl v)))))

theorem hasFree_fwdF_false {w r a b u v : Nat} (hwr : w ≠ r) (hwa : w ≠ a) (hwb : w ≠ b) :
    (fwdF r a b u v).hasFree w = false := by
  simp only [fwdF, FOFormula.hasFree, hasFree_foMemS, hasFree_foPairIn, natEq_false_of_ne hwr,
    natEq_false_of_ne hwa, natEq_false_of_ne hwb] <;>
    cases natEq w u <;> cases natEq w v <;> rfl

theorem hasFree_bwdF_false {w r a b u v : Nat} (hwr : w ≠ r) (hwa : w ≠ a) (hwb : w ≠ b) :
    (bwdF r a b u v).hasFree w = false := by
  simp only [bwdF, FOFormula.hasFree, hasFree_foMemS, hasFree_foPairIn, natEq_false_of_ne hwr,
    natEq_false_of_ne hwa, natEq_false_of_ne hwb] <;>
    cases natEq w u <;> cases natEq w v <;> rfl

/-- Alpha-renaming of the forth clause. -/
theorem fwdF_alpha (r a b u v u' v' : Nat) (huv : u ≠ v) (huv' : u' ≠ v')
    (h1 : u ≠ u') (_h2 : u ≠ v') (h3 : v ≠ u') (h4 : v ≠ v')
    (hur : u ≠ r) (hua : u ≠ a) (hub : u ≠ b) (hvr : v ≠ r) (hva : v ≠ a) (hvb : v ≠ b)
    (hur' : u' ≠ r) (hua' : u' ≠ a) (hub' : u' ≠ b) (hvr' : v' ≠ r) (_hva' : v' ≠ a) (hvb' : v' ≠
      b) :
    ND Ax [] (.imp (fwdF r a b u v) (fwdF r a b u' v')) := by
  refine .impI ?_
  show ND Ax [fwdF r a b u v] (.all u' (.imp (foMemS u' a) (.ex v' (.and (foMemS v' b)
    (foPairIn r u' v')))))
  refine ND.allI_free (hfCons (hasFree_fwdF_false hur' hua' hub') hfNil) (.impI ?_)
  have hall : ND Ax [foMemS u' a, fwdF r a b u v]
      (.all u (.imp (foMemS u a) (.ex v (.and (foMemS v b) (foPairIn r u v))))) := ND.hyp1
  have hi : ND Ax [foMemS u' a, fwdF r a b u v]
      (.imp (foMemS u' a) (.ex v (.and (foMemS v b) (foPairIn r u' v)))) :=
    ND.allE_via_eq (x := u) (y := u')
      (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl a))
        (ND.exCongr_free (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm huv),
            natEq_false_of_ne h3]) hfNil)
          (ND.andCongr (ND.iffRefl _) (foPairIn_congr (.eqRefl r) ND.hyp0 (.eqRefl v))))))
      (by
        simp [FOFormula.hasFree, natEq_false_of_ne h1, natEq_false_of_ne hua, natEq_false_of_ne huv,
        natEq_false_of_ne hub, natEq_false_of_ne hur])
      hall
  refine ND.exRename (v := v) (v' := v')
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl b)) (foPairIn_congr (.eqRefl r)
      (.eqRefl u') ND.hyp0)))
    (hfCons (by simp [natEq_false_of_ne h3, natEq_false_of_ne hva])
      (hfCons (hasFree_fwdF_false hvr hva hvb) hfNil))
    (by simp [FOFormula.hasFree, natEq_false_of_ne h4, natEq_false_of_ne hvb, natEq_false_of_ne hvr,
      natEq_false_of_ne h3])
    (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm h4), natEq_false_of_ne hvb',
      natEq_false_of_ne hvr', natEq_false_of_ne (Ne.symm huv')])
    (.impE hi ND.hyp0)

/-- Alpha-renaming of the back clause. -/
theorem bwdF_alpha (r a b u v u' v' : Nat) (huv : u ≠ v) (huv' : u' ≠ v')
    (h1 : u ≠ u') (h2 : u ≠ v') (_h3 : v ≠ u') (h4 : v ≠ v')
    (hur : u ≠ r) (hua : u ≠ a) (hub : u ≠ b) (hvr : v ≠ r) (hva : v ≠ a) (hvb : v ≠ b)
    (hur' : u' ≠ r) (hua' : u' ≠ a) (_hub' : u' ≠ b) (hvr' : v' ≠ r) (hva' : v' ≠ a) (hvb' : v' ≠
      b) :
    ND Ax [] (.imp (bwdF r a b u v) (bwdF r a b u' v')) := by
  refine .impI ?_
  show ND Ax [bwdF r a b u v] (.all v' (.imp (foMemS v' b) (.ex u' (.and (foMemS u' a)
    (foPairIn r u' v')))))
  refine ND.allI_free (hfCons (hasFree_bwdF_false hvr' hva' hvb') hfNil) (.impI ?_)
  have hall : ND Ax [foMemS v' b, bwdF r a b u v]
      (.all v (.imp (foMemS v b) (.ex u (.and (foMemS u a) (foPairIn r u v))))) := ND.hyp1
  have hi : ND Ax [foMemS v' b, bwdF r a b u v]
      (.imp (foMemS v' b) (.ex u (.and (foMemS u a) (foPairIn r u v')))) :=
    ND.allE_via_eq (x := v) (y := v')
      (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl b))
        (ND.exCongr_free (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne huv,
            natEq_false_of_ne h2]) hfNil)
          (ND.andCongr (ND.iffRefl _) (foPairIn_congr (.eqRefl r) (.eqRefl u) ND.hyp0)))))
      (by simp [FOFormula.hasFree, natEq_false_of_ne h4, natEq_false_of_ne hvb,
        natEq_false_of_ne (Ne.symm huv), natEq_false_of_ne hva, natEq_false_of_ne hvr])
      hall
  refine ND.exRename (v := u) (v' := u')
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl a)) (foPairIn_congr (.eqRefl r) ND.hyp0
      (.eqRefl v'))))
    (hfCons (by simp [natEq_false_of_ne h2, natEq_false_of_ne hub])
      (hfCons (hasFree_bwdF_false hur hua hub) hfNil))
    (by simp [FOFormula.hasFree, natEq_false_of_ne h1, natEq_false_of_ne hua, natEq_false_of_ne hur,
      natEq_false_of_ne h2])
    (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm h1), natEq_false_of_ne hua',
      natEq_false_of_ne hur', natEq_false_of_ne huv'])
    (.impE hi ND.hyp0)

/-- Instantiate `foIsBisimV r a b u v` at a pair `(x, y)`. -/
theorem isBisimV_at {Γ : List FOFormula} {r a b u v x y : Nat}
    (hab : a ≠ b) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (_huv : u ≠ v)
    (har : a ≠ r) (hbr : b ≠ r) (_hur : u ≠ r) (_hvr : v ≠ r)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyb : y ≠ b) (hyu : y ≠ u) (hyv : y ≠ v)
    (hB : ND Ax Γ (foIsBisimV r a b u v)) (hp : ND Ax Γ (foPairIn r x y)) :
    ND Ax Γ (.and (fwdF r x y u v) (bwdF r x y u v)) := by
  have h0 :
    ND Ax Γ (.all a (.all b (.imp (foPairIn r a b) (.and (fwdF r a b u v) (bwdF r a b u v))))) := hB
  have h1 : ND Ax Γ (.all b (.imp (foPairIn r x b) (.and (fwdF r x b u v) (bwdF r x b u v)))) :=
    ND.allE_via_eq (x := a) (y := x)
      (.impI (ND.allCongr_free (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hab),
          natEq_false_of_ne (Ne.symm hxb)]) hfNil)
        (ND.impCongr (foPairIn_congr (.eqRefl r) ND.hyp0 (.eqRefl b))
          (ND.andCongr
            (fwdF_congr (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hau),
                natEq_false_of_ne (Ne.symm hxu)]) hfNil)
              (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hav),
                natEq_false_of_ne (Ne.symm hxv)]) hfNil) (.eqRefl r) ND.hyp0 (.eqRefl b))
            (bwdF_congr (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hau),
                natEq_false_of_ne (Ne.symm hxu)]) hfNil)
              (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hav),
                natEq_false_of_ne (Ne.symm hxv)]) hfNil) (.eqRefl r) ND.hyp0 (.eqRefl b))))))
      (by
        have h1' := hasFree_fwdF_false (w := a) (r := r) (a := x) (b := b) (u := u) (v := v) har
          (Ne.symm hxa) hab
        have h2' := hasFree_bwdF_false (w := a) (r := r) (a := x) (b := b) (u := u) (v := v) har
          (Ne.symm hxa) hab
        simp [FOFormula.hasFree, h1', h2', natEq_false_of_ne har, natEq_false_of_ne (Ne.symm hxa),
          natEq_false_of_ne hab])
      h0
  have h2 : ND Ax Γ (.imp (foPairIn r x y) (.and (fwdF r x y u v) (bwdF r x y u v))) :=
    ND.allE_via_eq (x := b) (y := y)
      (.impI (ND.impCongr (foPairIn_congr (.eqRefl r) (.eqRefl x) ND.hyp0)
        (ND.andCongr
          (fwdF_congr (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hbu),
              natEq_false_of_ne (Ne.symm hyu)]) hfNil)
            (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hbv),
              natEq_false_of_ne (Ne.symm hyv)]) hfNil) (.eqRefl r) (.eqRefl x) ND.hyp0)
          (bwdF_congr (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hbu),
              natEq_false_of_ne (Ne.symm hyu)]) hfNil)
            (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm hbv),
              natEq_false_of_ne (Ne.symm hyv)]) hfNil) (.eqRefl r) (.eqRefl x) ND.hyp0))))
      (by
        have h1' := hasFree_fwdF_false (w := b) (r := r) (a := x) (b := y) (u := u) (v := v) hbr
          (Ne.symm hxb) (Ne.symm hyb)
        have h2' := hasFree_bwdF_false (w := b) (r := r) (a := x) (b := y) (u := u) (v := v) hbr
          (Ne.symm hxb) (Ne.symm hyb)
        simp [FOFormula.hasFree, h1', h2', natEq_false_of_ne hbr, natEq_false_of_ne (Ne.symm hxb),
          natEq_false_of_ne (Ne.symm hyb)])
      h1
  exact .impE h2 hp

/-- Use the forth clause at a member `w ∈_S x`. -/
theorem fwdF_at {Γ : List FOFormula} {r x y u v w : Nat}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hux : u ≠ x) (huy : u ≠ y) (hur : u ≠ r)
    (hf : ND Ax Γ (fwdF r x y u v)) (hm : ND Ax Γ (foMemS w x)) :
    ND Ax Γ (.ex v (.and (foMemS v y) (foPairIn r w v))) := by
  have h0 : ND Ax Γ (.all u (.imp (foMemS u x) (.ex v (.and (foMemS v y) (foPairIn r u v))))) := hf
  have h1 : ND Ax Γ (.imp (foMemS w x) (.ex v (.and (foMemS v y) (foPairIn r w v)))) :=
    ND.allE_via_eq (x := u) (y := w)
      (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl x))
        (ND.exCongr_free (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (Ne.symm huv),
            natEq_false_of_ne hvw]) hfNil)
          (ND.andCongr (ND.iffRefl _) (foPairIn_congr (.eqRefl r) ND.hyp0 (.eqRefl v))))))
      (by
        simp [FOFormula.hasFree, natEq_false_of_ne huw, natEq_false_of_ne hux,
          natEq_false_of_ne huv,
        natEq_false_of_ne huy, natEq_false_of_ne hur])
      h0
  exact .impE h1 hm

/-- Use the back clause at a member `w ∈_S y`. -/
theorem bwdF_at {Γ : List FOFormula} {r x y u v w : Nat}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hvx : v ≠ x) (hvy : v ≠ y) (hvr : v ≠ r)
    (hf : ND Ax Γ (bwdF r x y u v)) (hm : ND Ax Γ (foMemS w y)) :
    ND Ax Γ (.ex u (.and (foMemS u x) (foPairIn r u w))) := by
  have h0 : ND Ax Γ (.all v (.imp (foMemS v y) (.ex u (.and (foMemS u x) (foPairIn r u v))))) := hf
  have h1 : ND Ax Γ (.imp (foMemS w y) (.ex u (.and (foMemS u x) (foPairIn r u w)))) :=
    ND.allE_via_eq (x := v) (y := w)
      (.impI (ND.impCongr (foMemS_congr ND.hyp0 (.eqRefl y))
        (ND.exCongr_free (hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne huv,
            natEq_false_of_ne huw]) hfNil)
          (ND.andCongr (ND.iffRefl _) (foPairIn_congr (.eqRefl r) (.eqRefl u) ND.hyp0)))))
      (by simp [FOFormula.hasFree, natEq_false_of_ne hvw, natEq_false_of_ne hvy,
        natEq_false_of_ne (Ne.symm huv), natEq_false_of_ne hvx, natEq_false_of_ne hvr])
      h0
  exact .impE h1 hm

/-- Leibniz congruence of `foIsBisimV` in `r` with fixed binders. -/
theorem isBisimV_congr_r {Γ : List FOFormula} {r₁ r₂ a b u v : Nat}
    (hΓa : ∀ χ ∈ Γ, χ.hasFree a = false) (hΓb : ∀ χ ∈ Γ, χ.hasFree b = false)
    (hΓu : ∀ χ ∈ Γ, χ.hasFree u = false) (hΓv : ∀ χ ∈ Γ, χ.hasFree v = false)
    (hr : ND Ax Γ (.eq r₁ r₂)) :
    ND Ax Γ (.iff (foIsBisimV r₁ a b u v) (foIsBisimV r₂ a b u v)) :=
  ND.allCongr_free hΓa (ND.allCongr_free hΓb (ND.impCongr (foPairIn_congr hr (.eqRefl a)
    (.eqRefl b))
    (ND.andCongr (fwdF_congr hΓu hΓv hr (.eqRefl a) (.eqRefl b))
      (bwdF_congr hΓu hΓv hr (.eqRefl a) (.eqRefl b)))))

/-- Alpha-renaming of all four binders of `foIsBisimV` (binder sets disjoint, avoiding `r`). -/
theorem isBisimV_alpha (r a b u v a' b' u' v' : Nat)
    (hab : a ≠ b) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v)
    (_hab' : a' ≠ b') (hau' : a' ≠ u') (hav' : a' ≠ v') (hbu' : b' ≠ u') (hbv' : b' ≠
      v') (huv' : u' ≠ v')
    (har : a ≠ r) (hbr : b ≠ r) (hur : u ≠ r) (hvr : v ≠ r)
    (har' : a' ≠ r) (hbr' : b' ≠ r) (hur' : u' ≠ r) (hvr' : v' ≠ r)
    (d1 : a ≠ a') (d2 : a ≠ b') (d3 : a ≠ u') (d4 : a ≠ v')
    (d5 : b ≠ a') (d6 : b ≠ b') (d7 : b ≠ u') (d8 : b ≠ v')
    (d9 : u ≠ a') (d10 : u ≠ b') (d11 : u ≠ u') (d12 : u ≠ v')
    (d13 : v ≠ a') (d14 : v ≠ b') (d15 : v ≠ u') (d16 : v ≠ v') :
    ND Ax [] (.imp (foIsBisimV r a b u v) (foIsBisimV r a' b' u' v')) := by
  have hfV : ∀ w, w ≠ r → (foIsBisimV r a b u v).hasFree w = false := by
    intro w hwr
    rw [foIsBisimV_eq]
    if hwa : w = a then
      subst hwa; simp [FOFormula.hasFree]
    else if hwb : w = b then
      subst hwb; simp [FOFormula.hasFree]
    else
      have h1' :=
        hasFree_fwdF_false (w := w) (r := r) (a := a) (b := b) (u := u) (v := v) hwr hwa hwb
      have h2' :=
        hasFree_bwdF_false (w := w) (r := r) (a := a) (b := b) (u := u) (v := v) hwr hwa hwb
      simp [FOFormula.hasFree, h1', h2', natEq_false_of_ne hwr, natEq_false_of_ne hwa,
        natEq_false_of_ne hwb]
  refine .impI ?_
  rw [foIsBisimV_eq r a' b' u' v']
  refine ND.allI_free (hfCons (hfV a' har') hfNil) (ND.allI_free (hfCons (hfV b' hbr') hfNil)
    (.impI ?_))
  have hV : ND Ax [foPairIn r a' b', foIsBisimV r a b u v]
      (.all a (.all b (.imp (foPairIn r a b) (.and (fwdF r a b u v) (bwdF r a b u v))))) := ND.hyp1
  have h3 : ND Ax [foPairIn r a' b', foIsBisimV r a b u v]
      (.and (fwdF r a' b' u v) (bwdF r a' b' u v)) :=
    isBisimV_at (x := a') (y := b') hab hau hav hbu hbv huv har hbr hur hvr
      (Ne.symm d1) (Ne.symm d5) (Ne.symm d9) (Ne.symm d13) (Ne.symm d6) (Ne.symm d10) (Ne.symm d14)
      hV ND.hyp0
  exact ND.andI
    (.impE (ND.weakenNil (fwdF_alpha r a' b' u v u' v' huv huv' d11 d12 d15 d16 hur d9
      d10 hvr d13 d14 hur' (Ne.symm hau') (Ne.symm hbu') hvr'
      (Ne.symm hav') (Ne.symm hbv'))) (ND.andEL h3))
    (.impE (ND.weakenNil (bwdF_alpha r a' b' u v u' v' huv huv' d11 d12 d15 d16 hur d9
      d10 hvr d13 d14 hur' (Ne.symm hau') (Ne.symm hbu') hvr'
      (Ne.symm hav') (Ne.symm hbv'))) (ND.andER h3))

theorem hasFree_foIsBisim (w r : Nat) : (foIsBisim r).hasFree w = natEq w r := by
  rw [foIsBisim_eq, foIsBisimV_eq]
  if hwr : w = r then
    subst hwr
    simp [FOFormula.hasFree, natEq_false_of_ne (show w ≠ w + 1 by omega),
      natEq_false_of_ne (show w ≠ w + 2 by omega)]
  else if hw1 : w = r + 1 then
    subst hw1; simp [FOFormula.hasFree, natEq_false_of_ne hwr]
  else if hw2 : w = r + 2 then
    subst hw2; simp [FOFormula.hasFree, natEq_false_of_ne hwr]
  else
    have h1' := hasFree_fwdF_false (w := w) (r := r) (a := r + 1) (b := r + 2) (u := r + 3)
      (v := r + 4) hwr hw1 hw2
    have h2' := hasFree_bwdF_false (w := w) (r := r) (a := r + 1) (b := r + 2) (u := r + 3)
      (v := r + 4) hwr hw1 hw2
    simp [FOFormula.hasFree, h1', h2', natEq_false_of_ne hwr, natEq_false_of_ne hw1,
      natEq_false_of_ne hw2]

/-- Leibniz congruence of `foIsBisim` (canonical binders). -/
theorem foIsBisim_congr_nil (r₁ r₂ : Nat) :
    ND Ax [] (.imp (.eq r₁ r₂) (.iff (foIsBisim r₁) (foIsBisim r₂))) := by
  let B := max r₁ r₂ + 5
  have hc0 : ∀ w, B ≤ w → ∀ χ ∈ [FOFormula.eq r₁ r₂], χ.hasFree w = false := fun w hw =>
    hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (show w ≠ r₁ by omega),
      natEq_false_of_ne (show w ≠ r₂ by omega)]) hfNil
  have hc0' : ∀ w, B ≤ w → ∀ χ ∈ [FOFormula.eq r₂ r₁], χ.hasFree w = false := fun w hw =>
    hfCons (by simp [FOFormula.hasFree, natEq_false_of_ne (show w ≠ r₁ by omega),
      natEq_false_of_ne (show w ≠ r₂ by omega)]) hfNil
  have hc : ND Ax [.eq r₁ r₂]
      (.iff (foIsBisimV r₁ B (B + 1) (B + 2) (B + 3)) (foIsBisimV r₂ B (B + 1) (B + 2) (B + 3))) :=
    isBisimV_congr_r (hc0 B (by omega)) (hc0 (B + 1) (by omega)) (hc0 (B + 2) (by omega))
      (hc0 (B + 3) (by omega)) ND.hyp0
  have a1 : ND Ax [] (.imp (foIsBisimV r₁ (r₁ + 1) (r₁ + 2) (r₁ + 3) (r₁ + 4))
      (foIsBisimV r₁ B (B + 1) (B + 2) (B + 3))) :=
    isBisimV_alpha r₁ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a2 : ND Ax [] (.imp (foIsBisimV r₂ B (B + 1) (B + 2) (B + 3))
      (foIsBisimV r₂ (r₂ + 1) (r₂ + 2) (r₂ + 3) (r₂ + 4))) :=
    isBisimV_alpha r₂ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b1 : ND Ax [] (.imp (foIsBisimV r₂ (r₂ + 1) (r₂ + 2) (r₂ + 3) (r₂ + 4))
      (foIsBisimV r₂ B (B + 1) (B + 2) (B + 3))) :=
    isBisimV_alpha r₂ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b2 : ND Ax [] (.imp (foIsBisimV r₁ B (B + 1) (B + 2) (B + 3))
      (foIsBisimV r₁ (r₁ + 1) (r₁ + 2) (r₁ + 3) (r₁ + 4))) :=
    isBisimV_alpha r₁ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [foIsBisim_eq, foIsBisim_eq]
  exact .impI (ND.iffI
    (ND.impTrans (ND.weakenNil a1) (ND.impTrans (ND.iffEL hc) (ND.weakenNil a2)))
    (ND.impTrans (ND.weakenNil b1) (ND.impTrans (ND.iffER hc) (ND.weakenNil b2))))

/-! ## 3. `foBisim` -/

theorem hasFree_foBisim (w x y : Nat) : (foBisim x y).hasFree w = (natEq w x || natEq w y) := by
  simp only [foBisim, FOFormula.hasFree, hasFree_foIsBisim, hasFree_foPairIn]
  if hw : w = max x y + 1 then
    subst hw
    simp [natEq_false_of_ne (show max x y + 1 ≠ x by omega),
      natEq_false_of_ne (show max x y + 1 ≠ y by omega)]
  else
    simp [natEq_false_of_ne hw]

theorem foBisim_intro {Γ : List FOFormula} {x y r : Nat}
    (hB : ND Ax Γ (foIsBisim r)) (hp : ND Ax Γ (foPairIn r x y)) : ND Ax Γ (foBisim x y) := by
  let r₀ := max x y + 1
  show ND Ax Γ (.ex r₀ (.and (foIsBisim r₀) (foPairIn r₀ x y)))
  exact ND.exI_any (x := r₀) (y := r)
    (.impI (ND.andCongr (.impE (ND.weakenNil (foIsBisim_congr_nil r₀ r)) ND.hyp0)
      (foPairIn_congr ND.hyp0 (.eqRefl x) (.eqRefl y))))
    (fun h => by subst h; rfl)
    (fun hne => by simp [FOFormula.hasFree, hasFree_foIsBisim, natEq_false_of_ne hne,
      natEq_false_of_ne (show r₀ ≠ x by omega), natEq_false_of_ne (show r₀ ≠ y by omega)])
    (ND.andI hB hp)

theorem foBisim_elim {Γ : List FOFormula} {x y r : Nat} {θ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree r = false) (hθ : θ.hasFree r = false)
    (hrx : r ≠ x) (hry : r ≠ y)
    (hb : ND Ax Γ (foBisim x y))
    (hbody : ND Ax ((.and (foIsBisim r) (foPairIn r x y)) :: Γ) θ) : ND Ax Γ θ := by
  let r₀ := max x y + 1
  have h1 : ND Ax [foBisim x y] (.ex r (.and (foIsBisim r) (foPairIn r x y))) := by
    if hrr : r₀ = r then
      subst hrr; exact ND.hyp0
    else
      have h0 : ND Ax [foBisim x y] (.ex r₀ (.and (foIsBisim r₀) (foPairIn r₀ x y))) := ND.hyp0
      refine ND.exE_free
        (hfCons (by simp [hasFree_foBisim, natEq_false_of_ne (show r₀ ≠ x by omega),
          natEq_false_of_ne (show r₀ ≠ y by omega)]) hfNil)
        (by simp [FOFormula.hasFree, hasFree_foIsBisim, natEq_false_of_ne hrr,
          natEq_false_of_ne (show r₀ ≠ x by omega), natEq_false_of_ne (show r₀ ≠ y by omega)]) h0 ?_
      exact ND.exI_via_eq (x := r) (y := r₀)
        (.impI (ND.andCongr (.impE (ND.weakenNil (foIsBisim_congr_nil r r₀)) ND.hyp0)
          (foPairIn_congr ND.hyp0 (.eqRefl x) (.eqRefl y))))
        (by simp [FOFormula.hasFree, hasFree_foIsBisim, natEq_false_of_ne (Ne.symm hrr),
          natEq_false_of_ne hrx, natEq_false_of_ne hry])
        ND.hyp0
  exact ND.exE_free hΓ hθ (.impE (ND.weakenNil (.impI h1)) hb) hbody

theorem foBisim_congr {Γ : List FOFormula} {x₁ x₂ y₁ y₂ : Nat}
    (hx : ND Ax Γ (.eq x₁ x₂)) (hy : ND Ax Γ (.eq y₁ y₂)) :
    ND Ax Γ (.iff (foBisim x₁ y₁) (foBisim x₂ y₂)) := by
  let r := max (max x₁ x₂) (max (max y₁ y₂) (FOFormula.freshVarList Γ)) + 1
  have hrΓ : ∀ χ ∈ Γ, χ.hasFree r = false := hfΓ (by omega)
  refine ND.iffI (.impI ?_) (.impI ?_)
  · refine foBisim_elim (r := r) (hfCons
      (by simp [hasFree_foBisim, natEq_false_of_ne (show r ≠ x₁ by omega),
        natEq_false_of_ne (show r ≠ y₁ by omega)]) hrΓ)
      (by simp [hasFree_foBisim, natEq_false_of_ne (show r ≠ x₂ by omega),
        natEq_false_of_ne (show r ≠ y₂ by omega)])
      (by omega) (by omega) ND.hyp0 ?_
    exact foBisim_intro (r := r) (ND.andEL ND.hyp0)
      (.impE (ND.iffEL (foPairIn_congr (.eqRefl r) (ND.weaken1 (ND.weaken1 hx))
        (ND.weaken1 (ND.weaken1 hy)))) (ND.andER ND.hyp0))
  · refine foBisim_elim (r := r) (hfCons
      (by simp [hasFree_foBisim, natEq_false_of_ne (show r ≠ x₂ by omega),
        natEq_false_of_ne (show r ≠ y₂ by omega)]) hrΓ)
      (by simp [hasFree_foBisim, natEq_false_of_ne (show r ≠ x₁ by omega),
        natEq_false_of_ne (show r ≠ y₁ by omega)])
      (by omega) (by omega) ND.hyp0 ?_
    exact foBisim_intro (r := r) (ND.andEL ND.hyp0)
      (.impE (ND.iffER (foPairIn_congr (.eqRefl r) (ND.weaken1 (ND.weaken1 hx))
        (ND.weaken1 (ND.weaken1 hy)))) (ND.andER ND.hyp0))

/-! ## 4. `foMemQ` -/

theorem hasFree_foMemQ (w x y : Nat) : (foMemQ x y).hasFree w = (natEq w x || natEq w y) := by
  simp only [foMemQ, FOFormula.hasFree, hasFree_foBisim, hasFree_foMemS]
  if hw : w = max x y + 1 then
    subst hw
    simp [natEq_false_of_ne (show max x y + 1 ≠ x by omega),
      natEq_false_of_ne (show max x y + 1 ≠ y by omega)]
  else
    simp [natEq_false_of_ne hw] <;> cases natEq w x <;> cases natEq w y <;> simp

theorem foMemQ_intro {Γ : List FOFormula} {x y u : Nat}
    (hs : ND Ax Γ (foMemS u y)) (hb : ND Ax Γ (foBisim x u)) : ND Ax Γ (foMemQ x y) := by
  let u₀ := max x y + 1
  show ND Ax Γ (.ex u₀ (.and (foMemS u₀ y) (foBisim x u₀)))
  exact ND.exI_any (x := u₀) (y := u)
    (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl y)) (foBisim_congr (.eqRefl x) ND.hyp0)))
    (fun h => by subst h; rfl)
    (fun hne => by simp [FOFormula.hasFree, hasFree_foBisim, natEq_false_of_ne hne,
      natEq_false_of_ne (show u₀ ≠ x by omega), natEq_false_of_ne (show u₀ ≠ y by omega)])
    (ND.andI hs hb)

theorem foMemQ_elim {Γ : List FOFormula} {x y u : Nat} {θ : FOFormula}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree u = false) (hθ : θ.hasFree u = false)
    (hux : u ≠ x) (huy : u ≠ y)
    (hm : ND Ax Γ (foMemQ x y))
    (hbody : ND Ax ((.and (foMemS u y) (foBisim x u)) :: Γ) θ) : ND Ax Γ θ := by
  let u₀ := max x y + 1
  have h1 : ND Ax [foMemQ x y] (.ex u (.and (foMemS u y) (foBisim x u))) := by
    if huu : u₀ = u then
      subst huu; exact ND.hyp0
    else
      have h0 : ND Ax [foMemQ x y] (.ex u₀ (.and (foMemS u₀ y) (foBisim x u₀))) := ND.hyp0
      refine ND.exE_free (hfCons (by simp [hasFree_foMemQ, natEq_false_of_ne (show u₀ ≠ x by omega),
          natEq_false_of_ne (show u₀ ≠ y by omega)]) hfNil)
        (by simp [FOFormula.hasFree, hasFree_foBisim, natEq_false_of_ne huu,
          natEq_false_of_ne (show u₀ ≠ x by omega), natEq_false_of_ne (show u₀ ≠ y by omega)]) h0 ?_
      exact ND.exI_via_eq (x := u) (y := u₀)
        (.impI (ND.andCongr (foMemS_congr ND.hyp0 (.eqRefl y)) (foBisim_congr (.eqRefl x) ND.hyp0)))
        (by simp [FOFormula.hasFree, hasFree_foBisim, natEq_false_of_ne (Ne.symm huu),
          natEq_false_of_ne hux, natEq_false_of_ne huy])
        ND.hyp0
  exact ND.exE_free hΓ hθ (.impE (ND.weakenNil (.impI h1)) hm) hbody

theorem foMemQ_congr {Γ : List FOFormula} {x₁ x₂ y₁ y₂ : Nat}
    (hx : ND Ax Γ (.eq x₁ x₂)) (hy : ND Ax Γ (.eq y₁ y₂)) :
    ND Ax Γ (.iff (foMemQ x₁ y₁) (foMemQ x₂ y₂)) := by
  let u := max (max x₁ x₂) (max (max y₁ y₂) (FOFormula.freshVarList Γ)) + 1
  have huΓ : ∀ χ ∈ Γ, χ.hasFree u = false := hfΓ (by omega)
  refine ND.iffI (.impI ?_) (.impI ?_)
  · refine foMemQ_elim (u := u)
      (hfCons (by simp [hasFree_foMemQ, natEq_false_of_ne (show u ≠ x₁ by omega),
        natEq_false_of_ne (show u ≠ y₁ by omega)]) huΓ)
      (by simp [hasFree_foMemQ, natEq_false_of_ne (show u ≠ x₂ by omega),
        natEq_false_of_ne (show u ≠ y₂ by omega)])
      (by omega) (by omega) ND.hyp0 ?_
    exact foMemQ_intro (u := u)
      (.impE (ND.iffEL (foMemS_congr (.eqRefl u) (ND.weaken1 (ND.weaken1 hy)))) (ND.andEL ND.hyp0))
      (.impE (ND.iffEL (foBisim_congr (ND.weaken1 (ND.weaken1 hx)) (.eqRefl u))) (ND.andER ND.hyp0))
  · refine foMemQ_elim (u := u)
      (hfCons (by simp [hasFree_foMemQ, natEq_false_of_ne (show u ≠ x₂ by omega),
        natEq_false_of_ne (show u ≠ y₂ by omega)]) huΓ)
      (by simp [hasFree_foMemQ, natEq_false_of_ne (show u ≠ x₁ by omega),
        natEq_false_of_ne (show u ≠ y₁ by omega)])
      (by omega) (by omega) ND.hyp0 ?_
    exact foMemQ_intro (u := u)
      (.impE (ND.iffER (foMemS_congr (.eqRefl u) (ND.weaken1 (ND.weaken1 hy)))) (ND.andEL ND.hyp0))
      (.impE (ND.iffER (foBisim_congr (ND.weaken1 (ND.weaken1 hx)) (.eqRefl u))) (ND.andER ND.hyp0))

end BisimBase

end ConjectureMachines.Zf173.Logic
