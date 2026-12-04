/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Propositions
public import Cryptids.Semantics.Zf173.FOLCore

/-!
# Constructive `ZFProvable` Decoder & Generic Syntactic Interpretation
(`Cryptids.Semantics.Zf173.ZFDecode`)

Constructive (`permitted_axioms ⊆ ["propext", "Quot.sound"]`, no `Classical.choice` or `sorry`)
decoder `decodeZF : Nat → FOFormula` inverting `ConjectureMachines.cantorPair` (`x +
(x+y)(x+y+1)/2`)
and generic syntactic interpretation theorem `zfProvable_interp_to_nd`:
any `(EqF, MemF)` interpretation in `ND Ax` satisfying equality/membership congruence and the 5
interpreted ZF axioms (`Ext, Rep, Pow, Uni, Inf`) validates EVERY `ConjectureMachines.ZFProvable n`!
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-! ## 1. Pure Computable Inverse of `ConjectureMachines.cantorPair` -/

def zfTri : Nat → Nat
  | 0 => 0
  | n + 1 => zfTri n + (n + 1)

private theorem zfTri_eq_div2 (n : Nat) : zfTri n = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zfTri, ih]
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private theorem zfTri_succ (n : Nat) : zfTri (n + 1) = zfTri n + n + 1 := by
  simp only [zfTri]; omega

private theorem zfTri_mono {a b : Nat} (h : a ≤ b) : zfTri a ≤ zfTri b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    if hab : a ≤ b then
      have := ih hab; rw [zfTri_succ]; omega
    else
      have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

private theorem le_zfTri (n : Nat) : n ≤ zfTri n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [zfTri_succ]; omega

theorem cantorPair_eq_zfTri (x y : Nat) :
    ConjectureMachines.cantorPair x y = x + zfTri (x + y) := by
  unfold ConjectureMachines.cantorPair
  rw [zfTri_eq_div2]

/-- Computable inverse of `ConjectureMachines.cantorPair x y = x + (x+y)(x+y+1)/2`. -/
def zfUnpairAux (k s : Nat) : Nat × Nat :=
  if h : k ≤ s then (k, s - k)
  else zfUnpairAux (k - (s + 1)) (s + 1)
termination_by k
decreasing_by omega

def zfUnpair (n : Nat) : Nat × Nat := zfUnpairAux n 0

private theorem zfUnpairAux_step (k s : Nat) :
    zfUnpairAux (k + (s + 1)) s = zfUnpairAux k (s + 1) := by
  rw [zfUnpairAux, dite_eq_right (by omega)]
  have hsub : k + (s + 1) - (s + 1) = k := by omega
  rw [hsub]

private theorem zfUnpairAux_tri_add (d s x : Nat) (hx : x ≤ s + d) :
    zfUnpairAux (zfTri (s + d) - zfTri s + x) s = (x, s + d - x) := by
  induction d generalizing s with
  | zero =>
    have h0 : zfTri (s + 0) - zfTri s + x = x := by simp
    rw [h0, zfUnpairAux, dite_eq_left (by omega)]
    simp
  | succ d ih =>
    have h1 : s + (d + 1) = (s + 1) + d := by omega
    have h2 : zfTri (s + 1) = zfTri s + s + 1 := zfTri_succ s
    have h3 : zfTri (s + 1) ≤ zfTri ((s + 1) + d) := zfTri_mono (by omega)
    have htri : zfTri (s + (d + 1)) - zfTri s + x =
        (zfTri ((s + 1) + d) - zfTri (s + 1) + x) + (s + 1) := by
      rw [h1]; omega
    rw [htri, zfUnpairAux_step, ih (s + 1) (by omega), h1]

@[simp]
theorem zfUnpair_cantorPair (x y : Nat) : zfUnpair (ConjectureMachines.cantorPair x y) = (x, y) :=
  by
  rw [cantorPair_eq_zfTri, zfUnpair]
  have h := zfUnpairAux_tri_add (x + y) 0 x (by omega)
  simpa [zfTri, Nat.add_comm] using h

private theorem cantorPair_zfUnpairAux (k s : Nat) :
    ConjectureMachines.cantorPair (zfUnpairAux k s).1 (zfUnpairAux k s).2 = zfTri s + k := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [zfUnpairAux]
    if hk : k ≤ s then
      rw [dite_eq_left hk, cantorPair_eq_zfTri]
      have hsum : k + (s - k) = s := by omega
      rw [hsum]; omega
    else
      rw [dite_eq_right hk]
      have hlt : k - (s + 1) < k := by omega
      rw [ih (k - (s + 1)) hlt (s + 1), zfTri_succ]
      omega

@[simp]
theorem cantorPair_zfUnpair (n : Nat) :
    ConjectureMachines.cantorPair (zfUnpair n).1 (zfUnpair n).2 = n := by
  have h := cantorPair_zfUnpairAux n 0
  simpa [zfUnpair, zfTri] using h

theorem left_le_cantorPair (x y : Nat) : x ≤ ConjectureMachines.cantorPair x y := by
  rw [cantorPair_eq_zfTri]; omega

theorem right_le_cantorPair (x y : Nat) : y ≤ ConjectureMachines.cantorPair x y := by
  rw [cantorPair_eq_zfTri]; have := le_zfTri (x + y); omega

theorem left_lt_cantorPair_of_pos {x y : Nat} (hy : 0 < y) :
    x < ConjectureMachines.cantorPair x y := by
  rw [cantorPair_eq_zfTri]; have := le_zfTri (x + y); omega

theorem zfUnpair_fst_le (n : Nat) : (zfUnpair n).1 ≤ n := by
  have h := left_le_cantorPair (zfUnpair n).1 (zfUnpair n).2
  rwa [cantorPair_zfUnpair] at h

theorem zfUnpair_snd_le (n : Nat) : (zfUnpair n).2 ≤ n := by
  have h := right_le_cantorPair (zfUnpair n).1 (zfUnpair n).2
  rwa [cantorPair_zfUnpair] at h

theorem zfUnpair_fst_lt_of_snd_pos {n : Nat} (h : 0 < (zfUnpair n).2) : (zfUnpair n).1 < n := by
  have hlt := left_lt_cantorPair_of_pos (x := (zfUnpair n).1) h
  rwa [cantorPair_zfUnpair] at hlt

/-! ## 2. Total Well-Founded Decoder `decodeZF : Nat → FOFormula` -/

/-- Decode any `Nat` code in O'Rear's `zf2.nql` Gödel numbering to an `FOFormula`
(mapping non-WFF tags `≥ 5` to `.top`). -/
def decodeZF (n : Nat) : FOFormula :=
  if (zfUnpair n).2 = 0 then
    let q := zfUnpair (zfUnpair n).1
    .eq q.1 q.2
  else if (zfUnpair n).2 = 1 then
    let q := zfUnpair (zfUnpair n).1
    .mem q.1 q.2
  else if _h2 : (zfUnpair n).2 = 2 then
    let q := zfUnpair (zfUnpair n).1
    .imp (decodeZF q.1) (decodeZF q.2)
  else if _h3 : (zfUnpair n).2 = 3 then
    .not (decodeZF (zfUnpair n).1)
  else if _h4 : (zfUnpair n).2 = 4 then
    let q := zfUnpair (zfUnpair n).1
    .all q.1 (decodeZF q.2)
  else .top
termination_by n
decreasing_by
  · have hlt : (zfUnpair n).1 < n := zfUnpair_fst_lt_of_snd_pos (by omega)
    exact Nat.lt_of_le_of_lt (zfUnpair_fst_le _) hlt
  · have hlt : (zfUnpair n).1 < n := zfUnpair_fst_lt_of_snd_pos (by omega)
    exact Nat.lt_of_le_of_lt (zfUnpair_snd_le _) hlt
  · exact zfUnpair_fst_lt_of_snd_pos (by omega)
  · have hlt : (zfUnpair n).1 < n := zfUnpair_fst_lt_of_snd_pos (by omega)
    exact Nat.lt_of_le_of_lt (zfUnpair_snd_le _) hlt

@[simp] theorem decodeZF_zfEq (x y : Nat) : decodeZF (ConjectureMachines.zfEq x y) = .eq x y := by
  rw [decodeZF]; simp [ConjectureMachines.zfEq]

@[simp] theorem decodeZF_zfMem (x y : Nat) : decodeZF (ConjectureMachines.zfMem x y) = .mem x y :=
  by
  rw [decodeZF]; simp [ConjectureMachines.zfMem]

@[simp] theorem decodeZF_zfImp (φ ψ : Nat) :
    decodeZF (ConjectureMachines.zfImp φ ψ) = .imp (decodeZF φ) (decodeZF ψ) := by
  rw [decodeZF]; simp [ConjectureMachines.zfImp]

@[simp] theorem decodeZF_zfNot (φ : Nat) :
    decodeZF (ConjectureMachines.zfNot φ) = .not (decodeZF φ) := by
  rw [decodeZF]; simp [ConjectureMachines.zfNot]

@[simp] theorem decodeZF_zfAll (x φ : Nat) :
    decodeZF (ConjectureMachines.zfAll x φ) = .all x (decodeZF φ) := by
  rw [decodeZF]; simp [ConjectureMachines.zfAll]

@[simp] theorem decodeZF_zfEx (x φ : Nat) :
    decodeZF (ConjectureMachines.zfEx x φ) = .ex x (decodeZF φ) := by
  simp [ConjectureMachines.zfEx]

@[simp] theorem decodeZF_zfAnd (φ ψ : Nat) :
    decodeZF (ConjectureMachines.zfAnd φ ψ) = .and (decodeZF φ) (decodeZF ψ) := by
  simp [ConjectureMachines.zfAnd]

/-! ## 3. Generic Syntactic Interpretation `ZFProvable → ND Ax` -/

/-- Generic syntactic interpretation of O'Rear's `ZFProvable` into `ND Ax` via ANY `(EqF, MemF)`! -/
theorem zfProvable_interp_to_nd {Ax : FOFormula → Prop} (EqF MemF : Nat → Nat → FOFormula)
    (hEq_free : ∀ v x y, v ≠ x → v ≠ y → (EqF x y).hasFree v = false)
    (hMem_free : ∀ v x y, v ≠ x → v ≠ y → (MemF x y).hasFree v = false)
    (hEq_refl : ∀ x, ND Ax [] (EqF x x))
    (hEq_b7 : ∀ x y, ND Ax [] (.ex x (EqF x y)))
    (hEq_trans : ∀ x y z, ND Ax [] (.imp (EqF x y) (.imp (EqF x z) (EqF y z))))
    (hMem_congrL : ∀ x y z, ND Ax [] (.imp (EqF x y) (.imp (MemF x z) (MemF y z))))
    (hMem_congrR : ∀ x y z, ND Ax [] (.imp (EqF x y) (.imp (MemF z x) (MemF z y))))
    (hExt : ND Ax [] ((decodeZF ConjectureMachines.axExt).interp EqF MemF))
    (hRep : ∀ φ : Nat, ND Ax [] ((decodeZF (ConjectureMachines.axRep φ)).interp EqF MemF))
    (hPow : ND Ax [] ((decodeZF ConjectureMachines.axPow).interp EqF MemF))
    (hUni : ND Ax [] ((decodeZF ConjectureMachines.axUni).interp EqF MemF))
    (hInf : ND Ax [] ((decodeZF ConjectureMachines.axInf).interp EqF MemF))
    {n : Nat} (h : ConjectureMachines.ZFProvable n) :
    ND Ax [] ((decodeZF n).interp EqF MemF) := by
  induction h with
  | moot => simpa [FOFormula.interp] using hEq_refl 0
  | mp _ _ ih1 ih2 =>
    simp only [decodeZF_zfImp, FOFormula.interp] at ih2
    exact .impE ih2 ih1
  | gen x _ ih =>
    simp only [decodeZF_zfAll, FOFormula.interp]
    exact ND.allI (fun _ hm => by cases hm) ih
  | b1 φ ψ χ =>
    simp only [ConjectureMachines.axB1, decodeZF_zfImp, FOFormula.interp]
    exact ND.b1 _ _ _
  | b2 φ =>
    simp only [ConjectureMachines.axB2, decodeZF_zfImp, decodeZF_zfNot, FOFormula.interp]
    exact ND.b2 _
  | b3 φ ψ =>
    simp only [ConjectureMachines.axB3, decodeZF_zfImp, decodeZF_zfNot, FOFormula.interp]
    exact ND.b3 _ _
  | b4 x φ ψ =>
    simp only [ConjectureMachines.axB4, decodeZF_zfImp, decodeZF_zfAll, FOFormula.interp]
    exact .allDist
  | b6a x y z hxz hzy =>
    simp only [ConjectureMachines.axB6a, decodeZF_zfAnd, decodeZF_zfImp, decodeZF_zfAll,
      decodeZF_zfEq, decodeZF_zfMem, FOFormula.interp]
    exact ND.andI
      (ND.vacQuant_free (hEq_free z x y (Ne.symm hxz) hzy))
      (ND.vacQuant_free (hMem_free z x y (Ne.symm hxz) hzy))
  | b6b x y φ =>
    simp only [ConjectureMachines.axB6b, decodeZF_zfImp, decodeZF_zfAll, FOFormula.interp]
    exact ND.allSwap x y _
  | b6c x φ =>
    simp only [ConjectureMachines.axB6c, decodeZF_zfImp, decodeZF_zfEx, decodeZF_zfAll,
      FOFormula.interp]
    exact ND.b6c x _
  | b7 x y =>
    simp only [ConjectureMachines.axB7, decodeZF_zfEx, decodeZF_zfEq, FOFormula.interp]
    exact hEq_b7 x y
  | b8a x y z =>
    simp only [ConjectureMachines.axB8a, decodeZF_zfImp, decodeZF_zfEq, FOFormula.interp]
    exact hEq_trans x y z
  | b8b x y z =>
    simp only [ConjectureMachines.axB8b, decodeZF_zfImp, decodeZF_zfEq, decodeZF_zfMem,
      FOFormula.interp]
    exact hMem_congrL x y z
  | b8c x y z =>
    simp only [ConjectureMachines.axB8c, decodeZF_zfImp, decodeZF_zfEq, decodeZF_zfMem,
      FOFormula.interp]
    exact hMem_congrR x y z
  | ext => exact hExt
  | rep φ => exact hRep φ
  | pow => exact hPow
  | uni => exact hUni
  | inf => exact hInf

end ConjectureMachines.Zf173.Logic
