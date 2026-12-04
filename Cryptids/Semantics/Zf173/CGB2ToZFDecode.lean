/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFKits
public import Cryptids.Semantics.Zf173.CGB2Core

/-!
# CGB2 → ZF: Decoder and `WF`-Relativization Toolkit (`Cryptids.Semantics.Zf173.CGB2ToZFDecode`)

* `cgbDec : Nat → FOFormula` decodes a `C_NEQ + G_B2` code: atoms `1, 2 ↦ ⊥` (`cF = 2`,
  halting target `1`), atoms `0, 3 ↦ ⊤`, `cI ↦ →`, `cQ x a ↦ ∀x`, `cM a b ↦ ¬(b ∈ a)`,
  `cE a b ↦ ¬(a = b)`; with `(cgbDec c).freshVar ≤ c`.
* `cgbRel K c := (cgbDec c).relativize (fWF K)` and its hygiene: free variables, `K`-shift.
* Context tools: `ctxEquiv`, `ndDischarge` (discharging superfluous `WF v` hypotheses).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 1. The Decoder -/

/-- Decoding of the four atoms `0, 1, 2, 3`. -/
def cgbAtom : Nat → FOFormula
  | 1 => .bot
  | 2 => .bot
  | _ => .imp .bot .bot

theorem cgbAtom_freshVar (c : Nat) : (cgbAtom c).freshVar = 0 := by
  unfold cgbAtom; split <;> rfl

/-- Decoder `τ'` of `C_NEQ + G_B2` codes into first-order formulas. -/
def cgbDec (c : Nat) : FOFormula :=
  if _hc : c < 4 then cgbAtom c
  else
    match (c - 4) % 4 with
    | 0 => .imp (cgbDec (cUnpair ((c - 4) / 4)).1) (cgbDec (cUnpair ((c - 4) / 4)).2)
    | 1 => .all (cUnpair ((c - 4) / 4)).2 (cgbDec (cUnpair ((c - 4) / 4)).1)
    | 2 => .imp (.mem (cUnpair ((c - 4) / 4)).2 (cUnpair ((c - 4) / 4)).1) .bot
    | _ => .imp (.eq (cUnpair ((c - 4) / 4)).1 (cUnpair ((c - 4) / 4)).2) .bot
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

theorem cgb_dec_cI (a b : Nat) : (cI a b - 4) / 4 = cPair a b ∧ (cI a b - 4) % 4 = 0 := by
  unfold cI; constructor <;> omega
theorem cgb_dec_cQ (x a : Nat) : (cQ x a - 4) / 4 = cPair a x ∧ (cQ x a - 4) % 4 = 1 := by
  unfold cQ; constructor <;> omega
theorem cgb_dec_cM (a b : Nat) : (cM a b - 4) / 4 = cPair a b ∧ (cM a b - 4) % 4 = 2 := by
  unfold cM; constructor <;> omega
theorem cgb_dec_cE (a b : Nat) : (cE a b - 4) / 4 = cPair a b ∧ (cE a b - 4) % 4 = 3 := by
  unfold cE; constructor <;> omega

theorem cgb_nlt4_cI (a b : Nat) : ¬ cI a b < 4 := by unfold cI; omega
theorem cgb_nlt4_cQ (x a : Nat) : ¬ cQ x a < 4 := by unfold cQ; omega
theorem cgb_nlt4_cM (a b : Nat) : ¬ cM a b < 4 := by unfold cM; omega
theorem cgb_nlt4_cE (a b : Nat) : ¬ cE a b < 4 := by unfold cE; omega

theorem cgbDec_lt4 {c : Nat} (hc : c < 4) : cgbDec c = cgbAtom c := by
  rw [cgbDec, dite_eq_left hc]

theorem cgbDec_zero : cgbDec 0 = .imp .bot .bot := by
  rw [cgbDec_lt4 (by decide)]; rfl

theorem cgbDec_one : cgbDec 1 = .bot := by
  rw [cgbDec_lt4 (by decide)]; rfl

theorem cgbDec_cF : cgbDec cF = .bot := by
  rw [cgbDec_lt4 (by decide)]; rfl

theorem cgbDec_cI (a b : Nat) : cgbDec (cI a b) = .imp (cgbDec a) (cgbDec b) := by
  rw [cgbDec, dite_eq_right (cgb_nlt4_cI a b)]
  simp [(cgb_dec_cI a b).1, (cgb_dec_cI a b).2]

theorem cgbDec_cQ (x a : Nat) : cgbDec (cQ x a) = .all x (cgbDec a) := by
  rw [cgbDec, dite_eq_right (cgb_nlt4_cQ x a)]
  simp [(cgb_dec_cQ x a).1, (cgb_dec_cQ x a).2]

theorem cgbDec_cM (a b : Nat) : cgbDec (cM a b) = .imp (.mem b a) .bot := by
  rw [cgbDec, dite_eq_right (cgb_nlt4_cM a b)]
  simp [(cgb_dec_cM a b).1, (cgb_dec_cM a b).2]

theorem cgbDec_cE (a b : Nat) : cgbDec (cE a b) = .imp (.eq a b) .bot := by
  rw [cgbDec, dite_eq_right (cgb_nlt4_cE a b)]
  simp [(cgb_dec_cE a b).1, (cgb_dec_cE a b).2]

/-- Free-variable bound (strong induction; avoids `code_rec`, which is not choice-free). -/
theorem cgbDec_freshVar (c : Nat) : (cgbDec c).freshVar ≤ c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    if hc : c < 4 then
      rw [cgbDec_lt4 hc, cgbAtom_freshVar]; exact Nat.zero_le c
    else
      have hp1 := cUnpair_dec_fst_lt hc
      have hp2 := cUnpair_dec_snd_lt hc
      have i1 := ih _ hp1
      have i2 := ih _ hp2
      rw [cgbDec, dite_eq_right hc]
      split <;> simp only [FOFormula.freshVar] <;> omega

/-! ## 2. `fWF` Hygiene -/

theorem fWF_usesVar {K v x : Nat} (hxv : x ≠ v) (hx : x < K) : (fWF K v).usesVar x = false := by
  have h0 : x ≠ K := by omega
  have h1 : x ≠ K + 1 := by omega
  have h2 : x ≠ K + 1 + 1 := by omega
  have h3 : x ≠ K + 1 + 2 := by omega
  have h4 : x ≠ K + 1 + 3 := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.usesVar, natEq_false_of_ne hxv,
    natEq_false_of_ne h0, natEq_false_of_ne h1, natEq_false_of_ne h2, natEq_false_of_ne h3,
    natEq_false_of_ne h4]

theorem fWF_hasFree {K v x : Nat} (hxv : x ≠ v) (hx : x < K) : (fWF K v).hasFree x = false :=
  FOFormula.hasFree_eq_false_of_usesVar (fWF_usesVar hxv hx)

theorem fWF_hasBound {K v x : Nat} (hx : x < K) : (fWF K v).hasBound x = false := by
  have h0 : x ≠ K := by omega
  have h1 : x ≠ K + 1 := by omega
  have h2 : x ≠ K + 1 + 1 := by omega
  have h3 : x ≠ K + 1 + 2 := by omega
  have h4 : x ≠ K + 1 + 3 := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.hasBound,
    natEq_false_of_ne h0, natEq_false_of_ne h1, natEq_false_of_ne h2, natEq_false_of_ne h3,
    natEq_false_of_ne h4]

theorem fWF_subst_ne {K v x : Nat} (y : Nat) (hxv : x ≠ v) (hx : x < K) :
    (fWF K v).subst x y = fWF K v :=
  FOFormula.subst_noop _ (fWF_usesVar hxv hx)

theorem fWF_subst_self {K x : Nat} (y : Nat) (hx : x < K) :
    (fWF K x).subst x y = fWF K y := by
  have h0 : K ≠ x := by omega
  have h1 : K + 1 ≠ x := by omega
  have h2 : K + 1 + 1 ≠ x := by omega
  have h3 : K + 1 + 2 ≠ x := by omega
  have h4 : K + 1 + 3 ≠ x := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.subst, h0, h1, h2, h3, h4]

/-! ## 3. Relativization -/

/-- `WF_K`-relativization. -/
def relK (K : Nat) (φ : FOFormula) : FOFormula := φ.relativize (fWF K)

/-- The relativized decoding of a code. -/
def cgbRel (K c : Nat) : FOFormula := relK K (cgbDec c)

theorem relK_hasBound {K x : Nat} (hx : x < K) :
    ∀ φ : FOFormula, (relK K φ).hasBound x = φ.hasBound x
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ => by
    have i1 := relK_hasBound hx φ
    have i2 := relK_hasBound hx ψ
    simp only [relK, FOFormula.relativize, FOFormula.hasBound] at *
    rw [i1, i2]
  | .all z φ => by
    have ih := relK_hasBound hx φ
    simp only [relK, FOFormula.relativize, FOFormula.hasBound] at *
    rw [ih, fWF_hasBound hx]; simp

theorem relK_hasFree {K v : Nat} (hv : v < K) :
    ∀ φ : FOFormula, φ.freshVar ≤ K → (relK K φ).hasFree v = φ.hasFree v
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .imp φ ψ, h => by
    simp only [FOFormula.freshVar] at h
    have i1 := relK_hasFree hv φ (by omega)
    have i2 := relK_hasFree hv ψ (by omega)
    simp only [relK, FOFormula.relativize, FOFormula.hasFree] at *
    rw [i1, i2]
  | .all z φ, h => by
    simp only [FOFormula.freshVar] at h
    have i1 := relK_hasFree hv φ (by omega)
    simp only [relK, FOFormula.relativize, FOFormula.hasFree] at *
    rw [i1]
    if hvz : v = z then
      subst hvz; simp
    else
      rw [fWF_hasFree hvz hv]; simp

theorem relK_subst {K x : Nat} (y : Nat) (hx : x < K) :
    ∀ φ : FOFormula, (relK K φ).subst x y = relK K (φ.subst x y)
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ => by
    have i1 := relK_subst y hx φ
    have i2 := relK_subst y hx ψ
    simp only [relK, FOFormula.relativize, FOFormula.subst] at *
    rw [i1, i2]
  | .all z φ => by
    have i1 := relK_subst y hx φ
    simp only [relK, FOFormula.relativize, FOFormula.subst] at *
    if hzx : z = x then
      rw [ite_eq_left hzx, ite_eq_left hzx]; rfl
    else
      rw [ite_eq_right hzx, ite_eq_right hzx]
      simp only [FOFormula.relativize]
      rw [fWF_subst_ne y (Ne.symm hzx) hx, i1]

theorem cgbRel_hasFree {K c v : Nat} (hc : c ≤ K) (hv : v < K) :
    (cgbRel K c).hasFree v = (cgbDec c).hasFree v :=
  relK_hasFree hv _ (Nat.le_trans (cgbDec_freshVar c) hc)

/-- `K`-shift of a relativized formula. -/
theorem relK_shift (kS : StagesKit) {K K' : Nat} :
    ∀ φ : FOFormula, φ.freshVar ≤ K → φ.freshVar ≤ K' →
      ND ZFAx [] (.iff (relK K φ) (relK K' φ))
  | .bot, _, _ => ND.iffRefl _
  | .eq _ _, _, _ => ND.iffRefl _
  | .mem _ _, _, _ => ND.iffRefl _
  | .imp φ ψ, h1, h2 => by
    simp only [FOFormula.freshVar] at h1 h2
    exact ND.impCongr (relK_shift kS φ (by omega) (by omega)) (relK_shift kS ψ (by omega)
      (by omega))
  | .all z φ, h1, h2 => by
    simp only [FOFormula.freshVar] at h1 h2
    exact ND.allCongr_nil (ND.impCongr (kS.shift [] K K' z (by omega) (by omega))
      (relK_shift kS φ (by omega) (by omega)))

theorem cgbRel_shift (kS : StagesKit) {K K' c : Nat} (hK : c ≤ K) (hK' : c ≤
    K') {Γ : List FOFormula} :
    ND ZFAx Γ (.iff (cgbRel K c) (cgbRel K' c)) :=
  ND.weakenNil (relK_shift kS _ (Nat.le_trans (cgbDec_freshVar c) hK)
    (Nat.le_trans (cgbDec_freshVar c) hK'))

theorem cgbRel_cI (K a b : Nat) : cgbRel K (cI a b) = .imp (cgbRel K a) (cgbRel K b) := by
  simp only [cgbRel, relK, cgbDec_cI, FOFormula.relativize]

/-- `cI` decodes to an implication (kept as an `iff` for the compiler interface). -/
theorem cgbRel_cI_iff (K a b : Nat) {Γ : List FOFormula} :
    ND ZFAx Γ (.iff (cgbRel K (cI a b)) (.imp (cgbRel K a) (cgbRel K b))) := by
  rw [cgbRel_cI]; exact ND.iffRefl _

theorem cgbRel_cQ (K x a : Nat) :
    cgbRel K (cQ x a) = .all x (.imp (fWF K x) (cgbRel K a)) := by
  simp only [cgbRel, relK, cgbDec_cQ, FOFormula.relativize]

theorem cgbRel_cM (K a b : Nat) : cgbRel K (cM a b) = .imp (.mem b a) .bot := by
  simp only [cgbRel, relK, cgbDec_cM, FOFormula.relativize]

theorem cgbRel_cE (K a b : Nat) : cgbRel K (cE a b) = .imp (.eq a b) .bot := by
  simp only [cgbRel, relK, cgbDec_cE, FOFormula.relativize]

theorem cgbRel_cF (K : Nat) : cgbRel K cF = .bot := by
  simp only [cgbRel, relK, cgbDec_cF, FOFormula.relativize]

theorem cgbRel_one (K : Nat) : cgbRel K 1 = .bot := by
  simp only [cgbRel, relK, cgbDec_one, FOFormula.relativize]

/-! ## 4. Contexts of `WF` Hypotheses -/

theorem ctxEquiv {Ax : FOFormula → Prop} {Γ₁ Γ₂ : List FOFormula} {φ : FOFormula}
    (heq : ∀ ψ, ψ ∈ Γ₁ → ND Ax Γ₂ ψ) (d : ND Ax Γ₁ φ) : ND Ax Γ₂ φ := by
  induction Γ₁ generalizing φ with
  | nil => exact ND.weakenNil d
  | cons a L ih =>
    exact .impE (ih (fun ψ hψ => heq ψ (List.Mem.tail _ hψ)) (.impI d)) (heq a (List.Mem.head _))

/-- Choice-free membership test on `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: L => natEq x y || memNat x L

theorem memNat_true {x : Nat} : ∀ {L : List Nat}, memNat x L = true → x ∈ L
  | [], h => by simp [memNat] at h
  | y :: L, h => by
    simp only [memNat, Bool.or_eq_true] at h
    cases h with
    | inl h => rw [natEq_eq_true.mp h]; exact List.Mem.head _
    | inr h => exact List.Mem.tail _ (memNat_true h)

theorem memNat_false {x : Nat} : ∀ {L : List Nat}, memNat x L = false → x ∉ L
  | [], _ => fun h => nomatch h
  | y :: L, h => by
    simp only [memNat, Bool.or_eq_false_iff] at h
    intro hm
    cases hm with
    | head => exact absurd (natEq_self x) (by rw [h.1]; exact Bool.noConfusion)
    | tail _ ht => exact memNat_false h.2 ht

theorem wfCtx_hasFree {K x : Nat} (hx : x < K) {L : List Nat} (hL : x ∉ L) :
    ∀ ψ ∈ L.map (fWF K), ψ.hasFree x = false := by
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨v, hv, rfl⟩
  exact fWF_hasFree (fun he => hL (he ▸ hv)) hx

/-- Discharge superfluous `WF` hypotheses on variables not free in the goal. -/
theorem ndDischarge (kS : StagesKit) {K : Nat} (S : List Nat) (θ : FOFormula) :
    ∀ (L : List Nat), (∀ v ∈ L, v < K) → (∀ v ∈ L, θ.hasFree v = true → v ∈ S) →
      ND ZFAx ((L ++ S).map (fWF K)) θ → ND ZFAx (S.map (fWF K)) θ
  | [], _, _, d => d
  | l :: L, hK, hS, d => by
    have hK' : ∀ v ∈ L, v < K := fun v hv => hK v (List.Mem.tail _ hv)
    have hS' : ∀ v ∈ L, θ.hasFree v = true → v ∈ S := fun v hv => hS v (List.Mem.tail _ hv)
    refine ndDischarge kS S θ L hK' hS' ?_
    have hl : l < K := hK l (List.Mem.head _)
    cases hm : memNat l (L ++ S) with
    | true =>
      have hmem : fWF K l ∈ (L ++ S).map (fWF K) := List.mem_map.mpr ⟨l, memNat_true hm, rfl⟩
      exact .weaken (fun ψ hψ => by
        cases hψ with
        | head => exact hmem
        | tail _ ht => exact ht) d
    | false =>
      have hnm := memNat_false hm
      have hθ : θ.hasFree l = false := by
        cases h : θ.hasFree l with
        | false => rfl
        | true => exact absurd (List.mem_append_right L (hS l (List.Mem.head _) h)) hnm
      exact ND.exE_free (wfCtx_hasFree hl hnm) hθ (kS.nonempty _ K l hl) d

/-- Shift a context of `WF` hypotheses between binder bases. -/
theorem wfCtx_shift (kS : StagesKit) {K K' : Nat} {S : List Nat} {φ : FOFormula}
    (hK : ∀ v ∈ S, v < K) (hK' : ∀ v ∈ S, v < K') (d : ND ZFAx (S.map (fWF K')) φ) :
    ND ZFAx (S.map (fWF K)) φ :=
  ctxEquiv (fun ψ hψ => by
    rcases List.mem_map.mp hψ with ⟨v, hv, rfl⟩
    exact .impE (ND.iffEL (kS.shift _ K K' v (hK v hv) (hK' v hv)))
      (.hyp (List.mem_map.mpr ⟨v, hv, rfl⟩))) d

end ConjectureMachines.Semantics.Zf173
