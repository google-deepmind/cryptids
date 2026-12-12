/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertBase
public import Cryptids.Semantics.PA.Zf173.InternalCGB2Compile
public import Cryptids.Semantics.PA.Zf157.Kit

/-!
# A definable fold over raw codes

Every code `c ≥ 4` is `4 * pairC u v + 4 + t` with a tag `t < 4`.  A `Recipe` gives the value
at codes `< 4` and combines, at a larger code, the tag, the two components and the values at
the two components.  The fold is a `TreeRecSpec`, hence a definable function of every model of
`PA`, and it satisfies the expected equations at `cIA`, `cQA`, `cMA`, `cEA`.
-/

@[expose] public section

noncomputable section

namespace ConjectureMachines.Semantics.PA.Zf157

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M
local notation "cI" => cIA (PAM M)
local notation "cQ" => cQA (PAM M)
local notation "cM" => cMA (PAM M)
local notation "cE" => cEA (PAM M)
local notation "cF" => cFA (PAM M)

/-! ## Decoding -/

/-- Tag of a code `≥ 4`. -/
def tagOf (c : PAM M) : PAM M := (c - 4) % 4

/-- First component of a code `≥ 4`. -/
def fstOf (c : PAM M) : PAM M := fstC (PAM M) ((c - 4) / 4)

/-- Second component of a code `≥ 4`. -/
def sndOf (c : PAM M) : PAM M := sndC (PAM M) ((c - 4) / 4)

theorem small_lt4 (n : ℕ) (h : n < 4) : ((n : ℕ) : PAM M) < 4 := by
  simpa using natCast_lt_iff (M := M).mpr h

theorem code_dec {c p r : PAM M} (hc : c = 4 * p + r + 4) (hr : r < 4) :
    4 ≤ c ∧ (c - 4) / 4 = p ∧ (c - 4) % 4 = r := by
  subst hc
  refine ⟨le_of_le_of_eq (le_add_right_pam 4 (4 * p + r)) (add_comm _ _), ?_⟩
  rw [add_sub_cancel_right_pam]
  exact (div_mod_eq_iff (a := 4 * p + r) (b := 4) (q := p) (r := r) hr).mpr rfl

theorem dec_cI (a b : PAM M) :
    4 ≤ cI a b ∧ tagOf (cI a b) = 0 ∧ fstOf (cI a b) = a ∧ sndOf (cI a b) = b := by
  obtain ⟨h4, hq, hr⟩ := code_dec (c := cI a b) (p := pairC (PAM M) a b) (r := 0)
    (by rw [cIA_pam_eqR]; ring) (by simpa using small_lt4 (M := M) 0 (by decide))
  refine ⟨h4, hr, ?_, ?_⟩
  · unfold fstOf; rw [hq, fstC_pairC_pam]
  · unfold sndOf; rw [hq, sndC_pairC_pam]

/-- `cQA x a` has the body `a` as first and the index `x` as second component. -/
theorem dec_cQ (x a : PAM M) :
    4 ≤ cQ x a ∧ tagOf (cQ x a) = 1 ∧ fstOf (cQ x a) = a ∧ sndOf (cQ x a) = x := by
  obtain ⟨h4, hq, hr⟩ := code_dec (c := cQ x a) (p := pairC (PAM M) a x) (r := 1)
    (by rw [cQA_pam_eqR]; ring) (by simpa using small_lt4 (M := M) 1 (by decide))
  refine ⟨h4, hr, ?_, ?_⟩
  · unfold fstOf; rw [hq, fstC_pairC_pam]
  · unfold sndOf; rw [hq, sndC_pairC_pam]

theorem dec_cM (a b : PAM M) :
    4 ≤ cM a b ∧ tagOf (cM a b) = 2 ∧ fstOf (cM a b) = a ∧ sndOf (cM a b) = b := by
  obtain ⟨h4, hq, hr⟩ := code_dec (c := cM a b) (p := pairC (PAM M) a b) (r := 2)
    (by rw [cMA_pam_eqR]; ring) (by simpa using small_lt4 (M := M) 2 (by decide))
  refine ⟨h4, hr, ?_, ?_⟩
  · unfold fstOf; rw [hq, fstC_pairC_pam]
  · unfold sndOf; rw [hq, sndC_pairC_pam]

theorem dec_cE (a b : PAM M) :
    4 ≤ cE a b ∧ tagOf (cE a b) = 3 ∧ fstOf (cE a b) = a ∧ sndOf (cE a b) = b := by
  obtain ⟨h4, hq, hr⟩ := code_dec (c := cE a b) (p := pairC (PAM M) a b) (r := 3)
    (by rw [cEA_pam_eqR]; ring) (by simpa using small_lt4 (M := M) 3 (by decide))
  refine ⟨h4, hr, ?_, ?_⟩
  · unfold fstOf; rw [hq, fstC_pairC_pam]
  · unfold sndOf; rw [hq, sndC_pairC_pam]

theorem fstOf_lt {c : PAM M} (hc : 4 ≤ c) : fstOf c < c := fstC_sub4_ltR hc

theorem sndOf_lt {c : PAM M} (hc : 4 ≤ c) : sndOf c < c := sndC_sub4_ltR hc

theorem paFun_tagOf {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => tagOf (f xs)) :=
  paFun_mod (paFun_sub hf (paFun_const 4)) (paFun_const 4)

theorem paFun_fstOf {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => fstOf (f xs)) :=
  paFunN_congr (fun _ => (fstC_pam_eq _).symm)
    (paFun_mUnpair_snd (paFun_div (paFun_sub hf (paFun_const 4)) (paFun_const 4)))

theorem paFun_sndOf {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => sndOf (f xs)) :=
  paFunN_congr (fun _ => (sndC_pam_eq _).symm)
    (paFun_mUnpair_fst (paFun_div (paFun_sub hf (paFun_const 4)) (paFun_const 4)))

/-! ## Recipes -/

/-- The data of a fold: `base arg c` for `c < 4` and
`node arg tag fst snd (value at fst) (value at snd)` for `c ≥ 4`. -/
structure Recipe (M : Type) [PAStructure M] [PAModel M] where
  base : PAM M → PAM M → PAM M
  node : PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M
  dbase : ∀ {k : ℕ} {f g : (Fin k → PAM M) → PAM M}, PAFunN k f → PAFunN k g →
    PAFunN k (fun xs => base (f xs) (g xs))
  dnode : ∀ {k : ℕ} {f0 f1 f2 f3 f4 f5 : (Fin k → PAM M) → PAM M}, PAFunN k f0 → PAFunN k f1 →
    PAFunN k f2 → PAFunN k f3 → PAFunN k f4 → PAFunN k f5 →
    PAFunN k (fun xs => node (f0 xs) (f1 xs) (f2 xs) (f3 xs) (f4 xs) (f5 xs))

namespace Recipe

variable (R : Recipe M)

def Step (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (c < 4 ∧ res = R.base arg c) ∨
  (4 ≤ c ∧ ∃ r₁ r₂ : PAM M, L (fstOf c) arg r₁ ∧ L (sndOf c) arg r₂ ∧
    res = R.node arg (tagOf c) (fstOf c) (sndOf c) r₁ r₂)

theorem Step_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res')
    (h : R.Step L₁ c arg res) : R.Step L₂ c arg res := by
  rcases h with h0 | ⟨hc, r₁, r₂, h1, h2, hr⟩
  · exact .inl h0
  · exact .inr ⟨hc, r₁, r₂, hm _ _ _ (fstOf_lt hc) h1, hm _ _ _ (sndOf_lt hc) h2, hr⟩

def spec : TreeRecSpec M where
  Step := R.Step
  mono := R.Step_mono
  det {L₁ L₂ c arg r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨hc0, hr1⟩ | ⟨hc, a₁, b₁, h11, h12, hr1⟩ <;>
    rcases hs2 with ⟨hc0', hr2⟩ | ⟨hc', a₂, b₂, h21, h22, hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0' (not_lt_of_ge hc)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstOf_lt hc) h11 h21
      have hb : b₁ = b₂ := hdet _ _ _ _ (sndOf_lt hc) h12 h22
      rw [hr1, hr2, ha, hb]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfk : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hp1 : PAFunN 3 (fun xs ↦ fstOf (entryC (fe xs))) := paFun_fstOf hfc
    have hp2 : PAFunN 3 (fun xs ↦ sndOf (entryC (fe xs))) := paFun_sndOf hfc
    have htg : PAFunN 3 (fun xs ↦ tagOf (entryC (fe xs))) := paFun_tagOf hfc
    have hd0 := paDef_and (paDef_lt hfc (paFun_const 4)) (paDef_eq hfr (R.dbase hfk hfc))
    have hdN := paDef_and (paDef_le (paFun_const 4) hfc)
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (R.dnode (paFun_weaken (paFun_weaken hfk)) (paFun_weaken (paFun_weaken htg))
              (paFun_weaken (paFun_weaken hp1)) (paFun_weaken (paFun_weaken hp2))
              (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [Step, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 hdN)
  step_ex c arg ih := by
    by_cases hc0 : c < 4
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := R.Step) R.Step_mono c arg (R.base arg c) (.inl ⟨hc0, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hc : 4 ≤ c := le_of_not_gt hc0
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstOf c) (fstOf_lt hc) arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (sndOf c) (sndOf_lt hc) arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := R.Step) R.Step_mono ht1 hl1 ht2 hl2 c arg
          (R.node arg (tagOf c) (fstOf c) (sndOf c) r1 r2) (fstOf_lt hc) (sndOf_lt hc)
          (fun _ l1 l2 ↦ .inr ⟨hc, r1, r2, l1, l2, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩

/-- The fold of the recipe at the code `c` with parameter `arg`. -/
def eval (arg c : PAM M) : PAM M := R.spec.eval c arg

theorem defEval {k : ℕ} {fa fc : (Fin k → PAM M) → PAM M} (ha : PAFunN k fa)
    (hc : PAFunN k fc) : PAFunN k (fun xs => R.eval (fa xs) (fc xs)) :=
  R.spec.paFun_app hc ha

theorem small (arg : PAM M) {c : PAM M} (hc : c < 4) : R.eval arg c = R.base arg c := by
  rcases R.spec.spec c arg with ⟨_, hr⟩ | ⟨h4, _⟩
  · exact hr
  · exact absurd hc (not_lt_of_ge h4)

theorem big (arg : PAM M) {c : PAM M} (hc : 4 ≤ c) :
    R.eval arg c = R.node arg (tagOf c) (fstOf c) (sndOf c) (R.eval arg (fstOf c))
      (R.eval arg (sndOf c)) := by
  rcases R.spec.spec c arg with ⟨h0, _⟩ | ⟨_, r₁, r₂, ⟨_, h1⟩, ⟨_, h2⟩, hr⟩
  · exact absurd h0 (not_lt_of_ge hc)
  · unfold eval
    rw [hr, h1, h2]

theorem imp (arg a b : PAM M) :
    R.eval arg (cI a b) = R.node arg 0 a b (R.eval arg a) (R.eval arg b) := by
  obtain ⟨h4, ht, hf, hs⟩ := dec_cI a b
  rw [R.big arg h4, ht, hf, hs]

theorem box (arg x a : PAM M) :
    R.eval arg (cQ x a) = R.node arg 1 a x (R.eval arg a) (R.eval arg x) := by
  obtain ⟨h4, ht, hf, hs⟩ := dec_cQ x a
  rw [R.big arg h4, ht, hf, hs]

theorem mem (arg a b : PAM M) :
    R.eval arg (cM a b) = R.node arg 2 a b (R.eval arg a) (R.eval arg b) := by
  obtain ⟨h4, ht, hf, hs⟩ := dec_cM a b
  rw [R.big arg h4, ht, hf, hs]

theorem eqn (arg a b : PAM M) :
    R.eval arg (cE a b) = R.node arg 3 a b (R.eval arg a) (R.eval arg b) := by
  obtain ⟨h4, ht, hf, hs⟩ := dec_cE a b
  rw [R.big arg h4, ht, hf, hs]

end Recipe

/-! ## Small numerals -/

theorem pnat_ne {a b : ℕ} (h : a ≠ b) : ((a : ℕ) : PAM M) ≠ ((b : ℕ) : PAM M) :=
  fun e => h (natCast_inj_pam.mp e)

theorem ne01 : (0 : PAM M) ≠ 1 := by
  simpa only [Nat.cast_zero, Nat.cast_one] using pnat_ne (M := M) (by decide : 0 ≠ 1)
theorem ne02 : (0 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pnat_ne (M := M) (by decide : 0 ≠ 2)
theorem ne03 : (0 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pnat_ne (M := M) (by decide : 0 ≠ 3)
theorem ne12 : (1 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pnat_ne (M := M) (by decide : 1 ≠ 2)
theorem ne13 : (1 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pnat_ne (M := M) (by decide : 1 ≠ 3)
theorem ne23 : (2 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_ofNat] using pnat_ne (M := M) (by decide : 2 ≠ 3)

theorem lt4_0 : (0 : PAM M) < 4 := by simpa using small_lt4 (M := M) 0 (by decide)
theorem lt4_1 : (1 : PAM M) < 4 := by simpa using small_lt4 (M := M) 1 (by decide)
theorem lt4_2 : (2 : PAM M) < 4 := by simpa using small_lt4 (M := M) 2 (by decide)
theorem lt4_3 : (3 : PAM M) < 4 := by simpa using small_lt4 (M := M) 3 (by decide)

/-- The four codes below `4`. -/
theorem small_cases {c : PAM M} (hc : c < 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  obtain ⟨n, hn, rfl⟩ := (lt_natCast_iff (n := 4)).mp (by simpa only [Nat.cast_ofNat] using hc)
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem four_le_cI (a b : PAM M) : 4 ≤ cI a b := (dec_cI a b).1
theorem four_le_cQ (x a : PAM M) : 4 ≤ cQ x a := (dec_cQ x a).1
theorem four_le_cM (a b : PAM M) : 4 ≤ cM a b := (dec_cM a b).1
theorem four_le_cE (a b : PAM M) : 4 ≤ cE a b := (dec_cE a b).1

/-! ## Shapes, injectivity of the constructors, induction -/

theorem tagOf_small {c : PAM M} (h : c < 4) : tagOf c = 0 := by
  unfold tagOf
  rw [sub_eq_zero_of_le_pam (le_of_lt h)]
  exact ((div_mod_eq_iff (a := (0 : PAM M)) (b := 4) (q := 0) (r := 0) lt4_0).mpr
    (by ring)).2

theorem code_shape {c : PAM M} (hc : 4 ≤ c) :
    (∃ a b, c = cI a b) ∨ (∃ x a, c = cQ x a) ∨ (∃ a b, c = cM a b) ∨ (∃ a b, c = cE a b) := by
  rcases code_casesA hc with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · exact .inl ⟨_, _, e⟩
  · exact .inr (.inl ⟨_, _, e⟩)
  · exact .inr (.inr (.inl ⟨_, _, e⟩))
  · exact .inr (.inr (.inr ⟨_, _, e⟩))

theorem cI_inj {a b a' b' : PAM M} (h : cI a b = cI a' b') : a = a' ∧ b = b' := by
  have h1 := (dec_cI a b).2.2
  rw [h] at h1
  exact ⟨h1.1.symm.trans (dec_cI a' b').2.2.1, h1.2.symm.trans (dec_cI a' b').2.2.2⟩

theorem cQ_inj {x a x' a' : PAM M} (h : cQ x a = cQ x' a') : x = x' ∧ a = a' := by
  have h1 := (dec_cQ x a).2.2
  rw [h] at h1
  exact ⟨h1.2.symm.trans (dec_cQ x' a').2.2.2, h1.1.symm.trans (dec_cQ x' a').2.2.1⟩

theorem cM_inj {a b a' b' : PAM M} (h : cM a b = cM a' b') : a = a' ∧ b = b' := by
  have h1 := (dec_cM a b).2.2
  rw [h] at h1
  exact ⟨h1.1.symm.trans (dec_cM a' b').2.2.1, h1.2.symm.trans (dec_cM a' b').2.2.2⟩

theorem cE_inj {a b a' b' : PAM M} (h : cE a b = cE a' b') : a = a' ∧ b = b' := by
  have h1 := (dec_cE a b).2.2
  rw [h] at h1
  exact ⟨h1.1.symm.trans (dec_cE a' b').2.2.1, h1.2.symm.trans (dec_cE a' b').2.2.2⟩

theorem lt_cI_left (a b : PAM M) : a < cI a b := by
  have h := fstOf_lt (four_le_cI a b)
  rwa [(dec_cI a b).2.2.1] at h

theorem lt_cI_right (a b : PAM M) : b < cI a b := by
  have h := sndOf_lt (four_le_cI a b)
  rwa [(dec_cI a b).2.2.2] at h

theorem lt_cQ_var (x a : PAM M) : x < cQ x a := by
  have h := sndOf_lt (four_le_cQ x a)
  rwa [(dec_cQ x a).2.2.2] at h

theorem lt_cQ_body (x a : PAM M) : a < cQ x a := by
  have h := fstOf_lt (four_le_cQ x a)
  rwa [(dec_cQ x a).2.2.1] at h

theorem lt_cM_left (a b : PAM M) : a < cM a b := by
  have h := fstOf_lt (four_le_cM a b)
  rwa [(dec_cM a b).2.2.1] at h

theorem lt_cM_right (a b : PAM M) : b < cM a b := by
  have h := sndOf_lt (four_le_cM a b)
  rwa [(dec_cM a b).2.2.2] at h

theorem lt_cE_left (a b : PAM M) : a < cE a b := by
  have h := fstOf_lt (four_le_cE a b)
  rwa [(dec_cE a b).2.2.1] at h

theorem lt_cE_right (a b : PAM M) : b < cE a b := by
  have h := sndOf_lt (four_le_cE a b)
  rwa [(dec_cE a b).2.2.2] at h

/-- Induction over codes with the induction hypothesis at both components of every node. -/
theorem code_ind {P : PAM M → Prop} (hP : PADef1 P) (h0 : ∀ c : PAM M, c < 4 → P c)
    (hI : ∀ a b : PAM M, P a → P b → P (cI a b))
    (hQ : ∀ x a : PAM M, P x → P a → P (cQ x a))
    (hM : ∀ a b : PAM M, P a → P b → P (cM a b))
    (hE : ∀ a b : PAM M, P a → P b → P (cE a b)) (c : PAM M) : P c := by
  refine strong_ind1 hP (fun c ih => ?_) c
  by_cases hc : c < 4
  · exact h0 c hc
  · rcases code_shape (le_of_not_gt hc) with ⟨a, b, rfl⟩ | ⟨x, a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · exact hI a b (ih a (lt_cI_left a b)) (ih b (lt_cI_right a b))
    · exact hQ x a (ih x (lt_cQ_var x a)) (ih a (lt_cQ_body x a))
    · exact hM a b (ih a (lt_cM_left a b)) (ih b (lt_cM_right a b))
    · exact hE a b (ih a (lt_cE_left a b)) (ih b (lt_cE_right a b))

end ConjectureMachines.Semantics.PA.Zf157
