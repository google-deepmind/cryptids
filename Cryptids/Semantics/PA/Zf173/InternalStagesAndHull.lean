/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.BridgeND
public import Cryptids.Semantics.PA.Zf173.HullP.ZFHull
public import Cryptids.Semantics.PA.Zf173.InternalCGB2Compile
public import Cryptids.Semantics.PA.Zf173.InternalNDToZF
public import Cryptids.Semantics.PA.Zf173.ZFAxARename

/-!
# `InternalStagesAndHull`: Internal `StagesKitA`, `HullWFStmtA`, and `CGB2 → ZF`

Provides inside every `[PAStructure M] [PAModel M]`:
1. `stagesKitA : StagesKitA M`, lifted from `Cryptids.Semantics.Zf173.stagesKit` via
   `nd_to_ndProvA_zfAx` and `ndProvA_rename` (`rBlockSwapA` + `rSwapsA`).
2. `hullWFStmtA : HullWFStmtA M`, lifted from `HullP.d_hull0` via `(P)`
   (`ndp_to_ndProvA_zfAx_instPred`) and 3 injective variable renamings `(R)`.
3. `cInconsistentA_to_mzfInconsistent : CInconsistentA (PAM M) → MZFInconsistent M`.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM

section Helpers
variable {M : Type} [PAStructure M] [PAModel M]

private theorem natCast_ne_pam' {a b : ℕ} (h : a ≠ b) : (a : PAM M) ≠ (b : PAM M) :=
  fun heq => h (natCast_inj_pam.mp heq)

private theorem natCast_lt_pam' {a b : ℕ} (h : a < b) : (a : PAM M) < (b : PAM M) :=
  natCast_lt_iff.mpr h

private theorem natCast_le_pam' {a b : ℕ} (h : a ≤ b) : (a : PAM M) ≤ (b : PAM M) :=
  natCast_le_iff.mpr h

omit [PAModel M] in
private theorem paDef_ne {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun xs ↦ f xs ≠ g xs) :=
  paDef_not (paDef_eq hf hg)

private theorem cast_add_eq_pam {a b : ℕ} {x y : PAM M}
    (hx : (a : PAM M) = x := by simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat])
    (hy : (b : PAM M) = y := by simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]) :
    ((a + b : ℕ) : PAM M) = x + y := by
  rw [Nat.cast_add, hx, hy]

private theorem ofNat_add_eq_pam {a b c : ℕ} {x y z : PAM M} (h : a + b = c)
    (hx : (a : PAM M) = x := by simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat])
    (hy : (b : PAM M) = y := by simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat])
    (hz : (c : PAM M) = z := by simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]) :
    x + y = z := by
  rw [← hx, ← hy, ← hz, ← Nat.cast_add, h]

private theorem lt_succ_pam (x : PAM M) : x < x + 1 := lt_succ_self_pam x

private theorem lt_add_pos_pam (a : PAM M) {b : PAM M} (hb : 0 < b) : a < a + b := by
  have h := add_lt_add_left_pam hb a
  rwa [add_zero] at h

private theorem add_lt_cast_pam (a : PAM M) {i j : ℕ} {x y : PAM M}
    (h : i < j)
    (hx : (i : PAM M) = x := by simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat])
    (hy : (j : PAM M) = y := by simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]) :
    a + x < a + y := by
  rw [← hx, ← hy]
  exact add_lt_add_left_pam (natCast_lt_pam' h) a

private theorem ndProvA_zf_rename (rArg Γ φ : PAM M) (hd : NDProvA (ZFAxA (M := M)) Γ φ) :
    NDProvA (ZFAxA (M := M)) (ctxMapRenameA rArg Γ) (renameA rArg φ) :=
  ndProvA_rename paDef_zfAxA paDef_zfAxA (fun r ψ hψ => ndProvA_rename_zfAx r ψ hψ) rArg Γ φ hd

/-! ## 1. `mkSwapListA` & Disjoint Swap-List Evaluation -/

noncomputable def mkSwapListA : List (PAM M × PAM M) → PAM M
  | [] => 0
  | (a, b) :: rest => fConsA (mPair a b) (mkSwapListA rest)

noncomputable def listSwapEval : List (PAM M × PAM M) → PAM M → PAM M
  | [], v => v
  | (a, b) :: rest, v => swap1A a b (listSwapEval rest v)

theorem swapListEval_mkSwapListA (ps : List (PAM M × PAM M)) (v : PAM M) :
    swapListEval (mkSwapListA ps) v = listSwapEval ps v := by
  induction ps with
  | nil => simp [mkSwapListA, listSwapEval, swapListEval_zero]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [mkSwapListA, listSwapEval, swapListEval_cons, mUnpair_mPair, ih]

def swapEndpoints (ps : List (PAM M × PAM M)) : List (PAM M) :=
  ps.map Prod.fst ++ ps.map Prod.snd

theorem listSwapEval_not_mem (ps : List (PAM M × PAM M)) {v : PAM M}
    (hv : v ∉ swapEndpoints ps) : listSwapEval ps v = v := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [swapEndpoints, List.map_cons, List.mem_append, List.mem_cons, not_or] at hv
    have hvrest : v ∉ swapEndpoints rest := by
      simp only [swapEndpoints, List.mem_append, not_or]
      exact ⟨hv.1.2, hv.2.2⟩
    rw [listSwapEval, ih hvrest, swap1A, ite_eq_right hv.1.1, ite_eq_right hv.2.1]

omit [PAStructure M] [PAModel M] in
private theorem nodup_swapEndpoints_tail {a b : PAM M} {rest : List (PAM M × PAM M)}
    (hnd : (swapEndpoints ((a, b) :: rest)).Nodup) : (swapEndpoints rest).Nodup := by
  simp only [swapEndpoints, List.map_cons, List.cons_append] at hnd
  have h1 := (List.nodup_cons.mp hnd).2
  unfold swapEndpoints
  rw [List.nodup_append] at h1 ⊢
  rcases h1 with ⟨hf, htl, hdisj⟩
  exact ⟨hf, (List.nodup_cons.mp htl).2,
    fun u hu1 v hv2 => hdisj u hu1 v (List.mem_cons_of_mem b hv2)⟩

omit [PAStructure M] [PAModel M] in
private theorem not_mem_swapEndpoints_snd_of_nodup {a b : PAM M} {rest : List (PAM M × PAM M)}
    (hnd : (swapEndpoints ((a, b) :: rest)).Nodup) : b ∉ swapEndpoints rest := by
  simp only [swapEndpoints, List.map_cons, List.cons_append] at hnd
  have h1 := (List.nodup_cons.mp hnd).2
  rw [List.nodup_append] at h1
  intro hmem
  rcases List.mem_append.mp hmem with hbf | hbs
  · exact (h1.2.2 b hbf b List.mem_cons_self) rfl
  · exact (List.nodup_cons.mp h1.2.1).1 hbs

theorem listSwapEval_fst : ∀ (ps : List (PAM M × PAM M)),
    (swapEndpoints ps).Nodup → ∀ p ∈ ps, listSwapEval ps p.1 = p.2
  | [], _, _, h => nomatch h
  | (a, b) :: rest, hnd, (x, y), hmem => by
    have hrest_nd := nodup_swapEndpoints_tail hnd
    have hbn := not_mem_swapEndpoints_snd_of_nodup hnd
    simp only [swapEndpoints, List.map_cons, List.cons_append, List.nodup_cons,
      List.mem_append, List.mem_cons, not_or] at hnd
    have han : a ∉ swapEndpoints rest := by
      simp only [swapEndpoints, List.mem_append, not_or]
      exact ⟨hnd.1.1, hnd.1.2.2⟩
    cases hmem with
    | head =>
      rw [listSwapEval, listSwapEval_not_mem rest han, swap1A, ite_eq_left rfl]
    | tail _ ht =>
      have ih := listSwapEval_fst rest hrest_nd (x, y) ht
      have hy_mem : y ∈ swapEndpoints rest :=
        List.mem_append.mpr (Or.inr (List.mem_map_of_mem ht))
      have hya : y ≠ a := fun h => han (h ▸ hy_mem)
      have hyb : y ≠ b := fun h => hbn (h ▸ hy_mem)
      rw [listSwapEval, ih, swap1A, ite_eq_right hya, ite_eq_right hyb]

theorem listSwapEval_snd : ∀ (ps : List (PAM M × PAM M)),
    (swapEndpoints ps).Nodup → ∀ p ∈ ps, listSwapEval ps p.2 = p.1
  | [], _, _, h => nomatch h
  | (a, b) :: rest, hnd, (x, y), hmem => by
    have hrest_nd := nodup_swapEndpoints_tail hnd
    have hbn := not_mem_swapEndpoints_snd_of_nodup hnd
    simp only [swapEndpoints, List.map_cons, List.cons_append, List.nodup_cons,
      List.mem_append, List.mem_cons, not_or] at hnd
    have hab : a ≠ b := hnd.1.2.1
    have han : a ∉ swapEndpoints rest := by
      simp only [swapEndpoints, List.mem_append, not_or]
      exact ⟨hnd.1.1, hnd.1.2.2⟩
    cases hmem with
    | head =>
      rw [listSwapEval, listSwapEval_not_mem rest hbn, swap1A, ite_eq_right (Ne.symm hab),
        ite_eq_left rfl]
    | tail _ ht =>
      have ih := listSwapEval_snd rest hrest_nd (x, y) ht
      have hx_mem : x ∈ swapEndpoints rest :=
        List.mem_append.mpr (Or.inl (List.mem_map_of_mem ht))
      have hxa : x ≠ a := fun h => han (h ▸ hx_mem)
      have hxb : x ≠ b := fun h => hbn (h ▸ hx_mem)
      rw [listSwapEval, ih, swap1A, ite_eq_right hxa, ite_eq_right hxb]

/-! ## 2. `renameA` Congruence / Composition & `substA` Commutativity -/

theorem fListRenameA_congr {r₁ r₂ c : PAM M}
    (h : ∀ v : PAM M, fListHasA v c ≠ 0 → rEval r₁ v = rEval r₂ v) :
    fListRenameA r₁ c = fListRenameA r₂ c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₁ r₂ : PAM M,
      (∀ v : PAM M, fListHasA v c₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      fListRenameA r₁ c₀ = fListRenameA r₂ c₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        (∀ v : PAM M, fListHasA v (xs 0) ≠ 0 → rEval (xs 1) v = rEval (xs 2) v) →
        fListRenameA (xs 1) (xs 0) = fListRenameA (xs 2) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_fListHasA (paFun_proj (Fin.last 3)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 1) (paFun_proj (Fin.last 3)))
                    (paFun_rEval (paFun_proj 2) (paFun_proj (Fin.last 3))))))
        (paDef_eq (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0))
                  (paFun_fListRenameA (paFun_proj 2) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₁ r₂ h ↦ ?_) c r₁ r₂ h
  by_cases hc : c₀ = 0
  · subst hc; simp [fListRenameA_zero]
  · have hc' := fConsA_eta hc
    rw [hc'] at h ⊢
    rw [fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₁ (fListHeadA c₀) = rEval r₂ (fListHeadA c₀) := by
      apply h
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have htl : fListRenameA r₁ (fListTailA c₀) = fListRenameA r₂ (fListTailA c₀) := by
      refine ih (fListTailA c₀) (fListTailA_lt hc) r₁ r₂ fun v hv => h v ?_
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff] at hz
      exact hv hz.2
    rw [hhd, htl]

theorem fListRenameA_comp {r₁ r₂ r₃ c : PAM M}
    (h : ∀ v : PAM M, fListHasA v c ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) :
    fListRenameA r₂ (fListRenameA r₁ c) = fListRenameA r₃ c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₁ r₂ r₃ : PAM M,
      (∀ v : PAM M, fListHasA v c₀ ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) →
      fListRenameA r₂ (fListRenameA r₁ c₀) = fListRenameA r₃ c₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        (∀ v : PAM M, fListHasA v (xs 0) ≠ 0 → rEval (xs 2) (rEval (xs 1) v) = rEval (xs 3) v) →
        fListRenameA (xs 2) (fListRenameA (xs 1) (xs 0)) = fListRenameA (xs 3) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_fListHasA (paFun_proj (Fin.last 4)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 2) (paFun_rEval (paFun_proj 1) (paFun_proj
            (Fin.last 4))))
                    (paFun_rEval (paFun_proj 3) (paFun_proj (Fin.last 4))))))
        (paDef_eq (paFun_fListRenameA (paFun_proj 2) (paFun_fListRenameA (paFun_proj 1)
          (paFun_proj 0)))
                  (paFun_fListRenameA (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ forall_congr' fun r₃' ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₁ r₂ r₃ h ↦ ?_) c r₁ r₂ r₃ h
  by_cases hc : c₀ = 0
  · subst hc; simp [fListRenameA_zero]
  · have hc' := fConsA_eta hc
    rw [hc'] at h ⊢
    rw [fListRenameA_cons, fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₂ (rEval r₁ (fListHeadA c₀)) = rEval r₃ (fListHeadA c₀) := by
      apply h
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have htl : fListRenameA r₂ (fListRenameA r₁ (fListTailA c₀)) =
      fListRenameA r₃ (fListTailA c₀) := by
      refine ih (fListTailA c₀) (fListTailA_lt hc) r₁ r₂ r₃ fun v hv => h v ?_
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff] at hz
      exact hv hz.2
    rw [hhd, htl]

theorem renameA_congr {r₁ r₂ φ : PAM M}
    (h : ∀ v : PAM M, usesVarA v φ ≠ 0 → rEval r₁ v = rEval r₂ v) :
    renameA r₁ φ = renameA r₂ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₁ r₂ : PAM M,
      (∀ v : PAM M, usesVarA v φ₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      renameA r₁ φ₀ = renameA r₂ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        (∀ v : PAM M, usesVarA v (xs 0) ≠ 0 → rEval (xs 1) v = rEval (xs 2) v) →
        renameA (xs 1) (xs 0) = renameA (xs 2) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_usesVarA (paFun_proj (Fin.last 3)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 1) (paFun_proj (Fin.last 3)))
                    (paFun_rEval (paFun_proj 2) (paFun_proj (Fin.last 3))))))
        (paDef_eq (paFun_renameA (paFun_proj 1) (paFun_proj 0))
                  (paFun_renameA (paFun_proj 2) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₁ r₂ h ↦ ?_) φ r₁ r₂ h
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [heq] at h ⊢
    rw [renameA_eq, renameA_eq]
    have h1 : rEval r₁ (fArg1A c) = rEval r₂ (fArg1A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₁ (fArg2A c) = rEval r₂ (fArg2A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hmem] at h ⊢
    rw [renameA_mem, renameA_mem]
    have h1 : rEval r₁ (fArg1A c) = rEval r₂ (fArg1A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₁ (fArg2A c) = rEval r₂ (fArg2A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hpred] at h ⊢
    rw [renameA_pred, renameA_pred]
    congr 1
    refine fListRenameA_congr fun v hv => h v ?_
    rw [usesVarA_pred]; exact hv
  · have hlt1 : fArg1A c < c := by
      have := lt_fImpA_left (fArg1A c) (fArg2A c); rwa [← himp] at this
    have hlt2 : fArg2A c < c := by
      have := lt_fImpA_right (fArg1A c) (fArg2A c); rwa [← himp] at this
    rw [himp] at h ⊢
    rw [renameA_imp, renameA_imp]
    have h1 : renameA r₁ (fArg1A c) = renameA r₂ (fArg1A c) := by
      refine ih _ hlt1 r₁ r₂ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.1
    have h2 : renameA r₁ (fArg2A c) = renameA r₂ (fArg2A c) := by
      refine ih _ hlt2 r₁ r₂ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [h1, h2]
  · have hlt : fArg2A c < c := by
      have := lt_fAllA_right (fArg1A c) (fArg2A c); rwa [← hall] at this
    rw [hall] at h ⊢
    rw [renameA_all, renameA_all]
    have hx : rEval r₁ (fArg1A c) = rEval r₂ (fArg1A c) := by
      apply h; rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff] at hz; exact hz.1 rfl
    have hb : renameA r₁ (fArg2A c) = renameA r₂ (fArg2A c) := by
      refine ih _ hlt r₁ r₂ fun v hv => h v ?_
      rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [hx, hb]

theorem renameA_comp {r₁ r₂ r₃ φ : PAM M}
    (h : ∀ v : PAM M, usesVarA v φ ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) :
    renameA r₂ (renameA r₁ φ) = renameA r₃ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₁ r₂ r₃ : PAM M,
      (∀ v : PAM M, usesVarA v φ₀ ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) →
      renameA r₂ (renameA r₁ φ₀) = renameA r₃ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        (∀ v : PAM M, usesVarA v (xs 0) ≠ 0 → rEval (xs 2) (rEval (xs 1) v) = rEval (xs 3) v) →
        renameA (xs 2) (renameA (xs 1) (xs 0)) = renameA (xs 3) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_usesVarA (paFun_proj (Fin.last 4)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 2) (paFun_rEval (paFun_proj 1) (paFun_proj
            (Fin.last 4))))
                    (paFun_rEval (paFun_proj 3) (paFun_proj (Fin.last 4))))))
        (paDef_eq (paFun_renameA (paFun_proj 2) (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
                  (paFun_renameA (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ forall_congr' fun r₃' ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₁ r₂ r₃ h ↦ ?_) φ r₁ r₂ r₃ h
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [heq] at h ⊢
    rw [renameA_eq, renameA_eq, renameA_eq]
    have h1 : rEval r₂ (rEval r₁ (fArg1A c)) = rEval r₃ (fArg1A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₂ (rEval r₁ (fArg2A c)) = rEval r₃ (fArg2A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hmem] at h ⊢
    rw [renameA_mem, renameA_mem, renameA_mem]
    have h1 : rEval r₂ (rEval r₁ (fArg1A c)) = rEval r₃ (fArg1A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₂ (rEval r₁ (fArg2A c)) = rEval r₃ (fArg2A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hpred] at h ⊢
    rw [renameA_pred, renameA_pred, renameA_pred]
    congr 1
    refine fListRenameA_comp fun v hv => h v ?_
    rw [usesVarA_pred]; exact hv
  · have hlt1 : fArg1A c < c := by
      have := lt_fImpA_left (fArg1A c) (fArg2A c); rwa [← himp] at this
    have hlt2 : fArg2A c < c := by
      have := lt_fImpA_right (fArg1A c) (fArg2A c); rwa [← himp] at this
    rw [himp] at h ⊢
    rw [renameA_imp, renameA_imp, renameA_imp]
    have h1 : renameA r₂ (renameA r₁ (fArg1A c)) = renameA r₃ (fArg1A c) := by
      refine ih _ hlt1 r₁ r₂ r₃ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.1
    have h2 : renameA r₂ (renameA r₁ (fArg2A c)) = renameA r₃ (fArg2A c) := by
      refine ih _ hlt2 r₁ r₂ r₃ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [h1, h2]
  · have hlt : fArg2A c < c := by
      have := lt_fAllA_right (fArg1A c) (fArg2A c); rwa [← hall] at this
    rw [hall] at h ⊢
    rw [renameA_all, renameA_all, renameA_all]
    have hx : rEval r₂ (rEval r₁ (fArg1A c)) = rEval r₃ (fArg1A c) := by
      apply h; rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff] at hz; exact hz.1 rfl
    have hb : renameA r₂ (renameA r₁ (fArg2A c)) = renameA r₃ (fArg2A c) := by
      refine ih _ hlt r₁ r₂ r₃ fun v hv => h v ?_
      rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [hx, hb]

theorem renameA_eq_self {r φ : PAM M}
    (h : ∀ v : PAM M, usesVarA v φ ≠ 0 → rEval r v = v) : renameA r φ = φ := by
  have hc := renameA_congr (r₁ := r) (r₂ := 0) (φ := φ) fun v hv => by
    rw [rEval_zero]; exact h v hv
  rwa [renameA_zero] at hc

theorem subst2A_eq_seq {d h x y φ : PAM M} (hdh : d ≠ h) (hxh : x ≠ h) :
    subst2A d h x y φ = substA h y (substA d x φ) := by
  let z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have hzd : d < z := lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
    (lt_succ_pam _)) (le_max_right _ _)
  have hzh : h < z := lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
    (lt_succ_pam _)) (le_max_right _ _)
  have hzx : x < z := lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_succ_pam _)) (le_max_right _ _)
  have huz : usesVarA z φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have huz' : usesVarA z (substA d x φ) = 0 := by
    by_cases hdx : hasFreeA d φ = 0
    · rwa [substA_noop hdx]
    · rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
      have hfu : hasFreeA z φ = 0 := hasFreeA_eq_zero_of_usesVarA huz
      have hbu : hasBoundA z φ = 0 := hasBoundA_eq_zero_of_usesVarA huz
      rw [hasFreeA_substA_ne (ne_of_gt hzd) (ne_of_gt hzx), hasBoundA_substA]
      exact ⟨hfu, hbu⟩
  unfold subst2A; dsimp only
  rw [substA_comm hdh.symm hxh.symm (ne_of_gt hzd), substA_cancel huz']

/-! ## 3. Formula Translation Matches & `StagesKitA` -/

private theorem foFormulaToA_fSub (K a b : ℕ) :
    foFormulaToA (ConjectureMachines.Semantics.Zf173.fSub K a b) =
      fSubA (K : PAM M) (a : PAM M) (b : PAM M) := by
  simp only [ConjectureMachines.Semantics.Zf173.fSub, foFormulaToA, fSubA]

private theorem foFormulaToA_fRegOn (K h : ℕ) :
    foFormulaToA (ConjectureMachines.Semantics.Zf173.fRegOn K h) =
      fRegOnA (K : PAM M) (h : PAM M) := by
  simp only [ConjectureMachines.Semantics.Zf173.fRegOn, FOFormula.ex, FOFormula.and, FOFormula.not,
    foFormulaToA, foFormulaToA_fSub, fRegOnA, fExA, fAndA, fNegA, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]

private theorem foFormulaToA_fIsHier (K h : ℕ) :
    foFormulaToA (ConjectureMachines.Semantics.Zf173.fIsHier K h) =
      fIsHierA (K : PAM M) (h : PAM M) := by
  simp only [ConjectureMachines.Semantics.Zf173.fIsHier, FOFormula.ex, FOFormula.and, FOFormula.not,
    FOFormula.iff, foFormulaToA, foFormulaToA_fRegOn, foFormulaToA_fSub, fIsHierA,
    fExA, fAndA, fNegA, fIffA, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

private theorem foFormulaToA_fWF (K x : ℕ) :
    foFormulaToA (ConjectureMachines.Semantics.Zf173.fWF K x) =
      fWFA (K : PAM M) (x : PAM M) := by
  simp only [ConjectureMachines.Semantics.Zf173.fWF, FOFormula.ex, FOFormula.and, FOFormula.not,
    foFormulaToA, foFormulaToA_fIsHier, fWFA, fExA, fAndA, fNegA, Nat.cast_add, Nat.cast_one]

@[simp] private theorem renameA_fSubA (r K a b : PAM M) :
    renameA r (fSubA K a b) = fSubA (rEval r K) (rEval r a) (rEval r b) := by
  simp only [fSubA, renameA_all, renameA_imp, renameA_mem]

private theorem renameA_fRegOnA_of_shift {r K h K' : PAM M}
    (h0 : rEval r K = K') (h1 : rEval r (K + 1) = K' + 1) (h2 : rEval r (K + 2) = K' + 2) :
    renameA r (fRegOnA K h) = fRegOnA K' (rEval r h) := by
  simp only [fRegOnA, fExA, fAndA, fNegA, renameA_all, renameA_imp, renameA_bot,
    renameA_mem, renameA_fSubA, h0, h1, h2]

private theorem renameA_fIsHierA_of_shift {r K h K' : PAM M}
    (h0 : rEval r K = K') (h1 : rEval r (K + 1) = K' + 1) (h2 : rEval r (K + 2) = K' + 2)
    (h3 : rEval r (K + 3) = K' + 3) :
    renameA r (fIsHierA K h) = fIsHierA K' (rEval r h) := by
  simp only [fIsHierA, fExA, fAndA, fNegA, fIffA, renameA_all, renameA_imp, renameA_bot,
    renameA_mem, renameA_fSubA, renameA_fRegOnA_of_shift h0 h1 h2, h0, h1, h2, h3]

private theorem renameA_fWFA_of_shift {r K x K' : PAM M}
    (h0 : rEval r K = K') (h1 : rEval r (K + 1) = K' + 1) (h2 : rEval r (K + 2) = K' + 2)
    (h3 : rEval r (K + 3) = K' + 3) (h4 : rEval r (K + 4) = K' + 4) :
    renameA r (fWFA K x) = fWFA K' (rEval r x) := by
  have h1' : rEval r ((K + 1) + 1) = (K' + 1) + 1 := by
    rw [show (K + 1 : PAM M) + 1 = K + 2 from by ring,
      show (K' + 1 : PAM M) + 1 = K' + 2 from by ring]; exact h2
  have h2' : rEval r ((K + 1) + 2) = (K' + 1) + 2 := by
    rw [show (K + 1 : PAM M) + 2 = K + 3 from by ring,
      show (K' + 1 : PAM M) + 2 = K' + 3 from by ring]; exact h3
  have h3' : rEval r ((K + 1) + 3) = (K' + 1) + 3 := by
    rw [show (K + 1 : PAM M) + 3 = K + 4 from by ring,
      show (K' + 1 : PAM M) + 3 = K' + 4 from by ring]; exact h4
  simp only [fWFA, fExA, fAndA, fNegA, renameA_all, renameA_imp, renameA_bot, renameA_mem,
    renameA_fIsHierA_of_shift h1 h1' h2' h3', h0, h1]

@[simp] private theorem renameA_fNegA (r φ : PAM M) : renameA r (fNegA φ) = fNegA (renameA r φ) :=
  by
  simp only [fNegA, renameA_imp, renameA_bot]

@[simp] private theorem renameA_fAndA (r φ ψ : PAM M) :
    renameA r (fAndA φ ψ) = fAndA (renameA r φ) (renameA r ψ) := by
  simp only [fAndA, renameA_fNegA, renameA_imp]

@[simp] private theorem renameA_fIffA (r φ ψ : PAM M) :
    renameA r (fIffA φ ψ) = fIffA (renameA r φ) (renameA r ψ) := by
  simp only [fIffA, renameA_fAndA, renameA_imp]

@[simp] private theorem renameA_fExA (r x φ : PAM M) :
    renameA r (fExA x φ) = fExA (rEval r x) (renameA r φ) := by
  simp only [fExA, renameA_fNegA, renameA_all]

private theorem renameA_psi2A (r ψ d h u p : PAM M) :
    renameA r (psi2A ψ d h u p) =
      psi2A (renameA r ψ) (rEval r d) (rEval r h) (rEval r u) (rEval r p) := by
  simp only [psi2A, renameA_substA]

private theorem renameA_hullClosA_of_shift {r K ψ d h C u p w K' : PAM M}
    (h0 : rEval r K = K') (h1 : rEval r (K + 1) = K' + 1) (h2 : rEval r (K + 2) = K' + 2)
    (h3 : rEval r (K + 3) = K' + 3) (h4 : rEval r (K + 4) = K' + 4) :
    renameA r (hullClosA K ψ d h C u p w) =
      hullClosA K' (renameA r ψ) (rEval r d) (rEval r h) (rEval r C)
        (rEval r u) (rEval r p) (rEval r w) := by
  simp only [hullClosA, renameA_all, renameA_imp, renameA_mem, renameA_fAndA, renameA_fExA,
    renameA_fSubA, renameA_fWFA_of_shift h0 h1 h2 h3 h4, renameA_psi2A, h0]

private theorem renameA_hullSeedA_of_shift {r K ψ d C w K' : PAM M}
    (h0 : rEval r K = K') (h1 : rEval r (K + 1) = K' + 1) (h2 : rEval r (K + 2) = K' + 2)
    (h3 : rEval r (K + 3) = K' + 3) (h4 : rEval r (K + 4) = K' + 4) :
    renameA r (hullSeedA K ψ d C w) =
      hullSeedA K' (renameA r ψ) (rEval r d) (rEval r C) (rEval r w) := by
  simp only [hullSeedA, renameA_imp, renameA_fExA, renameA_fAndA, renameA_mem, renameA_substA,
    renameA_fWFA_of_shift h0 h1 h2 h3 h4]

private theorem blockSwapA_low {len a b v : PAM M} (hle : a + len ≤ b)
    (h1 : a ≤ v) (h2 : v < a + len) : blockSwapA len a b v = b + (v - a) := by
  simp [blockSwapA, hle, h1, h2]

private theorem blockSwapA_zero_low {len S v : PAM M} (hle : len ≤ S) (hv : v < len) :
    blockSwapA len 0 S v = S + v := by
  have h0v : (0 : PAM M) ≤ v := zero_le_pam v
  have hle' : (0 : PAM M) + len ≤ S := by simpa [zero_add] using hle
  have hv' : v < (0 : PAM M) + len := by simpa [zero_add] using hv
  have hv0 : v - 0 = v := (sub_eq_iff_eq_add_pam h0v).mpr (zero_add v).symm
  rw [blockSwapA_low hle' h0v hv', hv0]

private theorem blockSwapA_zero_high {len S v : PAM M} (hle : len ≤ S)
    (h1 : S ≤ v) (h2 : v < S + len) : blockSwapA len 0 S v = v - S := by
  have hnot : ¬ ((0 : PAM M) ≤ v ∧ v < len) := by
    intro h
    exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le h.2 hle)) (lt_irrefl S)
  simp only [blockSwapA, zero_add, hle, ↓reduceIte, hnot, h1, h2, and_self]

private theorem blockSwapA_mid {len S v : PAM M} (hle : len ≤ S) (h1 : len ≤ v) (h2 : v < S) :
    blockSwapA len 0 S v = v := by
  have hn1 : ¬ ((0 : PAM M) ≤ v ∧ v < len) := by
    intro h; exact not_lt_of_ge h1 h.2
  have hn2 : ¬ (S ≤ v ∧ v < S + len) := by
    intro h; exact not_lt_of_ge h.1 h2
  simp only [blockSwapA, zero_add, hle, ↓reduceIte, hn1, hn2]

private theorem blockSwapA_eq_self {len a b v : PAM M}
    (h1 : ¬ (a ≤ v ∧ v < a + len)) (h2 : ¬ (b ≤ v ∧ v < b + len)) :
    blockSwapA len a b v = v := by
  unfold blockSwapA
  by_cases hle : a + len ≤ b
  · simp only [hle, ↓reduceIte, h1, h2]
  · simp only [hle, ↓reduceIte]

private theorem blockSwapA_zero_ge {len S v : PAM M} (hle : len ≤ S) (h : S + len ≤ v) :
    blockSwapA len 0 S v = v := by
  refine blockSwapA_eq_self ?_ ?_
  · intro hv
    have hlt : v < S := lt_of_lt_of_le (by simpa [zero_add] using hv.2) hle
    exact not_lt_of_ge (le_trans (le_add_right_pam S len) h) hlt
  · intro hv; exact not_lt_of_ge h hv.2

private theorem nodup_swapEndpoints_split {ps : List (PAM M × PAM M)} {S : PAM M}
    (hL : (ps.map Prod.fst).Nodup) (hR : (ps.map Prod.snd).Nodup)
    (hLge : ∀ x ∈ ps.map Prod.fst, S ≤ x)
    (hRlt : ∀ y ∈ ps.map Prod.snd, y < S) :
    (swapEndpoints ps).Nodup := by
  rw [swapEndpoints, List.nodup_append]
  refine ⟨hL, hR, fun x hx1 y hy2 heq => ?_⟩
  subst heq
  exact not_lt_of_ge (hLge x hx1) (hRlt x hy2)

private def adjLt : List (PAM M) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ adjLt (y :: rest)

private theorem nodup_of_pairwise_lt :
    ∀ {l : List (PAM M)}, l.Pairwise (· < ·) → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hpw => by
    rw [List.pairwise_cons] at hpw
    exact List.nodup_cons.mpr ⟨fun hmem => absurd (hpw.1 x hmem) (lt_irrefl x),
      nodup_of_pairwise_lt hpw.2⟩

private theorem pairwise_lt_of_adjLt : ∀ {l : List (PAM M)}, adjLt l → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, ⟨hxy, hrest⟩ => by
    have hpw := pairwise_lt_of_adjLt hrest
    rw [List.pairwise_cons]
    exact ⟨fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact lt_trans hxy ((List.pairwise_cons.mp hpw).1 z hmem), hpw⟩

private theorem nodup_of_adjLt {l : List (PAM M)} (h : adjLt l) : l.Nodup :=
  nodup_of_pairwise_lt (pairwise_lt_of_adjLt h)

private theorem add_lt_add_right_pam' {a b c : PAM M} (h : a < b) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left_pam h c

private theorem add_lt_pam_nat {a : PAM M} {i j : ℕ} (h : i < j) :
    a + (i : PAM M) < a + (j : PAM M) :=
  add_lt_add_left_pam (natCast_lt_pam' h) a

private theorem wfShift_to_M0 {K M₀ x : PAM M} (hxK : x < K) (hKM : K + 5 ≤ M₀) :
    NDProvA (ZFAxA (M := M)) 0 (fIffA (fWFA K x) (fWFA M₀ x)) := by
  have d0 : ConjectureMachines.Zf173.Logic.ND ConjectureMachines.Semantics.Zf173.ZFAx []
      (.iff (ConjectureMachines.Semantics.Zf173.fWF 10 0)
            (ConjectureMachines.Semantics.Zf173.fWF 20 0)) :=
    (ConjectureMachines.Semantics.Zf173.stagesKit
      ConjectureMachines.Semantics.Zf173.basicSetsKit).shift [] 10 20 0 (by decide) (by decide)
  have hA0 : NDProvA (ZFAxA (M := M)) 0 (fIffA (fWFA (10 : PAM M) 0) (fWFA 20 0)) := by
    have hraw := nd_to_ndProvA_zfAx (M := M) d0
    simpa only [ctxToA, foFormulaToA, foFormulaToA_fWF, FOFormula.iff, FOFormula.and, FOFormula.not,
      fIffA, fAndA, fNegA, Nat.cast_zero, Nat.cast_ofNat] using hraw
  let S : PAM M := max (M₀ + 5) 30
  have h25S : (25 : PAM M) ≤ S :=
    le_trans (natCast_le_pam' (by decide : 25 ≤ 30)) (le_max_right _ _)
  have hM5S : M₀ + 5 ≤ S := le_max_left _ _
  have hb {v : PAM M} (hv : v < 25) : rEval (rBlockSwapA (25 : PAM M) 0 S) v = S + v := by
    rw [rEval_rBlockSwapA]
    exact blockSwapA_zero_low h25S hv
  have hlt25 : ∀ {k : ℕ} {v : PAM M}, k < 25 →
      ((k : ℕ) : PAM M) = v → v < (25 : PAM M) := by
    intro k v hk hkv; rw [← hkv]; exact natCast_lt_pam' hk
  have h1 := ndProvA_zf_rename (rBlockSwapA 25 0 S) 0 _ hA0
  have h1_lhs : renameA (rBlockSwapA 25 0 S) (fWFA (10 : PAM M) 0) = fWFA (S + 10) S :=
    (renameA_fWFA_of_shift
      (hb (hlt25 (k := 10) (by decide) Nat.cast_ofNat))
      ((hb (hlt25 (k := 11) (by decide) (cast_add_eq_pam (a := 10) (b := 1)))).trans (by ring))
      ((hb (hlt25 (k := 12) (by decide) (cast_add_eq_pam (a := 10) (b := 2)))).trans (by ring))
      ((hb (hlt25 (k := 13) (by decide) (cast_add_eq_pam (a := 10) (b := 3)))).trans (by ring))
      ((hb (hlt25 (k := 14) (by decide) (cast_add_eq_pam (a := 10) (b := 4)))).trans (by ring)))
    |>.trans (by rw [hb (hlt25 (k := 0) (by decide) Nat.cast_zero), add_zero])
  have h1_rhs : renameA (rBlockSwapA 25 0 S) (fWFA (20 : PAM M) 0) = fWFA (S + 20) S :=
    (renameA_fWFA_of_shift
      (hb (hlt25 (k := 20) (by decide) Nat.cast_ofNat))
      ((hb (hlt25 (k := 21) (by decide) (cast_add_eq_pam (a := 20) (b := 1)))).trans (by ring))
      ((hb (hlt25 (k := 22) (by decide) (cast_add_eq_pam (a := 20) (b := 2)))).trans (by ring))
      ((hb (hlt25 (k := 23) (by decide) (cast_add_eq_pam (a := 20) (b := 3)))).trans (by ring))
      ((hb (hlt25 (k := 24) (by decide) (cast_add_eq_pam (a := 20) (b := 4)))).trans (by ring)))
    |>.trans (by rw [hb (hlt25 (k := 0) (by decide) Nat.cast_zero), add_zero])
  simp only [ctxMapRenameA_zero, renameA_fIffA, h1_lhs, h1_rhs] at h1
  let ps : List (PAM M × PAM M) :=
    [(S, x), (S + 10, K), (S + 11, K + 1), (S + 12, K + 2), (S + 13, K + 3), (S + 14, K + 4),
     (S + 20, M₀), (S + 21, M₀ + 1), (S + 22, M₀ + 2), (S + 23, M₀ + 3), (S + 24, M₀ + 4)]
  have hL : (ps.map Prod.fst).Nodup := by
    refine nodup_of_adjLt ?_
    simp only [ps, List.map_cons, List.map_nil, adjLt]
    exact ⟨lt_add_pos_pam S (natCast_lt_pam' (by decide : 0 < 10)),
      add_lt_cast_pam S (i := 10) (j := 11) (by decide),
      add_lt_cast_pam S (i := 11) (j := 12) (by decide),
      add_lt_cast_pam S (i := 12) (j := 13) (by decide),
      add_lt_cast_pam S (i := 13) (j := 14) (by decide),
      add_lt_cast_pam S (i := 14) (j := 20) (by decide),
      add_lt_cast_pam S (i := 20) (j := 21) (by decide),
      add_lt_cast_pam S (i := 21) (j := 22) (by decide),
      add_lt_cast_pam S (i := 22) (j := 23) (by decide),
      add_lt_cast_pam S (i := 23) (j := 24) (by decide), trivial⟩
  have hK4M : K + 4 < M₀ := lt_of_lt_of_le (add_lt_cast_pam K (i := 4) (j := 5) (by decide)) hKM
  have hR : (ps.map Prod.snd).Nodup := by
    refine nodup_of_adjLt ?_
    simp only [ps, List.map_cons, List.map_nil, adjLt]
    exact ⟨hxK, lt_add_pos_pam K zero_lt_one_pam,
      add_lt_cast_pam K (i := 1) (j := 2) (by decide),
      add_lt_cast_pam K (i := 2) (j := 3) (by decide),
      add_lt_cast_pam K (i := 3) (j := 4) (by decide), hK4M,
      lt_add_pos_pam M₀ zero_lt_one_pam,
      add_lt_cast_pam M₀ (i := 1) (j := 2) (by decide),
      add_lt_cast_pam M₀ (i := 2) (j := 3) (by decide),
      add_lt_cast_pam M₀ (i := 3) (j := 4) (by decide), trivial⟩
  have hLge : ∀ u ∈ ps.map Prod.fst, S ≤ u := by
    intro u hu
    simp only [ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact le_rfl | exact le_add_right_pam _ _
  have hRlt : ∀ u ∈ ps.map Prod.snd, u < S := by
    intro u hu
    have hM5 : M₀ + 4 < S := lt_of_lt_of_le (add_lt_cast_pam M₀ (i := 4) (j := 5) (by decide)) hM5S
    have hM3 : M₀ + 3 < S := lt_trans (add_lt_cast_pam M₀ (i := 3) (j := 4) (by decide)) hM5
    have hM2 : M₀ + 2 < S := lt_trans (add_lt_cast_pam M₀ (i := 2) (j := 3) (by decide)) hM3
    have hM1 : M₀ + 1 < S := lt_trans (add_lt_cast_pam M₀ (i := 1) (j := 2) (by decide)) hM2
    have hM0 : M₀ < S := lt_trans (lt_add_pos_pam M₀ zero_lt_one_pam) hM1
    have hK4 : K + 4 < S := lt_trans hK4M hM0
    have hK3 : K + 3 < S := lt_trans (add_lt_cast_pam K (i := 3) (j := 4) (by decide)) hK4
    have hK2 : K + 2 < S := lt_trans (add_lt_cast_pam K (i := 2) (j := 3) (by decide)) hK3
    have hK1 : K + 1 < S := lt_trans (add_lt_cast_pam K (i := 1) (j := 2) (by decide)) hK2
    have hK0 : K < S := lt_trans (lt_add_pos_pam K zero_lt_one_pam) hK1
    simp only [ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact lt_trans hxK hK0 | assumption
  have hnd := nodup_swapEndpoints_split hL hR hLge hRlt
  have hsw (a b : PAM M) (hm : (a, b) ∈ ps) : rEval (rSwapsA (mkSwapListA ps)) a = b := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]; exact listSwapEval_fst ps hnd (a, b) hm
  have h2 := ndProvA_zf_rename (rSwapsA (mkSwapListA ps)) 0 _ h1
  have h2_lhs : renameA (rSwapsA (mkSwapListA ps)) (fWFA (S + 10) S) = fWFA K x :=
    (renameA_fWFA_of_shift
      (hsw (S + 10) K (by simp [ps]))
      (by rw [show (S + 10 : PAM M) + 1 = S + 11 from by ring]; exact hsw (S + 11) (K + 1) (by
        simp [ps]))
      (by rw [show (S + 10 : PAM M) + 2 = S + 12 from by ring]; exact hsw (S + 12) (K + 2) (by
        simp [ps]))
      (by rw [show (S + 10 : PAM M) + 3 = S + 13 from by ring]; exact hsw (S + 13) (K + 3) (by
        simp [ps]))
      (by rw [show (S + 10 : PAM M) + 4 = S + 14 from by ring]; exact hsw (S + 14) (K + 4) (by
        simp [ps])))
    |>.trans (by rw [hsw S x (by simp [ps])])
  have h2_rhs : renameA (rSwapsA (mkSwapListA ps)) (fWFA (S + 20) S) = fWFA M₀ x :=
    (renameA_fWFA_of_shift
      (hsw (S + 20) M₀ (by simp [ps]))
      (by rw [show (S + 20 : PAM M) + 1 = S + 21 from by ring]; exact hsw (S + 21) (M₀ + 1) (by
        simp [ps]))
      (by rw [show (S + 20 : PAM M) + 2 = S + 22 from by ring]; exact hsw (S + 22) (M₀ + 2) (by
        simp [ps]))
      (by rw [show (S + 20 : PAM M) + 3 = S + 23 from by ring]; exact hsw (S + 23) (M₀ + 3) (by
        simp [ps]))
      (by rw [show (S + 20 : PAM M) + 4 = S + 24 from by ring]; exact hsw (S + 24) (M₀ + 4) (by
        simp [ps])))
    |>.trans (by rw [hsw S x (by simp [ps])])
  simpa only [ctxMapRenameA_zero, renameA_fIffA, h2_lhs, h2_rhs] using h2

private noncomputable def wfSwapPairs (S x K : PAM M) : List (PAM M × PAM M) :=
  [(S, x), (S + 10, K), (S + 11, K + 1), (S + 12, K + 2), (S + 13, K + 3), (S + 14, K + 4)]

private theorem wfSwapPairs_nodup {S x K : PAM M} (hxK : x < K) (hKS : K + 5 ≤ S) :
    (swapEndpoints (wfSwapPairs S x K)).Nodup := by
  refine nodup_swapEndpoints_split (S := S) ?_ ?_ ?_ ?_
  · refine nodup_of_adjLt ?_
    simp only [wfSwapPairs, List.map_cons, List.map_nil, adjLt]
    exact ⟨lt_add_pos_pam S (natCast_lt_pam' (by decide : 0 < 10)),
      add_lt_cast_pam S (i := 10) (j := 11) (by decide),
      add_lt_cast_pam S (i := 11) (j := 12) (by decide),
      add_lt_cast_pam S (i := 12) (j := 13) (by decide),
      add_lt_cast_pam S (i := 13) (j := 14) (by decide), trivial⟩
  · refine nodup_of_adjLt ?_
    simp only [wfSwapPairs, List.map_cons, List.map_nil, adjLt]
    exact ⟨hxK, lt_add_pos_pam K zero_lt_one_pam,
      add_lt_cast_pam K (i := 1) (j := 2) (by decide),
      add_lt_cast_pam K (i := 2) (j := 3) (by decide),
      add_lt_cast_pam K (i := 3) (j := 4) (by decide), trivial⟩
  · intro u hu
    simp only [wfSwapPairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact le_rfl | exact le_add_right_pam _ _
  · intro u hu
    have hK4 : K + 4 < S := lt_of_lt_of_le (add_lt_cast_pam K (i := 4) (j := 5) (by decide)) hKS
    have hK3 : K + 3 < S := lt_trans (add_lt_cast_pam K (i := 3) (j := 4) (by decide)) hK4
    have hK2 : K + 2 < S := lt_trans (add_lt_cast_pam K (i := 2) (j := 3) (by decide)) hK3
    have hK1 : K + 1 < S := lt_trans (add_lt_cast_pam K (i := 1) (j := 2) (by decide)) hK2
    have hK0 : K < S := lt_trans (lt_add_pos_pam K zero_lt_one_pam) hK1
    simp only [wfSwapPairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact lt_trans hxK hK0 | assumption

private theorem renameA_fWFA_wfSwapPairs {S x K : PAM M} (hxK : x < K) (hKS : K + 5 ≤ S) :
    renameA (rSwapsA (mkSwapListA (wfSwapPairs S x K))) (fWFA (S + 10) S) = fWFA K x := by
  have hnd := wfSwapPairs_nodup hxK hKS
  have hsw (a b : PAM M) (hm : (a, b) ∈ wfSwapPairs S x K) :
      rEval (rSwapsA (mkSwapListA (wfSwapPairs S x K))) a = b := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]; exact listSwapEval_fst _ hnd (a, b) hm
  refine (renameA_fWFA_of_shift
    (hsw (S + 10) K (by simp [wfSwapPairs]))
    (by rw [show (S + 10 : PAM M) + 1 = S + 11 from by ring]; exact hsw (S + 11) (K + 1) (by
      simp [wfSwapPairs]))
    (by rw [show (S + 10 : PAM M) + 2 = S + 12 from by ring]; exact hsw (S + 12) (K + 2) (by
      simp [wfSwapPairs]))
    (by rw [show (S + 10 : PAM M) + 3 = S + 13 from by ring]; exact hsw (S + 13) (K + 3) (by
      simp [wfSwapPairs]))
    (by rw [show (S + 10 : PAM M) + 4 = S + 14 from by ring]; exact hsw (S + 14) (K + 4) (by
      simp [wfSwapPairs])))
    |>.trans (by rw [hsw S x (by simp [wfSwapPairs])])

private theorem renameA_blockSwap_10_0 {S : PAM M} (h15S : (15 : PAM M) ≤ S) :
    renameA (rBlockSwapA 15 0 S) (fWFA (10 : PAM M) 0) = fWFA (S + 10) S := by
  have hb {v : PAM M} (hv : v < 15) : rEval (rBlockSwapA (15 : PAM M) 0 S) v = S + v := by
    rw [rEval_rBlockSwapA]; exact blockSwapA_zero_low h15S hv
  have hlt15 : ∀ {k : ℕ} {v : PAM M}, k < 15 →
      ((k : ℕ) : PAM M) = v → v < (15 : PAM M) := by
    intro k v hk hkv; rw [← hkv]; exact natCast_lt_pam' hk
  refine (renameA_fWFA_of_shift
    (hb (hlt15 (k := 10) (by decide) Nat.cast_ofNat))
    ((hb (hlt15 (k := 11) (by decide) (cast_add_eq_pam (a := 10) (b := 1)))).trans (by ring))
    ((hb (hlt15 (k := 12) (by decide) (cast_add_eq_pam (a := 10) (b := 2)))).trans (by ring))
    ((hb (hlt15 (k := 13) (by decide) (cast_add_eq_pam (a := 10) (b := 3)))).trans (by ring))
    ((hb (hlt15 (k := 14) (by decide) (cast_add_eq_pam (a := 10) (b := 4)))).trans (by ring)))
    |>.trans (by rw [hb (hlt15 (k := 0) (by decide) Nat.cast_zero), add_zero])

private theorem stagesKitA_shift : WFShiftStmtA M := by
  intro Γ K K' x hxK hxK'
  let M₀ : PAM M := max K K' + 10
  have hK5M : K + 5 ≤ M₀ :=
    add_le_add_pam (le_max_left K K') (natCast_le_pam' (by decide : 5 ≤ 10))
  have hK5M' : K' + 5 ≤ M₀ :=
    add_le_add_pam (le_max_right K K') (natCast_le_pam' (by decide : 5 ≤ 10))
  have h1 := wfShift_to_M0 hxK hK5M
  have h2 := wfShift_to_M0 hxK' hK5M'
  exact ndProvA_weaken_nil Γ (ndProvA_iffTrans h1 (ndProvA_iffSym h2))

private theorem stagesKitA_nonempty : WFNonemptyStmtA M := by
  intro Γ K x hxK
  have d0 : ConjectureMachines.Zf173.Logic.ND ConjectureMachines.Semantics.Zf173.ZFAx []
      (.ex 0 (ConjectureMachines.Semantics.Zf173.fWF 10 0)) :=
    (ConjectureMachines.Semantics.Zf173.stagesKit
      ConjectureMachines.Semantics.Zf173.basicSetsKit).nonempty [] 10 0 (by decide)
  have hA0 : NDProvA (ZFAxA (M := M)) 0 (fExA 0 (fWFA (10 : PAM M) 0)) := by
    have hraw := nd_to_ndProvA_zfAx (M := M) d0
    simpa only [ctxToA, foFormulaToA, foFormulaToA_fWF, FOFormula.ex, FOFormula.not,
      fExA, fNegA, Nat.cast_zero, Nat.cast_ofNat] using hraw
  let S : PAM M := max (K + 5) 20
  have h15S : (15 : PAM M) ≤ S :=
    le_trans (natCast_le_pam' (by decide : 15 ≤ 20)) (le_max_right _ _)
  have hKS : K + 5 ≤ S := le_max_left _ _
  have h1 := ndProvA_zf_rename (rBlockSwapA 15 0 S) 0 _ hA0
  have hb0 : rEval (rBlockSwapA (15 : PAM M) 0 S) 0 = S := by
    rw [rEval_rBlockSwapA]
    exact (blockSwapA_zero_low h15S (natCast_lt_pam' (by decide : 0 < 15))).trans (by simp)
  simp only [ctxMapRenameA_zero, renameA_fExA, renameA_blockSwap_10_0 h15S, hb0] at h1
  have h2 := ndProvA_zf_rename (rSwapsA (mkSwapListA (wfSwapPairs S x K))) 0 _ h1
  have hnd := wfSwapPairs_nodup hxK hKS
  have hS_x : rEval (rSwapsA (mkSwapListA (wfSwapPairs S x K))) S = x := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]
    exact listSwapEval_fst _ hnd (S, x) (by simp [wfSwapPairs])
  simp only [ctxMapRenameA_zero, renameA_fExA, renameA_fWFA_wfSwapPairs hxK hKS, hS_x] at h2
  exact ndProvA_weaken_nil Γ h2

private theorem stagesKitA_notSelf : WFNotSelfStmtA M := by
  intro Γ K x hxK
  have d0 : ConjectureMachines.Zf173.Logic.ND ConjectureMachines.Semantics.Zf173.ZFAx []
      (.imp (ConjectureMachines.Semantics.Zf173.fWF 10 0) (.not (.mem 0 0))) :=
    (ConjectureMachines.Semantics.Zf173.stagesKit
      ConjectureMachines.Semantics.Zf173.basicSetsKit).notSelf [] 10 0 (by decide)
  have hA0 : NDProvA (ZFAxA (M := M)) 0 (fImpA (fWFA (10 : PAM M) 0) (fNegA (fMemA 0 0))) := by
    have hraw := nd_to_ndProvA_zfAx (M := M) d0
    simpa only [ctxToA, foFormulaToA, foFormulaToA_fWF, FOFormula.not,
      fNegA, Nat.cast_zero, Nat.cast_ofNat] using hraw
  let S : PAM M := max (K + 5) 20
  have h15S : (15 : PAM M) ≤ S :=
    le_trans (natCast_le_pam' (by decide : 15 ≤ 20)) (le_max_right _ _)
  have hKS : K + 5 ≤ S := le_max_left _ _
  have h1 := ndProvA_zf_rename (rBlockSwapA 15 0 S) 0 _ hA0
  have hb0 : rEval (rBlockSwapA (15 : PAM M) 0 S) 0 = S := by
    rw [rEval_rBlockSwapA]
    exact (blockSwapA_zero_low h15S (natCast_lt_pam' (by decide : 0 < 15))).trans (by simp)
  simp only [ctxMapRenameA_zero, renameA_imp, renameA_fNegA, renameA_mem,
    renameA_blockSwap_10_0 h15S, hb0] at h1
  have h2 := ndProvA_zf_rename (rSwapsA (mkSwapListA (wfSwapPairs S x K))) 0 _ h1
  have hnd := wfSwapPairs_nodup hxK hKS
  have hS_x : rEval (rSwapsA (mkSwapListA (wfSwapPairs S x K))) S = x := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]
    exact listSwapEval_fst _ hnd (S, x) (by simp [wfSwapPairs])
  simp only [ctxMapRenameA_zero, renameA_imp, renameA_fNegA, renameA_mem,
    renameA_fWFA_wfSwapPairs hxK hKS, hS_x] at h2
  exact ndProvA_weaken_nil Γ h2

private theorem stagesKitA_elem : WFElemStmtA M := by
  intro Γ K x y hxK hyK hxy
  have d0 : ConjectureMachines.Zf173.Logic.ND ConjectureMachines.Semantics.Zf173.ZFAx []
      (.imp (ConjectureMachines.Semantics.Zf173.fWF 10 0)
        (.imp (.mem 1 0) (ConjectureMachines.Semantics.Zf173.fWF 10 1))) :=
    (ConjectureMachines.Semantics.Zf173.stagesKit
      ConjectureMachines.Semantics.Zf173.basicSetsKit).elem [] 10 0 1 (by decide) (by decide)
        (by decide)
  have hA0 : NDProvA (ZFAxA (M := M)) 0
      (fImpA (fWFA (10 : PAM M) 0) (fImpA (fMemA 1 0) (fWFA 10 1))) := by
    have hraw := nd_to_ndProvA_zfAx (M := M) d0
    simpa only [ctxToA, foFormulaToA, foFormulaToA_fWF, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] using hraw
  let S : PAM M := max (K + 5) 20
  have h15S : (15 : PAM M) ≤ S :=
    le_trans (natCast_le_pam' (by decide : 15 ≤ 20)) (le_max_right _ _)
  have hKS : K + 5 ≤ S := le_max_left _ _
  have h1 := ndProvA_zf_rename (rBlockSwapA 15 0 S) 0 _ hA0
  have hb {v : PAM M} (hv : v < 15) : rEval (rBlockSwapA (15 : PAM M) 0 S) v = S + v := by
    rw [rEval_rBlockSwapA]; exact blockSwapA_zero_low h15S hv
  have hlt15 : ∀ {k : ℕ} {v : PAM M}, k < 15 →
      ((k : ℕ) : PAM M) = v → v < (15 : PAM M) := by
    intro k v hk hkv; rw [← hkv]; exact natCast_lt_pam' hk
  have hb0 : rEval (rBlockSwapA (15 : PAM M) 0 S) 0 = S :=
    (hb (hlt15 (k := 0) (by decide) Nat.cast_zero)).trans (add_zero S)
  have hb1 : rEval (rBlockSwapA (15 : PAM M) 0 S) 1 = S + 1 :=
    hb (hlt15 (k := 1) (by decide) Nat.cast_one)
  have h1_rhs : renameA (rBlockSwapA 15 0 S) (fWFA (10 : PAM M) 1) = fWFA (S + 10) (S + 1) :=
    (renameA_fWFA_of_shift
      (hb (hlt15 (k := 10) (by decide) Nat.cast_ofNat))
      ((hb (hlt15 (k := 11) (by decide) (cast_add_eq_pam (a := 10) (b := 1)))).trans (by ring))
      ((hb (hlt15 (k := 12) (by decide) (cast_add_eq_pam (a := 10) (b := 2)))).trans (by ring))
      ((hb (hlt15 (k := 13) (by decide) (cast_add_eq_pam (a := 10) (b := 3)))).trans (by ring))
      ((hb (hlt15 (k := 14) (by decide) (cast_add_eq_pam (a := 10) (b := 4)))).trans (by ring)))
    |>.trans (by rw [hb1])
  simp only [ctxMapRenameA_zero, renameA_imp, renameA_mem,
    renameA_blockSwap_10_0 h15S, h1_rhs, hb0, hb1] at h1
  let ps : List (PAM M × PAM M) := (S + 1, y) :: wfSwapPairs S x K
  have hL : (ps.map Prod.fst).Nodup := by
    have hnd0 : ([S, S + 10, S + 11, S + 12, S + 13, S + 14] : List (PAM M)).Nodup := by
      refine nodup_of_adjLt ?_
      simp only [adjLt]
      exact ⟨lt_add_pos_pam S (natCast_lt_pam' (by decide : 0 < 10)),
        add_lt_cast_pam S (i := 10) (j := 11) (by decide),
        add_lt_cast_pam S (i := 11) (j := 12) (by decide),
        add_lt_cast_pam S (i := 12) (j := 13) (by decide),
        add_lt_cast_pam S (i := 13) (j := 14) (by decide), trivial⟩
    have hmem : (S + 1 : PAM M) ∉ ([S, S + 10, S + 11, S + 12, S + 13, S + 14] : List (PAM M)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h)
      · exact absurd h.symm (ne_of_lt (lt_add_pos_pam S zero_lt_one_pam))
      · exact absurd h (ne_of_lt (add_lt_cast_pam S (i := 1) (j := 10) (by decide)))
      · exact absurd h (ne_of_lt (add_lt_cast_pam S (i := 1) (j := 11) (by decide)))
      · exact absurd h (ne_of_lt (add_lt_cast_pam S (i := 1) (j := 12) (by decide)))
      · exact absurd h (ne_of_lt (add_lt_cast_pam S (i := 1) (j := 13) (by decide)))
      · exact absurd h (ne_of_lt (add_lt_cast_pam S (i := 1) (j := 14) (by decide)))
    simpa [ps, wfSwapPairs] using List.nodup_cons.mpr ⟨hmem, hnd0⟩
  have hR : (ps.map Prod.snd).Nodup := by
    have hnd0 : ([x, K, K + 1, K + 2, K + 3, K + 4] : List (PAM M)).Nodup := by
      refine nodup_of_adjLt ?_
      simp only [adjLt]
      exact ⟨hxK, lt_add_pos_pam K zero_lt_one_pam,
        add_lt_cast_pam K (i := 1) (j := 2) (by decide),
        add_lt_cast_pam K (i := 2) (j := 3) (by decide),
        add_lt_cast_pam K (i := 3) (j := 4) (by decide), trivial⟩
    have hmem : y ∉ ([x, K, K + 1, K + 2, K + 3, K + 4] : List (PAM M)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h)
      · exact hxy h.symm
      · exact absurd h (ne_of_lt hyK)
      · exact absurd h (ne_of_lt (lt_trans hyK (lt_add_pos_pam K zero_lt_one_pam)))
      · exact absurd h (ne_of_lt (lt_trans hyK (lt_add_pos_pam K (natCast_lt_pam'
          (by decide : 0 < 2)))))
      · exact absurd h (ne_of_lt (lt_trans hyK (lt_add_pos_pam K (natCast_lt_pam'
          (by decide : 0 < 3)))))
      · exact absurd h (ne_of_lt (lt_trans hyK (lt_add_pos_pam K (natCast_lt_pam'
          (by decide : 0 < 4)))))
    simpa [ps, wfSwapPairs] using List.nodup_cons.mpr ⟨hmem, hnd0⟩
  have hLge : ∀ u ∈ ps.map Prod.fst, S ≤ u := by
    intro u hu
    simp only [ps, wfSwapPairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact le_rfl | exact le_add_right_pam _ _
  have hRlt : ∀ u ∈ ps.map Prod.snd, u < S := by
    intro u hu
    have hK4 : K + 4 < S := lt_of_lt_of_le (add_lt_cast_pam K (i := 4) (j := 5) (by decide)) hKS
    have hK3 : K + 3 < S := lt_trans (add_lt_cast_pam K (i := 3) (j := 4) (by decide)) hK4
    have hK2 : K + 2 < S := lt_trans (add_lt_cast_pam K (i := 2) (j := 3) (by decide)) hK3
    have hK1 : K + 1 < S := lt_trans (add_lt_cast_pam K (i := 1) (j := 2) (by decide)) hK2
    have hK0 : K < S := lt_trans (lt_add_pos_pam K zero_lt_one_pam) hK1
    simp only [ps, wfSwapPairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact lt_trans hyK hK0 | exact lt_trans hxK hK0 | assumption
  have hnd := nodup_swapEndpoints_split hL hR hLge hRlt
  have hsw (a b : PAM M) (hm : (a, b) ∈ ps) : rEval (rSwapsA (mkSwapListA ps)) a = b := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]; exact listSwapEval_fst ps hnd (a, b) hm
  have h2 := ndProvA_zf_rename (rSwapsA (mkSwapListA ps)) 0 _ h1
  have h2_wf : ∀ z, rEval (rSwapsA (mkSwapListA ps)) S = x →
      (z = S ∨ z = S + 1) →
      renameA (rSwapsA (mkSwapListA ps)) (fWFA (S + 10) z) =
        fWFA K (if z = S then x else y) := by
    intro z hSx hz
    refine (renameA_fWFA_of_shift
      (hsw (S + 10) K (by simp [ps, wfSwapPairs]))
      (by rw [show (S + 10 : PAM M) + 1 = S + 11 from by ring]; exact hsw (S + 11) (K + 1) (by
        simp [ps, wfSwapPairs]))
      (by rw [show (S + 10 : PAM M) + 2 = S + 12 from by ring]; exact hsw (S + 12) (K + 2) (by
        simp [ps, wfSwapPairs]))
      (by rw [show (S + 10 : PAM M) + 3 = S + 13 from by ring]; exact hsw (S + 13) (K + 3) (by
        simp [ps, wfSwapPairs]))
      (by rw [show (S + 10 : PAM M) + 4 = S + 14 from by ring]; exact hsw (S + 14) (K + 4) (by
        simp [ps, wfSwapPairs])))
      |>.trans ?_
    rcases hz with rfl | rfl
    · simp [hSx]
    · have hne : (S + 1 : PAM M) ≠ S := ne_of_gt (lt_add_pos_pam S zero_lt_one_pam)
      simp [hne, hsw (S + 1) y (by simp [ps])]
  have hS_x := hsw S x (by simp [ps, wfSwapPairs])
  have hS1_y := hsw (S + 1) y (by simp [ps])
  have hw0 := h2_wf S hS_x (Or.inl rfl)
  have hw1 := h2_wf (S + 1) hS_x (Or.inr rfl)
  have hne : (S + 1 : PAM M) ≠ S := ne_of_gt (lt_add_pos_pam S zero_lt_one_pam)
  simp only [ite_eq_right hne] at hw0 hw1
  simp only [ctxMapRenameA_zero, renameA_imp, renameA_mem, hw0, hw1, hS_x, hS1_y] at h2
  exact ndProvA_weaken_nil Γ h2

/-- Internal `StagesKitA` inside every `PAM M`. -/
theorem stagesKitA : StagesKitA M where
  shift := stagesKitA_shift
  nonempty := stagesKitA_nonempty
  notSelf := stagesKitA_notSelf
  elem := stagesKitA_elem

/-! ## 4. `HullP` Bridge & `hullWFStmtA` -/

@[simp] private theorem foFormulaPToA_bot :
    foFormulaPToA HullP.FOFormulaP.bot = fBotA M := rfl

@[simp] private theorem foFormulaPToA_eq (a b : ℕ) :
    foFormulaPToA (HullP.FOFormulaP.eq a b) = fEqA (a : PAM M) (b : PAM M) := rfl

@[simp] private theorem foFormulaPToA_mem (a b : ℕ) :
    foFormulaPToA (HullP.FOFormulaP.mem a b) = fMemA (a : PAM M) (b : PAM M) := rfl

@[simp] private theorem foFormulaPToA_imp (φ ψ : HullP.FOFormulaP) :
    foFormulaPToA (HullP.FOFormulaP.imp φ ψ) = fImpA (foFormulaPToA φ : PAM M) (foFormulaPToA ψ) :=
      rfl

@[simp] private theorem foFormulaPToA_all (x : ℕ) (φ : HullP.FOFormulaP) :
    foFormulaPToA (HullP.FOFormulaP.all x φ) = fAllA (x : PAM M) (foFormulaPToA φ) := rfl

@[simp] private theorem foFormulaPToA_not (φ : HullP.FOFormulaP) :
    foFormulaPToA φ.not = fNegA (foFormulaPToA φ : PAM M) := by
  simp [HullP.FOFormulaP.not, foFormulaPToA, fNegA]

@[simp] private theorem foFormulaPToA_and (φ ψ : HullP.FOFormulaP) :
    foFormulaPToA (φ.and ψ) = fAndA (foFormulaPToA φ : PAM M) (foFormulaPToA ψ) := by
  simp [HullP.FOFormulaP.and, HullP.FOFormulaP.not, foFormulaPToA, fAndA, fNegA]

@[simp] private theorem foFormulaPToA_iff (φ ψ : HullP.FOFormulaP) :
    foFormulaPToA (φ.iff ψ) = fIffA (foFormulaPToA φ : PAM M) (foFormulaPToA ψ) := by
  simp [HullP.FOFormulaP.iff, foFormulaPToA_and, foFormulaPToA, fIffA]

@[simp] private theorem foFormulaPToA_ex (x : ℕ) (φ : HullP.FOFormulaP) :
    foFormulaPToA (HullP.FOFormulaP.ex x φ) = fExA (x : PAM M) (foFormulaPToA φ) := by
  simp [HullP.FOFormulaP.ex, foFormulaPToA_not, foFormulaPToA, fExA]

@[simp] private theorem foFormulaPToA_fSubP (K a b : ℕ) :
    foFormulaPToA (HullP.fSubP K a b) = fSubA (K : PAM M) (a : PAM M) (b : PAM M) := by
  simp [HullP.fSubP, foFormulaPToA, fSubA]

@[simp] private theorem foFormulaPToA_fRegOnP (K h : ℕ) :
    foFormulaPToA (HullP.fRegOnP K h) = fRegOnA (K : PAM M) (h : PAM M) := by
  simp [HullP.fRegOnP, foFormulaPToA, foFormulaPToA_fSubP, fRegOnA, Nat.cast_add, Nat.cast_ofNat]

@[simp] private theorem foFormulaPToA_fIsHierP (K h : ℕ) :
    foFormulaPToA (HullP.fIsHierP K h) = fIsHierA (K : PAM M) (h : PAM M) := by
  simp [HullP.fIsHierP, foFormulaPToA, foFormulaPToA_fRegOnP, foFormulaPToA_fSubP,
    fIsHierA, Nat.cast_add, Nat.cast_ofNat]

@[simp] private theorem foFormulaPToA_fWFP (K x : ℕ) :
    foFormulaPToA (HullP.fWFP K x) = fWFA (K : PAM M) (x : PAM M) := by
  simp [HullP.fWFP, foFormulaPToA, foFormulaPToA_fIsHierP, fWFA, Nat.cast_add]

@[simp] private theorem instPredA_fSubA (pIdx d h tmpl K a b : PAM M) :
    instPredA pIdx d h tmpl (fSubA K a b) = fSubA K a b := by
  simp [fSubA]

@[simp] private theorem instPredA_fRegOnA (pIdx d h tmpl K v : PAM M) :
    instPredA pIdx d h tmpl (fRegOnA K v) = fRegOnA K v := by
  simp [fRegOnA]

@[simp] private theorem instPredA_fIsHierA (pIdx d h tmpl K v : PAM M) :
    instPredA pIdx d h tmpl (fIsHierA K v) = fIsHierA K v := by
  simp [fIsHierA]

@[simp] private theorem instPredA_fWFA (pIdx d h tmpl K x : PAM M) :
    instPredA pIdx d h tmpl (fWFA K x) = fWFA K x := by
  simp [fWFA]

private theorem instPredA_pred0_pair (tmpl : PAM M) {a b : ℕ} (ha : a ≠ 191) :
    instPredA 0 (190 : PAM M) 191 tmpl (fPredA 0 (listNatToA [a, b])) =
      psi2A tmpl 190 191 (a : PAM M) (b : PAM M) := by
  rw [instPredA_pred, ite_eq_left rfl]
  have h0 : fListGetA (listNatToA [a, b] : PAM M) 0 = (a : PAM M) := by
    rw [show (0 : PAM M) = ((0 : ℕ) : PAM M) from Nat.cast_zero.symm]
    exact fListGetA_listNatToA [a, b] 0 (by simp)
  have h1 : fListGetA (listNatToA [a, b] : PAM M) 1 = (b : PAM M) := by
    rw [show (1 : PAM M) = ((1 : ℕ) : PAM M) from Nat.cast_one.symm]
    exact fListGetA_listNatToA [a, b] 1 (by simp)
  rw [h0, h1, subst2A_eq_seq
    (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 190 ≠ 191))
    (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) ha), psi2A]

private theorem instPredA_pred0_d_191 (tmpl : PAM M) {a : ℕ} (ha : a ≠ 191) :
    instPredA 0 (190 : PAM M) 191 tmpl (fPredA 0 (listNatToA [a, 191])) =
      substA 190 (a : PAM M) tmpl := by
  rw [instPredA_pred, ite_eq_left rfl]
  have h0 : fListGetA (listNatToA [a, 191] : PAM M) 0 = (a : PAM M) := by
    rw [show (0 : PAM M) = ((0 : ℕ) : PAM M) from Nat.cast_zero.symm]
    exact fListGetA_listNatToA [a, 191] 0 (by simp)
  have h1 : fListGetA (listNatToA [a, 191] : PAM M) 1 = (191 : PAM M) := by
    rw [show (1 : PAM M) = ((1 : ℕ) : PAM M) from Nat.cast_one.symm]
    exact fListGetA_listNatToA [a, 191] 1 (by simp)
  rw [h0, h1,
    subst2A_eq_seq
      (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 190 ≠ 191))
      (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) ha),
    substA_self]

private theorem renameA_chain5_eq_self {r₁ r₂ r₃ r₄ r₅ φ : PAM M}
    (h : ∀ v : PAM M, usesVarA v φ ≠ 0 →
      rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ v)))) = v) :
    renameA r₅ (renameA r₄ (renameA r₃ (renameA r₂ (renameA r₁ φ)))) = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₁ r₂ r₃ r₄ r₅ : PAM M,
      (∀ v : PAM M, usesVarA v φ₀ ≠ 0 →
        rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ v)))) = v) →
      renameA r₅ (renameA r₄ (renameA r₃ (renameA r₂ (renameA r₁ φ₀)))) = φ₀) := by
    have hbody : PADefN 6 (fun xs : Fin 6 → PAM M ↦
        (∀ v : PAM M, usesVarA v (xs 0) ≠ 0 →
          rEval (xs 5) (rEval (xs 4) (rEval (xs 3) (rEval (xs 2) (rEval (xs 1) v)))) = v) →
        renameA (xs 5) (renameA (xs 4) (renameA (xs 3) (renameA (xs 2) (renameA (xs 1) (xs 0))))) =
          xs 0) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_usesVarA (paFun_proj (Fin.last 6)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq
            (paFun_rEval (paFun_proj 5) (paFun_rEval (paFun_proj 4)
              (paFun_rEval (paFun_proj 3) (paFun_rEval (paFun_proj 2)
                (paFun_rEval (paFun_proj 1) (paFun_proj (Fin.last 6)))))))
            (paFun_proj (Fin.last 6)))))
        (paDef_eq
          (paFun_renameA (paFun_proj 5) (paFun_renameA (paFun_proj 4)
            (paFun_renameA (paFun_proj 3) (paFun_renameA (paFun_proj 2)
              (paFun_renameA (paFun_proj 1) (paFun_proj 0))))))
          (paFun_proj 0))
    refine paDefN_congr (fun p ↦
      ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))
    refine forall_congr' fun a1 ↦ forall_congr' fun a2 ↦ forall_congr' fun a3 ↦
      forall_congr' fun a4 ↦ forall_congr' fun a5 ↦ ?_
    rw [show (0 : Fin 6) =
      (((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 6) = ((((Fin.last 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 6) = (((Fin.last 2).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 6) = ((Fin.last 3).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 6) = (Fin.last 4).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 6) = Fin.last 5 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₁ r₂ r₃ r₄ r₅ h ↦ ?_) φ r₁ r₂ r₃ r₄ r₅ h
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz,
      renameA_of_fTag_zero hz, renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [heq] at h ⊢
    simp only [renameA_eq]
    have h1 : rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ (fArg1A c))))) = fArg1A c := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ (fArg2A c))))) = fArg2A c := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hmem] at h ⊢
    simp only [renameA_mem]
    have h1 : rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ (fArg1A c))))) = fArg1A c := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ (fArg2A c))))) = fArg2A c := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hpred] at h ⊢
    simp only [renameA_pred]
    congr 1
    have hlist : ∀ l : PAM M, (∀ v : PAM M, fListHasA v l ≠ 0 →
        rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ v)))) = v) →
        fListRenameA r₅ (fListRenameA r₄ (fListRenameA r₃ (fListRenameA r₂ (fListRenameA r₁ l)))) =
          l := by
      intro l hl
      have hdefl : PADef1 (fun l₀ : PAM M ↦ ∀ s₁ s₂ s₃ s₄ s₅ : PAM M,
          (∀ v : PAM M, fListHasA v l₀ ≠ 0 →
            rEval s₅ (rEval s₄ (rEval s₃ (rEval s₂ (rEval s₁ v)))) = v) →
          fListRenameA s₅ (fListRenameA s₄ (fListRenameA s₃ (fListRenameA s₂ (fListRenameA s₁ l₀))))
            = l₀) := by
        have hb : PADefN 6 (fun xs : Fin 6 → PAM M ↦
            (∀ v : PAM M, fListHasA v (xs 0) ≠ 0 →
              rEval (xs 5) (rEval (xs 4) (rEval (xs 3) (rEval (xs 2) (rEval (xs 1) v)))) = v) →
            fListRenameA (xs 5) (fListRenameA (xs 4)
              (fListRenameA (xs 3) (fListRenameA (xs 2) (fListRenameA (xs 1) (xs 0))))) = xs 0) :=
          paDef_imp
            (paDef_all (paDef_imp
              (paDef_ne (paFun_fListHasA (paFun_proj (Fin.last 6)) (paFun_proj 0)) (paFun_const 0))
              (paDef_eq
                (paFun_rEval (paFun_proj 5) (paFun_rEval (paFun_proj 4)
                  (paFun_rEval (paFun_proj 3) (paFun_rEval (paFun_proj 2)
                    (paFun_rEval (paFun_proj 1) (paFun_proj (Fin.last 6)))))))
                (paFun_proj (Fin.last 6)))))
            (paDef_eq
              (paFun_fListRenameA (paFun_proj 5) (paFun_fListRenameA (paFun_proj 4)
                (paFun_fListRenameA (paFun_proj 3) (paFun_fListRenameA (paFun_proj 2)
                  (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0))))))
              (paFun_proj 0))
        refine paDefN_congr (fun p ↦
          ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hb)))))
        refine forall_congr' fun b1 ↦ forall_congr' fun b2 ↦ forall_congr' fun b3 ↦
          forall_congr' fun b4 ↦ forall_congr' fun b5 ↦ ?_
        rw [show (0 : Fin 6) =
          (((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.snoc_castSucc,
          show (1 : Fin 6) = ((((Fin.last 1).castSucc).castSucc).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          show (2 : Fin 6) = (((Fin.last 2).castSucc).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          show (3 : Fin 6) = ((Fin.last 3).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          show (4 : Fin 6) = (Fin.last 4).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_last,
          show (5 : Fin 6) = Fin.last 5 from rfl, Fin.snoc_last]
      refine strong_ind1 hdefl (fun l₀ ihl s₁ s₂ s₃ s₄ s₅ hl₀ ↦ ?_) l r₁ r₂ r₃ r₄ r₅ hl
      by_cases hz : l₀ = 0
      · subst hz; simp [fListRenameA_zero]
      · have hce := fConsA_eta hz
        have hhd : rEval s₅ (rEval s₄ (rEval s₃ (rEval s₂ (rEval s₁ (fListHeadA l₀))))) =
          fListHeadA l₀ := by
          apply hl₀
          conv_lhs => arg 2; rw [hce]
          rw [fListHasA_cons]
          intro hzz; rw [bOrA_zero_iff, bEqA_zero_iff] at hzz; exact hzz.1 rfl
        have htl : fListRenameA s₅ (fListRenameA s₄ (fListRenameA s₃
            (fListRenameA s₂ (fListRenameA s₁ (fListTailA l₀))))) = fListTailA l₀ := by
          refine ihl _ (fListTailA_lt hz) s₁ s₂ s₃ s₄ s₅ fun v hv => hl₀ v ?_
          conv_lhs => rw [hce, fListHasA_cons]
          intro hzz; rw [bOrA_zero_iff] at hzz; exact hv hzz.2
        conv_lhs => rw [hce, fListRenameA_cons, fListRenameA_cons, fListRenameA_cons,
          fListRenameA_cons, fListRenameA_cons, hhd, htl]
        exact hce.symm
    exact hlist (fArg2A c) fun v hv => h v (by rw [usesVarA_pred]; exact hv)
  · have hlt1 : fArg1A c < c := by
      have := lt_fImpA_left (fArg1A c) (fArg2A c); rwa [← himp] at this
    have hlt2 : fArg2A c < c := by
      have := lt_fImpA_right (fArg1A c) (fArg2A c); rwa [← himp] at this
    rw [himp] at h ⊢
    simp only [renameA_imp]
    have h1 : renameA r₅ (renameA r₄ (renameA r₃ (renameA r₂ (renameA r₁ (fArg1A c))))) =
      fArg1A c := by
      refine ih _ hlt1 r₁ r₂ r₃ r₄ r₅ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.1
    have h2 : renameA r₅ (renameA r₄ (renameA r₃ (renameA r₂ (renameA r₁ (fArg2A c))))) =
      fArg2A c := by
      refine ih _ hlt2 r₁ r₂ r₃ r₄ r₅ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [h1, h2]
  · have hlt : fArg2A c < c := by
      have := lt_fAllA_right (fArg1A c) (fArg2A c); rwa [← hall] at this
    rw [hall] at h ⊢
    simp only [renameA_all]
    have hx : rEval r₅ (rEval r₄ (rEval r₃ (rEval r₂ (rEval r₁ (fArg1A c))))) = fArg1A c := by
      apply h; rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff] at hz; exact hz.1 rfl
    have hb : renameA r₅ (renameA r₄ (renameA r₃ (renameA r₂ (renameA r₁ (fArg2A c))))) =
      fArg2A c := by
      refine ih _ hlt r₁ r₂ r₃ r₄ r₅ fun v hv => h v ?_
      rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [hx, hb]

private theorem hull0_inst_core (tmpl : PAM M)
    (hbd : hasBoundA (190 : PAM M) tmpl = 0)
    (hbh : hasBoundA (191 : PAM M) tmpl = 0)
    (hTmpl : ∀ v : PAM M, v < (HullP.d_hull0.varBound : PAM M) →
      v ≠ 190 → v ≠ 191 → usesVarA v tmpl = 0) :
    NDProvA (ZFAxA (M := M)) (fConsA (fWFA 200 191) 0)
      (fExA 192 (fAndA (fWFA 200 192)
        (fAndA (hullClosA 200 tmpl 190 191 192 193 194 195)
          (hullSeedA 200 tmpl 190 192 195)))) := by
  have hP := ndp_to_ndProvA_zfAx_instPred (pIdx := 0) (d₀ := 190) (h₀ := 191) (tmpl := tmpl)
    HullP.d_hull0 HullP.d_hull0.varBound le_rfl HullP.d_hull0_predLenOK
    (natCast_ne_pam' (by decide : 190 ≠ 191)) hbd hbh hTmpl
  have hctx0 : ctxInstPredPToA (0 : PAM M) 190 191 tmpl [HullP.fWFP HullP.k0 HullP.h0] =
      fConsA (fWFA 200 191) 0 := by
    simp [ctxInstPredPToA, HullP.k0, HullP.h0, foFormulaPToA_fWFP, instPredA_fWFA]
  have hpsi_up : instPredA (0 : PAM M) 190 191 tmpl
      (foFormulaPToA (HullP.psi2P HullP.psi0 HullP.d0 HullP.h0 HullP.u0 HullP.p0)) =
      psi2A tmpl 190 191 193 194 := by
    change instPredA (0 : PAM M) 190 191 tmpl (foFormulaPToA (HullP.FOFormulaP.pred 0 [193,
      194])) = _
    simpa [foFormulaPToA] using instPredA_pred0_pair tmpl (a := 193) (b := 194) (by decide)
  have hpsi_wp : instPredA (0 : PAM M) 190 191 tmpl
      (foFormulaPToA (HullP.psi2P HullP.psi0 HullP.d0 HullP.h0 HullP.w0 HullP.p0)) =
      psi2A tmpl 190 191 195 194 := by
    change instPredA (0 : PAM M) 190 191 tmpl (foFormulaPToA (HullP.FOFormulaP.pred 0 [195,
      194])) = _
    simpa [foFormulaPToA] using instPredA_pred0_pair tmpl (a := 195) (b := 194) (by decide)
  have hpsi_w : instPredA (0 : PAM M) 190 191 tmpl
      (foFormulaPToA (HullP.psi0.subst HullP.d0 HullP.w0)) =
      substA 190 195 tmpl := by
    change instPredA (0 : PAM M) 190 191 tmpl (foFormulaPToA (HullP.FOFormulaP.pred 0 [195,
      191])) = _
    simpa [foFormulaPToA] using instPredA_pred0_d_191 tmpl (a := 195) (by decide)
  have hconc0 : instPredA (0 : PAM M) 190 191 tmpl
      (foFormulaPToA (HullP.FOFormulaP.ex HullP.C0 (.and (HullP.fWFP HullP.k0 HullP.C0)
        (.and
          (HullP.hullClosP HullP.k0 HullP.psi0 HullP.d0 HullP.h0 HullP.C0 HullP.u0 HullP.p0
          HullP.w0)
          (HullP.hullSeedP HullP.k0 HullP.psi0 HullP.d0 HullP.C0 HullP.w0))))) =
      fExA 192 (fAndA (fWFA 200 192)
        (fAndA (hullClosA 200 tmpl 190 191 192 193 194 195)
          (hullSeedA 200 tmpl 190 192 195))) := by
    simp only [HullP.k0, HullP.d0, HullP.h0, HullP.C0, HullP.u0, HullP.p0,
      HullP.w0] at hpsi_up hpsi_wp hpsi_w ⊢
    simp only [HullP.hullClosP, HullP.hullSeedP, foFormulaPToA_ex, foFormulaPToA_and,
      foFormulaPToA_fWFP, foFormulaPToA_fSubP, foFormulaPToA_imp, foFormulaPToA_all,
      foFormulaPToA_mem,
      instPredA_ex, instPredA_and, instPredA_imp, instPredA_all, instPredA_mem,
      instPredA_fWFA, instPredA_fSubA, hpsi_up, hpsi_wp, hpsi_w]
    simp only [hullClosA, hullSeedA, Nat.cast_ofNat]
  rwa [hctx0, hconc0] at hP

private theorem hullWF_of_core (B₀ : ℕ)
    (hCore : ∀ tmpl : PAM M,
      hasBoundA (190 : PAM M) tmpl = 0 →
      hasBoundA (191 : PAM M) tmpl = 0 →
      (∀ v : PAM M, v < (B₀ : PAM M) → v ≠ 190 → v ≠ 191 → usesVarA v tmpl = 0) →
      NDProvA (ZFAxA (M := M)) (fConsA (fWFA 200 191) 0)
        (fExA 192 (fAndA (fWFA 200 192)
          (fAndA (hullClosA 200 tmpl 190 191 192 193 194 195)
            (hullSeedA 200 tmpl 190 192 195))))) :
    HullWFStmtA M := by
  intro Γ K ψ d h C u p w hfr hd hh hC hu hp hw hdh hCd hCh hCu hCp hCw hup huw hpw
    hud huh hpd hph hwd hwh hψC hψu hψp hψw hbd hbh hWF
  let B_nat : ℕ := max B₀ 300
  have hB300 : (300 : PAM M) ≤ (B_nat : PAM M) := natCast_le_pam' (le_max_right _ _)
  let S : PAM M := max (K + 10) ((B_nat : PAM M) + 10)
  have hKS : K + 10 ≤ S := le_max_left _ _
  have hKltS : K < S := lt_of_lt_of_le (lt_add_pos_pam K (natCast_lt_pam' (by decide : 0 < 10))) hKS
  have hBS : (B_nat : PAM M) + 10 ≤ S := le_max_right _ _
  have hBltS : (B_nat : PAM M) < S :=
    lt_of_lt_of_le (lt_add_pos_pam _ (natCast_lt_pam' (by decide : 0 < 10))) hBS
  have h300ltS : (300 : PAM M) < S := lt_of_le_of_lt hB300 hBltS
  let r₀ : PAM M := rBlockSwapA S 0 S
  let ps₀ : List (PAM M × PAM M) := [(S + d, (190 : PAM M)), (S + h, 191)]
  have hnd₀ : (swapEndpoints ps₀).Nodup := by
    refine nodup_swapEndpoints_split (S := S) ?_ ?_ ?_ ?_
    · simp only [ps₀, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
      exact fun heq => hdh ((add_left_inj_pam S).mp heq)
    · simp only [ps₀, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
      rw [← Nat.cast_ofNat (n := 190), ← Nat.cast_ofNat (n := 191)]
      exact natCast_ne_pam' (by decide : 190 ≠ 191)
    · intro x hx
      simp only [ps₀, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact le_add_right_pam _ _
    · intro x hx
      simp only [ps₀, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact lt_trans (natCast_lt_pam' (by decide : 190 < 300)) h300ltS
      · exact lt_trans (natCast_lt_pam' (by decide : 191 < 300)) h300ltS
  let r₀' : PAM M := rSwapsA (mkSwapListA ps₀)
  let tmpl₂ : PAM M := renameA r₀' (renameA r₀ ψ)
  have hr₀_lt {v : PAM M} (hv : v < S) : rEval r₀ v = S + v := by
    rw [rEval_rBlockSwapA]; exact blockSwapA_zero_low le_rfl hv
  have hr₀_high {v : PAM M} (hv : v < S) : rEval r₀ (S + v) = v := by
    rw [rEval_rBlockSwapA]
    refine (blockSwapA_zero_high le_rfl (le_add_right_pam _ _) (add_lt_add_left_pam hv S)).trans ?_
    rw [add_comm S v, add_sub_cancel_right_pam]
  have hr₀'_d : rEval r₀' (S + d) = 190 := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]
    exact listSwapEval_fst ps₀ hnd₀ (S + d, 190) (by simp [ps₀])
  have hr₀'_h : rEval r₀' (S + h) = 191 := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]
    exact listSwapEval_fst ps₀ hnd₀ (S + h, 191) (by simp [ps₀])
  have hbd₂ : hasBoundA (190 : PAM M) tmpl₂ = 0 := by
    rw [← hr₀'_d, hasBoundA_renameA, ← hr₀_lt (lt_trans hd hKltS), hasBoundA_renameA]; exact hbd
  have hbh₂ : hasBoundA (191 : PAM M) tmpl₂ = 0 := by
    rw [← hr₀'_h, hasBoundA_renameA, ← hr₀_lt (lt_trans hh hKltS), hasBoundA_renameA]; exact hbh
  have hTmpl₂ : ∀ v : PAM M, v < (B₀ : PAM M) → v ≠ 190 → v ≠ 191 → usesVarA v tmpl₂ = 0 := by
    intro v hvB₀ hv190 hv191
    have hvB : v < (B_nat : PAM M) := lt_of_lt_of_le hvB₀ (natCast_le_pam' (le_max_left _ _))
    have hvS : v < S := lt_trans hvB hBltS
    have hr₀'_v : rEval r₀' v = v := by
      rw [rEval_rSwapsA, swapListEval_mkSwapListA]
      refine listSwapEval_not_mem ps₀ ?_
      simp only [swapEndpoints, ps₀, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ne_of_lt (lt_of_lt_of_le hvS (le_add_right_pam _ _)),
        ne_of_lt (lt_of_lt_of_le hvS (le_add_right_pam _ _)), hv190, hv191⟩
    rw [← hr₀'_v, usesVarA_renameA, ← hr₀_high hvS, usesVarA_renameA]
    exact usesVarA_eq_zero_of_ge (le_trans hfr (le_trans (le_of_lt hKltS) (le_add_right_pam _ _)))
  have hP := hCore tmpl₂ hbd₂ hbh₂ hTmpl₂
  -- Renaming 1: `r_park := rBlockSwapA S 0 (S + K)` moves `[0, S)` ↔ `[S + K, 2*S + K)`, keeping
  -- `[S, S + K)` fixed.
  let r_park : PAM M := rBlockSwapA S 0 (S + K)
  have hS_SK : S ≤ S + K := le_add_right_pam _ _
  have hrp_lt {x : PAM M} (hx : x < 300) : rEval r_park x = S + K + x := by
    rw [rEval_rBlockSwapA]
    have hltS : x < S := lt_trans hx h300ltS
    have hx0 : x - 0 = x := (sub_eq_iff_eq_add_pam (zero_le_pam x)).mpr (zero_add x).symm
    rw [blockSwapA_low (by simpa [zero_add] using hS_SK) (zero_le_pam _)
      (by simpa [zero_add] using hltS), hx0]
  have hlt300 : ∀ {k : ℕ} {x : PAM M}, k < 300 →
      ((k : ℕ) : PAM M) = x → x < (300 : PAM M) := by
    intro k x hk hkx; rw [← hkx]; exact natCast_lt_pam' hk
  have hp190 := hrp_lt (hlt300 (k := 190) (by decide) Nat.cast_ofNat)
  have hp191 := hrp_lt (hlt300 (k := 191) (by decide) Nat.cast_ofNat)
  have hp192 := hrp_lt (hlt300 (k := 192) (by decide) Nat.cast_ofNat)
  have hp193 := hrp_lt (hlt300 (k := 193) (by decide) Nat.cast_ofNat)
  have hp194 := hrp_lt (hlt300 (k := 194) (by decide) Nat.cast_ofNat)
  have hp195 := hrp_lt (hlt300 (k := 195) (by decide) Nat.cast_ofNat)
  have hp200 := hrp_lt (hlt300 (k := 200) (by decide) Nat.cast_ofNat)
  have hp201 : rEval r_park ((200 : PAM M) + 1) = S + K + 200 + 1 :=
    (hrp_lt (hlt300 (k := 201) (by decide) (cast_add_eq_pam (a := 200) (b := 1)))).trans (by ring)
  have hp202 : rEval r_park ((200 : PAM M) + 2) = S + K + 200 + 2 :=
    (hrp_lt (hlt300 (k := 202) (by decide) (cast_add_eq_pam (a := 200) (b := 2)))).trans (by ring)
  have hp203 : rEval r_park ((200 : PAM M) + 3) = S + K + 200 + 3 :=
    (hrp_lt (hlt300 (k := 203) (by decide) (cast_add_eq_pam (a := 200) (b := 3)))).trans (by ring)
  have hp204 : rEval r_park ((200 : PAM M) + 4) = S + K + 200 + 4 :=
    (hrp_lt (hlt300 (k := 204) (by decide) (cast_add_eq_pam (a := 200) (b := 4)))).trans (by ring)
  have h1 := ndProvA_zf_rename r_park _ _ hP
  have h1_wf : ∀ {z : PAM M}, z < 300 →
      renameA r_park (fWFA (200 : PAM M) z) = fWFA (S + K + 200) (S + K + z) := by
    intro z hz
    exact (renameA_fWFA_of_shift hp200 hp201 hp202 hp203 hp204).trans (by rw [hrp_lt hz])
  have h1_clos : renameA r_park (hullClosA 200 tmpl₂ 190 191 192 193 194 195) =
      hullClosA (S + K + 200) (renameA r_park tmpl₂)
        (S + K + 190) (S + K + 191) (S + K + 192) (S + K + 193) (S + K + 194) (S + K + 195) :=
    (renameA_hullClosA_of_shift hp200 hp201 hp202 hp203 hp204).trans
      (by rw [hp190, hp191, hp192, hp193, hp194, hp195])
  have h1_seed : renameA r_park (hullSeedA 200 tmpl₂ 190 192 195) =
      hullSeedA (S + K + 200) (renameA r_park tmpl₂) (S + K + 190) (S + K + 192) (S + K + 195) :=
    (renameA_hullSeedA_of_shift hp200 hp201 hp202 hp203 hp204).trans (by rw [hp190, hp192, hp195])
  simp only [ctxMapRenameA_cons, ctxMapRenameA_zero, renameA_fExA, renameA_fAndA,
    h1_wf (hlt300 (k := 191) (by decide) Nat.cast_ofNat),
    h1_wf (hlt300 (k := 192) (by decide) Nat.cast_ofNat),
    h1_clos, h1_seed, hp192] at h1
  -- Renaming 2: `r_restore := rBlockSwapA K 0 S` swaps `[0, K)` ↔ `[S, S + K)`, fixing `≥ S + K`.
  let r_restore : PAM M := rBlockSwapA K 0 S
  have hK_le_S : K ≤ S := le_trans (le_add_right_pam K 10) hKS
  have hrr_ge (x : PAM M) : rEval r_restore (S + K + x) = S + K + x := by
    rw [rEval_rBlockSwapA]
    exact blockSwapA_zero_ge hK_le_S (le_add_right_pam (S + K) x)
  have hrr_ge_add (a b : PAM M) : rEval r_restore (S + K + a + b) = S + K + a + b := by
    rw [add_assoc (S + K) a b]; exact hrr_ge (a + b)
  have h2 := ndProvA_zf_rename r_restore _ _ h1
  have h2_wf (z : PAM M) :
      renameA r_restore (fWFA (S + K + 200) (S + K + z)) =
        fWFA (S + K + 200) (S + K + z) :=
    (renameA_fWFA_of_shift (hrr_ge 200) (hrr_ge_add 200 1) (hrr_ge_add 200 2)
      (hrr_ge_add 200 3) (hrr_ge_add 200 4)).trans (by rw [hrr_ge z])
  have h2_clos :
      renameA r_restore (hullClosA (S + K + 200) (renameA r_park tmpl₂)
        (S + K + 190) (S + K + 191) (S + K + 192) (S + K + 193) (S + K + 194) (S + K + 195)) =
      hullClosA (S + K + 200) (renameA r_restore (renameA r_park tmpl₂))
        (S + K + 190) (S + K + 191) (S + K + 192) (S + K + 193) (S + K + 194) (S + K + 195) :=
    (renameA_hullClosA_of_shift (hrr_ge 200) (hrr_ge_add 200 1) (hrr_ge_add 200 2)
      (hrr_ge_add 200 3) (hrr_ge_add 200 4)).trans
      (by rw [hrr_ge 190, hrr_ge 191, hrr_ge 192, hrr_ge 193, hrr_ge 194, hrr_ge 195])
  have h2_seed :
      renameA r_restore (hullSeedA (S + K + 200) (renameA r_park tmpl₂)
        (S + K + 190) (S + K + 192) (S + K + 195)) =
      hullSeedA (S + K + 200) (renameA r_restore (renameA r_park tmpl₂))
        (S + K + 190) (S + K + 192) (S + K + 195) :=
    (renameA_hullSeedA_of_shift (hrr_ge 200) (hrr_ge_add 200 1) (hrr_ge_add 200 2)
      (hrr_ge_add 200 3) (hrr_ge_add 200 4)).trans (by rw [hrr_ge 190, hrr_ge 192, hrr_ge 195])
  simp only [ctxMapRenameA_cons, ctxMapRenameA_zero, renameA_fExA, renameA_fAndA,
    h2_wf 191, h2_wf 192, h2_clos, h2_seed, hrr_ge 192] at h2
  -- Renaming 3: `r_final` maps `S + K + {190..195, 200..204}` back to `{d, h, C, u, p, w, K..K+4}`,
  -- leaving all other variables `< K` of `ψ` fixed!
  let ps_f : List (PAM M × PAM M) :=
    [(S + K + 190, d), (S + K + 191, h), (S + K + 192, C), (S + K + 193, u),
     (S + K + 194, p), (S + K + 195, w),
     (S + K + 200, K), (S + K + 201, K + 1), (S + K + 202, K + 2),
     (S + K + 203, K + 3), (S + K + 204, K + 4)]
  have hLf : (ps_f.map Prod.fst).Nodup := by
    refine nodup_of_adjLt ?_
    simp only [ps_f, List.map_cons, List.map_nil, adjLt]
    exact ⟨add_lt_cast_pam (S + K) (i := 190) (j := 191) (by decide),
      add_lt_cast_pam (S + K) (i := 191) (j := 192) (by decide),
      add_lt_cast_pam (S + K) (i := 192) (j := 193) (by decide),
      add_lt_cast_pam (S + K) (i := 193) (j := 194) (by decide),
      add_lt_cast_pam (S + K) (i := 194) (j := 195) (by decide),
      add_lt_cast_pam (S + K) (i := 195) (j := 200) (by decide),
      add_lt_cast_pam (S + K) (i := 200) (j := 201) (by decide),
      add_lt_cast_pam (S + K) (i := 201) (j := 202) (by decide),
      add_lt_cast_pam (S + K) (i := 202) (j := 203) (by decide),
      add_lt_cast_pam (S + K) (i := 203) (j := 204) (by decide), trivial⟩
  have hRf : (ps_f.map Prod.snd).Nodup := by
    have hKnd : ([K, K + 1, K + 2, K + 3, K + 4] : List (PAM M)).Nodup := by
      refine nodup_of_adjLt ?_
      simp only [adjLt]
      exact ⟨lt_add_pos_pam K zero_lt_one_pam,
        add_lt_cast_pam K (i := 1) (j := 2) (by decide),
        add_lt_cast_pam K (i := 2) (j := 3) (by decide),
        add_lt_cast_pam K (i := 3) (j := 4) (by decide), trivial⟩
    have not_in_K : ∀ z : PAM M, z < K → z ∉ ([K, K + 1, K + 2, K + 3, K + 4] : List (PAM M)) := by
      intro z hz hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact lt_irrefl _ hz
      · exact absurd hz (not_lt_of_ge (le_add_right_pam _ _))
      · exact absurd hz (not_lt_of_ge (le_add_right_pam _ _))
      · exact absurd hz (not_lt_of_ge (le_add_right_pam _ _))
      · exact absurd hz (not_lt_of_ge (le_add_right_pam _ _))
    have h6nd : ([d, h, C, u, p, w] : List (PAM M)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hdh, hCd.symm, hud.symm, hpd.symm, hwd.symm⟩,
        ⟨hCh.symm, huh.symm, hph.symm, hwh.symm⟩,
        ⟨hCu, hCp, hCw⟩, ⟨hup, huw⟩, hpw⟩
    change ([d, h, C, u, p, w] ++ [K, K + 1, K + 2, K + 3, K + 4] : List (PAM M)).Nodup
    rw [List.nodup_append]
    refine ⟨h6nd, hKnd, fun a ha b hb heq => ?_⟩
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact not_in_K _ hd hb | exact not_in_K _ hh hb | exact not_in_K _ hC hb |
              exact not_in_K _ hu hb | exact not_in_K _ hp hb | exact not_in_K _ hw hb
  have hLge_f : ∀ z ∈ ps_f.map Prod.fst, S + K ≤ z := by
    intro z hz
    simp only [ps_f, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact le_add_right_pam _ _
  have hRlt_f : ∀ z ∈ ps_f.map Prod.snd, z < S + K := by
    intro z hz
    have hK5 : K + 5 ≤ S + K := by rw [add_comm S K]; exact add_le_add_pam le_rfl (by
      exact le_trans (natCast_le_pam' (by decide : 5 ≤ 300)) (le_of_lt h300ltS))
    have hK4lt : K + 4 < S + K :=
      lt_of_lt_of_le (add_lt_cast_pam K (i := 4) (j := 5) (by decide)) hK5
    have hK3lt : K + 3 < S + K := lt_trans (add_lt_cast_pam K (i := 3) (j := 4) (by decide)) hK4lt
    have hK2lt : K + 2 < S + K := lt_trans (add_lt_cast_pam K (i := 2) (j := 3) (by decide)) hK3lt
    have hK1lt : K + 1 < S + K := lt_trans (add_lt_cast_pam K (i := 1) (j := 2) (by decide)) hK2lt
    have hK0lt : K < S + K := lt_trans (lt_add_pos_pam K zero_lt_one_pam) hK1lt
    simp only [ps_f, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_trans hd hK0lt
    · exact lt_trans hh hK0lt
    · exact lt_trans hC hK0lt
    · exact lt_trans hu hK0lt
    · exact lt_trans hp hK0lt
    · exact lt_trans hw hK0lt
    · exact hK0lt
    · exact hK1lt
    · exact hK2lt
    · exact hK3lt
    · exact hK4lt
  have hnd_f := nodup_swapEndpoints_split hLf hRf hLge_f hRlt_f
  let r_final : PAM M := rSwapsA (mkSwapListA ps_f)
  have hswf (a b : PAM M) (hm : (a, b) ∈ ps_f) : rEval r_final a = b := by
    rw [rEval_rSwapsA, swapListEval_mkSwapListA]; exact listSwapEval_fst ps_f hnd_f (a, b) hm
  have sw190 : rEval r_final (S + K + 190) = d := hswf (S + K + 190) d (by simp [ps_f])
  have sw191 : rEval r_final (S + K + 191) = h := hswf (S + K + 191) h (by simp [ps_f])
  have sw192 : rEval r_final (S + K + 192) = C := hswf (S + K + 192) C (by simp [ps_f])
  have sw193 : rEval r_final (S + K + 193) = u := hswf (S + K + 193) u (by simp [ps_f])
  have sw194 : rEval r_final (S + K + 194) = p := hswf (S + K + 194) p (by simp [ps_f])
  have sw195 : rEval r_final (S + K + 195) = w := hswf (S + K + 195) w (by simp [ps_f])
  have sw200 : rEval r_final (S + K + 200) = K := hswf (S + K + 200) K (by simp [ps_f])
  have sw201 : rEval r_final ((S + K + 200 : PAM M) + 1) = K + 1 := by
    rw [add_assoc,
      ofNat_add_eq_pam (a := 200) (b := 1) (c := 201) (x := 200) (y := 1) (z := 201) rfl
      Nat.cast_ofNat Nat.cast_one Nat.cast_ofNat]
    exact hswf (S + K + 201) (K + 1) (by simp [ps_f])
  have sw202 : rEval r_final ((S + K + 200 : PAM M) + 2) = K + 2 := by
    rw [add_assoc,
      ofNat_add_eq_pam (a := 200) (b := 2) (c := 202) (x := 200) (y := 2) (z := 202) rfl
      Nat.cast_ofNat Nat.cast_ofNat Nat.cast_ofNat]
    exact hswf (S + K + 202) (K + 2) (by simp [ps_f])
  have sw203 : rEval r_final ((S + K + 200 : PAM M) + 3) = K + 3 := by
    rw [add_assoc,
      ofNat_add_eq_pam (a := 200) (b := 3) (c := 203) (x := 200) (y := 3) (z := 203) rfl
      Nat.cast_ofNat Nat.cast_ofNat Nat.cast_ofNat]
    exact hswf (S + K + 203) (K + 3) (by simp [ps_f])
  have sw204 : rEval r_final ((S + K + 200 : PAM M) + 4) = K + 4 := by
    rw [add_assoc,
      ofNat_add_eq_pam (a := 200) (b := 4) (c := 204) (x := 200) (y := 4) (z := 204) rfl
      Nat.cast_ofNat Nat.cast_ofNat Nat.cast_ofNat]
    exact hswf (S + K + 204) (K + 4) (by simp [ps_f])
  have hpsi_back : renameA r_final (renameA r_restore (renameA r_park tmpl₂)) = ψ := by
    refine renameA_chain5_eq_self fun v hv => ?_
    have hvK : v < K := by
      by_contra hge
      exact hv (usesVarA_eq_zero_of_ge (le_trans hfr (le_of_not_gt hge)))
    have hvS : v < S := lt_trans hvK hKltS
    rw [hr₀_lt hvS]
    by_cases hvd : v = d
    · subst hvd
      rw [hr₀'_d, hp190, hrr_ge 190, sw190]
    · by_cases hvh : v = h
      · subst hvh
        rw [hr₀'_h, hp191, hrr_ge 191, sw191]
      · have hr₀'_Sv : rEval r₀' (S + v) = S + v := by
          rw [rEval_rSwapsA, swapListEval_mkSwapListA]
          refine listSwapEval_not_mem ps₀ ?_
          simp only [swapEndpoints, ps₀, List.map_cons, List.map_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun heq => hvd ((add_left_inj_pam S).mp heq),
            fun heq => hvh ((add_left_inj_pam S).mp heq),
            ne_of_gt (lt_trans (natCast_lt_pam' (by decide : 190 < 300)) (lt_of_lt_of_le h300ltS
              (le_add_right_pam _ _))),
            ne_of_gt (lt_trans (natCast_lt_pam' (by decide : 191 < 300)) (lt_of_lt_of_le h300ltS
              (le_add_right_pam _ _)))⟩
        have hrp_Sv : rEval r_park (S + v) = S + v := by
          rw [rEval_rBlockSwapA]
          refine blockSwapA_mid hS_SK (le_add_right_pam _ _) (add_lt_add_left_pam hvK S)
        have hrr_Sv : rEval r_restore (S + v) = v := by
          rw [rEval_rBlockSwapA]
          refine (blockSwapA_zero_high hK_le_S (le_add_right_pam _ _)
            (add_lt_add_left_pam hvK S)).trans ?_
          rw [add_comm S v, add_sub_cancel_right_pam]
        have hrf_v : rEval r_final v = v := by
          rw [rEval_rSwapsA, swapListEval_mkSwapListA]
          refine listSwapEval_not_mem ps_f ?_
          have hvC : v ≠ C := fun heq => hv (heq ▸ hψC)
          have hvu : v ≠ u := fun heq => hv (heq ▸ hψu)
          have hvp : v ≠ p := fun heq => hv (heq ▸ hψp)
          have hvw : v ≠ w := fun heq => hv (heq ▸ hψw)
          have hvltSK : v < S + K := lt_of_lt_of_le hvS (le_add_right_pam _ _)
          simp only [swapEndpoints, ps_f, List.map_cons, List.map_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            hvd, hvh, hvC, hvu, hvp, hvw, ne_of_lt hvK,
            ne_of_lt (lt_trans hvK (lt_add_pos_pam K zero_lt_one_pam)),
            ne_of_lt (lt_trans hvK (lt_add_pos_pam K (natCast_lt_pam' (by decide : 0 < 2)))),
            ne_of_lt (lt_trans hvK (lt_add_pos_pam K (natCast_lt_pam' (by decide : 0 < 3)))),
            ne_of_lt (lt_trans hvK (lt_add_pos_pam K (natCast_lt_pam' (by decide : 0 < 4))))⟩ <;>
          · exact ne_of_lt (lt_of_lt_of_le hvltSK (le_add_right_pam _ _))
        rw [hr₀'_Sv, hrp_Sv, hrr_Sv, hrf_v]
  have h3 := ndProvA_zf_rename r_final _ _ h2
  have h3_wf_191 : renameA r_final (fWFA (S + K + 200) (S + K + 191)) = fWFA K h :=
    (renameA_fWFA_of_shift sw200 sw201 sw202 sw203 sw204).trans (by rw [sw191])
  have h3_wf_192 : renameA r_final (fWFA (S + K + 200) (S + K + 192)) = fWFA K C :=
    (renameA_fWFA_of_shift sw200 sw201 sw202 sw203 sw204).trans (by rw [sw192])
  have h3_clos :
      renameA r_final (hullClosA (S + K + 200) (renameA r_restore (renameA r_park tmpl₂))
        (S + K + 190) (S + K + 191) (S + K + 192) (S + K + 193) (S + K + 194) (S + K + 195)) =
      hullClosA K ψ d h C u p w :=
    (renameA_hullClosA_of_shift sw200 sw201 sw202 sw203 sw204).trans
      (by rw [hpsi_back, sw190, sw191, sw192, sw193, sw194, sw195])
  have h3_seed :
      renameA r_final (hullSeedA (S + K + 200) (renameA r_restore (renameA r_park tmpl₂))
        (S + K + 190) (S + K + 192) (S + K + 195)) =
      hullSeedA K ψ d C w :=
    (renameA_hullSeedA_of_shift sw200 sw201 sw202 sw203 sw204).trans
      (by rw [hpsi_back, sw190, sw192, sw195])
  simp only [ctxMapRenameA_cons, ctxMapRenameA_zero, renameA_fExA, renameA_fAndA,
    h3_wf_191, h3_wf_192, h3_clos, h3_seed, sw192] at h3
  exact ndProvA_impE (ndProvA_weaken_nil Γ (ndProvA_impI h3)) hWF

/-- Internal `HullWFStmtA` inside every `PAM M`. -/
theorem hullWFStmtA : HullWFStmtA M :=
  hullWF_of_core HullP.d_hull0.varBound hull0_inst_core

/-- Internal `C_NEQ + G_B2` inconsistency inside `PAM M` yields `MZFInconsistent M`. -/
theorem cInconsistentA_to_mzfInconsistent (hc : ZfcIndependentTm.Sigma1.CInconsistentA (PAM M)) :
    MZFInconsistent M :=
  ndProvA_bot_to_mzfInconsistent (cgb2_inconsistentA stagesKitA hullWFStmtA hc)

end Helpers
end ConjectureMachines.Semantics.PA.Zf173
