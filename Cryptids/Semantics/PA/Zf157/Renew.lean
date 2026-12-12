/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Expose

/-!
# Down the tower: the run between two renewals, inside a model of PA
-/

@[expose] public section

noncomputable section
namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N)

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M


/-! ## The register `H` after an axiom command exceeds its parameter -/

theorem lt_IA_left (x y : PAM M) : x < IA x y := by
  obtain ⟨c, hc⟩ := le_CA_right y x
  refine lt_of_lt_of_le (lt_succ_self_pam x) ⟨c + 3 * (x + c) + 3, ?_⟩
  unfold IA
  rw [← hc]
  ring

theorem lt_IA_right (x y : PAM M) : y < IA x y := by
  obtain ⟨c, hc⟩ := le_CA_left y x
  refine lt_of_lt_of_le (lt_succ_self_pam y) ⟨c + 3 * (y + c) + 3, ?_⟩
  unfold IA
  rw [← hc]
  ring

theorem lt_A16A (a d h : PAM M) : a < A16A a d h := by
  unfold A16A QA
  exact lt_trans (lt_IA_right _ a) (lt_trans (lt_IA_left _ d)
    (lt_trans (lt_succ_self_pam _) (lt_IA_left _ _)))

theorem lt_GA (a d h : PAM M) : a < GA a d h := by
  unfold GA NA KA A34A JA MA
  exact lt_trans (lt_IA_left a d) (lt_trans (lt_succ_self_pam _) (lt_trans (lt_succ_self_pam _)
    (lt_trans (lt_IA_left _ _) (lt_trans (lt_IA_left _ _) (lt_trans (lt_IA_left _ _)
      (lt_trans (lt_IA_left _ _) (lt_IA_left _ _)))))))

theorem axNext_h_gt (t h d w r a : PAM M) : a < (axNext t h d w r a).h := by
  unfold axNext
  split_ifs
  · exact lt_A16A _ _ _
  · exact lt_A16A _ _ _
  · exact lt_GA _ _ _

/-- The run halts, or reaches the renewal of the marker `e + 1` with a cursor below `j`,
without increasing the cursor or the potential. -/
def Nx (e t h d W c j : PAM M) : Prop :=
  Hlt (18, mk8 W 0 t c 0 d h 0) ∨
    ∃ t' d' l', R (18, mk8 W 0 t c 0 d h 0) (18, mk8 0 0 t' l' 0 d' (e + 1) 0) ∧
      l' < j ∧ l' ≤ c ∧ d' + l' ≤ d + c

theorem paDef_Nx {k : ℕ} {fe ft fh fd fW fc fj : (Fin k → PAM M) → PAM M}
    (he : PAFunN k fe) (ht : PAFunN k ft) (hh : PAFunN k fh) (hd : PAFunN k fd)
    (hW : PAFunN k fW) (hc : PAFunN k fc) (hj : PAFunN k fj) :
    PADefN k (fun xs => Nx (fe xs) (ft xs) (fh xs) (fd xs) (fW xs) (fc xs) (fj xs)) := by
  have w3 : ∀ {f : (Fin k → PAM M) → PAM M}, PAFunN k f →
      PAFunN (k + 3) (fun us => f (Fin.init (Fin.init (Fin.init us)))) :=
    fun hf => paFun_weaken (paFun_weaken (paFun_weaken hf))
  refine paDef_or
    (paDef_Hlt 18
      (f := fun r (xs : Fin k → PAM M) => mk8 (fW xs) 0 (ft xs) (fc xs) 0 (fd xs) (fh xs) 0 r)
      (paFun_mk8 hW (paFun_const 0) ht hc (paFun_const 0) hd hh (paFun_const 0))) ?_
  exact paDef_ex' (Q := fun xs t' => ∃ d' l',
      R (18, mk8 (fW xs) 0 (ft xs) (fc xs) 0 (fd xs) (fh xs) 0)
        (18, mk8 0 0 t' l' 0 d' (fe xs + 1) 0) ∧ l' < fj xs ∧ l' ≤ fc xs ∧
        d' + l' ≤ fd xs + fc xs)
    (paDef_ex' (Q := fun (zs : Fin (k + 1) → PAM M) d' => ∃ l',
        R (18, mk8 (fW (Fin.init zs)) 0 (ft (Fin.init zs)) (fc (Fin.init zs)) 0
            (fd (Fin.init zs)) (fh (Fin.init zs)) 0)
          (18, mk8 0 0 (zs (Fin.last k)) l' 0 d' (fe (Fin.init zs) + 1) 0) ∧
        l' < fj (Fin.init zs) ∧ l' ≤ fc (Fin.init zs) ∧
        d' + l' ≤ fd (Fin.init zs) + fc (Fin.init zs))
      (paDef_ex' (Q := fun (ys : Fin (k + 2) → PAM M) l' =>
          R (18, mk8 (fW (Fin.init (Fin.init ys))) 0 (ft (Fin.init (Fin.init ys)))
              (fc (Fin.init (Fin.init ys))) 0 (fd (Fin.init (Fin.init ys)))
              (fh (Fin.init (Fin.init ys))) 0)
            (18, mk8 0 0 (Fin.init ys (Fin.last k)) l' 0 (ys (Fin.last (k + 1)))
              (fe (Fin.init (Fin.init ys)) + 1) 0) ∧
          l' < fj (Fin.init (Fin.init ys)) ∧ l' ≤ fc (Fin.init (Fin.init ys)) ∧
          ys (Fin.last (k + 1)) + l' ≤
            fd (Fin.init (Fin.init ys)) + fc (Fin.init (Fin.init ys)))
        (paDef_and
          (paDef_R 18 18
            (f := fun r (us : Fin (k + 3) → PAM M) =>
              mk8 (fW (Fin.init (Fin.init (Fin.init us)))) 0
                (ft (Fin.init (Fin.init (Fin.init us))))
                (fc (Fin.init (Fin.init (Fin.init us)))) 0
                (fd (Fin.init (Fin.init (Fin.init us))))
                (fh (Fin.init (Fin.init (Fin.init us)))) 0 r)
            (g := fun r (us : Fin (k + 3) → PAM M) =>
              mk8 0 0 (Fin.init (Fin.init us) (Fin.last k)) (us (Fin.last (k + 2))) 0
                (Fin.init us (Fin.last (k + 1)))
                (fe (Fin.init (Fin.init (Fin.init us))) + 1) 0 r)
            (paFun_mk8 (w3 hW) (paFun_const 0) (w3 ht) (w3 hc) (paFun_const 0) (w3 hd) (w3 hh)
              (paFun_const 0))
            (paFun_mk8 (paFun_const 0) (paFun_const 0)
              (paFun_weaken (paFun_weaken (paFun_proj (Fin.last k))))
              (paFun_proj (Fin.last (k + 2))) (paFun_const 0)
              (paFun_weaken (paFun_proj (Fin.last (k + 1))))
              (paFun_add (w3 he) (paFun_const 1)) (paFun_const 0)))
          (paDef_and (paDef_lt (paFun_proj (Fin.last (k + 2))) (w3 hj))
            (paDef_and (paDef_le (paFun_proj (Fin.last (k + 2))) (w3 hc))
              (paDef_le
                (paFun_add (paFun_weaken (paFun_proj (Fin.last (k + 1))))
                  (paFun_proj (Fin.last (k + 2))))
                (paFun_add (w3 hd) (w3 hc))))))))

section
variable (u : PAM M)

/-- A cursor at most one level above `j` leaves a cursor below `j`. -/
theorem fin_bound (hu : 2 ≤ u) {e n W t h d l i j : PAM M} (hW : Hd e (n + 1) W)
    (hl : l ≤ Tw u (i + 1)) (hj : Tw u i < j) : Nx e t h d W l j := by
  rcases expose e l (n + 1) W t h d hW with hH | ⟨t', d', l', hR, hS, hP⟩
  · exact .inl hH
  · have h2 := SnLe.shift _ _ _ (SnLe.shift _ _ _ hS)
    have h3 : Sf (Sf l') ≤ Sf (Sf (Tw u i)) :=
      le_trans (SnLe.le _ _ _ h2) (le_trans hl (Tw_succ_le u hu i))
    exact .inr ⟨t', d', l', hR, lt_of_le_of_lt (le_of_Sf_le (le_of_Sf_le h3)) hj,
      SnLe.le _ _ _ hS, hP⟩

/-- One axiom command, then on to the renewal. -/
theorem one_more {e n W t h d k a : PAM M} (hW : Hd e n W) (ha : (UA k).1 = a + 2) :
    Hlt (18, mk8 W 0 t k 0 d h 0) ∨
      ∃ t' d' l', R (18, mk8 W 0 t k 0 d h 0) (18, mk8 0 0 t' l' 0 d' (e + 1) 0) ∧
        SnLe (n + 5) l' k ∧ d' + l' ≤ d + k := by
  have hW0 := hW.ne_zero
  have hstep := (round_pos ⟨t, h, d, W, k⟩ hW0).2.2 a ha
  have hpk := CA_UA k
  rw [ha] at hpk
  have hc : Sf (axNext t h d W (UA k).2 a).l ≤ k := by
    have := axNext_l_le t h d W (UA k).2 a
    rwa [hpk] at this
  have hp : (axNext t h d W (UA k).2 a).d + (axNext t h d W (UA k).2 a).l ≤ d + k := by
    have := axNext_pot t h d W (UA k).2 a
    rw [hpk] at this
    exact le_trans this ⟨d, add_comm _ _⟩
  rcases axNext_hd (hW.push t) h d (UA k).2 a with hd2 | hd3
  · rcases ExpS.step hstep hc hp (expose e _ _ _ _ _ _ hd2) with hH | ⟨t', d', l', hR, hS, hP⟩
    · exact .inl hH
    · refine .inr ⟨t', d', l', hR, ?_, hP⟩
      have e1 : n + 1 + 2 + 1 + 1 = n + 5 := by ring
      rwa [e1] at hS
  · rcases ExpS.step hstep hc hp (expose e _ _ _ _ _ _ hd3) with hH | ⟨t', d', l', hR, hS, hP⟩
    · exact .inl hH
    · refine .inr ⟨t', d', l', hR, SnLe.drop 1 (n + 5) l' k ?_, hP⟩
      have e1 : n + 1 + 2 + 1 + 1 + 1 = n + 5 + 1 := by ring
      rwa [e1] at hS

theorem tw_shift {c j i : PAM M} (h : c + j = Tw u i) : CA (3 + j) c + j = Tw u (i + 1) := by
  rw [Tw_succ, ← h, CA_shift]

/-- The cursor one level up, read as a command. -/
theorem tw_cursor {c c₀ j i : PAM M} (h : c + j = Tw u (i + 1)) (h₀ : j + c₀ = Tw u i) :
    c = CA (3 + j) c₀ := by
  rw [add_comm] at h₀
  exact (add_right_inj_pam j).mp (h.trans (tw_shift u h₀).symm)

theorem miss_ne (h j : PAM M) : 1 + j ≠ h + (3 + j) := by
  intro e
  have e2 : (0 : PAM M) + (1 + j) = (h + 2) + (1 + j) :=
    calc (0 : PAM M) + (1 + j) = 1 + j := zero_add _
      _ = h + (3 + j) := e
      _ = (h + 2) + (1 + j) := by ring
  have e3 := (add_right_inj_pam (1 + j)).mp e2
  exact add_one_ne_zero (h + 1) ((show h + 1 + 1 = h + 2 by ring).trans e3.symm)

/-- Two levels: the command at the top is an axiom command, four applications of `S` remain. -/
theorem route4 (hu : 2 ≤ u) {e n W t h d c i j : PAM M} (hW : Hd e (n + 1) W)
    (hc : c + j = Tw u (i + 1 + 1)) (hle : j ≤ Tw u (i + 1)) (hlt : Tw u i < j) :
    Nx e t h d W c j := by
  obtain ⟨c₁, hc₁⟩ := hle
  have hcc := tw_cursor u hc hc₁
  have ha : (UA c).1 = (1 + j) + 2 := by
    rw [hcc, UA_CA]
    ring
  rcases one_more (t := t) (h := h) (d := d) hW ha with hH | ⟨t', d', l', hR, hS, hP⟩
  · exact .inl hH
  · have hS' := hS
    have e1 : n + 1 + 5 = n + 2 + 1 + 1 + 1 + 1 := by ring
    rw [e1] at hS
    have h4 := SnLe.shift _ _ _ (SnLe.shift _ _ _ (SnLe.shift _ _ _ (SnLe.shift _ _ _ hS)))
    have hcT : c ≤ Tw u (i + 1 + 1) := by
      rw [← hc]
      exact le_add_right_pam c j
    have hT : Tw u (i + 1 + 1) ≤ Sf (Sf (Sf (Sf (Tw u i)))) :=
      le_trans (Tw_succ_le u hu (i + 1)) (Sf_mono (Sf_mono (Tw_succ_le u hu i)))
    have h5 := le_trans (SnLe.le _ _ _ h4) (le_trans hcT hT)
    exact .inr ⟨t', d', l', hR, lt_of_le_of_lt
      (le_of_Sf_le (le_of_Sf_le (le_of_Sf_le (le_of_Sf_le h5)))) hlt, SnLe.le _ _ _ hS', hP⟩

/-- Three levels: six applications of `S` remain. -/
theorem route6 (hu : 2 ≤ u) {e n W t h d c i j : PAM M} (hW : Hd e (n + 1) W)
    (hc : c + j = Tw u (i + 1 + 1 + 1)) (hle : j ≤ Tw u (i + 1 + 1)) (hlt : Tw u i < j) :
    Nx e t h d W c j := by
  obtain ⟨c₁, hc₁⟩ := hle
  have hcc := tw_cursor u hc hc₁
  have ha : (UA c).1 = (1 + j) + 2 := by
    rw [hcc, UA_CA]
    ring
  rcases one_more (t := t) (h := h) (d := d) hW ha with hH | ⟨t', d', l', hR, hS, hP⟩
  · exact .inl hH
  · have hS' := hS
    have e1 : n + 1 + 5 = n + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e1] at hS
    have h6 := SnLe.shift _ _ _ (SnLe.shift _ _ _ (SnLe.shift _ _ _ (SnLe.shift _ _ _
      (SnLe.shift _ _ _ (SnLe.shift _ _ _ hS)))))
    have hcT : c ≤ Tw u (i + 1 + 1 + 1) := by
      rw [← hc]
      exact le_add_right_pam c j
    have hT : Tw u (i + 1 + 1 + 1) ≤ Sf (Sf (Sf (Sf (Sf (Sf (Tw u i)))))) :=
      le_trans (Tw_succ_le u hu (i + 1 + 1))
        (Sf_mono (Sf_mono (le_trans (Tw_succ_le u hu (i + 1))
          (Sf_mono (Sf_mono (Tw_succ_le u hu i))))))
    have h7 := le_trans (SnLe.le _ _ _ h6) (le_trans hcT hT)
    exact .inr ⟨t', d', l', hR, lt_of_le_of_lt
      (le_of_Sf_le (le_of_Sf_le (le_of_Sf_le (le_of_Sf_le (le_of_Sf_le (le_of_Sf_le h7))))))
      hlt, SnLe.le _ _ _ hS', hP⟩

theorem tw0_le5 : Tw u 0 ≤ Sf (Sf (Sf (Sf (Sf u)))) := by
  rw [Tw_zero]
  exact le_trans (le_Sf _) (le_trans (le_Sf _) (le_trans (le_Sf _) (le_Sf _)))

theorem tw1_le5 (hu : 2 ≤ u) : Tw u (0 + 1) ≤ Sf (Sf (Sf (Sf (Sf u)))) := by
  have h := Tw_succ_le u hu 0
  rw [Tw_zero] at h
  exact le_trans h (le_trans (le_Sf _) (le_Sf _))

theorem tw2_le5 (hu : 2 ≤ u) : Tw u (0 + 1 + 1) ≤ Sf (Sf (Sf (Sf (Sf u)))) := by
  have h1 := Tw_succ_le u hu 0
  rw [Tw_zero] at h1
  exact le_trans (Tw_succ_le u hu (0 + 1)) (Sf_mono (Sf_mono h1))

/-- At the bottom of the tower the stack is deeper than the cursor is long: the renewal is
reached with cursor zero. -/
theorem bottom {e n W t h d c j m : PAM M} (hW : Hd e (n + 1) W) (hj : j ≠ 0)
    (hm : n = m + 3) (hum : u + 1 ≤ m) (hcb : c ≤ Sf (Sf (Sf (Sf (Sf u))))) :
    Nx e t h d W c j := by
  rcases expose e c (n + 1) W t h d hW with hH | ⟨t', d', l', hR, hS, hP⟩
  · exact .inl hH
  · rcases eq_zero_or_exists_succ l' with rfl | ⟨l₀, rfl⟩
    · exact .inr ⟨t', d', 0, hR, lt_of_le_of_ne (zero_le_pam j) (Ne.symm hj), zero_le_pam c, hP⟩
    · exfalso
      have h1 := hS.mono hcb
      have e1 : n + 1 + 1 = m + 1 + 1 + 1 + 1 + 1 := by
        rw [hm]
        ring
      rw [e1] at h1
      have h2 := h1.cancel.cancel.cancel.cancel.cancel
      have h3 := SnLe.grow _ _ _ h2 ⟨l₀, add_comm 1 l₀⟩
      have h4 : u + 1 ≤ u := le_trans hum (le_trans ⟨l₀ + 1, add_comm m (l₀ + 1)⟩ h3)
      exact absurd h4 (not_le.mpr (lt_succ_self_pam u))

theorem inv_small {n i : PAM M} (hinv : 3 * u + 9 ≤ n + i) (hi : i ≤ 2) :
    ∃ m, n = m + 3 ∧ u + 1 ≤ m := by
  obtain ⟨k, hk⟩ := hinv
  obtain ⟨k2, hk2⟩ := hi
  refine ⟨3 * u + 4 + k + k2, ?_, ⟨2 * u + 3 + k + k2, by ring⟩⟩
  apply (add_right_inj_pam 2).mp
  calc n + 2 = n + (i + k2) := by rw [hk2]
    _ = (n + i) + k2 := by ring
    _ = 3 * u + 9 + k + k2 := by rw [← hk]
    _ = 3 * u + 4 + k + k2 + 3 + 2 := by ring

theorem not_mod_one : ¬ ∃ q : PAM M, (0 + 1 : PAM M) = 3 * q ∨ (0 + 1 : PAM M) = 3 * q + 2 := by
  rintro ⟨q, h | h⟩
  · rcases eq_zero_or_exists_succ q with rfl | ⟨q', rfl⟩
    · rw [mul_zero] at h
      exact add_one_ne_zero 0 h
    · have h2 : (0 : PAM M) + 1 = (3 * q' + 2) + 1 := h.trans (by ring)
      have h3 := (add_right_inj_pam 1).mp h2
      exact add_one_ne_zero (3 * q' + 1) ((show 3 * q' + 1 + 1 = 3 * q' + 2 by ring).trans h3.symm)
  · have h2 : (0 : PAM M) + 1 = (3 * q + 1) + 1 := h.trans (by ring)
    have h3 := (add_right_inj_pam 1).mp h2
    exact add_one_ne_zero (3 * q) h3.symm

theorem mod_down {i : PAM M}
    (h : ∃ q : PAM M, i + 1 + 1 + 1 = 3 * q ∨ i + 1 + 1 + 1 = 3 * q + 2) :
    ∃ q : PAM M, i = 3 * q ∨ i = 3 * q + 2 := by
  obtain ⟨q, h | h⟩ := h
  · rcases eq_zero_or_exists_succ q with rfl | ⟨q', rfl⟩
    · rw [mul_zero] at h
      exact absurd h (add_one_ne_zero _)
    · refine ⟨q', .inl ?_⟩
      have h2 : i + 1 + 1 + 1 = 3 * q' + 1 + 1 + 1 := h.trans (by ring)
      exact (add_right_inj_pam 1).mp ((add_right_inj_pam 1).mp ((add_right_inj_pam 1).mp h2))
  · rcases eq_zero_or_exists_succ q with rfl | ⟨q', rfl⟩
    · have h2 : i + 1 + 1 + 1 = 0 + 1 + 1 := h.trans (by ring)
      have h3 := (add_right_inj_pam 1).mp ((add_right_inj_pam 1).mp h2)
      exact absurd h3 (add_one_ne_zero _)
    · refine ⟨q', .inr ?_⟩
      have h2 : i + 1 + 1 + 1 = 3 * q' + 2 + 1 + 1 + 1 := h.trans (by ring)
      exact (add_right_inj_pam 1).mp ((add_right_inj_pam 1).mp ((add_right_inj_pam 1).mp h2))

/-- The claim of the descent through the tower at level `i`. -/
def TLs (e i : PAM M) : Prop :=
  ∀ n W t h d c j : PAM M, Hd e (n + 1) W → c + j = Tw u i → 3 * u + 9 ≤ n + i →
    (∃ q : PAM M, i = 3 * q ∨ i = 3 * q + 2) → 1 + j < h →
    Nx e t h d W c j

theorem paDef_TLs (e : PAM M) : PADef1 (fun i : PAM M => TLs u e i) := by
  refine paDef1_all7 (Q := fun i n W t h d c j => Hd e (n + 1) W → c + j = Tw u i →
    3 * u + 9 ≤ n + i → (∃ q : PAM M, i = 3 * q ∨ i = 3 * q + 2) →
    1 + j < h → Nx e t h d W c j) ?_
  have p := fun (i : Fin 8) => paFun_proj (M := M) i
  exact paDef_imp (paDef_Hd (paFun_const e) (paFun_add (p 1) (paFun_const 1)) (p 2))
    (paDef_imp (paDef_eq (paFun_add (p 6) (p 7)) (paFun_Tw u (p 0)))
      (paDef_imp (paDef_le (paFun_const (3 * u + 9)) (paFun_add (p 1) (p 0)))
        (paDef_imp
          (paDef_ex' (Q := fun (xs : Fin 8 → PAM M) q => xs 0 = 3 * q ∨ xs 0 = 3 * q + 2)
            (paDef_or
              (paDef_eq (paFun_weaken (p 0))
                (paFun_mul (paFun_const 3) (paFun_proj (Fin.last 8))))
              (paDef_eq (paFun_weaken (p 0))
                (paFun_add (paFun_mul (paFun_const 3) (paFun_proj (Fin.last 8)))
                  (paFun_const 2)))))
          (paDef_imp (paDef_lt (paFun_add (paFun_const 1) (p 7)) (p 4))
            (paDef_Nx (paFun_const e) (p 3) (p 4) (p 5) (p 2) (p 6) (p 7))))))

theorem one_ne_three : (1 : PAM M) ≠ 3 := by
  intro e3
  exact add_one_ne_zero (1 : PAM M)
    ((add_right_inj_pam 1).mp
      ((show (1 + 1 + 1 : PAM M) = 3 by ring).trans
        (e3.symm.trans (show (1 : PAM M) = 0 + 1 by ring))))

/-- Complete patterned triples, each without a collision and pushing four entries, down the
tower.  The register `H` stays above the parameter of the next command. -/
theorem triple_loop (hu : 2 ≤ u) (hF : FatalA u) (e : PAM M) : ∀ i : PAM M, TLs u e i := by
  refine strong_ind1 (paDef_TLs u e) ?_
  intro i ih n W t h d c j hW hc hinv hmod hgt
  have hW0 := hW.ne_zero
  have hcle : c ≤ Tw u i := by
    rw [← hc]
    exact le_add_right_pam c j
  have hh1 : 1 + j ≠ h + d := ne_of_lt (lt_of_lt_of_le hgt (le_add_right_pam h d))
  rcases eq_zero_or_exists_succ i with rfl | ⟨i₁, rfl⟩
  · -- level 0
    by_cases hj0 : j = 0
    · subst hj0
      rw [add_zero, Tw_zero] at hc
      subst hc
      have s := cmd_sh t h d W u hW0
      rcases hW.pop with ⟨hn, _⟩ | ⟨m, _, hW'⟩
      · exact absurd hn (add_one_ne_zero n)
      · exact .inl (s.hlt (hF h (UA W).1 d (UA W).2 hW'.ne_zero))
    · obtain ⟨m, hm, hum⟩ := inv_small u hinv (zero_le_pam 2)
      exact bottom u hW hj0 hm hum (le_trans hcle (tw0_le5 u))
  · rcases eq_zero_or_exists_succ i₁ with rfl | ⟨i₂, rfl⟩
    · -- level 1
      by_cases hlt : Tw u 0 < j
      · exact fin_bound u hu hW hcle hlt
      · by_cases hj0 : j = 0
        · exact absurd hmod (not_mod_one)
        · obtain ⟨m, hm, hum⟩ := inv_small u hinv ⟨1, by ring⟩
          exact bottom u hW hj0 hm hum (le_trans hcle (tw1_le5 u hu))
    · rcases eq_zero_or_exists_succ i₂ with rfl | ⟨i₃, rfl⟩
      · -- level 2
        by_cases hlt1 : Tw u (0 + 1) < j
        · exact fin_bound u hu hW hcle hlt1
        · by_cases hlt0 : Tw u 0 < j
          · exact route4 u hu hW hc (not_lt.mp hlt1) hlt0
          · by_cases hj0 : j = 0
            · subst hj0
              rw [add_zero, Tw_succ, Tw_succ, Tw_zero] at hc
              subst hc
              rw [add_zero] at hh1
              have s := cmd_ax_miss t h d W 3 0 u 1 hW0 hh1
                (by rw [add_zero]; exact one_ne_three)
              rw [show (1 + 2 : PAM M) = 3 by ring] at s
              refine .inl (Hlt.of_R1 s (hF _ _ _ _ ?_))
              exact CA_ne_zero (CA_ne_zero (CA_ne_zero (CA_ne_zero hW0)))
            · obtain ⟨m, hm, hum⟩ := inv_small u hinv ⟨0, by ring⟩
              exact bottom u hW hj0 hm hum (le_trans hcle (tw2_le5 u hu))
      · -- level i₃ + 3
        by_cases hlt2 : Tw u (i₃ + 1 + 1) < j
        · exact fin_bound u hu hW hcle hlt2
        · by_cases hlt1 : Tw u (i₃ + 1) < j
          · exact route4 u hu hW hc (not_lt.mp hlt2) hlt1
          · by_cases hlt0 : Tw u i₃ < j
            · exact route6 u hu hW hc (not_lt.mp hlt2) hlt0
            · -- a complete triple
              obtain ⟨c₀, hc₀⟩ := not_lt.mp hlt0
              have hc₀' : c₀ + j = Tw u i₃ := by rw [add_comm]; exact hc₀
              have h1 := tw_shift u hc₀'
              have h2 := tw_shift u h1
              have h3 := tw_shift u h2
              have hcc : c = CA (3 + j) (CA (3 + j) (CA (3 + j) c₀)) :=
                (add_right_inj_pam j).mp (hc.trans h3.symm)
              have step := cmd_ax_miss t h d W (3 + j) (3 + j) c₀ (1 + j) hW0 hh1
                (miss_ne (3 + j) j)
              rw [show (1 + j + 2 : PAM M) = 3 + j by ring, ← hcc] at step
              have hW₄ := (((hW.push t).push (QA d h)).push
                (A7A (1 + j) (3 + j + (3 + j)) (h + d) (3 + j))).push
                (A16A (1 + j) (3 + j + (3 + j)) (h + d))
              rw [show n + 1 + 1 + 1 + 1 + 1 = n + 4 + 1 by ring] at hW₄
              have hlt3 : i₃ < i₃ + 1 + 1 + 1 :=
                lt_trans (lt_succ_self_pam i₃)
                  (lt_trans (lt_succ_self_pam _) (lt_succ_self_pam _))
              have hinv' : 3 * u + 9 ≤ n + 4 + i₃ := le_trans hinv ⟨1, by ring⟩
              have hc₀c : c₀ ≤ c := by
                rw [hcc]
                exact le_trans (le_CA_right _ _) (le_trans (le_CA_right _ _) (le_CA_right _ _))
              rcases ih i₃ hlt3 (n + 4) _ 0 (GA (1 + j) (3 + j + (3 + j)) (h + d)) 0 c₀ j hW₄
                hc₀' hinv' (mod_down hmod) (lt_GA _ _ _)
                with hH | ⟨t', d', l', hR, hl1, hl2, hP⟩
              · exact .inl (Hlt.of_R1 step hH)
              · refine .inr ⟨t', d', l', step.reach.trans hR, hl1, le_trans hl2 hc₀c,
                  le_trans hP ?_⟩
                rw [zero_add]
                exact le_trans hc₀c ⟨d, add_comm _ _⟩


end
end ConjectureMachines.Zf157.Arith
