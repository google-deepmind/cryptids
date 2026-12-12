/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Compile

/-!
# Arithmetic for the renewal argument inside a model of PA

Order facts about the pairing, chains of the map `S z = C 0 z`, the tower `T 0 = S u`,
`T (i + 1) = C 3 (T i)` as a definable function of the model, and stacks with a marker at a
given depth.
-/

@[expose] public section

noncomputable section
namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M


/-! ## Triangular numbers and the pairing -/

theorem triA_add (n m : PAM M) : triA (n + m) = triA n + n * m + triA m := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_triA, show 2 * (triA n + n * m + triA m) =
    2 * triA n + 2 * (n * m) + 2 * triA m by ring, two_mul_triA n, two_mul_triA m]
  ring

theorem triA_mono {a b : PAM M} (h : a ≤ b) : triA a ≤ triA b := by
  obtain ⟨c, rfl⟩ := h
  rw [triA_add]
  exact ⟨a * c + triA c, by ring⟩

theorem CA_mono {a a' b b' : PAM M} (ha : a ≤ a') (hb : b ≤ b') : CA a b ≤ CA a' b' := by
  rw [CA_eq, CA_eq]
  exact add_le_add_pam (triA_mono (add_le_add_pam ha hb)) hb

theorem snd_le (z : PAM M) : (UA z).2 ≤ z := by
  have h := CA_UA z
  rw [CA_eq] at h
  exact ⟨triA ((UA z).1 + (UA z).2), by rw [add_comm]; exact h⟩

theorem fst_le (z : PAM M) : (UA z).1 ≤ z := by
  have h := le_CA_left (UA z).1 (UA z).2
  rwa [CA_UA] at h

theorem le_CA_right (a b : PAM M) : b ≤ CA a b := by
  have h := snd_le (CA a b)
  rwa [UA_CA] at h

/-- `S z = C 0 z`. -/
def Sf (z : PAM M) : PAM M := CA 0 z

theorem Sf_eq (z : PAM M) : Sf z = triA z + z := by
  unfold Sf
  rw [CA_eq, zero_add]

theorem Sf_mono {x y : PAM M} (h : x ≤ y) : Sf x ≤ Sf y := CA_mono le_rfl h

theorem le_Sf (x : PAM M) : x ≤ Sf x := le_CA_right 0 x

theorem Sf_zero : Sf (0 : PAM M) = 0 := CA_zero_zero

theorem succ_le_Sf {x : PAM M} (h : 1 ≤ x) : x + 1 ≤ Sf x := by
  rw [Sf_eq, add_comm x 1]
  exact add_le_add_pam (le_trans h (triA_ge x)) le_rfl

theorem le_of_Sf_le {x y : PAM M} (h : Sf x ≤ Sf y) : x ≤ y := by
  refine not_lt.mp (fun hlt => ?_)
  have h1 : y + 1 ≤ x := succ_le_of_lt_pam hlt
  have h2 : Sf (y + 1) ≤ Sf y := le_trans (Sf_mono h1) h
  have h3 : Sf y + 1 ≤ Sf (y + 1) := ⟨y + 1, by rw [Sf_eq, Sf_eq, triA_succ]⟩
  exact absurd (le_trans h3 h2) (not_le.mpr (lt_succ_self_pam _))

theorem lt_of_Sf_le {r l : PAM M} (h : Sf r ≤ l) (hl : l ≠ 0) : r < l := by
  rcases eq_zero_or_exists_succ r with rfl | ⟨r', rfl⟩
  · exact lt_of_le_of_ne (zero_le_pam l) (Ne.symm hl)
  · have h1 : (1 : PAM M) ≤ r' + 1 := ⟨r', add_comm 1 r'⟩
    exact lt_of_lt_of_le (lt_succ_self_pam _) (le_trans (succ_le_Sf h1) h)

theorem paFun_Sf {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => Sf (f xs)) := paFun_CA (paFun_const 0) hf

/-- Moving along an antidiagonal of the pairing. -/
theorem CA_shift : ∀ j a c : PAM M, CA a (c + j) = CA (a + j) c + j := by
  refine ind1 (P := fun j => ∀ a c : PAM M, CA a (c + j) = CA (a + j) c + j) ?_ ?_ ?_
  · refine paDef1_all2 (Q := fun j a c => CA a (c + j) = CA (a + j) c + j) ?_
    exact paDef_eq (paFun_CA (paFun_proj 1) (paFun_add (paFun_proj 2) (paFun_proj 0)))
      (paFun_add (paFun_CA (paFun_add (paFun_proj 1) (paFun_proj 0)) (paFun_proj 2))
        (paFun_proj 0))
  · intro a c
    rw [add_zero, add_zero, add_zero]
  · intro j ih a c
    rw [show c + (j + 1) = (c + j) + 1 by ring, ← CA_succ_pos, ih (a + 1) c]
    rw [show a + 1 + j = a + (j + 1) by ring]
    ring

theorem triA_two : triA (2 : PAM M) = 3 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_triA]
  ring

theorem C3_le_SS {t : PAM M} (h : 2 ≤ t) : CA 3 t ≤ Sf (Sf t) := by
  have h3 : 3 + t ≤ Sf t := by
    rw [Sf_eq]
    refine add_le_add_pam ?_ le_rfl
    rw [← triA_two]
    exact triA_mono h
  rw [CA_eq, Sf_eq (Sf t)]
  exact add_le_add_pam (triA_mono h3) (le_Sf t)

/-- One step of the pairing walk moves the second component by at most one. -/
theorem snd_succ_le (z : PAM M) : (UA (z + 1)).2 ≤ (UA z).2 + 1 := by
  have hz := CA_UA z
  rcases eq_zero_or_exists_succ (UA z).1 with h0 | ⟨i, hi⟩
  · rw [h0] at hz
    have : z + 1 = CA ((UA z).2 + 1) 0 := by rw [← hz, CA_zero_succ, hz]
    rw [this, UA_CA]
    exact zero_le_pam _
  · rw [hi] at hz
    have : z + 1 = CA i ((UA z).2 + 1) := by rw [← hz, CA_succ_pos, hz]
    rw [this, UA_CA]

theorem walk_le (v : PAM M) : ∀ w : PAM M, (UA (v + w)).2 ≤ (UA v).2 + w := by
  refine ind1 (P := fun w => (UA (v + w)).2 ≤ (UA v).2 + w) ?_ ?_ ?_
  · exact paDef_le (paFun_UA2 (paFun_add (paFun_const v) (paFun_proj 0)))
      (paFun_add (paFun_const (UA v).2) (paFun_proj 0))
  · rw [add_zero, add_zero]
  · intro w ih
    rw [← add_assoc]
    exact le_trans (snd_succ_le (v + w)) (by rw [← add_assoc]; exact add_le_add_pam ih le_rfl)

theorem carry_le (a s : PAM M) : (UA (CA 0 a + s)).2 ≤ a + s := by
  have h := walk_le (CA 0 a) s
  rwa [UA_CA] at h

/-- The cursor left by the axiom command after a collision with `h`. -/
theorem Sf_add_le {a s r : PAM M} (h : s ≤ r) : Sf (a + s) ≤ CA (a + 2) r := by
  obtain ⟨c, rfl⟩ := h
  rw [Sf_eq, CA_eq, show a + 2 + (s + c) = (a + s) + (2 + c) by ring, triA_add (a + s) (2 + c)]
  exact ⟨(a + s) * (1 + c) + triA (2 + c) + (s + c), by ring⟩

/-! ## Chains of `S` -/

def SnAt (a b k x y : PAM M) : Prop :=
  mBeta a b 0 = x ∧ (∀ i, i < k → Sf (mBeta a b i) ≤ mBeta a b (i + 1)) ∧ mBeta a b k ≤ y

/-- `S` applied `k` times to `x` is at most `y`. -/
def SnLe (k x y : PAM M) : Prop := ∃ a b, SnAt a b k x y

theorem paDef_SnAt {n : ℕ} {fa fb fk fx fy : (Fin n → PAM M) → PAM M} (ha : PAFunN n fa)
    (hb : PAFunN n fb) (hk : PAFunN n fk) (hx : PAFunN n fx) (hy : PAFunN n fy) :
    PADefN n (fun xs => SnAt (fa xs) (fb xs) (fk xs) (fx xs) (fy xs)) :=
  paDef_and (paDef_eq (paFun_mBeta ha hb (paFun_const 0)) hx)
    (paDef_and
      (paDef_all' (Q := fun xs i => i < fk xs →
          Sf (mBeta (fa xs) (fb xs) i) ≤ mBeta (fa xs) (fb xs) (i + 1))
        (paDef_imp (paDef_lt (paFun_proj (Fin.last n)) (paFun_weaken hk))
          (paDef_le
            (paFun_Sf (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb) (paFun_proj (Fin.last n))))
            (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb)
              (paFun_add (paFun_proj (Fin.last n)) (paFun_const 1))))))
      (paDef_le (paFun_mBeta ha hb hk) hy))

theorem paDef_SnLe {n : ℕ} {fk fx fy : (Fin n → PAM M) → PAM M} (hk : PAFunN n fk)
    (hx : PAFunN n fx) (hy : PAFunN n fy) :
    PADefN n (fun xs => SnLe (fk xs) (fx xs) (fy xs)) :=
  paDef_ex' (Q := fun xs a => ∃ b, SnAt a b (fk xs) (fx xs) (fy xs))
    (paDef_ex' (Q := fun (zs : Fin (n + 1) → PAM M) b =>
        SnAt (zs (Fin.last n)) b (fk (Fin.init zs)) (fx (Fin.init zs)) (fy (Fin.init zs)))
      (paDef_SnAt (paFun_weaken (paFun_proj (Fin.last n))) (paFun_proj (Fin.last (n + 1)))
        (paFun_weaken (paFun_weaken hk)) (paFun_weaken (paFun_weaken hx))
        (paFun_weaken (paFun_weaken hy))))

theorem SnLe.zero {x y : PAM M} (h : x ≤ y) : SnLe 0 x y := by
  obtain ⟨a, b, _, h0⟩ := mBeta_snoc 0 0 0 x
  exact ⟨a, b, h0, fun i hi => absurd hi (not_lt_zero_pam i), by rw [h0]; exact h⟩

theorem SnLe.succ {k x z y : PAM M} (h : SnLe k x z) (hz : Sf z ≤ y) : SnLe (k + 1) x y := by
  obtain ⟨a, b, h0, hs, hk⟩ := h
  obtain ⟨a', b', hpre, hnew⟩ := mBeta_snoc (k + 1) a b (Sf (mBeta a b k))
  have hle : ∀ i, i ≤ k → mBeta a' b' i = mBeta a b i :=
    fun i hi => hpre i (lt_add_one_iff_le.mpr hi)
  refine ⟨a', b', by rw [hle 0 (zero_le_pam k)]; exact h0, ?_, ?_⟩
  · intro i hi
    have hin := lt_add_one_iff_le.mp hi
    rcases lt_or_eq_of_le hin with hlt | rfl
    · rw [hle i hin, hle (i + 1) (succ_le_of_lt_pam hlt)]
      exact hs i hlt
    · rw [hle i le_rfl, hnew]
  · rw [hnew]
    exact le_trans (Sf_mono hk) hz

theorem SnLe.peel {k x y : PAM M} (h : SnLe (k + 1) x y) : ∃ z, SnLe k x z ∧ Sf z ≤ y := by
  obtain ⟨a, b, h0, hs, hk⟩ := h
  exact ⟨mBeta a b k, ⟨a, b, h0, fun i hi => hs i (lt_trans hi (lt_succ_self_pam k)), le_rfl⟩,
    le_trans (hs k (lt_succ_self_pam k)) hk⟩

theorem SnLe.mono {k x y y' : PAM M} (h : SnLe k x y) (hy : y ≤ y') : SnLe k x y' := by
  obtain ⟨a, b, h0, hs, hk⟩ := h
  exact ⟨a, b, h0, hs, le_trans hk hy⟩

theorem SnLe.zero_le {x y : PAM M} (h : SnLe 0 x y) : x ≤ y := by
  obtain ⟨a, b, h0, _, hk⟩ := h
  rwa [h0] at hk

/-- Drop the last application. -/
theorem SnLe.pred {k x y : PAM M} (h : SnLe (k + 1) x y) : SnLe k x y := by
  obtain ⟨z, hz, hy⟩ := h.peel
  exact hz.mono (le_trans (le_Sf z) hy)

/-- Cancel an application on the right. -/
theorem SnLe.cancel {k x y : PAM M} (h : SnLe (k + 1) x (Sf y)) : SnLe k x y := by
  obtain ⟨z, hz, hy⟩ := h.peel
  exact hz.mono (le_of_Sf_le hy)

theorem SnLe.le : ∀ k x y : PAM M, SnLe k x y → x ≤ y := by
  refine ind1 (P := fun k => ∀ x y : PAM M, SnLe k x y → x ≤ y) ?_ ?_ ?_
  · exact paDef1_all2 (Q := fun k x y => SnLe k x y → x ≤ y)
      (paDef_imp (paDef_SnLe (paFun_proj 0) (paFun_proj 1) (paFun_proj 2))
        (paDef_le (paFun_proj 1) (paFun_proj 2)))
  · intro x y h
    exact h.zero_le
  · intro k ih x y h
    obtain ⟨z, hz, hy⟩ := h.peel
    exact le_trans (ih x z hz) (le_trans (le_Sf z) hy)

/-- Move the first application into the start. -/
theorem SnLe.shift : ∀ k x y : PAM M, SnLe (k + 1) x y → SnLe k (Sf x) y := by
  refine ind1 (P := fun k => ∀ x y : PAM M, SnLe (k + 1) x y → SnLe k (Sf x) y) ?_ ?_ ?_
  · exact paDef1_all2 (Q := fun k x y => SnLe (k + 1) x y → SnLe k (Sf x) y)
      (paDef_imp
        (paDef_SnLe (paFun_add (paFun_proj 0) (paFun_const 1)) (paFun_proj 1) (paFun_proj 2))
        (paDef_SnLe (paFun_proj 0) (paFun_Sf (paFun_proj 1)) (paFun_proj 2)))
  · intro x y h
    obtain ⟨z, hz, hy⟩ := h.peel
    exact SnLe.zero (le_trans (Sf_mono hz.zero_le) hy)
  · intro k ih x y h
    obtain ⟨z, hz, hy⟩ := h.peel
    exact (ih x z hz).succ hy

/-- A positive start grows by at least one at each application. -/
theorem SnLe.grow : ∀ k x y : PAM M, SnLe k x y → 1 ≤ x → x + k ≤ y := by
  refine ind1 (P := fun k => ∀ x y : PAM M, SnLe k x y → 1 ≤ x → x + k ≤ y) ?_ ?_ ?_
  · exact paDef1_all2 (Q := fun k x y => SnLe k x y → 1 ≤ x → x + k ≤ y)
      (paDef_imp (paDef_SnLe (paFun_proj 0) (paFun_proj 1) (paFun_proj 2))
        (paDef_imp (paDef_le (paFun_const 1) (paFun_proj 1))
          (paDef_le (paFun_add (paFun_proj 1) (paFun_proj 0)) (paFun_proj 2))))
  · intro x y h _
    rw [add_zero]
    exact h.zero_le
  · intro k ih x y h hx
    obtain ⟨z, hz, hy⟩ := h.peel
    have h1 := ih x z hz hx
    have hz1 : (1 : PAM M) ≤ z := le_trans hx (SnLe.le k x z hz)
    rw [← add_assoc]
    exact le_trans (add_le_add_pam h1 le_rfl) (le_trans (succ_le_Sf hz1) hy)

theorem SnLe.zeros : ∀ k : PAM M, SnLe k 0 0 := by
  refine ind1 (P := fun k => SnLe k 0 0) ?_ ?_ ?_
  · exact paDef_SnLe (paFun_proj 0) (paFun_const 0) (paFun_const 0)
  · exact SnLe.zero le_rfl
  · intro k ih
    exact ih.succ (by rw [Sf_zero])

/-! ## The tower -/

section Tower
variable (u : PAM M)

def TwAt (a b i v : PAM M) : Prop :=
  mBeta a b 0 = Sf u ∧ (∀ k, k < i → mBeta a b (k + 1) = CA 3 (mBeta a b k)) ∧ mBeta a b i = v

def TwR (i v : PAM M) : Prop := ∃ a b, TwAt u a b i v

theorem paDef_TwAt {n : ℕ} {fa fb fi fv : (Fin n → PAM M) → PAM M} (ha : PAFunN n fa)
    (hb : PAFunN n fb) (hi : PAFunN n fi) (hv : PAFunN n fv) :
    PADefN n (fun xs => TwAt u (fa xs) (fb xs) (fi xs) (fv xs)) :=
  paDef_and (paDef_eq (paFun_mBeta ha hb (paFun_const 0)) (paFun_const (Sf u)))
    (paDef_and
      (paDef_all' (Q := fun xs k => k < fi xs →
          mBeta (fa xs) (fb xs) (k + 1) = CA 3 (mBeta (fa xs) (fb xs) k))
        (paDef_imp (paDef_lt (paFun_proj (Fin.last n)) (paFun_weaken hi))
          (paDef_eq
            (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb)
              (paFun_add (paFun_proj (Fin.last n)) (paFun_const 1)))
            (paFun_CA (paFun_const 3)
              (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb) (paFun_proj (Fin.last n)))))))
      (paDef_eq (paFun_mBeta ha hb hi) hv))

theorem paDef_TwR {n : ℕ} {fi fv : (Fin n → PAM M) → PAM M} (hi : PAFunN n fi)
    (hv : PAFunN n fv) : PADefN n (fun xs => TwR u (fi xs) (fv xs)) :=
  paDef_ex' (Q := fun xs a => ∃ b, TwAt u a b (fi xs) (fv xs))
    (paDef_ex' (Q := fun (zs : Fin (n + 1) → PAM M) b =>
        TwAt u (zs (Fin.last n)) b (fi (Fin.init zs)) (fv (Fin.init zs)))
      (paDef_TwAt u (paFun_weaken (paFun_proj (Fin.last n))) (paFun_proj (Fin.last (n + 1)))
        (paFun_weaken (paFun_weaken hi)) (paFun_weaken (paFun_weaken hv))))

theorem TwR.zero : TwR u 0 (Sf u) := by
  obtain ⟨a, b, _, h0⟩ := mBeta_snoc 0 0 0 (Sf u)
  exact ⟨a, b, h0, fun k hk => absurd hk (not_lt_zero_pam k), h0⟩

theorem TwR.succ {i v : PAM M} (h : TwR u i v) : TwR u (i + 1) (CA 3 v) := by
  obtain ⟨a, b, h0, hs, hi⟩ := h
  obtain ⟨a', b', hpre, hnew⟩ := mBeta_snoc (i + 1) a b (CA 3 v)
  have hle : ∀ k, k ≤ i → mBeta a' b' k = mBeta a b k :=
    fun k hk => hpre k (lt_add_one_iff_le.mpr hk)
  refine ⟨a', b', by rw [hle 0 (zero_le_pam i)]; exact h0, ?_, hnew⟩
  intro k hk
  have hin := lt_add_one_iff_le.mp hk
  rcases lt_or_eq_of_le hin with hlt | rfl
  · rw [hle k hin, hle (k + 1) (succ_le_of_lt_pam hlt)]
    exact hs k hlt
  · rw [hle k le_rfl, hnew, hi]

theorem TwR.pred {i v : PAM M} (h : TwR u (i + 1) v) : ∃ v', TwR u i v' ∧ v = CA 3 v' := by
  obtain ⟨a, b, h0, hs, hi⟩ := h
  exact ⟨mBeta a b i, ⟨a, b, h0, fun k hk => hs k (lt_trans hk (lt_succ_self_pam i)), rfl⟩,
    by rw [← hi, hs i (lt_succ_self_pam i)]⟩

theorem TwR.zero_eq {v : PAM M} (h : TwR u 0 v) : v = Sf u := by
  obtain ⟨a, b, h0, _, hi⟩ := h
  rw [← hi, h0]

theorem TwR.unique : ∀ i v v' : PAM M, TwR u i v → TwR u i v' → v = v' := by
  refine ind1 (P := fun i => ∀ v v' : PAM M, TwR u i v → TwR u i v' → v = v') ?_ ?_ ?_
  · exact paDef1_all2 (Q := fun i v v' => TwR u i v → TwR u i v' → v = v')
      (paDef_imp (paDef_TwR u (paFun_proj 0) (paFun_proj 1))
        (paDef_imp (paDef_TwR u (paFun_proj 0) (paFun_proj 2))
          (paDef_eq (paFun_proj 1) (paFun_proj 2))))
  · intro v v' h h'
    rw [h.zero_eq, h'.zero_eq]
  · intro i ih v v' h h'
    obtain ⟨w, hw, rfl⟩ := h.pred
    obtain ⟨w', hw', rfl⟩ := h'.pred
    rw [ih w w' hw hw']

theorem TwR.total : ∀ i : PAM M, ∃ v, TwR u i v := by
  refine ind1 (P := fun i => ∃ v, TwR u i v) ?_ ?_ ?_
  · exact paDef1_ex (paDef_TwR u (paFun_proj 0) (paFun_proj 1))
  · exact ⟨_, TwR.zero u⟩
  · rintro i ⟨v, hv⟩
    exact ⟨_, hv.succ⟩

/-- The tower over `u`. -/
def Tw (i : PAM M) : PAM M := Classical.choose (TwR.total u i)

theorem Tw_spec (i : PAM M) : TwR u i (Tw u i) := Classical.choose_spec (TwR.total u i)

theorem Tw_zero : Tw u 0 = Sf u := (Tw_spec u 0).zero_eq

theorem Tw_succ (i : PAM M) : Tw u (i + 1) = CA 3 (Tw u i) :=
  TwR.unique u (i + 1) _ _ (Tw_spec u (i + 1)) (Tw_spec u i).succ

theorem paFun_Tw {n : ℕ} {f : (Fin n → PAM M) → PAM M} (hf : PAFunN n f) :
    PAFunN n (fun xs => Tw u (f xs)) := by
  refine paDefN_congr (fun args => ?_)
    (paDef_TwR u (paFun_weaken hf) (paFun_proj (Fin.last n)))
  constructor
  · intro h
    exact TwR.unique u _ _ _ h (Tw_spec u _)
  · intro h
    rw [h]
    exact Tw_spec u _

theorem Tw_le_succ (i : PAM M) : Tw u i ≤ Tw u (i + 1) := by
  rw [Tw_succ]
  exact le_CA_right 3 _

theorem two_le_Tw (hu : 2 ≤ u) : ∀ i : PAM M, 2 ≤ Tw u i := by
  refine ind1 (P := fun i => 2 ≤ Tw u i) ?_ ?_ ?_
  · exact paDef_le (paFun_const 2) (paFun_Tw u (paFun_proj 0))
  · rw [Tw_zero]
    exact le_trans hu (le_Sf u)
  · intro i ih
    exact le_trans ih (Tw_le_succ u i)

theorem Tw_succ_le (hu : 2 ≤ u) (i : PAM M) : Tw u (i + 1) ≤ Sf (Sf (Tw u i)) := by
  rw [Tw_succ]
  exact C3_le_SS (two_le_Tw u hu i)

end Tower

/-! ## Stacks with a marker at a given depth -/

def HdAt (e a b n W : PAM M) : Prop :=
  mBeta a b 0 = CA (e + 1) 0 ∧
    (∀ i, i < n → mBeta a b i ≠ 0 ∧ (UA (mBeta a b (i + 1))).2 = mBeta a b i) ∧
    mBeta a b n = W

/-- `W` is a stack with `n` entries above the bottom marker `e + 1`. -/
def Hd (e n W : PAM M) : Prop := ∃ a b, HdAt e a b n W

theorem paDef_HdAt {k : ℕ} {fe fa fb fn fW : (Fin k → PAM M) → PAM M} (he : PAFunN k fe)
    (ha : PAFunN k fa) (hb : PAFunN k fb) (hn : PAFunN k fn) (hW : PAFunN k fW) :
    PADefN k (fun xs => HdAt (fe xs) (fa xs) (fb xs) (fn xs) (fW xs)) :=
  paDef_and
    (paDef_eq (paFun_mBeta ha hb (paFun_const 0))
      (paFun_CA (paFun_add he (paFun_const 1)) (paFun_const 0)))
    (paDef_and
      (paDef_all' (Q := fun xs i => i < fn xs → mBeta (fa xs) (fb xs) i ≠ 0 ∧
          (UA (mBeta (fa xs) (fb xs) (i + 1))).2 = mBeta (fa xs) (fb xs) i)
        (paDef_imp (paDef_lt (paFun_proj (Fin.last k)) (paFun_weaken hn))
          (paDef_and
            (paDef_not (paDef_eq
              (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb) (paFun_proj (Fin.last k)))
              (paFun_const 0)))
            (paDef_eq
              (paFun_UA2 (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb)
                (paFun_add (paFun_proj (Fin.last k)) (paFun_const 1))))
              (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb) (paFun_proj (Fin.last k)))))))
      (paDef_eq (paFun_mBeta ha hb hn) hW))

theorem paDef_Hd {k : ℕ} {fe fn fW : (Fin k → PAM M) → PAM M} (he : PAFunN k fe)
    (hn : PAFunN k fn) (hW : PAFunN k fW) :
    PADefN k (fun xs => Hd (fe xs) (fn xs) (fW xs)) :=
  paDef_ex' (Q := fun xs a => ∃ b, HdAt (fe xs) a b (fn xs) (fW xs))
    (paDef_ex' (Q := fun (zs : Fin (k + 1) → PAM M) b =>
        HdAt (fe (Fin.init zs)) (zs (Fin.last k)) b (fn (Fin.init zs)) (fW (Fin.init zs)))
      (paDef_HdAt (paFun_weaken (paFun_weaken he)) (paFun_weaken (paFun_proj (Fin.last k)))
        (paFun_proj (Fin.last (k + 1))) (paFun_weaken (paFun_weaken hn))
        (paFun_weaken (paFun_weaken hW))))

theorem Hd.base (e : PAM M) : Hd e 0 (CA (e + 1) 0) := by
  obtain ⟨a, b, _, h0⟩ := mBeta_snoc 0 0 0 (CA (e + 1) 0)
  exact ⟨a, b, h0, fun i hi => absurd hi (not_lt_zero_pam i), h0⟩

theorem Hd.ne_zero {e n W : PAM M} (h : Hd e n W) : W ≠ 0 := by
  obtain ⟨a, b, h0, hs, hn⟩ := h
  rcases eq_zero_or_exists_succ n with rfl | ⟨m, rfl⟩
  · rw [← hn, h0]
    exact CA_ne_zero_left (add_one_ne_zero e)
  · obtain ⟨hne, hx⟩ := hs m (lt_succ_self_pam m)
    intro hW
    rw [hn, hW, UA_zero] at hx
    exact hne hx.symm

theorem Hd.push {e n W : PAM M} (h : Hd e n W) (x : PAM M) : Hd e (n + 1) (CA x W) := by
  have hW0 := h.ne_zero
  obtain ⟨a, b, h0, hs, hn⟩ := h
  obtain ⟨a', b', hpre, hnew⟩ := mBeta_snoc (n + 1) a b (CA x W)
  have hle : ∀ i, i ≤ n → mBeta a' b' i = mBeta a b i :=
    fun i hi => hpre i (lt_add_one_iff_le.mpr hi)
  refine ⟨a', b', by rw [hle 0 (zero_le_pam n)]; exact h0, ?_, hnew⟩
  intro i hi
  have hin := lt_add_one_iff_le.mp hi
  rcases lt_or_eq_of_le hin with hlt | rfl
  · rw [hle i hin, hle (i + 1) (succ_le_of_lt_pam hlt)]
    exact hs i hlt
  · rw [hle i le_rfl, hnew, hn, UA_CA]
    exact ⟨hW0, rfl⟩

theorem Hd.pop {e n W : PAM M} (h : Hd e n W) :
    (n = 0 ∧ W = CA (e + 1) 0) ∨ ∃ m, n = m + 1 ∧ Hd e m (UA W).2 := by
  obtain ⟨a, b, h0, hs, hn⟩ := h
  rcases eq_zero_or_exists_succ n with rfl | ⟨m, rfl⟩
  · exact .inl ⟨rfl, by rw [← hn, h0]⟩
  · obtain ⟨_, hx⟩ := hs m (lt_succ_self_pam m)
    refine .inr ⟨m, rfl, a, b, h0, fun i hi => hs i (lt_trans hi (lt_succ_self_pam m)), ?_⟩
    rw [← hn, hx]

end ConjectureMachines.Zf157.Arith
