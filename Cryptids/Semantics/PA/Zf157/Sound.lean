/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Round

/-!
# Soundness of the register program inside a model of PA

For a definable predicate closed under the rules of the calculus of the machine, a halting run
from a state satisfying the invariant puts the code `1` in the predicate.
-/

@[expose] public section

namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N)

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M

theorem UA_zero : UA (0 : PAM M) = (0, 0) := by
  have := UA_CA (0 : PAM M) 0
  rwa [CA_zero_zero] at this

theorem CA_eq_zero {a b : PAM M} (h : CA a b = 0) : a = 0 ∧ b = 0 := by
  have h1 := UA_CA a b
  rw [h, UA_zero] at h1
  exact ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h1).2.symm⟩

theorem succ_le_of_lt_pam {a b : PAM M} (h : a < b) : a + 1 ≤ b :=
  not_lt.mp (fun hgt : b < a + 1 => absurd (lt_add_one_iff_le.mp hgt) (not_le.mpr h))

/-- The rules of the calculus of the machine. -/
structure RawRules (P : PAM M → Prop) : Prop where
  defP : ∀ {k : ℕ} {a : (Fin k → PAM M) → PAM M}, PAFunN k a → PADefN k (fun xs => P (a xs))
  zero : P 0
  mp : ∀ {a b}, P (IA a b) → P a → P b
  gen : ∀ d {a}, P a → P (QA d a)
  a16 : ∀ a d h, P (A16A a d h)
  a7 : ∀ a d h u, u ≤ d → P (A7A a d h u)
  g : ∀ a d h, a ≠ d → a ≠ h → P (GA a d h)

variable {P : PAM M → Prop}

/-! ## Stacks of theorems over a bottom marker -/

def StkBase (a b : PAM M) : Prop := ∃ e, 2 ≤ e ∧ mBeta a b 0 = CA (e + 1) 0

def StkStep (P : PAM M → Prop) (a b i : PAM M) : Prop :=
  mBeta a b i ≠ 0 ∧ ∃ x, P x ∧ mBeta a b (i + 1) = CA x (mBeta a b i)

def StkAt (P : PAM M → Prop) (n a b W : PAM M) : Prop :=
  StkBase a b ∧ (∀ i, i < n → StkStep P a b i) ∧ mBeta a b n = W

/-- `W` codes a stack whose entries are in `P`, over a bottom marker `e + 1` with `2 ≤ e`. -/
def Stk (P : PAM M → Prop) (W : PAM M) : Prop := ∃ n a b, StkAt P n a b W

theorem Stk.base {e : PAM M} (he : 2 ≤ e) : Stk P (CA (e + 1) 0) := by
  obtain ⟨a, b, _, h0⟩ := mBeta_snoc 0 0 0 (CA (e + 1) 0)
  exact ⟨0, a, b, ⟨e, he, h0⟩, fun i hi => absurd hi (not_lt_zero_pam i), h0⟩

theorem StkAt.ne_zero {n a b W : PAM M} (h : StkAt P n a b W) : W ≠ 0 := by
  obtain ⟨⟨e, _, h0⟩, hst, hn⟩ := h
  rcases eq_zero_or_exists_succ n with rfl | ⟨m, rfl⟩
  · rw [← hn, h0]
    exact fun hc => add_one_ne_zero e (CA_eq_zero hc).1
  · obtain ⟨hne, x, _, hx⟩ := hst m (lt_succ_self_pam m)
    rw [← hn, hx]
    exact fun hc => hne (CA_eq_zero hc).2

theorem Stk.ne_zero {W : PAM M} (h : Stk P W) : W ≠ 0 := by
  obtain ⟨n, a, b, h⟩ := h
  exact h.ne_zero

theorem Stk.push {x W : PAM M} (h : Stk P W) (hx : P x) : Stk P (CA x W) := by
  obtain ⟨n, a, b, hat⟩ := h
  have hW0 := hat.ne_zero
  obtain ⟨hb, hst, hn⟩ := hat
  obtain ⟨a', b', hpre, hnew⟩ := mBeta_snoc (n + 1) a b (CA x W)
  have hle : ∀ i, i ≤ n → mBeta a' b' i = mBeta a b i :=
    fun i hi => hpre i (lt_add_one_iff_le.mpr hi)
  refine ⟨n + 1, a', b', ?_, ?_, hnew⟩
  · obtain ⟨e, he, h0⟩ := hb
    exact ⟨e, he, by rw [hle 0 (zero_le_pam n)]; exact h0⟩
  · intro i hi
    have hin : i ≤ n := lt_add_one_iff_le.mp hi
    rcases lt_or_eq_of_le hin with hlt | rfl
    · obtain ⟨hne, y, hy, hstep⟩ := hst i hlt
      refine ⟨by rw [hle i hin]; exact hne, y, hy, ?_⟩
      rw [hle (i + 1) (succ_le_of_lt_pam hlt), hle i hin]
      exact hstep
    · refine ⟨by rw [hle i le_rfl, hn]; exact hW0, x, hx, ?_⟩
      rw [hnew, hle i le_rfl, hn]

theorem Stk.pop {W : PAM M} (h : Stk P W) :
    (∃ e, 2 ≤ e ∧ W = CA (e + 1) 0) ∨ (∃ x W', P x ∧ W = CA x W' ∧ Stk P W') := by
  obtain ⟨n, a, b, hb, hst, hn⟩ := h
  rcases eq_zero_or_exists_succ n with rfl | ⟨m, rfl⟩
  · obtain ⟨e, he, h0⟩ := hb
    exact .inl ⟨e, he, by rw [← hn, h0]⟩
  · obtain ⟨_, x, hx, hstep⟩ := hst m (lt_succ_self_pam m)
    exact .inr ⟨x, mBeta a b m, hx, by rw [← hn, hstep], m, a, b, hb,
      fun i hi => hst i (lt_trans hi (lt_succ_self_pam m)), rfl⟩

theorem paDef_StkBase {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M} (ha : PAFunN k fa)
    (hb : PAFunN k fb) : PADefN k (fun xs => StkBase (fa xs) (fb xs)) :=
  paDef_ex' (Q := fun xs e => 2 ≤ e ∧ mBeta (fa xs) (fb xs) 0 = CA (e + 1) 0)
    (paDef_and (paDef_le (paFun_const 2) (paFun_proj (Fin.last k)))
      (paDef_eq (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb) (paFun_const 0))
        (paFun_CA (paFun_add (paFun_proj (Fin.last k)) (paFun_const 1)) (paFun_const 0))))

theorem paDef_StkStep (r : RawRules P) {k : ℕ} {fa fb fi : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) (hi : PAFunN k fi) :
    PADefN k (fun xs => StkStep P (fa xs) (fb xs) (fi xs)) :=
  paDef_and (paDef_not (paDef_eq (paFun_mBeta ha hb hi) (paFun_const 0)))
    (paDef_ex' (Q := fun xs x => P x ∧
        mBeta (fa xs) (fb xs) (fi xs + 1) = CA x (mBeta (fa xs) (fb xs) (fi xs)))
      (paDef_and (r.defP (paFun_proj (Fin.last k)))
        (paDef_eq
          (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb)
            (paFun_add (paFun_weaken hi) (paFun_const 1)))
          (paFun_CA (paFun_proj (Fin.last k))
            (paFun_mBeta (paFun_weaken ha) (paFun_weaken hb) (paFun_weaken hi))))))

theorem paDef_StkAt (r : RawRules P) {k : ℕ} {fn fa fb fW : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k fn) (ha : PAFunN k fa) (hb : PAFunN k fb) (hW : PAFunN k fW) :
    PADefN k (fun xs => StkAt P (fn xs) (fa xs) (fb xs) (fW xs)) :=
  paDef_and (paDef_StkBase ha hb)
    (paDef_and
      (paDef_all' (Q := fun xs i => i < fn xs → StkStep P (fa xs) (fb xs) i)
        (paDef_imp (paDef_lt (paFun_proj (Fin.last k)) (paFun_weaken hn))
          (paDef_StkStep r (paFun_weaken ha) (paFun_weaken hb) (paFun_proj (Fin.last k)))))
      (paDef_eq (paFun_mBeta ha hb hn) hW))

theorem paDef_Stk (r : RawRules P) {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs => Stk P (f xs)) :=
  paDef_ex' (Q := fun xs n => ∃ a b, StkAt P n a b (f xs))
    (paDef_ex' (Q := fun (zs : Fin (k + 1) → PAM M) a =>
        ∃ b, StkAt P (zs (Fin.last k)) a b (f (Fin.init zs)))
      (paDef_ex' (Q := fun (ys : Fin (k + 2) → PAM M) b =>
          StkAt P (Fin.init ys (Fin.last k)) (ys (Fin.last (k + 1))) b (f (Fin.init (Fin.init ys))))
        (paDef_StkAt r (paFun_weaken (paFun_weaken (paFun_proj (Fin.last k))))
          (paFun_weaken (paFun_proj (Fin.last (k + 1)))) (paFun_proj (Fin.last (k + 2)))
          (paFun_weaken (paFun_weaken (paFun_weaken hf))))))

/-! ## The invariant -/

/-- Either the stack is exhausted and `h` holds the counter, or the stack is a stack of
theorems over a marker and `t`, `h` are theorems. -/
def InvA (P : PAM M → Prop) (s : SA M) : Prop :=
  (s.w = 0 ∧ 2 ≤ s.h) ∨ (Stk P s.w ∧ P s.t ∧ P s.h)

theorem paDef_InvA (r : RawRules P) {k : ℕ} {ft fh fd fw fl : (Fin k → PAM M) → PAM M}
    (ht : PAFunN k ft) (hh : PAFunN k fh) (hw : PAFunN k fw) :
    PADefN k (fun xs => InvA P ⟨ft xs, fh xs, fd xs, fw xs, fl xs⟩) :=
  paDefN_congr (fun _ => Iff.rfl)
    (paDef_or (paDef_and (paDef_eq hw (paFun_const 0)) (paDef_le (paFun_const 2) hh))
      (paDef_and (paDef_Stk r hw) (paDef_and (r.defP ht) (r.defP hh))))

theorem pop_inv {t d l w : PAM M} (hw : Stk P w) (ht : P t) :
    InvA P ⟨t, (UA w).1, d, (UA w).2, l⟩ := by
  rcases hw.pop with ⟨e, he, rfl⟩ | ⟨x, W', hx, rfl, hW'⟩
  · rw [UA_CA]
    exact .inl ⟨rfl, le_trans he (le_add_right_pam e 1)⟩
  · rw [UA_CA]
    exact .inr ⟨hW', ht, hx⟩

theorem ax_inv (r : RawRules P) (t h d w rr a : PAM M) (hstk : Stk P (CA t w)) (hh : P h) :
    InvA P (axNext t h d w rr a) := by
  have hq : P (QA d h) := r.gen d hh
  have h7 : P (A7A a ((UA rr).1 + (UA (UA rr).2).1) (h + d) (UA rr).1) :=
    r.a7 a _ _ _ (le_add_right_pam _ _)
  have h16 := r.a16 a ((UA rr).1 + (UA (UA rr).2).1) (h + d)
  have hst : Stk P (axStack t h d w rr a) := (hstk.push hq).push h7
  unfold axNext
  split_ifs with c1 c2
  · exact .inr ⟨hst, r.zero, h16⟩
  · exact .inr ⟨hst, r.zero, h16⟩
  · exact .inr ⟨hst.push h16, r.zero, r.g a _ _ c2 c1⟩

theorem sum_one {t h : PAM M} (h1 : t + h = 1) : t = 1 ∨ h = 1 := by
  rcases eq_zero_or_exists_succ h with hh0 | ⟨h', hh'⟩
  · rw [hh0, add_zero] at h1
    exact .inl h1
  · have e : t + h' + 1 = 0 + 1 := by
      rw [zero_add]
      calc t + h' + 1 = t + h := by rw [hh']; ring
        _ = 1 := h1
    have hz := add_eq_zero_iff_pam.mp ((add_right_inj_pam 1).mp e)
    exact .inr (by rw [hh', hz.2, zero_add])

/-- One round preserves the invariant, or shows `P 1`. -/
theorem inv_round (r : RawRules P) (s : SA M) (hi : InvA P s) :
    P 1 ∨ ∃ s', R1 (18, RepA s) (18, RepA s') ∧ InvA P s' := by
  rcases hi with ⟨hw, h2⟩ | ⟨hstk, ht, hh⟩
  · obtain ⟨c, hc⟩ := h2
    have htag : s.h + (UA (s.l + s.h)).1 = (c + (UA (s.l + s.h)).1) + 2 := by
      rw [← hc]
      ring
    exact .inr ⟨_, (round_zero s hw).2.2 _ htag,
      ax_inv r _ _ _ _ _ _ (Stk.base ⟨c, hc⟩) r.zero⟩
  · have hw0 := hstk.ne_zero
    rcases eq_zero_or_exists_succ (UA s.l).1 with h0 | ⟨g, hg⟩
    · by_cases h1 : s.t + s.h = 1
      · rcases sum_one h1 with e | e
        · exact .inl (e ▸ ht)
        · exact .inl (e ▸ hh)
      · exact .inr ⟨_, ((round_pos s hw0).1 h0).2 h1, pop_inv hstk hh⟩
    · rcases eq_zero_or_exists_succ g with rfl | ⟨a, rfl⟩
      · have h1 : (UA s.l).1 = 1 := by rw [hg, zero_add]
        by_cases hc : s.h = IA s.t (s.d + (UA (UA s.l).2).1) ∧ s.d + (UA (UA s.l).2).1 = 1
        · exact .inl (hc.2 ▸ r.mp (hc.1 ▸ hh) ht)
        · refine .inr ⟨_, ((round_pos s hw0).2.1 h1).2 hc, ?_⟩
          unfold mpNext
          split_ifs with he
          · exact .inr ⟨hstk, r.mp (he ▸ hh) ht, r.zero⟩
          · exact pop_inv hstk r.zero
      · have h2 : (UA s.l).1 = a + 2 := by
          rw [hg]
          ring
        exact .inr ⟨_, (round_pos s hw0).2.2 a h2, ax_inv r _ _ _ _ _ _ (hstk.push ht) hh⟩

/-! ## The induction along the halting run -/

theorem R1.run {s t : ℕ × (Reg → PAM M)} (h : R1 s t) :
    ∃ (hs : s.1 < z157Len) (ht : t.1 < z157Len) (m a b : PAM M),
      ArithRMReaches A z157GhostProg (addA A (ofNatA A 1) m) a b (st s.1 hs s.2)
        (st t.1 ht t.2) := by
  obtain ⟨u, ⟨hs, hu, hst⟩, ⟨_, ht, m, a₂, b₂, hr2⟩⟩ := h
  obtain ⟨a₁, b₁, hr1⟩ := arithRMStep_single_step pam_models_PA z157GhostProg hst
  obtain ⟨a, b, hr⟩ := arithRMReaches_trans pam_models_PA z157GhostProg hr1 hr2
  exact ⟨hs, ht, m, a, b, hr⟩

theorem site18 (hs : 18 < z157Len) : z157GhostProg ⟨18, hs⟩ ≠ .halt := by
  intro hc
  have f := ConjectureMachines.Zf157.RM.f18
  rw [z157N_eq hs, hc] at f
  simp [ConjectureMachines.Zf157.RM.toNI] at f

/-- A halting run from a state satisfying the invariant shows `P 1`. -/
theorem sound (r : RawRules P) (s₀ : SA M) (hi : InvA P s₀) (hh : Hlt (18, RepA s₀)) : P 1 := by
  by_contra hP1
  obtain ⟨hs, k, a, b, sₖ, hmain, hhalt⟩ := hh
  have hdef : PADef1 (fun j : PAM M => ∀ i t h d w l : PAM M,
      i + j = k → InvA P ⟨t, h, d, w, l⟩ →
        betaA A a b i = encodeRMStateA A (st 18 hs (mk8 w 0 t l 0 d h 0)) → False) := by
    refine paDef1_all6 (Q := fun j i t h d w l => i + j = k → InvA P ⟨t, h, d, w, l⟩ →
        betaA A a b i = encodeRMStateA A (st 18 hs (mk8 w 0 t l 0 d h 0)) → False) ?_
    have p := fun (i : Fin 7) => paFun_proj (M := M) i
    refine paDef_imp (paDef_eq (paFun_add (p 1) (p 0)) (paFun_const k))
      (paDef_imp (paDef_InvA r (p 2) (p 3) (p 5)) (paDef_imp ?_ (paDef_false 7)))
    refine paDef_eq (paFunN_congr (fun xs => (betaA_pam_eq a b (xs 1)).symm)
      (paFun_mBeta (paFun_const a) (paFun_const b) (p 1))) ?_
    exact paFun_enc 18 hs
      (f := fun r (xs : Fin 7 → PAM M) => mk8 (xs 5) 0 (xs 2) (xs 6) 0 (xs 4) (xs 3) 0 r)
      (paFun_mk8 (p 5) (paFun_const 0) (p 2) (p 6) (paFun_const 0) (p 4) (p 3) (paFun_const 0))
  have key : ∀ j i t h d w l : PAM M, i + j = k → InvA P ⟨t, h, d, w, l⟩ →
      betaA A a b i = encodeRMStateA A (st 18 hs (mk8 w 0 t l 0 d h 0)) → False := by
    refine strong_ind1 hdef ?_
    intro j ih i t h d w l hij hinv hβ
    rcases inv_round r ⟨t, h, d, w, l⟩ hinv with h1 | ⟨s', hR1, hinv'⟩
    · exact hP1 h1
    · obtain ⟨_, _, m, a', b', hr⟩ := hR1.run
      have hik : leA A i k := ⟨j, hij⟩
      obtain ⟨hle, hβ'⟩ := follow pam_models_PA hmain hhalt hik hβ hr (site18 _)
      obtain ⟨j', hj'⟩ := hle
      simp only [addA_pam, ofNatA_pam, Nat.cast_one] at hj' hβ'
      have hjj : j = j' + 1 + m := by
        apply (add_left_inj_pam i).mp
        rw [hij, ← hj']
        ring
      have hlt : j' < j := ⟨m, hjj.symm⟩
      exact ih j' hlt (i + (1 + m)) s'.t s'.h s'.d s'.w s'.l hj' hinv' hβ'
  exact key k 0 s₀.t s₀.h s₀.d s₀.w s₀.l (zero_add k) hi hmain.1

end ConjectureMachines.Zf157.Arith
