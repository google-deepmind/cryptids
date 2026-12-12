/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Support

/-!
# Indices that are not free

At a world with the incidence `Inc ma mb`, the truth of a well-formed code does not change along
the relation of a code that holds there and is not free in it.  It follows that two
quantifications at theorem labels commute.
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

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA NA RawRules)

local notation "I" => IA
local notation "Q" => QA
local notation "L" => MA
local notation "E" => EA
local notation "F" => (DA : PAM M)
local notation "N" => NA

variable {P : PAM M → Prop}

/-- With the incidence present and `i` true, `p` is kept along the relation of `i`. -/
def Stable (P : PAM M → Prop) (ma mb i p : PAM M) : Prop :=
  P (I (memF ma mb) (I i (I p (Q i p))))

theorem stable_iff (r : RawRules P) {ma mb i p : PAM M} (mab : ma ≠ mb) :
    Stable P ma mb i p ↔
      ∀ w v : World P, acc i w v → Inc ma mb w → w.has i → w.has p → v.has p := by
  constructor
  · intro g w v t m iw pw
    exact t _ (w.mp (w.mp (w.mp (w.thm g) ((tMem r mab w).mpr m)) iw) pw)
  · intro h
    refine rawValid r fun w => ?_
    rw [tI r, tI r, tI r, tQ r, tMem r mab]
    exact fun m i0 p0 v t => h w v t m i0 p0

/-- "If `p` fails, then one `j`-step away `i` holds and has a successor with `Q j p`". -/
def traceF (i j p : PAM M) : PAM M := I (N p) (Dia j (And i (Dia i (Q j p))))

/-- The quantifier step of `stable_all`. -/
theorem stable_box (r : RawRules P) {ma mb j i p : PAM M} (mab : ma ≠ mb) (hp : Wf ma mb p)
    (lj : Lab ma mb j) (ia : i ≠ ma) (ib : i ≠ mb) (fi : i = j ∨ NF i p)
    (ih : ∀ a x, depth a = depth p → Wf ma mb a → x ≠ ma → x ≠ mb → NF x a →
      Stable P ma mb x a) :
    Stable P ma mb i (Q j p) := by
  obtain ⟨gj, ja, jb⟩ := lj
  refine (stable_iff r mab).mpr fun w v t mw iw e => ?_
  rw [tQ r]
  intro u h
  by_contra np
  obtain ⟨iv, mv⟩ := active r ia ib t iw mw
  have mu : Inc ma mb u := (inc_move r ja jb h gj).mp mv
  have gu : u.has (traceF i j p) := (tI r _ _ _).mpr fun _ => (tDia r _ _ _).mpr
    ⟨v, acc_symm r h, (tAnd r _ _ _).mpr ⟨iv, (tDia r _ _ _).mpr ⟨w, acc_symm r t, e⟩⟩⟩
  obtain ⟨z, hz, ez⟩ := fresh r (traceF i j p) [p, i, j, ma, mb]
  have pz : p < z := hz p (by simp)
  have iz : i ≠ z := ne_of_lt (hz i (by simp))
  have jz : j ≠ z := ne_of_lt (hz j (by simp))
  have za : z ≠ ma := ne_of_gt (hz ma (by simp))
  have zb : z ≠ mb := ne_of_gt (hz mb (by simp))
  have fz : NF z p := nf_of_le (le_of_lt pz)
  obtain ⟨d, ud, ed⟩ := copy r j z mu
  obtain ⟨zd, md⟩ := active r za zb ud ((ez u).mpr gu) mu
  have nd : ¬ d.has p := fun a => np
    ((stable_iff r mab).mp (ih p z rfl hp za zb fz) d u (acc_symm r ud) md zd a)
  have nqd : ¬ d.has (ren j z p) := fun a =>
    nd ((via_copy r mab hp pz jz ja jb ed (good_has r gj d) md).mpr a)
  have wq : Wf ma mb (ren j z p) := wf_ren j z hp pz
  have dq : depth (ren j z p) = depth p := depth_ren j z p
  have qi := (stable_iff r mab).mp (ih _ i dq wq ia ib (nf_ren j z iz p fi))
  have qj := (stable_iff r mab).mp (ih _ j dq wq ja jb (nf_ren j z jz p (.inl rfl)))
  obtain ⟨s, ds, bs⟩ := (tDia r _ _ _).mp ((tI r _ _ _).mp ((ez d).mp zd) ((tN r _ _).mpr nd))
  obtain ⟨si, hs⟩ := (tAnd r _ _ _).mp bs
  obtain ⟨a, sa, ba⟩ := (tDia r _ _ _).mp hs
  have ms : Inc ma mb s := (inc_move r ja jb ds gj).mp md
  obtain ⟨ai, mt⟩ := active r ia ib sa si ms
  obtain ⟨y, ay, ey⟩ := copy r z j mt
  have py : y.has p := ay _ ba
  have my : Inc ma mb y := (inc_move r ja jb ay gj).mp mt
  have zy : y.has z := (ez y).mpr ((tI r _ _ _).mpr fun hn => absurd py ((tN r _ _).mp hn))
  have qy := (via_back r mab hp pz jz za zb ey zy my).mp py
  have qa := qj y a (acc_symm r ay) my (good_has r gj y) qy
  have qs := qi a s (acc_symm r sa) mt ai qa
  exact nqd (qj s d (acc_symm r ds) ms (good_has r gj s) qs)

/-- A code that holds and is not free in a well-formed code keeps it along its relation. -/
theorem stable_all (r : RawRules P) {ma mb : PAM M} (mab : ma ≠ mb) (v a : PAM M)
    (ha : Wf ma mb a) (va : v ≠ ma) (vb : v ≠ mb) (hv : NF v a) : Stable P ma mb v a := by
  have hd : PADef1 (fun n : PAM M => ∀ c i, depth c = n → Wf ma mb c → i ≠ ma → i ≠ mb →
      NF i c → Stable P ma mb i c) := by
    have pn := paFun_proj (M := M) (0 : Fin 3)
    have pc := paFun_proj (M := M) (1 : Fin 3)
    have pi := paFun_proj (M := M) (2 : Fin 3)
    exact ConjectureMachines.Zf157.Arith.paDef1_all2 (paDef_imp (paDef_eq (paFun_depth pc) pn)
      (paDef_imp (paDef_wf ma mb pc)
        (paDef_imp (paDef_not (paDef_eq pi (paFun_const ma)))
          (paDef_imp (paDef_not (paDef_eq pi (paFun_const mb)))
            (paDef_imp (paDef_nf pi pc)
              (r.defP (paFun_IA (paFun_const (memF ma mb))
                (paFun_IA pi (paFun_IA pc (paFun_QA pi pc))))))))))
  refine strong_ind1 hd (fun n ih => ?_) (depth a) a v rfl ha va vb hv
  intro c i hn hw ia ib hf
  by_cases hc : c < 4
  · refine (stable_iff r mab).mpr fun u t _ _ _ pu => ?_
    rcases (wf_small hc).mp hw with rfl | rfl
    · exact t.thm r.zero
    · exact absurd pu u.cons
  rcases mshape (le_of_not_gt hc) with ⟨b, c', rfl⟩ | ⟨z, b, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · obtain ⟨wb, wc⟩ := (wf_I b c').mp hw
    obtain ⟨fb, fc⟩ := (nf_I i b c').mp hf
    rw [depth_I] at hn
    have hs : depth b + depth c' < n := hn ▸ lt_succ_self_pam _
    have hbn : depth b < n := lt_of_le_of_lt (le_add_right_pam _ _) hs
    have hcn : depth c' < n :=
      lt_of_le_of_lt (le_add_right_pam _ _) (by rw [add_comm]; exact hs)
    have Sb := (stable_iff r mab).mp (ih _ hbn b i rfl wb ia ib fb)
    have Sc := (stable_iff r mab).mp (ih _ hcn c' i rfl wc ia ib fc)
    refine (stable_iff r mab).mpr fun u t e mu iu pu => ?_
    obtain ⟨it, mt⟩ := active r ia ib e iu mu
    rw [tI r] at pu ⊢
    exact fun bt => Sc u t e mu iu (pu (Sb t u (acc_symm r e) mt it bt))
  · obtain ⟨lz, wb⟩ := (wf_Q z b).mp hw
    rw [depth_Q] at hn
    have hbn : depth b < n := hn ▸ lt_succ_self_pam _
    exact stable_box r mab wb lz ia ib ((nf_Q i z b).mp hf) (ih _ hbn)
  · obtain ⟨ix, iy⟩ := (nf_M i x y).mp hf
    have xy : x ≠ y := (wf_M x y).mp hw
    refine (stable_iff r mab).mpr fun u t e mu iu pu => ?_
    obtain ⟨it, _⟩ := active r ia ib e iu mu
    by_contra nt
    exact ((inc_move_active r ix iy e iu it).mpr ⟨xy, nt⟩).2 pu
  · exact absurd hw (wf_E x y)

/-- Truth does not change along the relation of a code that holds and is not free. -/
theorem vac (r : RawRules P) {ma mb : PAM M} (mab : ma ≠ mb) {i p : PAM M} {w v : World P}
    (hp : Wf ma mb p) (hf : NF i p) (ia : i ≠ ma) (ib : i ≠ mb) (t : acc i w v)
    (iw : w.has i) (m : Inc ma mb w) : w.has p ↔ v.has p := by
  have S := (stable_iff r mab).mp (stable_all r mab i p hp ia ib hf)
  obtain ⟨iv, mv⟩ := active r ia ib t iw m
  exact ⟨S w v t m iw, S v w (acc_symm r t) mv iv⟩

/-- The same for a theorem label. -/
theorem vac_lab (r : RawRules P) {ma mb : PAM M} (mab : ma ≠ mb) {i p : PAM M} {w v : World P}
    (hp : Wf ma mb p) (hf : NF i p) (li : Lab ma mb i) (t : acc i w v) (m : Inc ma mb w) :
    w.has p ↔ v.has p :=
  vac r mab hp hf li.2.1 li.2.2 t (good_has r li.1 w) m

/-- The relation of a theorem label away from the incidence is reflexive. -/
theorem lab_refl (r : RawRules P) {ma mb i : PAM M} {w : World P} (li : Lab ma mb i)
    (m : Inc ma mb w) : acc i w w :=
  acc_refl r (good_has r li.1 w) li.2.1 li.2.2 m

theorem lab_move (r : RawRules P) {ma mb i : PAM M} {w v : World P} (li : Lab ma mb i)
    (t : acc i w v) (m : Inc ma mb w) : Inc ma mb v :=
  (inc_move r li.2.1 li.2.2 t li.1).mp m

/-- Quantifications at theorem labels commute. -/
theorem commute (r : RawRules P) {ma mb : PAM M} (mab : ma ≠ mb) {x y p : PAM M}
    (w : World P) (hp : Wf ma mb p) (lx : Lab ma mb x) (ly : Lab ma mb y)
    (mw : Inc ma mb w) (e : w.has (Q x (Q y p))) : w.has (Q y (Q x p)) := by
  rw [tQ r]
  intro v wv
  rw [tQ r]
  intro t vt
  have hv : v.has (Q x (Q y p)) :=
    (vac_lab r mab ((hp.box ly).box lx) ((nf_box y p).box x) ly wv mw).mp e
  have mt : Inc ma mb t := lab_move r lx vt (lab_move r ly wv mw)
  exact lab_refl r ly mt p (vt _ hv)

end ConjectureMachines.Semantics.PA.Zf157
