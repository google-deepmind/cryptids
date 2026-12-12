/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Vacuous

/-!
# The hull of a code

At a world carrying the mark `Inc ma mb` and not `Inc ma mn`, for every well-formed code `p` and
theorem labels `x`, `y`, `z` there is a `z`-successor at which the two hull conditions hold with
`p` in the place of the failure of an index.  The third part of the axiom gives the conditions
for a fresh index equivalent to the failure of a slice of `p`; a copy of that index at `z` then
carries them to `z`.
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

variable {P : PAM M → Prop} {ma mb : PAM M}

/-- Three distinct theorem labels. -/
structure Names (ma mb mn : PAM M) : Prop where
  ga : Good ma
  gb : Good mb
  gn : Good mn
  ab : ma ≠ mb
  an : ma ≠ mn
  bn : mb ≠ mn

/-- The mark of a world. -/
def Mark (ma mb mn : PAM M) (w : World P) : Prop := Inc ma mb w ∧ ¬ Inc ma mn w

/-- `c` is equivalent to the negation of `p`. -/
def Maps (P : PAM M → Prop) (p c : PAM M) : Prop := ∀ w : World P, w.has c ↔ ¬ w.has p

/-! ## The codes of the hull conditions -/

/-- Every `x`-successor with `p` is incident to `a`. -/
def allInc (p x a : PAM M) : PAM M := Q x (I p (memF a x))

/-- `p`, and if incident to `a` then so is every `x`-successor with `p`. -/
def slice (p x a : PAM M) : PAM M := And p (I (memF a x) (allInc p x a))

/-- The first hull condition for `p`. -/
def bCode (p x c : PAM M) : PAM M := Q x (I p (Dia x (And p (memF x c))))

/-- `HullU`. -/
def uCode (x y z : PAM M) : PAM M := Q z (I (memF z y) (memF z x))

/-- The second hull condition for `p`, with the inner index `z` separate from `c`. -/
def altCode (p x y c z : PAM M) : PAM M :=
  Q x (I (memF x c) (Dia y (And p (Q y (I (uCode x y z) (bCode p x c))))))

/-- Both hull conditions at a `z`-successor. -/
def hullCode (p x y z : PAM M) : PAM M := Dia z (And (bCode p x z) (altCode p x y z z))

/-- The second hull condition with the inner index `z` separate from `c`. -/
def Alt (x y c z : PAM M) (p : World P → Prop) (w : World P) : Prop :=
  ∀ t, acc x w t → Inc x c t → ∃ u, acc y t u ∧ p u ∧
    ∀ s, acc y u s → HullU x y z s → HullB x c p s

section Syntax

variable {p x y z c a i : PAM M}

theorem wf_allInc (hp : Wf ma mb p) (lx : Lab ma mb x) (ax : a ≠ x) :
    Wf ma mb (allInc p x a) := (hp.imp (wf_mem ax)).box lx

theorem wf_slice (hp : Wf ma mb p) (lx : Lab ma mb x) (ax : a ≠ x) :
    Wf ma mb (slice p x a) := hp.and ((wf_mem ax).imp (wf_allInc hp lx ax))

theorem wf_bCode (hp : Wf ma mb p) (lx : Lab ma mb x) (xc : x ≠ c) :
    Wf ma mb (bCode p x c) := (hp.imp ((hp.and (wf_mem xc)).dia lx)).box lx

theorem wf_uCode (lz : Lab ma mb z) (xz : x ≠ z) (yz : y ≠ z) : Wf ma mb (uCode x y z) :=
  ((wf_mem yz.symm).imp (wf_mem xz.symm)).box lz

theorem wf_altCode (hp : Wf ma mb p) (lx : Lab ma mb x) (ly : Lab ma mb y) (lz : Lab ma mb z)
    (xc : x ≠ c) (xz : x ≠ z) (yz : y ≠ z) : Wf ma mb (altCode p x y c z) :=
  ((wf_mem xc).imp
    ((hp.and (((wf_uCode lz xz yz).imp (wf_bCode hp lx xc)).box ly)).dia ly)).box lx

theorem wf_hullCode (hp : Wf ma mb p) (lx : Lab ma mb x) (ly : Lab ma mb y) (lz : Lab ma mb z)
    (xz : x ≠ z) (yz : y ≠ z) : Wf ma mb (hullCode p x y z) :=
  ((wf_bCode hp lx xz).and (wf_altCode hp lx ly lz xz xz yz)).dia lz

theorem nf_slice (h : NF i p) (ia : i ≠ a) (ix : i ≠ x) : NF i (slice p x a) :=
  h.and ((nf_mem ia ix).imp ((h.imp (nf_mem ia ix)).box x))

theorem nf_bCode (h : NF i p) (ix : i ≠ x) (ic : i ≠ c) : NF i (bCode p x c) :=
  (h.imp ((h.and (nf_mem ix ic)).dia x)).box x

theorem nf_uCode (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) : NF i (uCode x y z) :=
  ((nf_mem iz iy).imp (nf_mem iz ix)).box z

theorem nf_altCode (h : NF i p) (ix : i ≠ x) (ic : i ≠ c) (hu : NF i (uCode x y z)) :
    NF i (altCode p x y c z) :=
  ((nf_mem ix ic).imp ((h.and ((hu.imp (nf_bCode h ix ic)).box y)).dia y)).box x

theorem nf_hullCode (h : NF i p) (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) :
    NF i (hullCode p x y z) :=
  ((nf_bCode h ix iz).and (nf_altCode h ix iz (nf_uCode ix iy iz))).dia z

theorem nf_hull_x (p x y z : PAM M) : NF x (hullCode p x y z) :=
  ((nf_box x _).and (nf_box x _)).dia z

end Syntax

/-! ## Reading the codes -/

theorem tAllInc (r : RawRules P) {a x : PAM M} (ax : a ≠ x) (p : PAM M) (w : World P) :
    w.has (allInc p x a) ↔ ∀ v, acc x w v → v.has p → Inc a x v := by
  simp only [allInc, tQ r, tI r, tMem r ax]

theorem tSlice (r : RawRules P) {a x : PAM M} (ax : a ≠ x) (p : PAM M) (w : World P) :
    w.has (slice p x a) ↔ w.has p ∧ (Inc a x w → w.has (allInc p x a)) := by
  rw [slice, tAnd r, tI r, tMem r ax]

theorem tB (r : RawRules P) {x c : PAM M} (xc : x ≠ c) (p : PAM M) (w : World P) :
    w.has (bCode p x c) ↔ HullB x c (fun v => v.has p) w := by
  simp only [bCode, tQ r, tI r, tDia r, tAnd r, tMem r xc, HullB]

theorem tU (r : RawRules P) {x y z : PAM M} (zy : z ≠ y) (zx : z ≠ x) (w : World P) :
    w.has (uCode x y z) ↔ HullU x y z w := by
  simp only [uCode, tQ r, tI r, tMem r zy, tMem r zx, HullU]

theorem tAlt (r : RawRules P) {x y c z : PAM M} (xc : x ≠ c) (zy : z ≠ y) (zx : z ≠ x)
    (p : PAM M) (w : World P) :
    w.has (altCode p x y c z) ↔ Alt x y c z (fun v => v.has p) w := by
  simp only [altCode, tQ r, tI r, tMem r xc, tDia r, tAnd r, tU r zy zx, tB r xc, Alt]

theorem tHull (r : RawRules P) {x y z : PAM M} (xz : x ≠ z) (zy : z ≠ y) (p : PAM M)
    (w : World P) :
    w.has (hullCode p x y z) ↔
      ∃ v, acc z w v ∧ HullB x z (fun v => v.has p) v ∧ HullH x y z (fun v => v.has p) v := by
  simp only [hullCode, tDia r, tAnd r, tB r xz, tAlt r xz zy (Ne.symm xz), Alt, HullH]

/-! ## Moves -/

theorem off_iff {p c : PAM M} (cc : Maps P p c) (w : World P) : ¬ w.has c ↔ w.has p :=
  ⟨fun h => Classical.byContradiction fun np => h ((cc w).mpr np), fun h hc => (cc w).mp hc h⟩

/-- If some `x`-successor has `p`, some `x`-successor has the slice of `p`. -/
theorem hits (r : RawRules P) (mab : ma ≠ mb) {x p : PAM M} {w : World P} (hp : Wf ma mb p)
    (lx : Lab ma mb x) (mw : Inc ma mb w) (hit : ∃ v, acc x w v ∧ v.has p) :
    ∃ v, acc x w v ∧ v.has (slice p x ma) := by
  have ax : ma ≠ x := Ne.symm lx.2.1
  by_contra fail
  have hall : w.has (allInc p x ma) := (tAllInc r ax p w).mpr fun t wt pt => by
    by_contra mt
    exact fail ⟨t, wt, (tSlice r ax p t).mpr ⟨pt, fun m => absurd m mt⟩⟩
  obtain ⟨v, wv, pv⟩ := hit
  have qv := (vac_lab r mab (wf_allInc hp lx ax) (nf_box x _) lx wv mw).mp hall
  exact fail ⟨v, wv, (tSlice r ax p v).mpr ⟨pv, fun _ => qv⟩⟩

theorem keep_c (r : RawRules P) (mab : ma ≠ mb) {p c z : PAM M} {w u : World P}
    (cc : Maps P p c) (hp : Wf ma mb p) (nz : NF z p) (lz : Lab ma mb z) (e : acc z w u)
    (mw : Inc ma mb w) (cw : w.has c) : u.has c :=
  (cc u).mpr fun pu => (cc w).mp cw ((vac_lab r mab hp nz lz e mw).mpr pu)

theorem change_U (r : RawRules P) (mab : ma ≠ mb) {x y c z p : PAM M} {w : World P}
    (hp : Wf ma mb p) (nz : NF z p) (cc : Maps P p c) (lz : Lab ma mb z) (ca : c ≠ ma)
    (cb : c ≠ mb) (cw : w.has c) (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z)
    (cz : c ≠ z) (mw : Inc ma mb w) (h : HullU x y z w) : HullU x y c w := by
  intro v wv m
  obtain ⟨cv, mv⟩ := active r ca cb wv cw mw
  have z0 : HullU x y z v := (tU r (Ne.symm yz) (Ne.symm xz) v).mp
    ((vac r mab (wf_uCode lz xz yz) (nf_uCode (Ne.symm xc) (Ne.symm yc) cz) ca cb wv cw mw).mp
      ((tU r (Ne.symm yz) (Ne.symm xz) w).mpr h))
  obtain ⟨t, vt, e⟩ := copy r c z mv
  have mt := lab_move r lz vt mv
  have ct := keep_c r mab cc hp nz lz vt mv cv
  have bx := (bilateral r xc xz e ct ca cb mt).1
  have b_y := (bilateral r yc yz e ct ca cb mt).1
  exact (inc_move r (Ne.symm cz) (Ne.symm xz) vt lz.1).mpr (bx.mpr
    (z0 t vt (b_y.mp ((inc_move r (Ne.symm cz) (Ne.symm yz) vt lz.1).mp m))))

theorem carry_hit (r : RawRules P) (mab : ma ≠ mb) {x c p : PAM M} {w : World P}
    (hp : Wf ma mb p) (lx : Lab ma mb x) (xc : x ≠ c) (mw : Inc ma mb w)
    (hit : ∃ v, acc x w v ∧ v.has p ∧ Inc x c v) : HullB x c (fun v => v.has p) w := by
  have occ : w.has (Dia x (And p (memF x c))) := by
    obtain ⟨t, wt, pt, mt⟩ := hit
    exact (tDia r _ _ _).mpr ⟨t, wt, (tAnd r _ _ _).mpr ⟨pt, (tMem r xc t).mpr mt⟩⟩
  intro u wu _
  have hn := (vac_lab r mab ((hp.and (wf_mem xc)).dia lx) (nf_dia x _) lx wu mw).mp occ
  obtain ⟨t, ut, gt⟩ := (tDia r _ _ _).mp hn
  obtain ⟨pt, mt⟩ := (tAnd r _ _ _).mp gt
  exact ⟨t, ut, pt, (tMem r xc t).mp mt⟩

theorem improve_B (r : RawRules P) (mab : ma ≠ mb) {x c p : PAM M} {w : World P}
    (hp : Wf ma mb p) (lx : Lab ma mb x) (xc : x ≠ c) (mw : Inc ma mb w)
    (cc : Maps P (slice p x ma) c) (b0 : HullB x c (Off c) w) :
    HullB x c (fun v => v.has p) w := by
  have ax : ma ≠ x := Ne.symm lx.2.1
  intro t wt pt
  obtain ⟨d, wd, vd⟩ := hits r mab hp lx mw ⟨t, wt, pt⟩
  obtain ⟨u, du, ou, mu⟩ := b0 d wd ((off_iff cc d).mpr vd)
  have pu := ((tSlice r ax p u).mp ((off_iff cc u).mp ou)).1
  have h := carry_hit r mab hp lx xc (lab_move r lx wd mw) ⟨u, du, pu, mu⟩
  have h0 := (vac_lab r mab (wf_bCode hp lx xc) (nf_box x _) lx wd mw).mpr ((tB r xc p d).mpr h)
  exact (tB r xc p w).mp h0 t wt pt

theorem improve_P (r : RawRules P) (mab : ma ≠ mb) {x y c z p : PAM M} {w : World P}
    (hp : Wf ma mb p) (nz : NF z p) (lx : Lab ma mb x) (ly : Lab ma mb y) (lz : Lab ma mb z)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z) (ca : c ≠ ma)
    (cb : c ≠ mb) (mw : Inc ma mb w) (cc : Maps P (slice p x ma) c)
    (p0 : HullH x y c (Off c) w) : Alt x y c z (fun v => v.has p) w := by
  have ax : ma ≠ x := Ne.symm lx.2.1
  intro t wt mt
  obtain ⟨u, tu, ou, h⟩ := p0 t wt mt
  refine ⟨u, tu, ((tSlice r ax p u).mp ((off_iff cc u).mp ou)).1, fun v uv hU => ?_⟩
  have mv := lab_move r ly uv (lab_move r ly tu (lab_move r lx wt mw))
  by_contra reject
  by_cases xy : x = y
  · subst xy
    exact reject (improve_B r mab hp lx xc mv cc (h v uv fun _ _ a => a))
  have vv : Inc x c v :=
    (inc_move r (Ne.symm xy) yc uv ly.1).mp ((inc_move r (Ne.symm xy) yc tu ly.1).mp mt)
  have cv : v.has c := by
    by_contra offv
    have pv := ((tSlice r ax p v).mp ((off_iff cc v).mp offv)).1
    obtain ⟨d, vd, e⟩ := succ_witness r (And p (memF x c)) x v (good_has r lx.1 v) lx.2.1
      lx.2.2 mv ((tAnd r _ _ _).mpr ⟨pv, (tMem r xc v).mpr vv⟩)
    obtain ⟨pd, md⟩ := (tAnd r _ _ _).mp e
    exact reject (carry_hit r mab hp lx xc mv ⟨d, vd, pd, (tMem r xc d).mp md⟩)
  have cu := change_U r mab (wf_slice hp lx ax) (nf_slice nz lz.2.1 (Ne.symm xz)) cc lz ca cb
    cv xc yc xz yz cz mv hU
  exact reject (improve_B r mab hp lx xc mv cc (h v uv cu))

/-- A copy `z` of `c` replaces it in the outer positions of the hull conditions. -/
theorem change_outer (r : RawRules P) (mab : ma ≠ mb) {x y c z : PAM M} {w : World P}
    {pr : World P → Prop} (lx : Lab ma mb x) (ly : Lab ma mb y) (ca : c ≠ ma) (cb : c ≠ mb)
    (cw : w.has c) (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z)
    (mw : Inc ma mb w) (e : Cp c z w) (b0 : HullB x c pr w) (p0 : Alt x y c z pr w) :
    HullB x z pr w ∧ HullH x y z pr w := by
  have S0 : Support P ma mb c z (bond ma mb c z) := support_copy r mab cz ca cb
  have hw : w.has (bond ma mb c z) := (bond_iff r mab cz w).mpr ⟨⟨e, cw⟩, mw⟩
  have Sx : ∀ {g : PAM M}, Support P ma mb c z g → Support P ma mb c z (Dia x g) :=
    fun h => support_dia r mab xc xz lx.1 lx.2.1 lx.2.2 h
  have Sy : ∀ {g : PAM M}, Support P ma mb c z g → Support P ma mb c z (Dia y g) :=
    fun h => support_dia r mab yc yz ly.1 ly.2.1 ly.2.2 h
  have use : ∀ {g : PAM M} {v : World P}, Support P ma mb c z g → v.has g →
      (Inc x c v ↔ Inc x z v) :=
    fun h hv => (((support_iff r mab).mp h _ hv).2 x xc xz).2
  constructor
  · intro u wu p1
    obtain ⟨v, uv, pv, mv⟩ := b0 u wu p1
    refine ⟨v, uv, pv, (use (Sx (Sx S0)) ?_).mp mv⟩
    exact (tDia r _ _ _).mpr ⟨u, acc_symm r uv, (tDia r _ _ _).mpr ⟨w, acc_symm r wu, hw⟩⟩
  · intro t wt mt
    have ht : t.has (Dia x (bond ma mb c z)) := (tDia r _ _ _).mpr ⟨w, acc_symm r wt, hw⟩
    have t0 := (use (Sx S0) ht).mpr mt
    obtain ⟨u, tu, pu, h⟩ := p0 t wt t0
    refine ⟨u, tu, pu, fun v uv hU g vg pg => ?_⟩
    obtain ⟨d, gd, pd, md⟩ := h v uv hU g vg pg
    refine ⟨d, gd, pd, (use (Sx (Sx (Sy (Sy (Sx S0))))) ?_).mp md⟩
    exact (tDia r _ _ _).mpr ⟨g, acc_symm r gd, (tDia r _ _ _).mpr ⟨v, acc_symm r vg,
      (tDia r _ _ _).mpr ⟨u, acc_symm r uv, (tDia r _ _ _).mpr ⟨t, acc_symm r tu, ht⟩⟩⟩⟩

theorem take_hull (r : RawRules P) (mab : ma ≠ mb) {x y z c p : PAM M} {v u : World P}
    (hp : Wf ma mb p) (lx : Lab ma mb x) (ly : Lab ma mb y) (lz : Lab ma mb z) (xz : x ≠ z)
    (yz : y ≠ z) (nz : NF z p) (mv : Inc ma mb v) (ca : c ≠ ma) (cb : c ≠ mb) (cv : v.has c)
    (xc : x ≠ c) (yc : y ≠ c) (cz : c ≠ z) (cc : Maps P (slice p x ma) c) (vu : acc x v u)
    (bh : HullB x c (Off c) u) (ph : HullH x y c (Off c) u) :
    ∃ t, acc z v t ∧ HullB x z (fun s => s.has p) t ∧ HullH x y z (fun s => s.has p) t := by
  have ax : ma ≠ x := Ne.symm lx.2.1
  have mu := lab_move r lx vu mv
  have b1 := improve_B r mab hp lx xc mu cc bh
  have p1 := improve_P r mab hp nz lx ly lz xc yc xz yz cz ca cb mu cc ph
  obtain ⟨t, vt, e⟩ := copy r c z mv
  have mt := lab_move r lz vt mv
  have bo : Wf ma mb (And (bCode p x c) (altCode p x y c z)) :=
    (wf_bCode hp lx xc).and (wf_altCode hp lx ly lz xc xz yz)
  have bn : NF z (And (bCode p x c) (altCode p x y c z)) :=
    (nf_bCode nz (Ne.symm xz) (Ne.symm cz)).and
      (nf_altCode nz (Ne.symm xz) (Ne.symm cz) (nf_box z _))
  have bn' : NF x (And (bCode p x c) (altCode p x y c z)) := (nf_box x _).and (nf_box x _)
  have bu : u.has (And (bCode p x c) (altCode p x y c z)) := (tAnd r _ _ _).mpr
    ⟨(tB r xc p u).mpr b1, (tAlt r xc (Ne.symm yz) (Ne.symm xz) p u).mpr p1⟩
  have bv := (vac_lab r mab bo bn' lx vu mv).mpr bu
  have et := (tAnd r _ _ _).mp ((vac_lab r mab bo bn lz vt mv).mp bv)
  have ct := keep_c r mab cc (wf_slice hp lx ax) (nf_slice nz lz.2.1 (Ne.symm xz)) lz vt mv cv
  obtain ⟨o1, o2⟩ := change_outer r mab lx ly ca cb ct xc yc xz yz cz mt e
    ((tB r xc p t).mp et.1) ((tAlt r xc (Ne.symm yz) (Ne.symm xz) p t).mp et.2)
  exact ⟨t, vt, o1, o2⟩

/-! ## Marked worlds and the hull -/

/-- There is a marked world. -/
theorem seeds (r : RawRules P) {ma mb mn : PAM M} (h : Names ma mb mn) (w : World P) :
    ∃ s : World P, Mark ma mb mn s := by
  obtain ⟨c, hc, dc⟩ := fresh r F [ma, mb, mn]
  have ca : c ≠ ma := ne_of_gt (hc ma (by simp))
  have cb : c ≠ mb := ne_of_gt (hc mb (by simp))
  obtain ⟨v, _, o, vo, bo, _⟩ := core_witness r ca ca w
  have vc : ¬ v.has c := fun e => v.cons ((dc v).mp e)
  obtain ⟨t, _, _, mA⟩ := bo v (acc_symm r vo) vc
  obtain ⟨u, tu, ec⟩ := copy r c mb mA
  have mu : Inc ma mb u := (transfer r (Ne.symm ca) h.ab ec).1
    ((inc_move r (Ne.symm h.ab) (Ne.symm cb) tu h.gb).mp mA)
  obtain ⟨s, us, g, sg, _, ps, _⟩ := core_witness r (Ne.symm h.an) (Ne.symm h.an) u
  refine ⟨s, (inc_move r (Ne.symm h.an) (Ne.symm h.bn) us h.gn).mp mu, fun ms => ?_⟩
  obtain ⟨z, _, nz, _⟩ := ps s (acc_symm r sg) ms
  exact nz (good_has r h.gn z)

theorem has_gap (r : RawRules P) {ma mb mn x p : PAM M} {w : World P} (h : Names ma mb mn)
    (hp : Wf ma mb p) (lx : Lab ma mb x) (xn : x ≠ mn) (mw : Mark ma mb mn w) :
    ∃ v, acc x w v ∧ ¬ v.has (slice p x ma) := by
  have ax : ma ≠ x := Ne.symm lx.2.1
  by_contra all
  have each : ∀ t, acc x w t → t.has (slice p x ma) :=
    fun t wt => Classical.byContradiction fun nt => all ⟨t, wt, nt⟩
  obtain ⟨rr, wr, er⟩ := copy r mb x mw.1
  have mr : Inc ma x rr := (transfer r h.ab ax er).1 (lab_move r lx wr mw.1)
  have qr := ((tSlice r ax p rr).mp (each rr wr)).2 mr
  have hall : w.has (allInc p x ma) :=
    (vac_lab r h.ab (wf_allInc hp lx ax) (nf_box x _) lx wr mw.1).mpr qr
  obtain ⟨u, wu, eu⟩ := copy r mn x mw.1
  have pm := ((tSlice r ax p u).mp (each u wu)).1
  have mu : Inc ma x u := (tAllInc r ax p w).mp hall u wu pm
  have nn : Inc ma mn u := (bilateral r h.an ax eu (good_has r h.gn u) (Ne.symm h.an)
    (Ne.symm h.bn) (lab_move r lx wu mw.1)).2.mpr mu
  exact mw.2 ((inc_move r lx.2.1 xn wu lx.1).mpr nn)

/-- The hull of a well-formed code over theorem labels, at every marked world. -/
theorem restore (r : RawRules P) {ma mb mn x y z p : PAM M} {w : World P}
    (names : Names ma mb mn) (hp : Wf ma mb p) (lx : Lab ma mb x) (ly : Lab ma mb y)
    (lz : Lab ma mb z) (xz : x ≠ z) (yz : y ≠ z) (nz : NF z p) (xn : x ≠ mn)
    (mw : Mark ma mb mn w) :
    ∃ v, acc z w v ∧ HullB x z (fun s => s.has p) v ∧ HullH x y z (fun s => s.has p) v := by
  have mab := names.ab
  obtain ⟨u, wu, nu⟩ := has_gap r names hp lx xn mw
  have mu := lab_move r lx wu mw.1
  obtain ⟨c, hc, ec⟩ := fresh r (N (slice p x ma)) [x, y, ma, mb, z, p]
  have cc : Maps P (slice p x ma) c := fun s => (ec s).trans (tN r s _)
  have cx : c ≠ x := ne_of_gt (hc x (by simp))
  have cy : c ≠ y := ne_of_gt (hc y (by simp))
  have ca : c ≠ ma := ne_of_gt (hc ma (by simp))
  have cb : c ≠ mb := ne_of_gt (hc mb (by simp))
  have cz : c ≠ z := ne_of_gt (hc z (by simp))
  have fc : NF c p := nf_of_le (le_of_lt (hc p (by simp)))
  obtain ⟨v, uv, t, vt, b0, p0, _⟩ := core_witness r cx cy u
  obtain ⟨cv, mv⟩ := active r ca cb uv ((cc u).mpr nu) mu
  have h := take_hull r mab hp lx ly lz xz yz nz mv ca cb cv (Ne.symm cx) (Ne.symm cy) cz cc
    vt b0 p0
  have ho : Wf ma mb (hullCode p x y z) := wf_hullCode hp lx ly lz xz yz
  have hu := (vac r mab ho (nf_hullCode fc cx cy cz) ca cb uv ((cc u).mpr nu) mu).mpr
    ((tHull r xz (Ne.symm yz) p v).mpr h)
  exact (tHull r xz (Ne.symm yz) p w).mp ((vac_lab r mab ho (nf_hull_x p x y z) lx wu mw.1).mpr hu)

end ConjectureMachines.Semantics.PA.Zf157
