/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.FrameG

/-!
# Worlds with an incidence

All statements here are about a world at which some incidence `Inc j k` holds.  At such a world
a code that holds and is different from `j` and `k` has successors along its own relation
realizing every code of the world, its relation is reflexive there, and copies have the same
incidences in both directions.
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

/-! ## Codes for incidences and copies -/

/-- The incidence of `a` and `b` as a code. -/
def memF (a b : PAM M) : PAM M := N (L a b)

/-- "`a` and `b` are copies" as a code. -/
def eqF (a b : PAM M) : PAM M := N (E a b)

/-- One of the two incidences of `x` and `u`. -/
def sideF (b : Bool) (x u : PAM M) : PAM M := if b then memF x u else memF u x

/-- One of the two incidences of `x` and `u`. -/
def Side (b : Bool) (x u : PAM M) (w : World P) : Prop := if b then Inc x u w else Inc u x w

/-- An incidence of `a` and `b` two steps away. -/
def popF (a b : PAM M) : PAM M := Dia a (Dia b (memF a b))

theorem tMem (r : RawRules P) {a b : PAM M} (h : a ≠ b) (w : World P) :
    w.has (memF a b) ↔ Inc a b w :=
  (tN r w _).trans ⟨fun n => ⟨h, n⟩, fun m => m.2⟩

theorem tEq (r : RawRules P) {a b : PAM M} (h : a ≠ b) (w : World P) :
    w.has (eqF a b) ↔ Cp a b w :=
  (tN r w _).trans ⟨fun n => .inr n, fun m => m.resolve_left h⟩

theorem tSide (r : RawRules P) (b : Bool) {x u : PAM M} (h : x ≠ u) (w : World P) :
    w.has (sideF b x u) ↔ Side b x u w := by
  cases b
  · exact tMem r (Ne.symm h) w
  · exact tMem r h w

theorem side_fw (r : RawRules P) (b : Bool) {x y u : PAM M} {w : World P} (ux : u ≠ x)
    (uy : u ≠ y) (e : Cp x y w) : Side b x u w → Side b y u w := by
  cases b
  · exact (transfer r ux uy e).1
  · exact (transfer r ux uy e).2

theorem side_move (r : RawRules P) (b : Bool) {x u i : PAM M} {w v : World P} (ix : i ≠ x)
    (iu : i ≠ u) (t : acc i w v) (gw : w.has i) (gv : v.has i) :
    Side b x u w ↔ Side b x u v := by
  cases b
  · exact inc_move_active r iu ix t gw gv
  · exact inc_move_active r ix iu t gw gv

/-- Theorem labels above any list. -/
theorem many_good (l : List (PAM M)) : ∃ c : PAM M, Good c ∧ ∀ a ∈ l, a < c :=
  ⟨I l.sum l.sum, ⟨l.sum, rfl⟩, fun _ ha => lt_of_le_of_lt (le_sum_of_mem ha) (lt_I_left _ _)⟩

/-! ## Moving an incidence to a pair of theorem labels -/

theorem pop_of_mark (r : RawRules P) {j k a b : PAM M} {w : World P} (ga : Good a)
    (gb : Good b) (ab : a ≠ b) (aj : a ≠ j) (ak : a ≠ k) (bk : b ≠ k) (m : Inc j k w) :
    w.has (popF a b) := by
  obtain ⟨p, wp, e⟩ := copy r j a m
  have m1 : Inc a k p :=
    (transfer r (Ne.symm m.1) (Ne.symm ak) e).2 ((inc_move r aj ak wp ga).mp m)
  obtain ⟨q, pq, g⟩ := copy r k b m1
  have m2 : Inc a b q :=
    (transfer r ak ab g).1 ((inc_move r (Ne.symm ab) bk pq gb).mp m1)
  exact (tDia r w a _).mpr ⟨p, wp, (tDia r p b _).mpr ⟨q, pq, (tMem r ab q).mpr m2⟩⟩

/-- "Two steps back, `i` holds and can be lost along its own relation". -/
def lostF (a b i : PAM M) : PAM M := Dia b (Dia a (And i (Dia i (N i))))

/-- Where an incidence of two theorem labels is two steps away, a code that holds is kept along
its own relation. -/
theorem persist_of_pop (r : RawRules P) {a b i : PAM M} {w v : World P} (ga : Good a)
    (gb : Good b) (ab : a ≠ b) (p : w.has (popF a b)) (t : acc i w v) (iw : w.has i) :
    v.has i := by
  by_contra iv
  obtain ⟨u, wu, pu⟩ := (tDia r w a _).mp p
  obtain ⟨z, uz, mz0⟩ := (tDia r u b _).mp pu
  have mz : Inc a b z := (tMem r ab z).mp mz0
  have lz : z.has (lostF a b i) := (tDia r z b _).mpr ⟨u, acc_symm r uz, (tDia r u a _).mpr
    ⟨w, acc_symm r wu, (tAnd r w _ _).mpr ⟨iw, (tDia r w i _).mpr ⟨v, t, (tN r v i).mpr iv⟩⟩⟩⟩
  obtain ⟨d, hd, ed⟩ := fresh r (lostF a b i) [a, b, i]
  obtain ⟨s, hs, es⟩ := fresh r (lostF a b i) [a, b, i, d]
  have da : d ≠ a := ne_of_gt (hd a (by simp))
  have db : d ≠ b := ne_of_gt (hd b (by simp))
  have di : d ≠ i := ne_of_gt (hd i (by simp))
  have sa : s ≠ a := ne_of_gt (hs a (by simp))
  have sb : s ≠ b := ne_of_gt (hs b (by simp))
  have si : s ≠ i := ne_of_gt (hs i (by simp))
  have sd : s ≠ d := ne_of_gt (hs d (by simp))
  obtain ⟨y, zy, ey⟩ := copy r a d mz
  obtain ⟨dy, my⟩ := active r da db zy ((ed z).mpr lz) mz
  have dm : Inc d b y := (transfer r (Ne.symm ab) (Ne.symm db) ey).2 my
  obtain ⟨t', yt, et⟩ := copy r b s dm
  obtain ⟨st, mt⟩ := active r sd sb yt ((es y).mpr ((ed y).mp dy)) dm
  have ms : Inc d s t' := (transfer r db (Ne.symm sd) et).1 mt
  obtain ⟨q, tq, hq⟩ := (tDia r t' b _).mp ((es t').mp st)
  obtain ⟨o, qo, ho⟩ := (tDia r q a _).mp hq
  obtain ⟨io, hn⟩ := (tAnd r o _ _).mp ho
  obtain ⟨n, on, no⟩ := (tDia r o i _).mp hn
  have mq : Inc d s q := (inc_move r (Ne.symm db) (Ne.symm sb) tq gb).mp ms
  have mo : Inc d s o := (inc_move r (Ne.symm da) (Ne.symm sa) qo ga).mp mq
  exact (tN r n i).mp no (active r (Ne.symm di) (Ne.symm si) on io mo).1

/-! ## Witnesses under a guard -/

/-- Given a guard `g` that implies the code `x` and the incidence `Inc j k`: a fresh index `c`
whose failure, with the incidence, implies the guard, and worlds `v`, `z`, `s` around an instance
of the third part of the axiom at `c`, `x`, `d`, with the guard at `v` and `s`. -/
theorem guarded_witness (r : RawRules P) {j k x : PAM M} {w : World P} (d : PAM M)
    (av : List (PAM M)) (xj : x ≠ j) (xk : x ≠ k) (g : PAM M) (gw : w.has g)
    (mark : ∀ t : World P, t.has g → t.has x ∧ Inc j k t) :
    ∃ c, (∀ a ∈ av, c ≠ a) ∧ c ≠ x ∧ c ≠ d ∧ c ≠ j ∧ c ≠ k ∧
      (∀ o : World P, Inc j k o → ¬ o.has c → o.has g) ∧
      ∃ v z s : World P, acc x v z ∧ acc x v s ∧ v.has g ∧ s.has g ∧ Inc x c s ∧
        HullH x d c (Off c) z ∧ Cp d x z := by
  obtain ⟨a, ga, ha⟩ := many_good (M := M) [x, j, k]
  obtain ⟨b, gb, hb⟩ := many_good (M := M) [a, x, j, k]
  obtain ⟨c, hc, ec⟩ := fresh r (And (popF a b) (N g)) (a :: b :: x :: j :: k :: d :: av)
  have ax : a ≠ x := ne_of_gt (ha x (by simp))
  have aj : a ≠ j := ne_of_gt (ha j (by simp))
  have ak : a ≠ k := ne_of_gt (ha k (by simp))
  have ba : b ≠ a := ne_of_gt (hb a (by simp))
  have bk : b ≠ k := ne_of_gt (hb k (by simp))
  have ca : c ≠ a := ne_of_gt (hc a (by simp))
  have cb : c ≠ b := ne_of_gt (hc b (by simp))
  have cx : c ≠ x := ne_of_gt (hc x (by simp))
  have cj : c ≠ j := ne_of_gt (hc j (by simp))
  have ck : c ≠ k := ne_of_gt (hc k (by simp))
  have cd : c ≠ d := ne_of_gt (hc d (by simp))
  have back : ∀ o : World P, o.has (popF a b) → ¬ o.has c → o.has g := fun o po no => by
    by_contra ng
    exact no ((ec o).mpr ((tAnd r o _ _).mpr ⟨po, (tN r o g).mpr ng⟩))
  have use : ∀ o : World P, Inc j k o → ¬ o.has c → o.has g := fun o m =>
    back o (pop_of_mark r ga gb (Ne.symm ba) aj ak bk m)
  obtain ⟨v, wv, z, vz, bz, pz, ez, _⟩ := core_witness r cx cd w
  have nv : ¬ v.has c := fun cv => by
    have cw := persist_of_pop r ga gb (Ne.symm ba) ((tAnd r v _ _).mp ((ec v).mp cv)).1
      (acc_symm r wv) cv
    exact (tN r w g).mp ((tAnd r w _ _).mp ((ec w).mp cw)).2 gw
  obtain ⟨s, vs, ns, ms⟩ := bz v (acc_symm r vz) nv
  have gs := back s (pop_of_mark r ga gb (Ne.symm ba) ax (Ne.symm ca) (Ne.symm cb) ms) ns
  obtain ⟨xs, js⟩ := mark s gs
  have mv := (active r xj xk (acc_symm r vs) xs js).2
  exact ⟨c, fun e he => ne_of_gt (hc e (by simp [he])), cx, cd, cj, ck, use, v, z, s, vz, vs,
    use v mv nv, gs, ms, pz, ez⟩

/-- A code that holds and avoids the incidence has a successor along its own relation with any
given code of the world. -/
theorem succ_witness (r : RawRules P) (p i : PAM M) (w : World P) {j k : PAM M}
    (iw : w.has i) (ij : i ≠ j) (ik : i ≠ k) (m : Inc j k w) (pw : w.has p) :
    ∃ v, acc i w v ∧ v.has p := by
  by_contra bad
  have ge : ∀ s : World P, s.has (And (And p (Q i (N p))) (And i (memF j k))) ↔
      (s.has p ∧ ∀ t, acc i s t → ¬ t.has p) ∧ (s.has i ∧ Inc j k s) := fun s => by
    simp only [tAnd r, tQ r, tN r, tMem r m.1]
  have gw := (ge w).mpr ⟨⟨pw, fun t e pt => bad ⟨t, e, pt⟩⟩, iw, m⟩
  obtain ⟨_, _, _, _, _, _, _, v, _, s, _, vs, gv, gs, _⟩ :=
    guarded_witness r i [] ij ik _ gw (fun t h => ((ge t).mp h).2)
  exact ((ge v).mp gv).1.2 s vs ((ge s).mp gs).1.1

theorem refl_at (r : RawRules P) (p i : PAM M) (w : World P) {j k : PAM M} (iw : w.has i)
    (ij : i ≠ j) (ik : i ≠ k) (m : Inc j k w) (h : ∀ v, acc i w v → v.has p) : w.has p := by
  by_contra nw
  obtain ⟨v, e, nv⟩ := succ_witness r (N p) i w iw ij ik m ((tN r w p).mpr nw)
  exact (tN r v p).mp nv (h v e)

/-- The relation of a code that holds and avoids the incidence is reflexive at the world. -/
theorem acc_refl (r : RawRules P) {i j k : PAM M} {w : World P} (iw : w.has i) (ij : i ≠ j)
    (ik : i ≠ k) (m : Inc j k w) : acc i w w :=
  fun p hp => refl_at r p i w iw ij ik m fun _ e => e p hp

/-! ## Copies have the same incidences -/

/-- "`x` and `y` are copies, `x` holds, and one incidence with `u` separates them". -/
def sitF (b : Bool) (x y u : PAM M) : PAM M :=
  And (And (eqF x y) x) (And (N (sideF b x u)) (sideF b y u))

/-- The situation together with a third copy `d` and the incidence `Inc j k`. -/
def badF (b : Bool) (x y u d j k : PAM M) : PAM M :=
  And (And (sitF b x y u) (And (eqF y d) (sideF b d u))) (memF j k)

theorem side_back (r : RawRules P) (b : Bool) {x y u j k : PAM M} {w : World P} (ux : u ≠ x)
    (uy : u ≠ y) (e : Cp x y w) (gx : w.has x) (xj : x ≠ j) (xk : x ≠ k) (mw : Inc j k w)
    (hy : Side b y u w) : Side b x u w := by
  by_cases xy : x = y
  · rw [xy]
    exact hy
  by_contra nx
  have ge : ∀ s : World P, s.has (sitF b x y u) ↔
      (Cp x y s ∧ s.has x) ∧ (¬ Side b x u s ∧ Side b y u s) := fun s => by
    simp only [sitF, tAnd r, tN r, tEq r xy, tSide r b (Ne.symm ux), tSide r b (Ne.symm uy)]
  have gw : w.has (sitF b x y u) := (ge w).mpr ⟨⟨e, gx⟩, nx, hy⟩
  obtain ⟨d, hd, ed⟩ := fresh r (I (N (sideF b x u)) (sitF b x y u)) [x, y, u, j, k]
  have dx : d ≠ x := ne_of_gt (hd x (by simp))
  have dy : d ≠ y := ne_of_gt (hd y (by simp))
  have du : d ≠ u := ne_of_gt (hd u (by simp))
  have dj : d ≠ j := ne_of_gt (hd j (by simp))
  have dk : d ≠ k := ne_of_gt (hd k (by simp))
  have proxy : ∀ s : World P, s.has d ↔ (¬ Side b x u s → s.has (sitF b x y u)) := fun s => by
    rw [ed s, tI r, tN r, tSide r b (Ne.symm ux)]
  have dw : w.has d := (proxy w).mpr fun _ => gw
  obtain ⟨p, wp, eyp⟩ := copy r y d mw
  obtain ⟨dp, mp⟩ := active r dj dk wp dw mw
  have np : ¬ Side b x u p := fun hp => nx ((side_move r b dx du wp dw dp).mpr hp)
  have gp := (proxy p).mp dp np
  have dp0 : Side b d u p := side_fw r b uy (Ne.symm du) eyp ((ge p).mp gp).2.2
  have ge' : ∀ s : World P, s.has (badF b x y u d j k) ↔
      (s.has (sitF b x y u) ∧ Cp y d s ∧ Side b d u s) ∧ Inc j k s := fun s => by
    simp only [badF, tAnd r, tEq r (Ne.symm dy), tSide r b du, tMem r mw.1]
  have gp' : p.has (badF b x y u d j k) := (ge' p).mpr ⟨⟨gp, eyp, dp0⟩, mp⟩
  obtain ⟨c, hc, cx, cd, cj, ck, ec, v, z, s, vz, vs, gv0, gs0, ms, ps, edx⟩ :=
    guarded_witness r d [y, u] xj xk _ gp'
      (fun t h => ⟨((ge t).mp ((ge' t).mp h).1.1).1.2, ((ge' t).mp h).2⟩)
  have cy : c ≠ y := hc y (by simp)
  have gv := ((ge' v).mp gv0).1
  have gs := ((ge' s).mp gs0).1
  have xv := ((ge v).mp gv.1).1.2
  have xs := ((ge s).mp gs.1).1.2
  have ys : Inc y c s := (transfer r cx cy ((ge s).mp gs.1).1.1).2 ms
  have ds : Inc d c s := (transfer r cy cd gs.2.1).2 ys
  have dv : Inc d c v := (inc_move_active r (Ne.symm dx) (Ne.symm cx) vs xv xs).mpr ds
  obtain ⟨gz, jz⟩ := active r xj xk vz xv ((ge' v).mp gv0).2
  have mz : Inc x c z := (transfer r cd cx edx).2
    ((inc_move_active r (Ne.symm dx) (Ne.symm cx) vz xv gz).mp dv)
  have rd : Side b d u z := (side_move r b (Ne.symm dx) (Ne.symm ux) vz xv gz).mp gv.2.2
  have rx : Side b x u z := side_fw r b (Ne.symm du) ux edx rd
  obtain ⟨t, zt, ht⟩ := succ_witness r (And (memF x c) (sideF b x u)) x z gz xj xk jz
    ((tAnd r z _ _).mpr ⟨(tMem r (Ne.symm cx) z).mpr mz, (tSide r b (Ne.symm ux) z).mpr rx⟩)
  obtain ⟨mt0, rx0⟩ := (tAnd r t _ _).mp ht
  have mt := (tMem r (Ne.symm cx) t).mp mt0
  have rx' := (tSide r b (Ne.symm ux) t).mp rx0
  obtain ⟨o, t_o, no, _⟩ := ps t zt mt
  have dt := (proxy t).mpr fun hn => absurd rx' hn
  have jt := (active r xj xk zt gz jz).2
  obtain ⟨do', jo⟩ := active r dj dk t_o dt jt
  have rr := (side_move r b dx du t_o dt do').mp rx'
  exact ((ge o).mp ((ge' o).mp (ec o jo no)).1.1).2.1 rr

/-- Copies have the same incidences, in both positions and both directions. -/
theorem bilateral (r : RawRules P) {x y u j k : PAM M} {w : World P} (ux : u ≠ x) (uy : u ≠ y)
    (e : Cp x y w) (gx : w.has x) (xj : x ≠ j) (xk : x ≠ k) (mw : Inc j k w) :
    (Inc x u w ↔ Inc y u w) ∧ (Inc u x w ↔ Inc u y w) :=
  ⟨⟨side_fw r true ux uy e, side_back r true ux uy e gx xj xk mw⟩,
    ⟨side_fw r false ux uy e, side_back r false ux uy e gx xj xk mw⟩⟩

end ConjectureMachines.Semantics.PA.Zf157
