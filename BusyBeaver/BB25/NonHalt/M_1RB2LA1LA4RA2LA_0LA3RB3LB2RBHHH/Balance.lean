/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.Core

/-!
# `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` (`BB(2,5)` `#36`) — funding invariant and progress (`Balance`)

The in-flight invariant `Account` / `Live` (surplus measured in thirds of a projected tape square),
settlement of debt by recursion on the actual medium derivation (`cash`), the short-tail reserve
(`absorb`), positive machine progress from every live configuration (`close`), and `sufficient`:
a live configuration reachable from blank yields `IsNotHalt` for the zipper model.

The *crystal* is the fixed 85-bit word `bit` on `J = Fin 85` (`Core.lean`), which satisfies
`bit (jump j 15) = eqb (prev j) (bit j)` (`crystal`). `Medium z n m j v` says that `v` is the
part of the crystal read from `z` up to position `j`, written as pairs `pair j` (two copies of
`bit j`) and the shortened tile `mark`.
-/

@[expose] public section

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
open D Mode

/-- An in-flight certificate. The medium contains m parked defects, the
    right word has charge wt and the cut is owed k uncancelled minuses.
    The surplus is measured in thirds of a projected tape square. -/
def funded (A : Book) (i : I) (n m : Nat) (j : J) (k : Nat) (w : W) (b : Nat) :=
  302 + 9*(m + wt w + k) ≤ 3*hgt i n + ph i + bias A j k w + 3*b

def room (i : I) (v w : W) := 272 ≤ (head i).length + v.length + w.length

structure Account (A : Book) (t : RT) (i : I) (n m : Nat) (j : J) (v w : W) (b : Nat) (k : Nat) :
    Prop where
  right : Right t w b
  valid : aligned k w
  span : room i v w
  size : 36 ≤ w.length
  money : funded A i n m j k w b

def Live (A : Book) (t : RT) (x : C) :=
  ∃ i n m j v w b, x = atEnd i (v ++ w) ∧ Medium (start i) n m j v ∧
    Account A t i n m j v w b 0

private def stack (i : I) (v : W) := (letters v).reverse ++ head i

private def Cashed (A : Book) (t : RT) (i : I) (v w : W) (k : Nat) :=
  ∃ out, drain k (stack i v) = some out ∧ Live A t ⟨br,(letters w).reverse ++ out,[]⟩

private theorem zero_cash {A : Book} {t : RT} {i n m j v w b}
    (h : Medium (start i) n m j v) (a : Account A t i n m j v w b 0) : Cashed A t i v w 0 := by
  refine ⟨_,drain0 _,i,n,m,j,v,w,b,?_,h,a⟩
  simp [atEnd,stack,letters]

private theorem move22 {A : Book} {t : RT} {i n m j v w b k} (cert : Borders A) (hb : bit j = false)
    (a : Account A t i (n+1) m (jump j 1) (v ++ pair j) w b (k+1)) :
    Account A t i n m j v (false::false::w) b (k+1) := by
  obtain ⟨r,g,s,l,h⟩ := a
  refine ⟨R_prepend r [false,false],al_two g,?_,by simp; omega,?_⟩
  · simp [room,pair] at s ⊢; omega
  have z := back2 cert j hb k w g
  simp only [funded,hgt,wt] at h ⊢; omega

private theorem move32 {A : Book} {t : RT} {i n m j v w b} (cert : Borders A) (hb : bit j = true)
    (a : Account A t i (n+1) m (jump j 1) (v ++ pair j) w b 1) :
    Account A t i n m j v (true::false::w) b 0 := by
  obtain ⟨r,g,s,l,h⟩ := a
  refine ⟨R_prepend r [true,false],(al0 _).mpr (al_odd g),?_,by simp; omega,?_⟩
  · simp [room,pair] at s ⊢; omega
  have z := back1 cert j hb w g
  simp only [funded,hgt,wt] at h ⊢; omega

private theorem move33 {A : Book} {t : RT} {i n m j v w b k} (cert : Borders A) (hb : bit j = true)
    (a : Account A t i (n+1) m (jump j 1) (v ++ pair j) w b (k+2)) :
    Account A t i n m j v (false::false::w) b k := by
  obtain ⟨r,g,s,l,h⟩ := a
  refine ⟨R_prepend r [false,false],al_down (al_down g),?_,by simp; omega,?_⟩
  · simp [room,pair] at s ⊢; omega
  have z := back33 cert j hb k w g
  simp only [funded,hgt,wt] at h ⊢; omega

private theorem move322 {A : Book} {t : RT} {i n m j v w b k} (cert : Borders A)
    (hs : slot j = true)
    (a : Account A t i (n+2) (m+1) (jump j 2) (v ++ mark) w b (k+1)) :
    Account A t i n m j v (false::false::false::w) b k := by
  obtain ⟨r,g,s,l,h⟩ := a
  refine ⟨R_prepend r [false,false,false],al_two (al_down g),?_,by simp; omega,?_⟩
  · simp [room,mark] at s ⊢; omega
  have z := back_mark cert j hs k w g
  simp only [funded,hgt,wt] at h ⊢; omega

/-- Pay any debt by recursing on the *actual* snoc grammar, not on a
    presumed unique decoding of the observed prefix. At the empty prefix
    even the maximum of all auxiliary scores is only 301. -/
private theorem cash {A : Book} {t : RT} {i n m j v w b k} (ac : Borders A)
    (tc : allR (checkR t) t [] = true) (h : Medium (start i) n m j v)
    (a : Account A t i n m j v w b k) : Cashed A t i v w k := by
  induction h generalizing w k with
  | nil =>
    have s := a.money
    have f := bias_le ac (start i) k w
    have g := (head_gain i).2
    have e := (R_info tc a.right).2
    unfold funded hgt at s
    omega
  | @normal n m j v h ih =>
    cases k with
    | zero => exact zero_cash h.normal a
    | succ k =>
      have vv := h.normal
      cases hb : bit j with
      | false =>
        obtain ⟨o,he,ho⟩ := ih (move22 ac hb a)
        refine ⟨d::d::o,?_,?_⟩
        · simp only [stack,pair,hb,letters,List.map_append,List.map_cons,List.map_nil,
            List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
            List.singleton_append,List.append_assoc,letter]
          change drain (k+1) (d::d::stack i v) = _
          rw [drain_d,drain_d,he]; rfl
        · simpa [letters,letter] using ho
      | true =>
        cases k with
        | zero =>
          obtain ⟨o,he,ho⟩ := ih (move32 ac hb a)
          rw [drain0] at he; cases he
          refine ⟨d::D.t::stack i v,?_,?_⟩
          · simp only [stack,pair,hb,letters,List.map_append,List.reverse_append,List.append_assoc]
            change drain 1 (D.t::D.t::stack i v) = _
            rw [drain,drain0]; rfl
          · simpa [letters,letter] using ho
        | succ k =>
          obtain ⟨o,he,ho⟩ := ih (move33 ac hb a)
          refine ⟨d::d::o,?_,?_⟩
          · simp only [stack,pair,hb,letters,List.map_append,List.reverse_append,List.append_assoc]
            change drain (k+2) (D.t::D.t::stack i v) = _
            rw [drain,drain,he]; rfl
          · simpa [letters,letter] using ho
  | @short n m j v h hs ih =>
    cases k with
    | zero => exact zero_cash (h.short hs) a
    | succ k =>
      obtain ⟨o,he,ho⟩ := ih (move322 ac hs a)
      refine ⟨d::d::d::o,?_,?_⟩
      · simp only [stack,mark,letters,List.map_append,List.reverse_append,List.append_assoc]
        change drain (k+1) (d::d::D.t::stack i v) = _
        rw [drain_d,drain_d,drain,he]; rfl
      · simpa [letters,letter] using ho
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
open Mode

/-- Slots are far apart. This reserve handles small untrusted tails where
    absorbing any further would collide with the right observation window. -/
private def allowance (j : J) :=
  let k := j.val
  if k == 0 then 10 else if k < 15 then min (k-1) 10 else
  if k < 29 then min (k-15) 10 else if k < 44 then min (k-29) 10 else
  if k < 58 then min (k-44) 10 else if k < 71 then min (k-58) 10 else min (k-71) 10

private theorem slot_gap : ∀ j : J, allowance j ≤ 10 ∧
    allowance (jump j 1) ≤ allowance j + 1 ∧
    (slot j = true → allowance (jump j 2) + 10 ≤ allowance j) := by decide +kernel

private theorem sparse {z n m j v} (h : Medium z n m j v) : 12*m + allowance j ≤ n + 10 := by
  induction h with
  | nil => simpa only [Nat.mul_zero,Nat.zero_add] using (slot_gap z).1
  | @normal n m j v h ih => have := (slot_gap j).2.1; omega
  | @short n m j v h hs ih => have := (slot_gap j).2.2 hs; omega

private theorem enough {i : I} {n m j v w} (h : Medium (start i) n m j v)
    (s : room i v w) (l : w.length < 39) : 302 + 9*(m+wt w) ≤ 3*hgt i n := by
  have a := sparse h
  have b := width h
  have c := wt_len w
  have d : ∀ r : I, 56 ≤ (head r).length := by decide +kernel
  have e := d i
  unfold room at s; unfold hgt
  omega

private theorem pushPair {A : Book} {t : RT} {i n m j v w b} (ac : Borders A)
    (tc : allR (checkR t) t [] = true) (a : Account A t i n m j v (pair j ++ w) b 0)
    (l : 36 ≤ w.length) : Account A t i (n+1) m (jump j 1) (v ++ pair j) w b 0 := by
  obtain ⟨r,g,s,_,h⟩ := a
  have e : ok (pair j) = true := by unfold pair; cases bit j <;> rfl
  refine ⟨R_drop tc r (by omega),(al0 _).mpr (ok_after _ _ e ((al0 _).mp g)),?_,l,?_⟩
  · simp [room] at s ⊢; omega
  have z := grow_pair ac j w
  have f : wt (pair j ++ w) = wt w := by unfold pair; cases bit j <;> rfl
  unfold funded hgt at h ⊢; rw [f] at h; omega

private theorem pushMark {A : Book} {t : RT} {i n m j v w b} (ac : Borders A)
    (tc : allR (checkR t) t [] = true) (hs : slot j = true)
    (a : Account A t i n m j v (mark ++ w) b 0) (l : 36 ≤ w.length) :
    Account A t i (n+2) (m+1) (jump j 2) (v ++ mark) w b 0 := by
  obtain ⟨r,g,s,_,h⟩ := a
  refine ⟨R_drop tc r (by omega),(al0 _).mpr ((al0 (mark ++ w)).mp g),?_,l,?_⟩
  · simp [room] at s ⊢; omega
  have z := grow_mark ac j hs w
  have f : wt (mark ++ w) = wt w+1 := rfl
  unfold funded hgt at h ⊢; rw [f] at h; omega

/-- Reclassifications take zero TM steps, but each shortens the untrusted
    word. They cannot make a spurious infinite orbit. -/
def Ripe (A : Book) (t : RT) (x : C) :=
  ∃ i n m j v w b, x = atEnd i (v ++ w) ∧ Medium (start i) n m j v ∧
    Account A t i n m j v w b 0 ∧ (w.length < 39 ∨ grow j w = false)

theorem absorb {A : Book} {t : RT} {i n m j v w b} (ac : Borders A)
    (tc : allR (checkR t) t [] = true) (h : Medium (start i) n m j v)
    (a : Account A t i n m j v w b 0) : Ripe A t (atEnd i (v ++ w)) := by
  by_cases l : w.length < 39
  · exact ⟨_,_,_,_,_,_,_,rfl,h,a,.inl l⟩
  cases hg : grow j w with
  | false => exact ⟨_,_,_,_,_,_,_,rfl,h,a,.inr hg⟩
  | true =>
    simp only [grow,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hg
    rcases hg with g|⟨hs,g⟩
    · have eq : w = pair j ++ w.drop 2 := by rw [←g,List.take_append_drop]
      rw [eq] at a ⊢; rw [←List.append_assoc]
      exact absorb ac tc h.normal (pushPair ac tc a (by rw [List.length_drop]; omega))
    · have eq : w = mark ++ w.drop 3 := by rw [←g,List.take_append_drop]
      rw [eq] at a ⊢; rw [←List.append_assoc]
      exact absorb ac tc (h.short hs) (pushMark ac tc hs a (by rw [List.length_drop]; omega))
termination_by w.length
decreasing_by all_goals simp only [List.length_drop]; omega

private theorem post {A : Book} {t : RT} {i n m j v w b} (pr : Prices A)
    (tc : allR (checkR t) t [] = true) (h : Medium (start i) n m j v)
    (a : Account A t i n m j v w b 0) (ri : w.length < 39 ∨ grow j w = false) :
    ∃ b', Right t (scan (stream j w) 0).1 b' ∧
      funded A (inc i) (n + carry (start i)) m (jump j 15) (scan (stream j w) 0).2
        (scan (stream j w) 0).1 b' := by
  obtain ⟨r,g,s,l,p⟩ := a
  have hv := (al0 _).mp g
  have f := (head_gain i).1
  rcases ri with ri|ri
  · obtain ⟨b',r',e⟩ := plain j tc r hv (by omega)
    have z := enough h s ri
    refine ⟨b',r',?_⟩
    unfold funded hgt; unfold hgt at z; omega
  · obtain ⟨b',r',e⟩ := pr j w hv l ri t b tc r
    refine ⟨b',r',?_⟩
    unfold funded hgt at p ⊢; omega

private theorem scan_grows (j : J) (w : W) : w.length + 1 ≤ (scan (stream j w) 0).1.length := by
  have h := join_len (prev j::w)
  rw [scan_len,stream,List.length_cons]
  exact h

theorem close {A : Book} {t : RT} (ac : Borders A) (pr : Prices A)
    (tc : allR (checkR t) t [] = true) (x : C) (h : Live A t x) :
    ∃ y, Pos x y ∧ Live A t y := by
  have fresh : Ripe A t x := by
    obtain ⟨i,n,m,j,v,w,b,rfl,h,a⟩ := h
    exact absorb ac tc h a
  obtain ⟨i,n,m,j,v,w,b,rfl,mv,a,ri⟩ := fresh
  have l := a.size
  have wn : w ≠ [] := by intro e; rw [e] at l; contradiction
  obtain ⟨u,mu,p⟩ := front mv w wn
  obtain ⟨b',r',f⟩ := post pr tc mv a ri
  have grows := scan_grows j w
  have s : room (inc i) u (scan (stream j w) 0).1 := by
    have s0 := a.span
    have v0 := width mv
    have v1 := width mu
    have e := (head_gain i).2.2.2
    unfold room at s0 ⊢; omega
  obtain ⟨out,he,hl⟩ := cash ac tc mu ⟨r',scan_ok _,s,by omega,f⟩
  have q := bscan (stream j w) _ _ [] he
  rw [List.append_nil] at q
  refine ⟨_,?_,hl⟩
  rcases q with eq|stepQ
  · exact eq ▸ p
  exact p.trans stepQ

theorem sufficient {A : Book} {t : RT} (ac : Borders A) (pr : Prices A)
    (tc : allR (checkR t) t [] = true) {x : C} (e : Pos blank x) (h : Live A t x) :
    IsNotHalt := nonhalt _ e h (close ac pr tc)
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
