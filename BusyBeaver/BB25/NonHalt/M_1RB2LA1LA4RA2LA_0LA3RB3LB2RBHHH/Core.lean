/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` (`BB(2,5)` `#36`) — zipper model and invariants (`Core`)

Lean-core-only part of the `IsNotHalt` certificate; this module has no imports.

The stack in the direction of motion starts with the scanned cell. The all-zero tail is
implicit. `Proof.lean` relates one zipper step to one `BusyBeaver.step`.

`Medium` describes a segment of a periodic 85-bit word. Normally each bit is written twice.
At six positions, two pairs can instead be written as a single three-cell tile. The two
boundary checks use `RT` on the right and `Book` on the left.
-/

@[expose] public section

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
inductive D where | z | u | d | t | f deriving DecidableEq
inductive Mode where | al | ar | bl | br deriving DecidableEq
open D Mode
abbrev Tape := List D
structure C where
  mode : Mode
  l : Tape
  r : Tape
deriving DecidableEq

def hd : Tape → D | [] => z | x::_ => x
def tl : Tape → Tape | [] => [] | _::s => s
def put0 : Tape → Tape | [] => [] | x::xs => z::x::xs

def actA (l r : Tape) : D → Option C
  | z => some ⟨br,u::l,r⟩
  | u => some ⟨al,l,d::r⟩
  | d => some ⟨al,l,u::r⟩
  | t => some ⟨ar,f::l,r⟩
  | f => some ⟨al,l,d::r⟩

def actB (l r : Tape) : D → Option C
  | z => some ⟨al,l,put0 r⟩
  | u => some ⟨br,t::l,r⟩
  | d => some ⟨bl,l,t::r⟩
  | t => some ⟨br,d::l,r⟩
  | f => none

def step : C → Option C
  | ⟨al,l,r⟩ => actA (tl l) r (hd l)
  | ⟨ar,l,r⟩ => actA l (tl r) (hd r)
  | ⟨bl,l,r⟩ => actB (tl l) r (hd l)
  | ⟨br,l,r⟩ => actB l (tl r) (hd r)

def blank : C := ⟨ar,[],[]⟩
inductive Pos : C → C → Prop where
  | one {x y} : step x = some y → Pos x y
  | more {x y z} : step x = some y → Pos y z → Pos x z

theorem Pos.trans {x y z : C} (p : Pos x y) (q : Pos y z) : Pos x z := by
  induction p with
  | one e => exact .more e q
  | more e _ ih => exact .more e (ih q)

def Star (x y : C) := x = y ∨ Pos x y
theorem Star.trans {x y z : C} (p : Star x y) (q : Star y z) : Star x z := by
  rcases p with rfl|p
  · exact q
  rcases q with rfl|q
  · exact .inr p
  exact .inr (p.trans q)

private theorem enter {x y z : C} (e : step x = some y) (h : Star y z) : Pos x z := by
  rcases h with rfl|h
  · exact .one e
  exact .more e h

def run (x : C) : Nat → Option C
  | 0 => some x
  | n+1 => (run x n).bind step

def IsNotHalt := ∀ n, ∃ y, run blank n = some y

theorem nonhalt (I : C → Prop) {s : C} (p : Pos blank s) (h : I s)
    (close : ∀ x, I x → ∃ y, Pos x y ∧ I y) : IsNotHalt := by
  have every : ∀ n, ∃ x, run blank n = some x ∧ ∃ y, Pos x y ∧ I y := by
    intro n
    induction n with
    | zero => exact ⟨_,rfl,_,p,h⟩
    | succ n ih =>
      obtain ⟨x,hx,y,q,hy⟩ := ih
      rw [run,hx,Option.bind_some]
      cases q with
      | one e => exact ⟨_,e,close _ hy⟩
      | more e r => exact ⟨_,e,_,r,hy⟩
  intro n
  obtain ⟨x,hx,_⟩ := every n
  exact ⟨x,hx⟩

theorem from_run {x y : C} {k : Nat} (h : run x (k+1) = some y) : Pos x y := by
  induction k generalizing y with
  | zero => exact .one h
  | succ k ih =>
    rw [run] at h
    cases e : run x (k+1) with
    | none => rw [e] at h; contradiction
    | some v => rw [e] at h; exact (ih e).trans (.one h)

/- Words are in *physical* order, not stack order. true=3 in the output,
   true=1 in the signed stream. -/
abbrev W := List Bool
def letter : Bool → D | false => d | true => t
def sign : Bool → D | false => d | true => u
def letters (xs : W) : Tape := xs.map letter
def signs (xs : W) : Tape := xs.map sign
def eqb (a b : Bool) : Bool := a == b

def join : W → W
  | [] => []
  | [x] => if x then [false] else []
  | x::y::w => eqb x y :: join (y::w)

private def edge (p : Bool) : W → W
  | [] => if p then [false] else []
  | x::xs => eqb p x :: join (x::xs)

private theorem edge_eq (p : Bool) (w : W) : edge p w = join (p::w) := by cases w <;> rfl

def segment : W → Bool → W
  | [],_ => []
  | [a],b => [eqb a b]
  | a::b::w,c => eqb a b :: segment (b::w) c

private theorem join_app (w : W) (b : Bool) (r : W) :
    join (w ++ b::r) = segment w b ++ join (b::r) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons (eqb a x)) ih

private theorem segment_app (w : W) (b c : Bool) (r : W) :
    segment (w ++ b::r) c = segment w b ++ segment (b::r) c := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons (eqb a x)) ih

private theorem seg_len (w : W) (b : Bool) : (segment w b).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons x xs => exact congrArg Nat.succ ih

theorem join_len (w : W) : w.length ≤ (join w).length + 1 := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    cases w with
    | nil => cases a <;> decide
    | cons x xs => exact Nat.succ_le_succ ih

/-- Cancelling a minus sign crosses arbitrarily many 2s. -/
def drain : Nat → Tape → Option Tape
  | 0,l => some l
  | n+1, d::l => (drain (n+1) l).map (List.cons d)
  | n+1, t::l => (drain n l).map (List.cons d)
  | _+1, _ => none

theorem drain0 (l : Tape) : drain 0 l = some l := by rw [drain]

theorem drain_d (n : Nat) (l : Tape) : drain n (d::l) = (drain n l).map (List.cons d) := by
  cases n with
  | zero => rw [drain0,drain0]; rfl
  | succ => rfl

private theorem cross2 (n : Nat) (l r out : Tape) (h : drain (n+1) l = some out) :
    ∃ mid, Pos ⟨bl,l,t::r⟩ ⟨br,mid,r⟩ ∧ drain n mid = some (d::out) := by
  induction l generalizing r out with
  | nil => contradiction
  | cons x l ih =>
    cases x with
    | t =>
      refine ⟨d::d::l,.more rfl (.one rfl),?_⟩
      rw [drain_d,drain_d]
      change (drain n l).map (List.cons d) = some out at h
      rw [h]; rfl
    | d =>
      rw [drain_d] at h
      cases e : drain (n+1) l with
      | none => rw [e] at h; contradiction
      | some v =>
        rw [e] at h; cases h
        obtain ⟨mid,p,hm⟩ := ih (t::r) v e
        refine ⟨d::mid,.more rfl (p.trans (.one rfl)),?_⟩
        rw [drain_d,hm]; rfl
    | _ => contradiction

/-- Right-to-left evaluation: the unmatched debt is a demand on the left prefix. -/
def act (a : Bool) (p : W × Nat) : W × Nat :=
  if a then if p.2 == 0 then (true::p.1,0) else (false::p.1,p.2-1)
  else (false::p.1,p.2+1)

def scan : W → Nat → W × Nat
  | [],k => ([],k)
  | a::s,k => act a (scan s k)

private theorem scan_app (s v : W) (k : Nat) :
    scan (s ++ v) k = ((scan s (scan v k).2).1 ++ (scan v k).1,(scan s (scan v k).2).2) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.cons_append,scan,ih,scan]
    unfold act
    cases a with
    | false => rfl
    | true => simp only [↓reduceIte]; split <;> rfl

theorem scan_len (s : W) (k : Nat) : (scan s k).1.length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [scan,act]
    split
    · split <;> exact congrArg Nat.succ ih
    · exact congrArg Nat.succ ih

theorem bscan (s : W) (l out : Tape) (r : Tape) (h : drain (scan s 0).2 l = some out) :
    Star ⟨br,l,signs s ++ r⟩ ⟨br,(letters (scan s 0).1).reverse ++ out,r⟩ := by
  induction s generalizing l out with
  | nil => change drain 0 l = some out at h; rw [drain0] at h; cases h; exact .inl rfl
  | cons a s ih =>
    cases e : scan s 0 with
    | mk v k =>
      rw [scan,e,act] at h ⊢
      rw [e] at ih
      cases a with
      | false =>
        obtain ⟨mid,p,hm⟩ := cross2 k l (signs s ++ r) out h
        have q := ih mid _ hm
        have z := enter (x := ⟨br,l,d :: (signs s ++ r)⟩) (y := ⟨bl,l,t :: (signs s ++ r)⟩)
          rfl (.inr p)
        simp only [letters,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
          Bool.false_eq_true,↓reduceIte] at q ⊢
        exact (Star.trans (.inr z) q)
      | true =>
        cases k with
        | zero =>
          change drain 0 l = some out at h
          rw [drain0] at h; cases h
          have q := ih (t::l) _ rfl
          simp only [letters,List.map_cons,List.reverse_cons,List.append_assoc,
              List.singleton_append,
            ↓reduceIte,BEq.rfl] at q ⊢
          exact .inr (enter rfl q)
        | succ k =>
          change drain k l = some out at h
          have hp : drain (k+1) (t::l) = some (d::out) := by rw [drain,h]; rfl
          have q := ih (t::l) _ hp
          change Star _ ⟨br,(letters (false::v)).reverse ++ out,r⟩
          simp only [letters,List.map_cons,List.reverse_cons,List.append_assoc,
              List.singleton_append] at q ⊢
          exact .inr (enter rfl q)

/-- A on binary suffixes computes the adjacent equality word. -/
private theorem ascan (w : W) (l : Tape) :
    Star ⟨al,(letters w).reverse ++ l,[]⟩ ⟨al,l,signs (match w with
      | [] => []
      | b::s => (!b)::join (b::s))⟩ := by
  induction w generalizing l with
  | nil => exact .inl rfl
  | cons a w ih =>
    simp only [letters,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (ih (letter a :: l)).trans ?_
    cases w with
    | nil =>
      cases a with
      | false => exact .inr (.one rfl)
      | true => exact .inr (.more rfl (.more rfl (.more rfl (.more rfl (.one rfl)))))
    | cons b s =>
      cases a with
      | false => cases b <;> exact .inr (.one rfl)
      | true => cases b <;> exact .inr (.more rfl (.more rfl (.one rfl)))
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

/-- Every maximal false run has even length; true=3. -/
def ok : W → Bool
  | [] => true
  | true::w => ok w
  | false::false::w => ok w
  | _ => false

/-- Number of odd runs of 3, not number of 3s. -/
def wt : W → Nat
  | [] => 0
  | false::w => wt w
  | true::true::w => wt w
  | true::w => wt w + 1

private theorem wt_one (w : W) : wt (true::w) ≤ wt w + 1 ∧ wt w ≤ wt (true::w) + 1 := by
  induction w with
  | nil => decide
  | cons a s ih =>
    cases a with
    | true => exact ⟨ih.2,ih.1⟩
    | false => change wt s + 1 ≤ wt s + 1 ∧ wt s ≤ wt s + 1 + 1; omega

theorem wt_len (w : W) : wt w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    cases a with
    | false => exact Nat.le.step ih
    | true => exact Nat.le_trans (wt_one s).1 (Nat.succ_le_succ ih)

private theorem wt_app (w r : W) : wt (w ++ r) ≤ wt w + wt r := by
  induction w using wt.induct with
  | case1 => simp [wt]
  | case2 s ih => exact ih
  | case3 s ih => exact ih
  | case4 s hn ih =>
    have m : wt (true::s) = wt s + 1 := by cases s with
      | nil => rfl
      | cons a s => cases a <;> first | rfl | exact False.elim (hn _ rfl)
    rw [m,List.cons_append]
    have := (wt_one (s++r)).1; omega

def aligned (k : Nat) (v : W) : Prop := ∃ w : W, v = List.replicate k false ++ w ∧ ok w = true

theorem al0 (v : W) : aligned 0 v ↔ ok v = true := by simp [aligned]

private theorem al_add {k : Nat} {v : W} (h : aligned k v) : aligned (k+1) (false::v) := by
  obtain ⟨w,rfl,hw⟩ := h
  exact ⟨w,by rw [List.replicate_succ,List.cons_append],hw⟩

theorem al_down {k : Nat} {v : W} (h : aligned (k+1) v) : aligned k (false::v) := by
  obtain ⟨w,rfl,hw⟩ := h
  refine ⟨false::false::w,?_,hw⟩
  rw [← List.cons_append,← List.replicate_succ]
  have e : k+1+1 = k + 2 := rfl
  rw [e,← List.replicate_append_replicate,List.append_assoc]; rfl

theorem al_two {k : Nat} {v : W} (h : aligned k v) : aligned k (false::false::v) :=
  al_down (al_add h)

theorem al_odd {v : W} (h : aligned 1 v) : ok (true::false::v) = true :=
  (al0 (false::v)).mp (al_down h)

theorem scan_ok (s : W) : aligned (scan s 0).2 (scan s 0).1 := by
  induction s with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x s ih =>
    cases e : scan s 0 with
    | mk v k =>
      rw [e] at ih; rw [scan,e]
      cases x with
      | false => exact al_add ih
      | true =>
        cases k with
        | zero => exact (al0 (true::v)).mpr ((al0 v).mp ih)
        | succ k => exact al_down ih

private def tiles : W → Nat
  | [] => 0
  | true::true::s => tiles s + 1
  | false::false::s => tiles s + 1
  | true::s => tiles s + 1
  | false::s => tiles s + 1

theorem ok_after (w v : W) (hw : ok w = true) (h : ok (w ++ v) = true) : ok v = true := by
  induction w using tiles.induct with
  | case1 => exact h
  | case2 s ih | case3 s ih | case4 s _ ih => exact ih hw h
  | case5 s hn _ => cases s with
    | nil => contradiction
    | cons x xs => cases x <;> first | contradiction | exact False.elim (hn _ rfl)

private theorem ok_app (w v : W) (hw : ok w = true) (h : ok v = true) : ok (w ++ v) = true := by
  induction w using tiles.induct with
  | case1 => exact h
  | case2 s ih | case3 s ih | case4 s _ ih => exact ih hw
  | case5 s hn _ => cases s with
    | nil => contradiction
    | cons x xs => cases x <;> first | contradiction | exact False.elim (hn _ rfl)

/-- A test that a prefix can be charged independently of the rest. -/
def sealedAt (w : W) (b : Bool) := ok w && (wt (w ++ [b]) == wt w + wt [b])

private theorem separate (w : W) (b : Bool) (r : W) (h : wt (w ++ [b]) = wt w + wt [b]) :
    wt (w ++ b::r) = wt w + wt (b::r) := by
  induction w using wt.induct with
  | case1 => simp [wt]
  | case2 s ih | case3 s ih => exact ih h
  | case4 s hn ih =>
    cases s with
    | nil => cases b with
      | false => change wt r + 1 = 1 + wt r; omega
      | true => contradiction
    | cons x xs =>
      cases x with
      | true => exact False.elim (hn _ rfl)
      | false =>
        change wt ((false::xs) ++ [b]) + 1 = wt (false::xs) + 1 + wt [b] at h
        have e : wt ((false::xs) ++ [b]) = wt (false::xs) + wt [b] := by omega
        change wt ((false::xs) ++ b::r) + 1 = wt (false::xs) + 1 + wt (b::r)
        have k := ih e
        omega

private theorem seal_ok {w : W} {b : Bool} (h : sealedAt w b = true) : ok w = true :=
  (Bool.and_eq_true_iff.mp h).1

private theorem seal_wt {w : W} {b : Bool} (h : sealedAt w b = true) (r : W) :
    wt (w ++ b::r) = wt w + wt (b::r) := separate w b r (eq_of_beq (Bool.and_eq_true_iff.mp h).2)

/-- End a middle piece just before a change of letter. -/
private theorem cut_switch (w : W) (x : Bool) (r : W) (h : ok (w ++ x::(!x)::r) = true) :
    sealedAt (w ++ [x]) (!x) = true := by
  induction w using tiles.induct with
  | case1 => cases x <;> first | rfl | contradiction
  | case2 s ih | case3 s ih => exact ih h
  | case4 s hn ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (ih h)
    unfold sealedAt
    refine Bool.and_eq_true_iff.mpr ⟨a,?_⟩
    cases s with
    | nil => cases x <;> decide
    | cons y s =>
      cases y with
      | true => exact False.elim (hn _ rfl)
      | false =>
        apply beq_iff_eq.mpr
        change wt ((false::s) ++ [x] ++ [!x]) + 1 = wt ((false::s) ++ [x]) + 1 + wt [!x]
        have := eq_of_beq b; omega
  | case5 s hn _ =>
    cases s with
    | nil => cases x <;> first | contradiction | rfl
    | cons y ys => cases y <;> first | contradiction | exact False.elim (hn _ rfl)

private theorem pair_bound (b : Bool) (s : W) (k : Nat) :
    wt (scan (true::b::s) k).1 + (scan (true::b::s) k).2 ≤
      wt (scan s k).1 + (scan s k).2 := by
  rw [scan,scan]
  cases scan s k with
  | mk w n =>
    cases b with
    | false => exact Nat.le_refl _
    | true =>
      cases n with
      | zero => exact Nat.le_refl _
      | succ n =>
        cases n with
        | zero => exact Nat.le_refl _
        | succ n => exact Nat.le.step (Nat.le.step (Nat.le_refl _))

private theorem single_bound (b : Bool) (s : W) (k : Nat) :
    wt (scan (b::s) k).1 + (scan (b::s) k).2 ≤
      wt (scan s k).1 + (scan s k).2 + 1 := by
  rw [scan]
  cases scan s k with
  | mk w n =>
    cases b with
    | false => exact Nat.le_refl _
    | true =>
      cases n with
      | zero => exact (wt_one w).1
      | succ n => exact Nat.le.step (Nat.le.step (Nat.le_refl _))

private theorem segment_bound (w : W) (b : Bool) (k : Nat) (h : ok w = true) :
    wt (scan (segment w b) k).1 + (scan (segment w b) k).2 ≤ wt w + k := by
  induction w using tiles.induct with
  | case1 => exact Nat.le_refl _
  | case5 s hn _ => cases s with
    | nil => contradiction
    | cons x xs => cases x <;> first | contradiction | exact False.elim (hn _ rfl)
  | case3 s ih =>
    cases s with
    | nil => exact Nat.le_trans (pair_bound (eqb false b) [] k) (ih h)
    | cons y s => exact Nat.le_trans (pair_bound (eqb false y) (segment (y::s) b) k) (ih h)
  | case2 s ih =>
    cases s with
    | nil => exact Nat.le_trans (pair_bound (eqb true b) [] k) (ih h)
    | cons y s => exact Nat.le_trans (pair_bound (eqb true y) (segment (y::s) b) k) (ih h)
  | case4 s hn ih =>
    have e := ih h
    have d : wt (true::s) + k = wt s + k + 1 := by
      cases s with
      | nil => change 1 + k = 0+k+1; omega
      | cons y s =>
        cases y with
        | true => exact False.elim (hn _ rfl)
        | false => change wt s + 1 + k = wt s + k + 1; omega
    rw [d]
    cases s with
    | nil => exact Nat.le_trans (single_bound (eqb true b) [] k) (Nat.succ_le_succ e)
    | cons y s => exact Nat.le_trans (single_bound (eqb true y) (segment (y::s) b) k)
                    (Nat.succ_le_succ e)
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
open D Mode
abbrev J := Fin 85
abbrev I := Fin 6

def jump (j : J) (n : Nat) : J := ⟨(j.val+n)%85,Nat.mod_lt _ (by decide)⟩
def inc (i : I) : I := ⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩

private theorem jump0 (j : J) : jump j 0 = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

private theorem jumps (j : J) (m n : Nat) : jump (jump j m) n = jump j (m+n) := by
  apply Fin.ext
  simp [jump,Nat.mod_add_mod,Nat.add_assoc]

/-- An exact moving binary crystal. The cells are pairs, not letters. -/
def bit (j : J) : Bool := (22961142067849872154960886 / 2^j.val) % 2 == 1
def prev (j : J) := bit (jump j 84)
def slot (j : J) := j == 13 || j == 27 || j == 42 || j == 56 || j == 69 || j == 84
def carry (j : J) : Nat := if j == 56 then 2 else
  if j == 13 || j == 42 || j == 55 || j == 84 then 1 else 0

def start (i : I) : J := match i.val with
  | 0 => 13 | 1 => 27 | 2 => 42 | 3 => 56 | 4 => 69 | _ => 84

def pair (j : J) := [bit j,bit j]
def mark := [true,false,false]

def paint : J → Nat → W
  | _,0 => []
  | j,n+1 => pair j ++ paint (jump j 1) n

private def base (j : J) := jump j (15-carry j)
private def pending (j : J) := paint (base j) (carry j)

private theorem crystal : ∀ j : J, bit (jump j 15) = eqb (prev j) (bit j) := by decide +kernel

private theorem slotted : ∀ j : J, slot j = true → bit j = true ∧ bit (jump j 1) = false := by
      decide +kernel

private theorem seams : ∀ i : I, base (start i) = start (inc i) := by decide +kernel

inductive Medium (z : J) : Nat → Nat → J → W → Prop where
  | nil : Medium z 0 0 z []
  | normal {n m j v} : Medium z n m j v →
      Medium z (n+1) m (jump j 1) (v ++ pair j)
  | short {n m j v} : Medium z n m j v → slot j = true →
      Medium z (n+2) (m+1) (jump j 2) (v ++ mark)

theorem width {z n m j v} (h : Medium z n m j v) : v.length + m = 2*n := by
  induction h with
  | nil => rfl
  | normal h ih => simp only [List.length_append,pair,List.length_cons,List.length_nil]; omega
  | short h a ih => simp only [List.length_append,mark,List.length_cons,List.length_nil]; omega

theorem fill {z n m j v} (h : Medium z n m j v) (r : Nat) :
    Medium z (n+r) m (jump j r) (v ++ paint j r) := by
  induction r generalizing n j v with
  | zero => rw [jump0,paint,List.append_nil]; exact h
  | succ r ih =>
    have a := ih h.normal
    rw [jumps,List.append_assoc] at a
    rw [show n+1+r=n+(r+1) by omega,show 1+r=r+1 by omega] at a
    exact a

/-- Finite zipper evaluation without ever reading or suppressing an unknown
    context. extL=false allows the fixed left boundary to be used. -/
private def safe (extL : Bool) (x : C) : Bool :=
  !x.r.isEmpty && (!(extL && x.l.isEmpty) || x.mode == br || x.mode == ar) &&
    (!(x.mode == br) || !(x.r == [z]))

private def exec (extL : Bool) : Nat → C → Option C
  | 0,x => some x
  | n+1,x => if safe extL x then (step x).bind (exec extL n) else none

private def pad (l r : Tape) (x : C) : C := ⟨x.mode,x.l ++ l,x.r ++ r⟩

private theorem context (e : Bool) (l r : Tape) (hl : e = false → l = []) (x : C)
    (h : safe e x = true) : step (pad l r x) = (step x).map (pad l r) := by
  rcases x with ⟨q,L,R⟩
  cases R with
  | nil => contradiction
  | cons b R =>
    cases q with
    | br => cases b with
      | z => cases R with
        | nil => have := (Bool.and_eq_true_iff.mp h).2; contradiction
        | cons => rfl
      | _ => rfl
    | ar => cases b <;> rfl
    | al | bl =>
      cases L with
      | nil =>
        cases e with
        | true => contradiction
        | false => rw [hl rfl]; rfl
      | cons a L => cases a <;> rfl

private theorem exec_sound {e : Bool} {n : Nat} {x y : C} (hh : exec e n x = some y)
    (l r : Tape) (hl : e = false → l = []) : Star (pad l r x) (pad l r y) := by
  induction n generalizing x with
  | zero => cases hh; exact .inl rfl
  | succ n ih =>
    rw [exec] at hh
    split at hh
    next h =>
      have he := context e l r hl x h
      cases s : step x with
      | none => rw [s] at hh; contradiction
      | some z =>
        rw [s] at hh he
        exact .inr (enter he (ih hh))
    next => contradiction

def stream (j : J) (v : W) := true :: join (prev j :: v)
private def localSign (j : J) := [true,eqb (prev j) (bit j)]

private theorem stream_normal (j : J) (v : W) :
    stream j (pair j ++ v) = localSign j ++ stream (jump j 1) v := by
  have a : prev (jump j 1) = bit j := by
    unfold prev; rw [jumps]
    exact congrArg bit (by apply Fin.ext; simp [jump,Nat.mod_eq_of_lt j.isLt])
  unfold stream pair localSign
  rw [a]
  cases h : bit j <;> rfl

private theorem stream_short (j : J) (v : W) (h : slot j = true) :
    stream j (mark ++ v) = (localSign j ++ [false]) ++ stream (jump j 2) v := by
  have a : ∀ i : J, slot i = true → prev (jump i 2) = false := by decide +kernel
  unfold stream localSign
  rw [a j h,(slotted j h).1]; rfl

private def extra (j : J) := carry j + 1 - carry (jump j 1)
private def frag (j : J) := paint (base j) (extra j) ++ pending (jump j 1)
private def scar (j : J) := mark ++ paint (jump (base j) 2) (carry j)
private def bstate (v s : W) : C := ⟨br,(letters v).reverse,signs s⟩

private theorem lengths : ∀ j : J, carry j + 1 = extra j + carry (jump j 1) ∧
    jump (base j) (extra j) = base (jump j 1) ∧ jump (base j) (carry j) = jump j 15 ∧
    (slot j = true → carry (jump j 2) = 0 ∧ slot (base j) = true ∧
      jump (jump (base j) 2) (carry j) = base (jump j 2)) := by decide +kernel

private def normalTime (j : J) : Nat := if eqb (prev j) (bit j) then 2 else 4

private theorem normal_local : ∀ j : J, exec true (normalTime j)
    (bstate (pending j) (localSign j)) = some (bstate (frag j) []) := by decide +kernel

private def shortTime (j : J) : Nat := if carry j == 0 then 5 else 7+4*carry j

private theorem short_local : ∀ j : J, slot j = true → exec true (shortTime j)
    (bstate (pending j) (localSign j ++ [false])) = some (bstate (scar j) []) := by decide +kernel

def loaded (L : Tape) (v s : W) : C := ⟨br,(letters v).reverse ++ L,signs s⟩

private theorem pad_bstate (L : Tape) (a b : W) (s r : W) :
    pad ((letters a).reverse ++ L) (signs r) (bstate b s) = loaded L (a ++ b) (s ++ r) := by
  simp [pad,bstate,letters,signs,loaded]

private theorem strip {z n m j v} (h : Medium z n m j v) :
    ∃ q u, q + carry j = n + carry z ∧ Medium (base z) q m (base j) u ∧
      ∀ (L : Tape) (r : W), Star (loaded L (pending z) (stream z (v ++ r)))
        (loaded L (u ++ pending j) (stream j r)) := by
  induction h with
  | nil => exact ⟨0,[],rfl,.nil,fun _ _ => .inl rfl⟩
  | @normal n m j v h ih =>
    obtain ⟨q,u,hq,hu,go⟩ := ih
    obtain ⟨a,b,_⟩ := lengths j
    have F := fill hu (extra j)
    rw [b] at F
    refine ⟨_,_,by omega,F,?_⟩
    intro L r
    rw [List.append_assoc,List.append_assoc]
    refine (go L (pair j ++ r)).trans ?_
    rw [stream_normal]
    have e := exec_sound (normal_local j) ((letters u).reverse ++ L) (signs (stream (jump j 1) r))
        (by intro h; contradiction)
    rw [pad_bstate,pad_bstate,List.nil_append] at e
    exact e
  | @short n m j v h hs ih =>
    obtain ⟨q,u,hq,hu,go⟩ := ih
    obtain ⟨a,b,c⟩ := (lengths j).2.2.2 hs
    have F := fill (hu.short b) (carry j)
    rw [c,List.append_assoc] at F
    refine ⟨_,_,by omega,F,?_⟩
    intro L r
    rw [List.append_assoc]
    refine (go L (mark ++ r)).trans ?_
    have empty : pending (jump j 2) = [] := by rw [pending,a,paint]
    rw [stream_short _ _ hs,empty,List.append_nil]
    have e := exec_sound (short_local j hs) ((letters u).reverse ++ L) (signs (stream (jump j 2) r))
        (by intro h; contradiction)
    rw [pad_bstate,pad_bstate,List.nil_append] at e
    exact e
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
open D Mode

def head : I → Tape := fun i => match i.val with
  | 0 => [d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,t,d,d,t,t,t,t,d,d,t,t,d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,
           t,t,t,t,t,d,d,d,d,u,f,t,t,u]
  | 1 => [t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,d,d,d,t,t,d,d,d,d,d,d,t,t,d,d,d,d,d,d,t,t,t,t,t,t,t,t,t,t,t,
           t,d,d,t,t,t,d,d,t,d,d,d]
  | 2 => [d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,d,d,d,t,t,t,t,d,d,d,d,t,t,t,t,d,d,t,t,t,t,t,t,t,t,t,t,d,
           d,d,d,t,d,d,d,d,d,d,t,u]
  | 3 => [d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,t,d,d,t,t,d,d,t,t,d,d,d,d,t,t,t,t,t,t,t,t,d,d,t,t,d,
           d,d,d,t,t,t,d,d,d,d,u,f,t,t,u]
  | 4 => [t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,d,t,t,d,d,t,t,t,t,t,t,d,d,d,d,d,d,t,t,d,d,t,
           d,d,t,t,t,d,d,t,d,d,d]
  | _ => [d,d,d,d,t,t,d,d,t,t,t,t,t,t,t,t,t,t,t,t,t,t,d,d,d,d,d,d,t,t,t,t,d,d,t,t,t,t,d,d,d,d,d,d,d,
           d,d,d,d,d,d,d,d,d,t,u]

private def time : I → Nat := fun i => match i.val with
  | 0 => 218
  | 1 => 208
  | 2 => 248
  | 3 => 218
  | 4 => 196
  | _ => 224

def atEnd (i : I) (v : W) : C := ⟨br,(letters v).reverse ++ head i,[]⟩
private def startH (i : I) (b : Bool) : C := ⟨al,head i,[sign (!b)]⟩
private def endH (i : I) (b : Bool) := loaded (head (inc i)) (pending (start i))
  [true,eqb (prev (start i)) b]

private theorem head_local : ∀ (i : I) (b : Bool), exec false (time i) (startH i b) =
    some (endH i b) := by decide +kernel

private theorem head_scan (i : I) (v : W) (h : v ≠ []) :
    Pos (atEnd i v) (loaded (head (inc i)) (pending (start i)) (stream (start i) v)) := by
  cases v with
  | nil => contradiction
  | cons b s =>
    have a := ascan (b::s) (head i)
    have p := exec_sound (head_local i b) [] (signs (join (b::s))) (fun _ => rfl)
    simp only [pad,startH,endH,loaded,List.append_nil] at p
    exact enter rfl (a.trans p)

theorem front {i : I} {n m j v} (h : Medium (start i) n m j v) (r : W) (hr : r ≠ []) :
    ∃ u, Medium (start (inc i)) (n + carry (start i)) m (jump j 15) u ∧
      Pos (atEnd i (v ++ r)) (loaded (head (inc i)) u (stream j r)) := by
  obtain ⟨q,u,hq,hu,go⟩ := strip h
  have F := fill hu (carry j)
  rw [seams,hq,(lengths j).2.2.1] at F
  have hv : v ++ r ≠ [] := by simp [hr]
  have p := head_scan i _ hv
  refine ⟨_,F,?_⟩
  rcases go (head (inc i)) r with e|e
  · rw [e] at p; exact p
  exact p.trans e

/-- hgt counts projected letters (before shortening). The six-phase
    correction makes the deterministic gain exactly 5 in units of 1/3. -/
def ph (i : I) : Nat := (i.val % 3)*5
def hgt (i : I) (n : Nat) := (head i).length + 2*n
theorem head_gain : ∀ i : I,
    3*(head (inc i)).length + 6*carry (start i) + ph (inc i) = 3*(head i).length + ph i + 5 ∧
    (head i).length ≤ 60 ∧ ph i ≤ 10 ∧
      (head i).length ≤ (head (inc i)).length + 2*carry (start i) := by
  decide +kernel
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

inductive RT where
  | hole | tip (b : Nat) | fork (d t : RT)

def lookup : RT → W → Option Nat
  | .hole,_ => none
  | .tip b,[] => some b
  | .tip _,_::_ | .fork ..,[] => none
  | .fork d _,false::w => lookup d w
  | .fork _ t,true::w => lookup t w

def allR (f : W → Nat → Bool) : RT → W → Bool
  | .hole,_ => true
  | .tip b,v => f v b
  | .fork d t,v => allR f d (v ++ [false]) && allR f t (v ++ [true])

private theorem allR_sound {f : W → Nat → Bool} {t : RT} {w v : W} {b : Nat}
    (h : allR f t v = true) (e : lookup t w = some b) : f (v ++ w) b = true := by
  induction t generalizing v w with
  | hole => contradiction
  | tip b => cases w with
    | nil => cases e; rw [List.append_nil]; exact h
    | cons => contradiction
  | fork d t ih it =>
    cases w with
    | nil => contradiction
    | cons a s =>
      obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp h
      cases a with
      | false => simpa using ih hd (w := s) e
      | true => simpa using it ht (w := s) e

/-- At a switch the odd-run charge splits exactly, and aligned inputs
    split into two aligned subwords. The last 23 letters suffice. -/
def switchAt : W → W × Bool × W
  | a::b::s => if a == b then
      let u := switchAt (b::s)
      (a::u.1,u.2)
    else ([],a,s)
  | _ => ([],false,[])

def rightWord (s : W) := (scan (join s) 0).1
def charge (s : W) := wt (rightWord s) + (scan (join s) 0).2

def lastN (n : Nat) (w : W) := w.drop (w.length - n)

def pay (t : RT) (s : W) (b : Nat) : Bool :=
  let c := switchAt s
  let r := (!c.2.1)::c.2.2
  (s == c.1 ++ c.2.1 :: r) &&
    (!ok r || match lookup t (lastN 22 (rightWord s)) with
    | none => false
    | some b' => decide (3*charge r + b ≤ 3*wt r + 1 + b'))

def checkR (t : RT) (s : W) (b : Nat) : Bool :=
  (s.length == 22) && decide (b ≤ 13) && pay t (false::s) b && pay t (true::s) b

def Right (t : RT) (w : W) (b : Nat) : Prop :=
  ∃ p s : W, w = p ++ s ∧ lookup t s = some b

theorem R_prepend {t : RT} {w : W} {b : Nat} (h : Right t w b) (p : W) : Right t (p ++ w) b := by
  obtain ⟨u,s,rfl,e⟩ := h
  exact ⟨p ++ u,s,(List.append_assoc ..).symm,e⟩

private theorem suffix_scan (p : W) (x : Bool) (r : W) :
    rightWord (p ++ x::r) = (scan (segment p x) (scan (join (x::r)) 0).2).1 ++ rightWord (x::r) :=
        by
  unfold rightWord; rw [join_app,scan_app]

private theorem middle (p : W) (x : Bool) (r : W) (h : sealedAt p x = true) :
    charge (p ++ x::r) + wt (x::r) ≤ charge (x::r) + wt (p ++ x::r) := by
  rw [seal_wt h]
  unfold charge
  rw [suffix_scan,join_app,scan_app]
  have a := segment_bound p x (scan (join (x::r)) 0).2 (seal_ok h)
  have c := wt_app (scan (segment p x) (scan (join (x::r)) 0).2).1 (rightWord (x::r))
  dsimp only
  omega

private theorem pay_sound {t : RT} {u : W} {a : Bool} {b : Nat} {s : W}
    (h : pay t (a::s) b = true) (hw : ok (u ++ a::s) = true) :
    ∃ b', Right t (rightWord (u ++ a::s)) b' ∧
      3*charge (u ++ a::s) + b ≤ 3*wt (u ++ a::s) + 1 + b' := by
  unfold pay at h
  obtain ⟨hs,m⟩ := Bool.and_eq_true_iff.mp h
  have e := eq_of_beq hs
  generalize switchAt (a::s) = q at m e
  rcases q with ⟨v,x,r⟩
  dsimp only at e m
  have H : ok ((u ++ v) ++ x::(!x)::r) = true := by
    rw [List.append_assoc,←e]; exact hw
  have hc := cut_switch _ _ _ H
  have hr : ok ((!x)::r) = true := ok_after _ _ (seal_ok hc) (by simpa using H)
  simp only [hr,Bool.not_true,Bool.false_or] at m
  cases he : lookup t (lastN 22 (rightWord (a::s))) with
  | none => rw [he] at m; contradiction
  | some b' =>
    rw [he] at m
    have hm : 3*charge ((!x)::r) + b ≤ 3*wt ((!x)::r) + 1 + b' := of_decide_eq_true m
    refine ⟨b',?_,?_⟩
    · rw [suffix_scan]
      apply R_prepend
      exact ⟨(rightWord (a::s)).take ((rightWord (a::s)).length - 22),_,
        (List.take_append_drop ..).symm,he⟩
    · have f := middle _ _ r hc
      have g : u ++ a::s = ((u ++ v) ++ [x]) ++ (!x)::r := by
        rw [e]; simp
      rw [g]; omega

theorem R_info {t : RT} (cert : allR (checkR t) t [] = true) {w : W} {b : Nat}
    (h : Right t w b) : w.length ≥ 22 ∧ b ≤ 13 := by
  obtain ⟨p,s,rfl,e⟩ := h
  have r : checkR t s b = true := allR_sound cert e
  simp only [checkR,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at r
  rw [List.length_append]; omega

theorem R_drop {t : RT} (cert : allR (checkR t) t [] = true) {p s : W} {b : Nat}
    (h : Right t (p ++ s) b) (l : 22 ≤ s.length) : Right t s b := by
  obtain ⟨u,v,e,hv⟩ := h
  have r : checkR t v b = true := allR_sound cert hv
  simp only [checkR,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at r
  have le := congrArg List.length e
  rw [List.length_append,List.length_append] at le
  have q := congrArg (List.drop p.length) e
  simp only [List.drop_left,
    List.drop_append_of_le_length (show p.length ≤ u.length by omega)] at q
  exact ⟨_,_,q,hv⟩

private theorem right_flux {t : RT} (cert : allR (checkR t) t [] = true) {w : W} {b : Nat}
    (h : Right t w b) (hw : ok w = true) (hl : 23 ≤ w.length) :
    ∃ b', Right t (rightWord w) b' ∧ 3*charge w + b ≤ 3*wt w + 1 + b' := by
  obtain ⟨p,s,rfl,e⟩ := h
  have r : checkR t s b = true := allR_sound cert e
  simp only [checkR,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at r
  rw [← List.reverse_reverse p] at hw hl ⊢
  generalize p.reverse = l at hw hl ⊢
  cases l with
  | nil => simp at hl; omega
  | cons a u =>
    rw [List.reverse_cons] at hw ⊢
    rw [List.append_assoc,List.singleton_append] at hw ⊢
    cases a with
    | false => exact pay_sound r.1.2 hw
    | true => exact pay_sound r.2 hw
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

/-- A finite decision tree on tiles 22 (left) and 3 (right). Input
    need not be well formed to evaluate the tree or compare two trees.
    Missing letters select the 22 branch, i.e. right padding with 2s. -/
inductive Tree where
  | leaf (v : Nat)
  | fork (l r : Tree)

def low : Tree → Nat
  | .leaf v => v
  | .fork l r => min (low l) (low r)

def high : Tree → Nat
  | .leaf v => v
  | .fork l r => max (high l) (high r)

def evalT : Tree → W → Nat
  | .leaf v,_ => v
  | .fork _ r,true::s => evalT r s
  | .fork l _,[] => evalT l []
  | .fork l _,false::s => evalT l s.tail

def sub : Tree → W → Tree
  | t,[] => t
  | .leaf v,_::_ => .leaf v
  | .fork _ r,true::s => sub r s
  | .fork l _,false::s => sub l s.tail

private theorem ext3 (t : Tree) (w : W) : evalT t (true::w) = evalT (sub t [true]) w := by
  cases t <;> simp [evalT,sub]

private theorem ext2 (t : Tree) (w : W) :
    evalT t (false::false::w) = evalT (sub t [false,false]) w := by
  cases t <;> simp [evalT,sub]

private theorem ext4 (t : Tree) (w : W) : evalT t (false::false::false::false::w) =
    evalT (sub t [false,false,false,false]) w := by
  cases t with
  | leaf => rfl
  | fork l r => exact ext2 l w

private theorem ext33 (t : Tree) (w : W) :
    evalT t (true::true::w) = evalT (sub t [true,true]) w := by
  cases t with
  | leaf => rfl
  | fork l r => exact ext3 r w

private theorem ext_mark (t : Tree) (w : W) :
    evalT t (true::false::false::w) = evalT (sub t mark) w := by
  cases t with
  | leaf => rfl
  | fork l r => exact ext2 r w

private theorem lo_all (t : Tree) (w : W) : low t ≤ evalT t w := by
  induction t generalizing w with
  | leaf => exact Nat.le_refl _
  | fork l r il ir =>
    cases w with
    | nil => exact Nat.le_trans (Nat.min_le_left _ _) (il [])
    | cons x s => cases x with
      | true => exact Nat.le_trans (Nat.min_le_right _ _) (ir s)
      | false => exact Nat.le_trans (Nat.min_le_left _ _) (il s.tail)

private theorem hi_all (t : Tree) (w : W) : evalT t w ≤ high t := by
  induction t generalizing w with
  | leaf => exact Nat.le_refl _
  | fork l r il ir =>
    cases w with
    | nil => exact Nat.le_trans (il []) (Nat.le_max_left _ _)
    | cons x s => cases x with
      | true => exact Nat.le_trans (ir s) (Nat.le_max_right _ _)
      | false => exact Nat.le_trans (il s.tail) (Nat.le_max_left _ _)

private theorem tree_bounds (t : Tree) (p w : W) :
    low (sub t p) ≤ evalT t (p ++ w) ∧ evalT t (p ++ w) ≤ high (sub t p) := by
  induction t generalizing p w with
  | leaf v => cases p <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | fork l r il ir =>
    cases p with
    | nil => exact ⟨lo_all _ w,hi_all _ w⟩
    | cons x s => cases x with
      | true => exact ir s w
      | false => cases s with
        | nil => simp only [sub,List.tail_nil]; exact ⟨lo_all l w.tail,hi_all l w.tail⟩
        | cons a p => exact il p w

/-- Compare two potential functions on the entire infinite cylinder. -/
def cmpT (a b : Nat) : Tree → Tree → Bool
  | .fork l r,.fork q s => cmpT a b l q && cmpT a b r s
  | t,u => decide (high t + a ≤ low u + b)

private theorem cmp_ok {t u : Tree} {a b : Nat} (h : cmpT a b t u = true) (w : W) :
    evalT t w + a ≤ evalT u w + b := by
  induction t generalizing u w with
  | leaf v =>
    have e : v + a ≤ low u + b := of_decide_eq_true h
    exact Nat.le_trans e (Nat.add_le_add_right (lo_all u w) b)
  | fork l r il ir =>
    cases u with
    | leaf v =>
      have e : high (.fork l r) + a ≤ v + b := of_decide_eq_true h
      exact Nat.le_trans (Nat.add_le_add_right (hi_all (.fork l r) w) a) e
    | fork q s =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      cases w with
      | nil => exact il h1 []
      | cons x w => cases x with
        | true => exact ir h2 w
        | false => exact il h1 w.tail

abbrev Book := J → Nat → Tree
def page (A : Book) (j : J) (k : Nat) := A j (min k 12)
def bias (A : Book) (j : J) (k : Nat) (v : W) := evalT (page A j k) (v.drop k)

def cuts (A : Book) (j : J) (k : Nat) : Bool :=
  decide (high (page A j k) ≤ 72) &&
  (if bit j then
     cmpT 0 12 (page A (jump j 1) (k+2)) (sub (page A j k) [false,false,false,false])
   else cmpT 6 0 (page A (jump j 1) (k+1)) (sub (page A j (k+1)) [false,false])) &&
  (!slot j || cmpT 0 6 (page A (jump j 2) (k+1)) (sub (page A j k) [false,false,false,false]))

def borders (A : Book) (j : J) : Bool :=
  cmpT 0 6 (sub (page A j 0) (pair j)) (page A (jump j 1) 0) &&
  (!slot j || cmpT 0 12 (sub (page A j 0) mark) (page A (jump j 2) 0)) &&
  (!bit j || cmpT 6 0 (page A (jump j 1) 1) (sub (page A j 0) mark)) &&
  decide (∀ k : Fin 13, cuts A j k.val = true)

def Borders (A : Book) := ∀ j, borders A j = true

private theorem all_cuts {A : Book} (cert : Borders A) (j : J) (k : Nat) : cuts A j k = true := by
  have a : ∀ p : Fin 13, cuts A j p.val = true := of_decide_eq_true (Bool.and_eq_true_iff.mp (cert
      j)).2
  by_cases h : k < 13
  · exact a ⟨k,h⟩
  have c : cuts A j 12 = true := a ⟨12,by decide⟩
  unfold cuts page at c ⊢
  rw [show min k 12 = 12 by omega,show min (k+2) 12 = 12 by omega,show min (k+1) 12 = 12 by omega]
  exact c

theorem bias_le {A : Book} (cert : Borders A) (j : J) (k : Nat) (v : W) : bias A j k v ≤ 72 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_cuts cert j k)).1).1
  exact Nat.le_trans (hi_all _ _) (of_decide_eq_true h)

theorem grow_pair {A : Book} (cert : Borders A) (j : J) (v : W) :
    bias A j 0 (pair j ++ v) ≤ bias A (jump j 1) 0 v + 6 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cert
      j)).1).1).1
  have e := cmp_ok h v
  unfold bias pair
  unfold pair at e
  simp only [List.drop_zero]
  cases hb : bit j <;> rw [hb] at e
  · exact Nat.le_trans (Nat.le_of_eq (ext2 _ v)) e
  · exact Nat.le_trans (Nat.le_of_eq (ext33 _ v)) e

theorem grow_mark {A : Book} (cert : Borders A) (j : J) (hs : slot j = true) (v : W) :
    bias A j 0 (mark ++ v) ≤ bias A (jump j 2) 0 v + 12 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cert
      j)).1).1).2
  simp only [hs,Bool.not_true,Bool.false_or] at h
  exact Nat.le_trans (Nat.le_of_eq (ext_mark _ v)) (cmp_ok h v)

private theorem dropFalse (n m : Nat) (v : W) : (List.replicate (n+m) false ++ v).drop n =
    List.replicate m false ++ v := by
  rw [←List.replicate_append_replicate,List.append_assoc,List.drop_left' (by simp)]

theorem back2 {A : Book} (cert : Borders A) (j : J) (hb : bit j = false) (k : Nat) (v : W)
    (ha : aligned (k+1) v) :
    bias A (jump j 1) (k+1) v + 6 ≤ bias A j (k+1) (false::false::v) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_cuts cert j k)).1).2
  simp only [hb,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨w,rfl,_⟩ := ha
  unfold bias
  rw [List.drop_left' (by simp),←List.cons_append,←List.cons_append,←List.replicate_succ,
                            ←List.replicate_succ,
    dropFalse (k+1) 2]
  exact Nat.le_trans (cmp_ok h w) (Nat.le_of_eq (ext2 _ w).symm)

theorem back1 {A : Book} (cert : Borders A) (j : J) (hb : bit j = true) (v : W)
    (ha : aligned 1 v) : bias A (jump j 1) 1 v + 6 ≤ bias A j 0 (true::false::v) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cert j)).1).2
  simp only [hb,Bool.not_true,Bool.false_or] at h
  obtain ⟨w,rfl,_⟩ := ha
  exact Nat.le_trans (cmp_ok h w) (Nat.le_of_eq (ext_mark _ w).symm)

theorem back33 {A : Book} (cert : Borders A) (j : J) (hb : bit j = true) (k : Nat) (v : W)
    (ha : aligned (k+2) v) : bias A (jump j 1) (k+2) v ≤ bias A j k (false::false::v) + 12 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_cuts cert j k)).1).2
  simp only [hb,↓reduceIte] at h
  obtain ⟨w,rfl,_⟩ := ha
  unfold bias
  rw [List.drop_left' (by simp),←List.cons_append,←List.cons_append,←List.replicate_succ,
                            ←List.replicate_succ,
    dropFalse k 4]
  exact Nat.le_trans (cmp_ok h w) (Nat.add_le_add_right (Nat.le_of_eq (ext4 _ w).symm) 12)

theorem back_mark {A : Book} (cert : Borders A) (j : J) (hs : slot j = true) (k : Nat) (v : W)
    (ha : aligned (k+1) v) :
    bias A (jump j 2) (k+1) v ≤ bias A j k (false::false::false::v) + 6 := by
  have h := (Bool.and_eq_true_iff.mp (all_cuts cert j k)).2
  simp only [hs,Bool.not_true,Bool.false_or] at h
  obtain ⟨w,rfl,_⟩ := ha
  unfold bias
  rw [List.drop_left' (by simp),←List.cons_append,←List.cons_append,←List.cons_append,
    ←List.replicate_succ,←List.replicate_succ,←List.replicate_succ,dropFalse k 4]
  exact Nat.le_trans (cmp_ok h w) (Nat.add_le_add_right (Nat.le_of_eq (ext4 _ w).symm) 6)
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

/-- Full saturation has a *proof*, not a guessed cutoff. -/
private def minus : W → Nat
  | [] => 0
  | true::s => minus s
  | false::s => minus s + 1

private theorem saturated (s : W) (m : Nat) : scan s (s.length + m) =
    (List.replicate s.length false,m+2*minus s) := by
  induction s generalizing m with
  | nil => simp [scan,minus]
  | cons a s ih =>
    rw [List.length_cons,show s.length+1+m=s.length+(m+1) by omega,scan,ih]
    cases a with
    | false =>
      change (false::List.replicate s.length false,m+1+2*minus s+1) = _
      rw [minus,List.replicate_succ]; congr 1; omega
    | true =>
      rw [show m+1+2*minus s=m+2*minus s+1 by omega,minus]; rfl

def target (A : Book) (j : J) (k : Nat) (x : W) :=
  if 12 ≤ k then low (page A j 12) else low (sub (page A j k) (x.drop k))

private theorem floor_pay (A : Book) (j : J) (k : Nat) (x y : W) :
    target A j k x ≤ bias A j k (x ++ y) := by
  unfold target bias
  split
  next h =>
    unfold page
    rw [Nat.min_eq_right h]; exact lo_all _ _
  next =>
    by_cases h : k ≤ x.length
    · rw [List.drop_append_of_le_length h]; exact (tree_bounds _ _ _).1
    rw [List.drop_eq_nil_of_le (by omega),sub]; exact lo_all _ _

def testD (A : Book) (j : J) (a b : Nat) (s : W) (d : Nat) : Bool :=
  let p := scan s d
  decide (a + 9*(wt p.1 + p.2) ≤ 2 + target A j p.2 p.1 + 9*(b+d))

def through (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | k+1 => f (k+1) && through f k

private theorem through_ok {f : Nat → Bool} {k : Nat} (h : through f k = true) {n : Nat}
    (e : n ≤ k) : f n = true := by
  induction k with
  | zero => rw [show n=0 by omega]; exact h
  | succ k ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases c : n = k+1
    · rw [c]; exact a
    exact ih b (by omega)

private theorem all_debts {A : Book} {j : J} {a b : Nat} {s : W}
    (h : through (testD A j a b s) (s.length + 12) = true) (d : Nat) (y : W) :
    a + 9*(wt (scan s d).1 + (scan s d).2) ≤
      2 + bias A j (scan s d).2 ((scan s d).1 ++ y) + 9*(b+d) := by
  suffices a + 9*(wt (scan s d).1 + (scan s d).2) ≤
      2 + target A j (scan s d).2 (scan s d).1 + 9*(b+d) by
    have := floor_pay A j (scan s d).2 (scan s d).1 y; omega
  by_cases e : d ≤ s.length + 12
  · exact of_decide_eq_true (through_ok h e)
  have k := through_ok h (Nat.le_refl _)
  unfold testD at k
  rw [saturated] at k
  simp only [target,show 12 ≤ 12+2*minus s by omega,↓reduceIte,decide_eq_true_eq] at k
  have fd : d = s.length + (d-s.length) := by omega
  rw [fd,saturated]
  simp only [target,show 12 ≤ d-s.length+2*minus s by omega,↓reduceIte]
  omega

def initS (j : J) (p : W) (x : Bool) := true::segment (prev j::p) x

private theorem init_split (j : J) (p : W) (x : Bool) (r : W) :
    stream j (p ++ x::r) = initS j p x ++ join (x::r) := by
  unfold stream initS
  rw [← List.cons_append,join_app,List.cons_append]

/-- The score condition only prices the interaction at the left cut.
    The right witness is separate, using at least 23 following letters. -/
def StepPrice (A : Book) (j : J) (w : W) : Prop :=
  ∀ (t : RT) (b : Nat), allR (checkR t) t [] = true → Right t w b →
    ∃ b', Right t (scan (stream j w) 0).1 b' ∧
      bias A j 0 w + 9*(wt (scan (stream j w) 0).1 + (scan (stream j w) 0).2) + 3*b ≤
      5 + bias A (jump j 15) (scan (stream j w) 0).2 (scan (stream j w) 0).1 + 9*wt w + 3*b'

theorem plain {t : RT} {w : W} {b : Nat} (j : J) (cert : allR (checkR t) t [] = true)
    (h : Right t w b) (hw : ok w = true) (l : 23 ≤ w.length) :
    ∃ b', Right t (scan (stream j w) 0).1 b' ∧
      3*(wt (scan (stream j w) 0).1 + (scan (stream j w) 0).2) + b ≤ 3*wt w + 1 + b' := by
  obtain ⟨b',hy,hq⟩ := right_flux cert h hw l
  cases w with
  | nil => contradiction
  | cons x w =>
    refine ⟨b',?_,?_⟩
    · rw [show stream j (x::w) = [true,eqb (prev j) x] ++ join (x::w) from rfl,scan_app]
      exact R_prepend hy _
    · have r := pair_bound (eqb (prev j) x) (join (x::w)) 0
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 r) b) hq

private theorem cheap {A : Book} {j : J} {w : W} (hw : ok w = true) (l : 23 ≤ w.length)
    (h : bias A j 0 w ≤ 2) : StepPrice A j w := by
  intro t b cert hb
  obtain ⟨b',hy,hq⟩ := plain j cert hb hw l
  exact ⟨_,hy,by omega⟩

private theorem price_split {A : Book} {j : J} {p r : W} {x : Bool} {a : Nat}
    (h : through (testD A (jump j 15) a (wt p) (initS j p x)) ((initS j p x).length+12) = true)
    (ha : bias A j 0 (p ++ x::r) ≤ a) (hs : sealedAt p x = true)
    (hw : ok (p ++ x::r) = true) (l : 23 ≤ (x::r).length) : StepPrice A j (p ++ x::r) := by
  intro t b cert hb
  have hr := ok_after _ _ (seal_ok hs) hw
  obtain ⟨b',hy,hq⟩ := right_flux cert (R_drop cert hb (by omega)) hr l
  rw [init_split,scan_app,seal_wt hs]
  refine ⟨b',R_prepend hy _,?_⟩
  have g := all_debts h (scan (join (x::r)) 0).2 (rightWord (x::r))
  have f := wt_app (scan (initS j p x) (scan (join (x::r)) 0).2).1 (rightWord (x::r))
  unfold charge rightWord at hq
  unfold rightWord at g f
  dsimp only
  omega

inductive Plan where
  | free
  | check (n : Nat)
  | absorb
  | split (l r : Plan)

def peak (A : Book) (j : J) (p : W) := high (sub (page A j 0) p)

def localCheck (A : Book) (j : J) (p : W) (n : Nat) :=
  let x := (p.drop n).headD false
  let s := initS j (p.take n) x
  decide (n < p.length) && sealedAt (p.take n) x &&
    through (testD A (jump j 15) (peak A j p) (wt (p.take n)) s) (s.length + 12)

def grow (j : J) (w : W) : Bool := w.take 2 == pair j || (slot j && w.take 3 == mark)

def probe (A : Book) (j : J) : Plan → W → Bool
  | .free,p => decide (peak A j p ≤ 2)
  | .check n,p => localCheck A j p n
  | .absorb,p => grow j p
  | .split l r,p => decide (p.length < 12) && probe A j l (p ++ [false,false]) && probe A j r (p ++
                      [true])

private theorem peak_bound (A : Book) (j : J) (p r : W) : bias A j 0 (p ++ r) ≤ peak A j p :=
  (tree_bounds _ _ _).2

private theorem grow_app {j : J} {p : W} (h : grow j p = true) (r : W) :
    grow j (p ++ r) = true := by
  simp only [grow,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h ⊢
  rcases h with h|⟨hs,h⟩
  · have hh := congrArg List.length h
    simp only [List.length_take,pair,List.length_cons,List.length_nil] at hh
    exact .inl (by rw [List.take_append_of_le_length (by omega),h])
  · have hh := congrArg List.length h
    simp only [List.length_take,mark,List.length_cons,List.length_nil] at hh
    exact .inr ⟨hs,by rw [List.take_append_of_le_length (by omega),h]⟩

private theorem probe_ok {A : Book} {j : J} {p r : W} {pl : Plan}
    (h : probe A j pl p = true) (hw : ok r = true) (hf : ok (p ++ r) = true)
    (hl : 36 ≤ (p ++ r).length) (hp : p.length ≤ 13)
    (hg : grow j (p ++ r) = false) : StepPrice A j (p ++ r) := by
  induction pl generalizing p r with
  | free => exact cheap hf (by omega) (Nat.le_trans (peak_bound A j p r) (of_decide_eq_true h))
  | absorb => have f := grow_app h r; rw [hg] at f; contradiction
  | check n =>
    change localCheck A j p n = true at h
    unfold localCheck at h
    obtain ⟨m,k⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,g⟩ := Bool.and_eq_true_iff.mp m
    have hn : n < p.length := of_decide_eq_true e
    have a := peak_bound A j p r
    generalize hd : p.drop n = d at g k
    have d0 := congrArg List.length hd
    rw [List.length_drop] at d0
    cases d with
    | nil => simp at d0; omega
    | cons x s =>
      have hq : p ++ r = p.take n ++ x::(s ++ r) := by
        rw [← List.cons_append,←hd,←List.append_assoc,List.take_append_drop]
      rw [hq] at hf a ⊢
      have len := congrArg List.length hq
      rw [List.length_append (bs := x::(s++r)),List.length_take] at len
      exact price_split k a g hf (by omega)
  | split l t il it =>
    obtain ⟨z,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,a⟩ := Bool.and_eq_true_iff.mp z
    have d : p.length < 12 := of_decide_eq_true e
    cases r with
    | nil => simp at hl; omega
    | cons x r =>
      cases x with
      | true =>
        have g : (p ++ [true]) ++ r = p ++ true::r := by simp
        rw [←g] at hl hf hg ⊢
        exact it b hw hf hl (by simp; omega) hg
      | false =>
        cases r with
        | nil => contradiction
        | cons y r =>
          cases y with
          | true => contradiction
          | false =>
            have g : (p ++ [false,false]) ++ r = p ++ false::false::r := by simp
            rw [←g] at hl hf hg ⊢
            exact il a hw hf hl (by simp; omega) hg

def Prices (A : Book) := ∀ (j : J) (w : W), ok w = true → 36 ≤ w.length →
  grow j w = false → StepPrice A j w

theorem prices_ok {A : Book} (h : ∀ j, ∃ pl, probe A j pl [] = true) : Prices A := by
  intro j w hw hl hg
  obtain ⟨pl,hp⟩ := h j
  exact probe_ok hp hw hw hl (by decide) hg
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
