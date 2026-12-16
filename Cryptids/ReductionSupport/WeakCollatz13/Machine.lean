/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ReductionSupport.WeakCollatz13.Tape

/-!
# Literal arithmetic loops for the 13-state Collatz machine

The unary-hole design is inspired by calr3's `tinycryptids` Collatz work. This
proof uses the native machine, tape and execution definitions of `Cryptids`.
The new encoding stores the original Collatz value minus two; its physical
block is one cell shorter than the encoded round bound.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13

open scoped ConjectureMachines.WeakCollatz13

/- Descriptive names for the thirteen public states A through M. -/
namespace Role
abbrev back : Fin 13 := 0
abbrev disp : Fin 13 := 1
abbrev toH : Fin 13 := 2
abbrev stepH : Fin 13 := 3
abbrev hop2 : Fin 13 := 4
abbrev backO : Fin 13 := 5
abbrev markO : Fin 13 := 6
abbrev toHO : Fin 13 := 7
abbrev hop1 : Fin 13 := 8
abbrev home : Fin 13 := 9
abbrev fill : Fin 13 := 10
abbrev probe : Fin 13 := 11
abbrev cut : Fin 13 := 12
end Role

open Role

/-- The native blank-tape initial configuration. -/
abbrev startBlank : Cfg 13 2 := init

theorem startBlank_eq : startBlank = cfgR back blank blank := rfl

macro "wc13R" : tactic => `(tactic| (
  conv => arg 1; try simp only [ones_zero, ones_succ, cfgL_cons, cfgL_blank]
  refine Rch.tr (sR (by rfl)) ?_))

macro "wc13L" : tactic => `(tactic| (
  conv => arg 1; try simp only [ones_zero, ones_succ, cfgL_cons, cfgL_blank]
  refine Rch.tr (sL (by rfl)) ?_))

macro "wc13Rn" n:term : tactic =>
  `(tactic| refine Rch.tr (scanR (by rfl) $n _ _) ?_)

macro "wc13Ln" n:term : tactic =>
  `(tactic| refine Rch.tr (scanL (by rfl) $n _ _) ?_)

macro "wc13Done" : tactic => `(tactic| first
  | exact Rch.refl _
  | (simp only [ones_zero, ones_succ, cfgL_cons, cfgL_blank, cons_blank,
      ListBlank.tail_cons, tl_blank]; exact Rch.refl _))

/-- Hole at cell `a`, followed by `r` ones, with the head at the left endpoint. -/
def CF (a r : Nat) : Cfg 13 2 := cfgR disp blank (ones a (0 ::: ones r blank))

/-- Auxiliary physical-width notation. -/
def CS (M v : Nat) : Cfg 13 2 := CF (v - 1) (M - v)

/-- Encoded value `v` at encoded bound `M`; physical width is `M - 1`. -/
def ES (M v : Nat) : Cfg 13 2 := CS (M - 1) v

/-- A recurrent round begins after its first shifted halving. -/
def RS (M : Nat) : Cfg 13 2 := ES M (M / 2 - 1)

theorem go_home (n : Nat) (R : Strm) :
    Rch (cfgL home (ones n blank) R) (cfgR disp blank (ones n R)) := by
  wc13Ln n
  wc13R
  rw [cons_blank]
  wc13Done

/-- Halving marker at cell `m`, then `d` unprocessed ones, a hole and `r` ones. -/
def HL (m d r : Nat) : Cfg 13 2 :=
  cfgR toH (0 ::: ones m blank) (ones d (0 ::: ones r blank))

theorem hl_step (m d r : Nat) :
    Rch (HL m (d + 2) r) (HL (m + 1) d (r + 1)) := by
  unfold HL
  wc13Rn (d + 2)
  wc13L
  wc13L
  wc13Ln (d + 1)
  wc13R
  wc13R
  wc13Done

theorem hl_loop : ∀ j m d r,
    Rch (HL m (d + 2 * j) r) (HL (m + j) d (r + j)) := by
  intro j
  induction j with
  | zero => intro m d r; exact Rch.refl _
  | succ j ih =>
    intro m d r
    rw [show d + 2 * (j + 1) = d + 2 * j + 2 by omega]
    refine Rch.tr (hl_step m _ r) ?_
    have h := ih (m + 1) d (r + 1)
    rw [show m + 1 + j = m + (j + 1) by omega,
      show r + 1 + j = r + (j + 1) by omega] at h
    exact h

theorem disp_mark (a r : Nat) : Rch1 (CF (a + 1) r) (HL 0 a r) := by
  have h := stepR1 (q := disp) (L := blank)
    (R := ones (a + 1) (0 ::: ones r blank))
    (w := 0) (q' := toH) (by simp only [ones_succ, ListBlank.head_cons]; rfl)
  simpa only [CF, HL, ones_succ, ListBlank.tail_cons, ones_zero] using h

/-- State M cuts the result hole one cell left on a nontrivial even value. -/
theorem hl_even (m r : Nat) (hm : 1 ≤ m) :
    Rch (HL m 0 r) (CF (m - 1) (r + 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold HL
  wc13L
  wc13L
  wc13L
  simpa only [CF, Nat.add_sub_cancel, ones_succ] using go_home n (0 ::: ones (r + 2) blank)

theorem step_even (M v : Nat) (hv : v % 2 = 0) (h4 : 4 ≤ v) (hM : v ≤ M) :
    Rch1 (CS M v) (CS M (v / 2 - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 2 := ⟨v / 2 - 1, by omega⟩
  unfold CS
  rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega]
  refine Rch1.trans_reach (disp_mark _ _) ?_
  have h := hl_loop k 0 0 (M - (2 * k + 2))
  rw [Nat.zero_add, Nat.zero_add] at h
  refine Rch.tr h ?_
  refine Rch.tr (hl_even k _ (by omega)) ?_
  rw [show (2 * k + 2) / 2 - 1 - 1 = k - 1 by omega,
    show M - ((2 * k + 2) / 2 - 1) = M - (2 * k + 2) + k + 2 by omega]
  exact Rch.refl _

/-- The odd loop has `c` cells through the marker head, then `e` ones, a hole,
and `s` remaining cells. -/
def OL (c e s : Nat) : Cfg 13 2 :=
  cfgL markO (ones c blank) (ones e (0 ::: ones s blank))

theorem hl_odd (m r : Nat) (hr : 1 ≤ r) :
    Rch (HL m 1 r) (OL (m + 1) 2 (r - 1)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  unfold HL OL
  wc13R
  wc13L
  wc13L
  wc13R
  wc13R
  wc13R
  wc13L
  wc13L
  wc13L
  wc13Done

theorem ol_step (c e s : Nat) :
    Rch (OL (c + 1) e (s + 2)) (OL c (e + 3) s) := by
  unfold OL
  wc13R
  wc13Rn e
  wc13R
  wc13R
  wc13L
  wc13Ln (e + 2)
  wc13L
  wc13Done

theorem ol_loop : ∀ i c e s,
    Rch (OL (c + i) e (s + 2 * i)) (OL c (e + 3 * i) s) := by
  intro i
  induction i with
  | zero => intro c e s; exact Rch.refl _
  | succ i ih =>
    intro c e s
    rw [show c + (i + 1) = c + 1 + i by omega,
      show s + 2 * (i + 1) = s + 2 + 2 * i by omega]
    refine Rch.tr (ih (c + 1) e (s + 2)) ?_
    rw [show e + 3 * (i + 1) = e + 3 * i + 3 by omega]
    exact ol_step c _ s

end ConjectureMachines.WeakCollatz13
