/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
import BusyBeaver.Calculi.ProofKit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Busy Beaver Holdout `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`

`IsNotHalt` proof for `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`.

A *visit* `Visit X Y` of a left half-tape `X` starts in state `E` on the first cell of `X` and
ends in state `B` one cell to the right, with `X` replaced by `Y` and the right half untouched.
Seven local rules (`r1` .. `r7`) express visits to longer half-tapes through visits to
shorter ones. With the four-cell letters `D = 1100`, `o = 0110`, `i = 0010`, a visit acts on a
word over `{o, i}` as a binary increment, and `V (D x) = D (V (V x))`.

At the top level one round maps the half-tape `X` to `0 (V X)` (`round_top`). With
`P = 00110` and a fixed 90-cell front `Fc`, four rounds map `P^m Fc B0` to `P^(m+1) Fc B1`,
where `X = V^2047 B0`, `V (110 X) = D L` and `B1 = V^253952 L` (`epoch`). The rounds in front of
the counter are computed by a batched evaluator of the visit rules (`ev`, `ev_sound`); the same
evaluator reaches `P^11 Fc W12` from the blank tape (`base_reach`).

A half-tape is represented by a word over `{D, o, i}` in which each `D` also records one pending
visit to the rest (`Rep`). `visit_main` shows that if `T` represents `X` and the integer
rewriting `paint` / `lastA` started at `a` stays `≥ 7` on `T` (`safeb`), then
`V (110 X) = D L` exists and `V^(a-3) L` is represented by the rewritten word followed by the
binary digits of the final integer. Joining the last 253952 visits of one epoch with the first
2047 visits of the next gives the word map `advance` with `a = 256002`.

The first five words `T12` .. `T16` are safe by computation. From `T17` on the words satisfy
`Inv`: a fixed prefix of 80 letters, a fixed suffix of 32 letters, and a linear balance
condition, which is closed under `advance` and implies safety (`closure`).
-/

open Mathlib Relation Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA

@[expose] public section

/-- `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA"

/-- `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

end

/-! ## The machine -/

/-- Transition function for `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`. -/
def tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)

theorem target_eq_tm : target = tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-- Left half-tapes. -/
abbrev Half := ListBlank (Fin 2)

def cD : List (Fin 2) := [1, 1, 0, 0]
def cO : List (Fin 2) := [0, 1, 1, 0]
def cI : List (Fin 2) := [0, 0, 1, 0]
def cP : List (Fin 2) := [0, 0, 1, 1, 0]

theorem app_assoc' (l₁ l₂ : List (Fin 2)) (X : Half) : (l₁ ++ l₂) +> X = l₁ +> (l₂ +> X) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    change ListBlank.cons a ((l ++ l₂) +> X) = ListBlank.cons a (l +> (l₂ +> X))
    rw [ih]

theorem zeros_default (n : ℕ) : (List.replicate n (0 : Fin 2)) +> (default : Half) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ListBlank.cons (0 : Fin 2) ((List.replicate n (0 : Fin 2)) +> (default : Half)) = default
    rw [ih, zero_cons_default]

theorem app_zeros (l : List (Fin 2)) (n : ℕ) :
    (l ++ List.replicate n (0 : Fin 2)) +> (default : Half) = l +> default := by
  rw [app_assoc', zeros_default]

/-- A visit of the left half-tape `X`: from the head on its first cell in state `E` to the head
one cell to the right in state `B`, leaving `Y`. -/
def Visit (X Y : Half) : Prop :=
  ∀ r : Half, (X <{{(4 : Fin 6)}} r) [tm]⊢* (Y {{(1 : Fin 6)}}> r)

theorem r1 (X : Half) : Visit ([0, 1] +> X) ([0, 0] +> X) := by
  intro r
  execute

theorem r2 (X : Half) : Visit ([0, 0, 0] +> X) ([0, 1, 1] +> X) := by
  intro r
  execute

theorem r3 {X Y : Half} (H : Visit X Y) : Visit ([0, 0, 1, 0] +> X) ([0, 1, 1, 0] +> Y) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{(4 : Fin 6)}} ([1, 1, 0, 1] +> r)) ?_ ?_
  · execute
  refine ReachesStar.trans (H _) ?_
  execute

theorem r4 {X Y Z : Half} (H1 : Visit X Y) (H2 : Visit Y Z) :
    Visit ([1, 1, 0, 0] +> X) ([1, 1, 0, 0] +> Z) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{(4 : Fin 6)}} ([1, 1, 0, 0] +> r)) ?_ ?_
  · execute
  refine ReachesStar.trans (H1 _) ?_
  refine ReachesStar.trans (c₂ := Y <{{(4 : Fin 6)}} ([1, 1, 1, 0] +> r)) ?_ ?_
  · execute
  refine ReachesStar.trans (H2 _) ?_
  execute

theorem r5 {X Y : Half} (H : Visit X Y) : Visit ([0, 0, 1, 1, 0] +> X) ([0, 1, 1, 0, 0] +> Y) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{(4 : Fin 6)}} ([1, 1, 1, 0, 1] +> r)) ?_ ?_
  · execute
  refine ReachesStar.trans (H _) ?_
  execute

theorem r6 {X Y : Half} (H : Visit X Y) :
    Visit ([0, 0, 1, 1, 1, 0, 0] +> X) ([0, 1, 1, 0, 1, 1, 0] +> Y) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{(4 : Fin 6)}} ([1, 1, 0, 1, 1, 0, 1] +> r)) ?_ ?_
  · execute
  refine ReachesStar.trans (H _) ?_
  execute

theorem r7 {X Y Z : Half} (H1 : Visit X Y) (H2 : Visit ([1, 1, 0] +> Y) Z) :
    Visit ([1, 1, 0, 1, 1, 0, 0] +> X) ([1, 1, 0, 0] +> Z) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{(4 : Fin 6)}} ([1, 1, 0, 1, 1, 0, 0] +> r)) ?_ ?_
  · execute
  refine ReachesStar.trans (H1 _) ?_
  refine ReachesStar.trans (c₂ := ([1, 1, 0] +> Y) <{{(4 : Fin 6)}} ([1, 1, 1, 0] +> r)) ?_ ?_
  · execute
  refine ReachesStar.trans (H2 _) ?_
  execute

theorem hround (Y Z : Half) :
    (Y {{(1 : Fin 6)}}> ([1, 1, 1, 0, 0] +> Z)) [tm]⊢⁺
      (((0 : Fin 2) >> Y) <{{(4 : Fin 6)}} ([1, 1, 1, 0] +> Z)) := by
  execute

/-- The top-level slice: entry state on the half-tape `X`, with `111` to the right. -/
def top (X : Half) : Cfg (Fin 2) (Fin 6) := X <{{(4 : Fin 6)}} ([1, 1, 1] +> default)

theorem hstart : (init [] : Cfg (Fin 2) (Fin 6)) [tm]⊢* top ([0, 0, 1, 1, 1] +> default) := by
  rw [init_nil]
  unfold top
  execute

/-! ## Iterated visits -/

inductive VisitN : ℕ → Half → Half → Prop
  | zero (X : Half) : VisitN 0 X X
  | succ {n : ℕ} {X Y Z : Half} : Visit X Y → VisitN n Y Z → VisitN (n + 1) X Z

theorem VisitN.trans {a b : ℕ} {X Y Z : Half} (h1 : VisitN a X Y) (h2 : VisitN b Y Z) :
    VisitN (a + b) X Z := by
  induction h1 with
  | zero => simpa using h2
  | succ hv _ ih =>
    rw [Nat.add_right_comm]
    exact VisitN.succ hv (ih h2)

theorem VisitN.one {X Y : Half} (h : Visit X Y) : VisitN 1 X Y := VisitN.succ h (VisitN.zero Y)

theorem VisitN.snoc {n : ℕ} {X Y Z : Half} (h1 : VisitN n X Y) (h2 : Visit Y Z) :
    VisitN (n + 1) X Z :=
  h1.trans (VisitN.one h2)

theorem VisitN.succ_inv {n : ℕ} {X Z : Half} (h : VisitN (n + 1) X Z) :
    ∃ Y, Visit X Y ∧ VisitN n Y Z := by
  cases h with
  | succ hv hn => exact ⟨_, hv, hn⟩

theorem VisitN.zero_inv {X Z : Half} (h : VisitN 0 X Z) : Z = X := by
  cases h
  rfl

theorem VisitN.one_inv {X Z : Half} (h : VisitN 1 X Z) : Visit X Z := by
  obtain ⟨Y, h1, h2⟩ := h.succ_inv
  rw [h2.zero_inv]
  exact h1

theorem VisitN.split (a : ℕ) : ∀ {b : ℕ} {X Z : Half}, VisitN (a + b) X Z →
    ∃ Y, VisitN a X Y ∧ VisitN b Y Z := by
  induction a with
  | zero =>
    intro b X Z h
    exact ⟨X, VisitN.zero X, by simpa using h⟩
  | succ a ih =>
    intro b X Z h
    rw [Nat.add_right_comm] at h
    obtain ⟨Y, h1, h2⟩ := h.succ_inv
    obtain ⟨Y', h3, h4⟩ := ih h2
    exact ⟨Y', VisitN.succ h1 h3, h4⟩

theorem VisitN.seq : ∀ (n : ℕ) {X Z : Half}, VisitN n X Z →
    ∃ f : ℕ → Half, f 0 = X ∧ f n = Z ∧ ∀ j, j < n → Visit (f j) (f (j + 1)) := by
  intro n
  induction n with
  | zero =>
    intro X Z h
    rw [h.zero_inv]
    exact ⟨fun _ => X, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro X Z h
    obtain ⟨Y, h1, h2⟩ := h.succ_inv
    obtain ⟨f, f0, fn, fs⟩ := ih h2
    refine ⟨fun j => Nat.casesOn j X f, rfl, fn, ?_⟩
    intro j hj
    cases j with
    | zero =>
      change Visit X (f 0)
      rw [f0]
      exact h1
    | succ j => exact fs j (by omega)

/-! ## Doublers and digits -/

theorem v_o (X : Half) : Visit (cO +> X) (cI +> X) := r1 ([1, 0] +> X)

theorem w010 (X : Half) : Visit ([0, 1, 0] +> X) ([0, 0, 0] +> X) := r1 ([0] +> X)

theorem w011 (X : Half) : Visit ([0, 1, 1] +> X) ([0, 0, 1] +> X) := r1 ([1] +> X)

theorem vn_dbl (n : ℕ) : ∀ {X Y : Half}, VisitN (2 * n) X Y → VisitN n (cD +> X) (cD +> Y) := by
  induction n with
  | zero =>
    intro X Y h
    rw [h.zero_inv]
    exact VisitN.zero _
  | succ n ih =>
    intro X Y h
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring] at h
    obtain ⟨X1, h1, h⟩ := h.succ_inv
    obtain ⟨X2, h2, h⟩ := h.succ_inv
    exact VisitN.succ (r4 h1 h2) (ih h)

theorem vn_o_even {k : ℕ} {X Y : Half} (h : VisitN k X Y) : VisitN (2 * k) (cO +> X) (cO +> Y) := by
  induction h with
  | zero => exact VisitN.zero _
  | succ h1 _ ih =>
    rw [show 2 * (_ + 1) = (2 * _ + 1) + 1 by ring]
    exact VisitN.succ (v_o _) (VisitN.succ (r3 h1) ih)

theorem vn_i_even {k : ℕ} {X Y : Half} (h : VisitN k X Y) : VisitN (2 * k) (cI +> X) (cI +> Y) := by
  induction h with
  | zero => exact VisitN.zero _
  | succ h1 _ ih =>
    rw [show 2 * (_ + 1) = (2 * _ + 1) + 1 by ring]
    exact VisitN.succ (r3 h1) (VisitN.succ (v_o _) ih)

theorem vn_o_odd {k : ℕ} {X Y : Half} (h : VisitN k X Y) :
    VisitN (2 * k + 1) (cO +> X) (cI +> Y) :=
  (vn_o_even h).snoc (v_o _)

theorem vn_i_odd {k : ℕ} {X Y : Half} (h : VisitN (k + 1) X Y) :
    VisitN (2 * k + 1) (cI +> X) (cO +> Y) := by
  obtain ⟨X1, h1, h⟩ := h.succ_inv
  exact VisitN.succ (r3 h1) (vn_o_even h)

/-! ## Words, the carry, and binary digits -/

inductive Letter
  | d
  | o
  | i
  deriving DecidableEq

def carry (a : ℤ) : Letter → ℤ
  | .d => 2 * a - 2
  | .o => 2 * a
  | .i => (a - 1) / 2

def mark (a : ℤ) : Letter → Letter
  | .d => .d
  | .o => .d
  | .i => if a % 2 = 1 then .o else .i

def lastA (a : ℤ) : List Letter → ℤ
  | [] => a
  | t :: w => lastA (carry a t) w

def paint (a : ℤ) : List Letter → List Letter
  | [] => []
  | t :: w => mark a t :: paint (carry a t) w

def safeb (a : ℤ) : List Letter → Bool
  | [] => decide (7 ≤ a)
  | t :: w => decide (7 ≤ a) && safeb (carry a t) w

def turn (a : ℤ) : Letter → ℕ
  | .d => 0
  | .o => 0
  | .i => if a % 2 = 1 then 1 else 0

def turns (a : ℤ) : List Letter → ℕ
  | [] => 0
  | t :: w => turn a t + turns (carry a t) w

/-- Binary digits of `n`, lowest first, without the leading one; `f` is fuel. -/
def bitsN : ℕ → ℕ → List Letter
  | 0, _ => []
  | f + 1, n => if n ≤ 1 then [] else (if n % 2 = 1 then .i else .o) :: bitsN f (n / 2)

def bits (n : ℕ) : List Letter := bitsN n n

def bitsZ (a : ℤ) : List Letter := bits a.toNat

def low : ℕ → ℤ → List Letter
  | 0, _ => []
  | k + 1, r => (if r % 2 = 1 then .i else .o) :: low k (r / 2)

theorem lastA_app (a : ℤ) (u v : List Letter) : lastA a (u ++ v) = lastA (lastA a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons t u ih => exact ih _

theorem paint_app (a : ℤ) (u v : List Letter) :
    paint a (u ++ v) = paint a u ++ paint (lastA a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons t u ih =>
    change mark a t :: paint (carry a t) (u ++ v) = mark a t :: (paint (carry a t) u ++ _)
    rw [ih]
    rfl

theorem turns_app (a : ℤ) (u v : List Letter) :
    turns a (u ++ v) = turns a u + turns (lastA a u) v := by
  induction u generalizing a with
  | nil => simp [turns, lastA]
  | cons t u ih =>
    change turn a t + turns (carry a t) (u ++ v) = (turn a t + turns (carry a t) u) + _
    rw [ih]
    rw [Nat.add_assoc]
    rfl

theorem safeb_nil (a : ℤ) : safeb a [] = true ↔ 7 ≤ a := by
  simp [safeb]

theorem safeb_cons (a : ℤ) (t : Letter) (w : List Letter) :
    safeb a (t :: w) = true ↔ 7 ≤ a ∧ safeb (carry a t) w = true := by
  simp [safeb]

theorem safeb_head {a : ℤ} {w : List Letter} (h : safeb a w = true) : 7 ≤ a := by
  cases w with
  | nil => exact (safeb_nil a).1 h
  | cons t w => exact ((safeb_cons a t w).1 h).1

theorem safeb_app (a : ℤ) (u v : List Letter) (h : safeb a (u ++ v) = true) :
    safeb a u = true ∧ safeb (lastA a u) v = true := by
  induction u generalizing a with
  | nil => exact ⟨(safeb_nil a).2 (safeb_head h), h⟩
  | cons t u ih =>
    rw [List.cons_append, safeb_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    exact ⟨(safeb_cons a t u).2 ⟨h.1, h1⟩, h2⟩

theorem bitsN_succ (f n : ℕ) :
    bitsN (f + 1) n = if n ≤ 1 then [] else (if n % 2 = 1 then .i else .o) :: bitsN f (n / 2) :=
  rfl

theorem bitsN_fuel : ∀ (f g n : ℕ), n ≤ f → n ≤ g → bitsN f n = bitsN g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf hg
    have : n = 0 := by omega
    subst this
    cases g <;> rfl
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have : n = 0 := by omega
      subst this
      rfl
    | succ g =>
      rw [bitsN_succ, bitsN_succ]
      by_cases h : n ≤ 1
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]
        rw [ih g (n / 2) (by omega) (by omega)]

theorem bits_double {x : ℕ} (hx : 0 < x) : bits (2 * x) = .o :: bits x := by
  unfold bits
  rw [show 2 * x = (2 * x - 1) + 1 by omega, bitsN_succ, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  rw [show (2 * x - 1 + 1) / 2 = x by omega]
  rw [bitsN_fuel (2 * x - 1) x x (by omega) (le_refl x)]

theorem bits_sdouble {x : ℕ} (hx : 0 < x) : bits (2 * x + 1) = .i :: bits x := by
  unfold bits
  rw [bitsN_succ, ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [show (2 * x + 1) / 2 = x by omega]
  rw [bitsN_fuel (2 * x) x x (by omega) (le_refl x)]

theorem bitsZ_double {x : ℤ} (hx : 0 < x) : bitsZ (2 * x) = .o :: bitsZ x := by
  unfold bitsZ
  rw [show (2 * x).toNat = 2 * x.toNat by omega]
  exact bits_double (by omega)

theorem bitsZ_sdouble {x : ℤ} (hx : 0 < x) : bitsZ (2 * x + 1) = .i :: bitsZ x := by
  unfold bitsZ
  rw [show (2 * x + 1).toNat = 2 * x.toNat + 1 by omega]
  exact bits_sdouble (by omega)

/-! ## Scale and balance -/

structure St where
  q : ℤ
  p : ℤ
  x : ℤ

def stp (s : St) : Letter → St
  | .d => ⟨s.q, 2 * s.p, 2 * s.x⟩
  | .o => ⟨s.q, 2 * s.p, 2 * s.x - 2 * s.q⟩
  | .i => ⟨2 * s.q, s.p, s.x - 4 * s.q⟩

def run (s : St) : List Letter → St
  | [] => s
  | t :: w => run (stp s t) w

theorem run_app (s : St) (u v : List Letter) : run s (u ++ v) = run (run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons t u ih => exact ih _

theorem stp_q_pos (s : St) (t : Letter) (h : 0 < s.q) : 0 < (stp s t).q := by
  cases t <;> simp only [stp] <;> linarith

theorem run_q_pos (w : List Letter) : ∀ s : St, 0 < s.q → 0 < (run s w).q := by
  induction w with
  | nil => intro s h; exact h
  | cons t w ih => intro s h; exact ih _ (stp_q_pos s t h)

theorem x_pos_back (w : List Letter) : ∀ s : St, 0 < s.q → 0 < (run s w).x → 0 < s.x := by
  induction w with
  | nil => intro s _ h; exact h
  | cons t w ih =>
    intro s hq hx
    have h1 := ih (stp s t) (stp_q_pos s t hq) hx
    cases t <;> simp only [stp] at h1 <;> linarith

theorem half_bounds (a : ℤ) : a - 2 ≤ 2 * ((a - 1) / 2) ∧ 2 * ((a - 1) / 2) ≤ a - 1 := by
  omega

theorem safe_of_bal (w : List Letter) : ∀ (a : ℤ) (s : St), 0 < s.q → 0 < (run s w).x → 7 ≤ a →
    5 * s.x + 2 * s.q ≤ a * s.q → safeb a w = true := by
  induction w with
  | nil => intro a s _ _ ha _; exact (safeb_nil a).2 ha
  | cons t w ih =>
    intro a s hq hx ha hb
    rw [safeb_cons]
    refine ⟨ha, ?_⟩
    have hq' : 0 < (stp s t).q := stp_q_pos s t hq
    have hx1 : 0 < (stp s t).x := x_pos_back w (stp s t) hq' hx
    have hhb := half_bounds a
    have hm : (a - 2) * s.q ≤ (2 * ((a - 1) / 2)) * s.q := mul_le_mul_of_nonneg_right hhb.1 hq.le
    apply ih (carry a t) (stp s t) hq' hx
    · cases t <;> simp only [carry, stp] at hx1 ⊢
      · omega
      · omega
      · have h22 : 22 * s.q < a * s.q := by linarith
        have : 22 < a := lt_of_mul_lt_mul_right h22 hq.le
        omega
    · cases t <;> simp only [carry, stp] at hx1 ⊢
      · linarith
      · linarith
      · linarith

def bconst : ℤ := 8388378848

theorem lower (w : List Letter) : ∀ (a : ℤ) (s : St), 0 < s.q → safeb a w = true →
    bconst * s.p + s.x + 2 * s.q ≤ a * s.q →
    bconst * (run s w).p + (run s w).x + 2 * (run s w).q ≤ lastA a w * (run s w).q := by
  induction w with
  | nil => intro a s _ _ hb; exact hb
  | cons t w ih =>
    intro a s hq hs hb
    rw [safeb_cons] at hs
    have hhb := half_bounds a
    have hm : (a - 2) * s.q ≤ (2 * ((a - 1) / 2)) * s.q := mul_le_mul_of_nonneg_right hhb.1 hq.le
    apply ih (carry a t) (stp s t) (stp_q_pos s t hq) hs.2
    cases t <;> simp only [carry, stp]
    · linarith
    · linarith
    · linarith

theorem upper (w : List Letter) : ∀ (a : ℤ) (s : St), 0 < s.q → safeb a w = true →
    a * s.q < (bconst + 1) * s.p →
    lastA a w * (run s w).q < (bconst + 1) * (run s w).p := by
  induction w with
  | nil => intro a s _ _ hb; exact hb
  | cons t w ih =>
    intro a s hq hs hb
    rw [safeb_cons] at hs
    have hhb := half_bounds a
    have hm : (2 * ((a - 1) / 2)) * s.q ≤ (a - 1) * s.q := mul_le_mul_of_nonneg_right hhb.2 hq.le
    apply ih (carry a t) (stp s t) (stp_q_pos s t hq) hs.2
    cases t <;> simp only [carry, stp]
    · linarith
    · linarith
    · linarith

/-- Old word read from `s`, painted word read from `u`; `f = 2^(turns so far)`. -/
theorem amplify (w : List Letter) : ∀ (a : ℤ) (s u : St) (f : ℤ), 0 < u.q → 1 ≤ f →
    safeb a w = true → s.q = f * u.q → u.p = f * s.p →
    f * (s.x + a * s.q - bconst * s.p - 2 * s.q) ≤ 2 * u.x →
    (run s w).q = f * 2 ^ turns a w * (run u (paint a w)).q ∧
    (run u (paint a w)).p = f * 2 ^ turns a w * (run s w).p ∧
    f * 2 ^ turns a w * ((run s w).x + lastA a w * (run s w).q - bconst * (run s w).p -
      2 * (run s w).q) ≤ 2 * (run u (paint a w)).x := by
  induction w with
  | nil =>
    intro a s u f _ _ _ hq hp hb
    simp only [run, paint, turns, lastA, pow_zero, mul_one]
    exact ⟨hq, hp, hb⟩
  | cons t w ih =>
    intro a s u f hu hf hs hq hp hb
    rw [safeb_cons] at hs
    obtain ⟨ha, hs⟩ := hs
    have hfq : u.q ≤ f * s.q := by
      have h1 : (1 : ℤ) * u.q ≤ (f * f) * u.q := mul_le_mul_of_nonneg_right (by nlinarith) hu.le
      rw [hq]
      linarith
    cases t with
    | d =>
      have := ih (carry a .d) (stp s .d) (stp u .d) f hu hf hs
        (by simp only [stp]; exact hq) (by simp only [stp]; rw [hp]; ring)
        (by simp only [carry, stp]; linarith)
      simp only [run, turns, turn, paint, mark, lastA, Nat.zero_add]
      exact this
    | o =>
      have := ih (carry a .o) (stp s .o) (stp u .d) f hu hf hs
        (by simp only [stp]; exact hq) (by simp only [stp]; rw [hp]; ring)
        (by simp only [carry, stp]; linarith)
      simp only [run, turns, turn, paint, mark, lastA, Nat.zero_add]
      exact this
    | i =>
      rcases Int.emod_two_eq_zero_or_one a with hpar | hpar
      · obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
        have hc : (2 * c - 1) / 2 = c - 1 := by omega
        have := ih (carry (2 * c) .i) (stp s .i) (stp u .i) f
          (by simp only [stp]; linarith) hf hs
          (by simp only [stp]; rw [hq]; ring) (by simp only [stp]; exact hp)
          (by simp only [carry, stp]; rw [hc]; linarith)
        have hne : ¬ (2 * c % 2 = 1) := by omega
        simp only [run, turns, turn, paint, mark, lastA, ite_eq_right hne, Nat.zero_add]
        exact this
      · obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c + 1 := ⟨a / 2, by omega⟩
        have hc : (2 * c + 1 - 1) / 2 = c := by omega
        have := ih (carry (2 * c + 1) .i) (stp s .i) (stp u .o) (2 * f)
          (by simp only [stp]; exact hu) (by linarith) hs
          (by simp only [stp]; rw [hq]; ring) (by simp only [stp]; rw [hp]; ring)
          (by simp only [carry, stp]; rw [hc]; linarith)
        have hpo : 2 * c + 1 = 2 * c + 1 := rfl
        have hy : (2 * c + 1) % 2 = 1 := by omega
        simp only [run, turns, turn, paint, mark, lastA, ite_eq_left hy]
        have e : ∀ n : ℕ, f * (2 : ℤ) ^ (1 + n) = 2 * f * 2 ^ n := by
          intro n; rw [pow_add]; ring
        rw [e]
        exact this

theorem turn_ooii (a : ℤ) : 1 ≤ turns a [.o, .o, .i, .i] := by
  have h1 : ¬ (2 * (2 * a) % 2 = 1) := by omega
  have h2 : (2 * (2 * a) - 1) / 2 % 2 = 1 := by omega
  simp only [turns, turn, carry, h1, h2, ↓reduceIte]
  omega

theorem turns_block (a : ℤ) (u : List Letter) : 1 ≤ turns a (u ++ [.o, .o, .i, .i]) := by
  rw [turns_app]
  have := turn_ooii (lastA a u)
  omega

theorem three_blocks (a : ℤ) (u₁ u₂ u₃ v : List Letter) :
    3 ≤ turns a ((u₁ ++ [.o, .o, .i, .i]) ++ ((u₂ ++ [.o, .o, .i, .i]) ++
      ((u₃ ++ [.o, .o, .i, .i]) ++ v))) := by
  rw [turns_app a (u₁ ++ [Letter.o, Letter.o, Letter.i, Letter.i]),
    turns_app _ (u₂ ++ [Letter.o, Letter.o, Letter.i, Letter.i]),
    turns_app _ (u₃ ++ [Letter.o, Letter.o, Letter.i, Letter.i])]
  have h1 := turns_block a u₁
  have h2 := turns_block (lastA a (u₁ ++ [Letter.o, Letter.o, Letter.i, Letter.i])) u₂
  have h3 := turns_block (lastA (lastA a (u₁ ++ [Letter.o, Letter.o, Letter.i, Letter.i]))
    (u₂ ++ [Letter.o, Letter.o, Letter.i, Letter.i])) u₃
  omega

theorem split_bits (k : ℕ) : ∀ (c r : ℤ), 0 < c → 0 ≤ r → r < 2 ^ k →
    bitsZ (c * 2 ^ k + r) = low k r ++ bitsZ c := by
  induction k with
  | zero =>
    intro c r _ hr0 hr1
    have : r = 0 := by simp at hr1; omega
    subst this
    simp [low]
  | succ k ih =>
    intro c r hc hr0 hr1
    rw [pow_succ] at hr1 ⊢
    have hP : (0 : ℤ) < 2 ^ k := by positivity
    have hr2 : r / 2 < 2 ^ k := by omega
    have hpos : 0 < c * 2 ^ k + r / 2 := by
      have : 2 ^ k ≤ c * 2 ^ k := by nlinarith
      omega
    have hdiv : r % 2 + 2 * (r / 2) = r := by omega
    rcases Int.emod_two_eq_zero_or_one r with h | h
    · have e : c * (2 ^ k * 2) + r = 2 * (c * 2 ^ k + r / 2) := by rw [h] at hdiv; linarith
      rw [e, bitsZ_double hpos, ih c (r / 2) hc (by omega) hr2]
      simp only [low, h]
      rfl
    · have e : c * (2 ^ k * 2) + r = 2 * (c * 2 ^ k + r / 2) + 1 := by rw [h] at hdiv; linarith
      rw [e, bitsZ_sdouble hpos, ih c (r / 2) hc (by omega) hr2]
      simp only [low, h]
      rfl

theorem bal_low (k : ℕ) : ∀ (u : ℤ) (s : St), 0 < s.q → 0 ≤ u → (17 * u + 13) * s.q ≤ s.x →
    13 * (run s (low k u)).q ≤ (run s (low k u)).x := by
  induction k with
  | zero => intro u s hq hu hb; simp only [low, run]; nlinarith
  | succ k ih =>
    intro u s hq hu hb
    rcases Int.emod_two_eq_zero_or_one u with h | h
    · obtain ⟨c, rfl⟩ : ∃ c, u = 2 * c := ⟨u / 2, by omega⟩
      have hc : 2 * c / 2 = c := by omega
      have hne : ¬ (2 * c % 2 = 1) := by omega
      simp only [low, run, ite_eq_right hne, hc]
      apply ih c (stp s .o) (by simp only [stp]; exact hq) (by omega)
      simp only [stp]
      have : 0 ≤ c * s.q := mul_nonneg (by omega) hq.le
      nlinarith
    · obtain ⟨c, rfl⟩ : ∃ c, u = 2 * c + 1 := ⟨u / 2, by omega⟩
      have hc : (2 * c + 1) / 2 = c := by omega
      have hy : (2 * c + 1) % 2 = 1 := by omega
      simp only [low, run, ite_eq_left hy, hc]
      apply ih c (stp s .i) (by simp only [stp]; linarith) (by omega)
      simp only [stp]
      nlinarith

theorem scale_low (k : ℕ) : ∀ (u : ℤ) (s : St) (j : ℕ), s.p = 2 ^ (k + j) * s.q →
    ∃ j' : ℕ, (run s (low k u)).p = 2 ^ j' * (run s (low k u)).q := by
  induction k with
  | zero => intro u s j h; exact ⟨j, by simpa [low, run] using h⟩
  | succ k ih =>
    intro u s j h
    simp only [low, run]
    split_ifs with hu
    · apply ih (u / 2) (stp s .i) j
      simp only [stp]
      rw [h, show k + 1 + j = (k + j) + 1 by omega, pow_succ]
      ring
    · apply ih (u / 2) (stp s .o) (j + 2)
      simp only [stp]
      rw [h, show k + (j + 2) = (k + 1 + j) + 1 by omega, pow_succ]
      ring

/-! ## The invariant and its closure -/

def a0 : ℤ := 256002

def s0 : St := ⟨32768, 1, 229152⟩

def Qw : List Letter := [
  .i, .d, .d, .i, .d, .d, .d, .d, .d, .i, .d, .d, .i, .i, .d, .d, .i, .d, .i, .i, .d, .i, .d, .i,
  .d, .d, .d, .i, .d, .d, .i, .d, .i, .i, .i, .d, .d, .d, .d, .i, .d, .i, .d, .d, .i, .d, .i, .d,
  .d, .d, .d, .d, .i, .d, .d, .i, .d, .i, .d, .i, .d, .i, .d, .d, .i, .i, .d, .d, .d, .i, .d, .d,
  .d, .d, .d, .d, .d, .d, .i, .d]

def tau : List Letter := [
  .o, .o, .o, .o, .o, .i, .i, .i, .o, .o, .o, .o, .o, .o, .o, .i, .o, .o, .i, .i, .i, .i, .i, .i,
  .i, .i, .o, .o, .i, .i, .i, .i]

def advance (T : List Letter) : List Letter := paint a0 T ++ bitsZ (lastA a0 T)

def Inv (T : List Letter) : Prop :=
  (∃ mid, T = Qw ++ (mid ++ tau)) ∧
    ∃ K : ℕ, (run s0 T).p = 2 ^ K * (run s0 T).q ∧ 4 * (run s0 T).q ≤ (run s0 T).x

theorem tau_bits : bitsZ bconst = tau := by decide +kernel

theorem tau_turns (a : ℤ) : 3 ≤ turns a tau := by
  have e : tau = ([.o, .o, .o] ++ [.o, .o, .i, .i]) ++
      (([.i, .o, .o, .o, .o, .o, .o, .o, .i] ++ [.o, .o, .i, .i]) ++
        (([.i, .i, .i, .i, .i, .i] ++ [.o, .o, .i, .i]) ++ [.i, .i])) := rfl
  rw [e]
  exact three_blocks a _ _ _ _

theorem run_tau (s : St) :
    run s tau = ⟨65536 * s.q, 65536 * s.p, 65536 * s.x - 553344 * s.q⟩ := by
  rcases s with ⟨q, p, x⟩
  simp only [tau, run, stp, St.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem Qw_paint : paint a0 Qw = Qw := by decide +kernel

theorem Qw_upper : lastA a0 Qw * (run s0 Qw).q < (bconst + 1) * (run s0 Qw).p := by
  decide +kernel

theorem closure (T : List Letter) (hT : Inv T) : safeb a0 T = true ∧ Inv (advance T) := by
  obtain ⟨⟨mid, ET⟩, K, Hp, Hx⟩ := hT
  have Hq0 : 0 < s0.q := by decide +kernel
  have Hqe : 0 < (run s0 T).q := run_q_pos T s0 Hq0
  have Hsafe : safeb a0 T = true :=
    safe_of_bal T a0 s0 Hq0 (by linarith) (by decide +kernel) (by decide +kernel)
  refine ⟨Hsafe, ?_⟩
  have Hlow := lower T a0 s0 Hq0 Hsafe (by decide +kernel)
  have Hup : lastA a0 T * (run s0 T).q < (bconst + 1) * (run s0 T).p := by
    have Hs' : safeb a0 (Qw ++ (mid ++ tau)) = true := by rw [← ET]; exact Hsafe
    have Hs2 := (safeb_app a0 Qw (mid ++ tau) Hs').2
    rw [ET, lastA_app, run_app]
    exact upper (mid ++ tau) _ _ (run_q_pos Qw s0 Hq0) Hs2 Qw_upper
  obtain ⟨Hq', Hp', Hamp⟩ := amplify T a0 s0 s0 1 Hq0 le_rfl Hsafe (by ring) (by ring)
    (by decide +kernel)
  obtain ⟨r, EA⟩ : ∃ r, lastA a0 T = bconst * 2 ^ K + r := ⟨lastA a0 T - bconst * 2 ^ K, by ring⟩
  rw [EA, Hp] at Hlow Hup
  rw [EA, Hp] at Hamp
  have Hr6 : 6 ≤ r := by
    have h1 : 6 * (run s0 T).q ≤ r * (run s0 T).q := by linarith
    exact le_of_mul_le_mul_right h1 Hqe
  have Hrlt : r < 2 ^ K := by
    have h2 : r * (run s0 T).q < 2 ^ K * (run s0 T).q := by linarith
    exact lt_of_mul_lt_mul_right h2 Hqe.le
  have Hc : 3 ≤ turns a0 T := by
    rw [ET, ← List.append_assoc, turns_app]
    have := tau_turns (lastA a0 (Qw ++ mid))
    omega
  have HFv : (8 : ℤ) ≤ 2 ^ turns a0 T := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ turns a0 T := pow_le_pow_right₀ (by norm_num) Hc
  have HF0 : (0 : ℤ) ≤ 2 ^ turns a0 T := by positivity
  have Hque : 0 < (run s0 (paint a0 T)).q := run_q_pos _ s0 Hq0
  have Hbal : (17 * r + 13) * (run s0 (paint a0 T)).q ≤ (run s0 (paint a0 T)).x := by
    have E1 : (r + 2) * (run s0 T).q ≤ (run s0 T).x + r * (run s0 T).q - 2 * (run s0 T).q := by
      linarith
    have E2 : 2 ^ turns a0 T * ((r + 2) * (run s0 T).q) ≤ 2 * (run s0 (paint a0 T)).x := by
      have := mul_le_mul_of_nonneg_left E1 HF0
      linarith
    rw [Hq'] at E2
    have E3 : (64 : ℤ) ≤ 2 ^ turns a0 T * 2 ^ turns a0 T := by nlinarith
    have E4 : 0 ≤ (r + 2) * (run s0 (paint a0 T)).q := mul_nonneg (by linarith) Hque.le
    have E5 := mul_le_mul_of_nonneg_right E3 E4
    have E6 : 0 ≤ r * (run s0 (paint a0 T)).q := mul_nonneg (by linarith) Hque.le
    linarith
  have Ebits : bitsZ (lastA a0 T) = low K r ++ tau := by
    rw [EA, split_bits K bconst r (by decide +kernel) (by linarith) Hrlt, tau_bits]
  have Eadv : advance T = paint a0 T ++ (low K r ++ tau) := by
    unfold advance
    rw [Ebits]
  refine ⟨⟨paint (lastA a0 Qw) (mid ++ tau) ++ low K r, ?_⟩, ?_⟩
  · rw [Eadv, ET, paint_app, Qw_paint]
    simp only [List.append_assoc]
  · rw [Eadv, run_app, run_app, run_tau]
    have Hb1 := bal_low K r (run s0 (paint a0 T)) Hque (by linarith) Hbal
    have Hsc : (run s0 (paint a0 T)).p = 2 ^ (K + 2 * turns a0 T) * (run s0 (paint a0 T)).q := by
      rw [Hp', Hp, Hq']
      ring
    obtain ⟨j', Hs1⟩ := scale_low K r (run s0 (paint a0 T)) (2 * turns a0 T) Hsc
    have Hq1 := run_q_pos (low K r) _ Hque
    refine ⟨j', ?_, ?_⟩
    · simp only
      rw [Hs1]
      ring
    · simp only
      linarith

/-! ## Representations -/

def cells : Letter → List (Fin 2)
  | .d => cD
  | .o => cO
  | .i => cI

def enc : List Letter → Half → Half
  | [], X => X
  | t :: w, X => cells t +> enc w X

def encl : List Letter → List (Fin 2)
  | [] => []
  | t :: w => cells t ++ encl w

theorem enc_encl (w : List Letter) (X : Half) : enc w X = encl w +> X := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change cells t +> enc w X = (cells t ++ encl w) +> X
    rw [ih, app_assoc']

/-- `T` represents `X`: a doubler stands in front of a tape that still owes one visit. -/
inductive Rep : List Letter → Half → Prop
  | nil : Rep [] default
  | o {t : List Letter} {X : Half} : Rep t X → Rep (.o :: t) (cO +> X)
  | i {t : List Letter} {X : Half} : Rep t X → Rep (.i :: t) (cI +> X)
  | d {t : List Letter} {X Y : Half} : Visit X Y → Rep t Y → Rep (.d :: t) (cD +> X)

theorem Rep_bitsN (f : ℕ) : ∀ n : ℕ, Rep (bitsN f n) (enc (bitsN f n) default) := by
  induction f with
  | zero => intro n; exact Rep.nil
  | succ f ih =>
    intro n
    rw [bitsN_succ]
    split_ifs
    · exact Rep.nil
    · exact Rep.i (ih _)
    · exact Rep.o (ih _)

theorem Rep_bitsZ (a : ℤ) : Rep (bitsZ a) (enc (bitsZ a) default) := Rep_bitsN _ _

theorem v_blank : Visit default (cO +> default) := by
  have h := r2 (default : Half)
  have e1 : ([0, 0, 0] : List (Fin 2)) +> (default : Half) = default := by
    simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
  have e2 : ([0, 1, 1] : List (Fin 2)) +> (default : Half) = cO +> default := by
    simp only [cO, listblank_append_cons, listblank_append_nil, zero_cons_default]
  rw [e1, e2] at h
  exact h

theorem v_succ (p : ℕ) (hp : 1 ≤ p) :
    Visit (enc (bits p) default) (enc (bits (p + 1)) default) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases Nat.even_or_odd' p with ⟨x, rfl | rfl⟩
    · have hx : 0 < x := by omega
      rw [bits_double hx, bits_sdouble hx]
      exact v_o _
    · rcases Nat.eq_zero_or_pos x with rfl | hx
      · exact v_blank
      · rw [bits_sdouble hx, show 2 * x + 1 + 1 = 2 * (x + 1) by ring, bits_double (by omega)]
        exact r3 (ih x (by omega) (by omega))

theorem vn_bits (n : ℕ) : ∀ a : ℕ, 1 ≤ a →
    VisitN n (enc (bits a) default) (enc (bits (a + n)) default) := by
  induction n with
  | zero => intro a _; exact VisitN.zero _
  | succ n ih =>
    intro a ha
    rw [show a + (n + 1) = (a + 1) + n by omega]
    exact VisitN.succ (v_succ a ha) (ih (a + 1) (by omega))

/-- The visit lemma. -/
theorem visit_main (T : List Letter) : ∀ (a : ℤ) (X : Half), Rep T X → safeb a T = true →
    ∃ H Lt R', Visit ([0, 0, 1] +> X) (cO +> H) ∧ Visit H Lt ∧
      Visit ([1, 1, 0] +> X) (cD +> Lt) ∧ VisitN (a - 3).toNat Lt R' ∧
      Rep (paint a T ++ bitsZ (lastA a T)) R' := by
  induction T with
  | nil =>
    intro a X HR Hs
    cases HR
    have ha : 7 ≤ a := (safeb_nil a).1 Hs
    refine ⟨cO +> default, cI +> default, enc (bitsZ a) default, ?_, v_o _, ?_, ?_, Rep_bitsZ a⟩
    · have h := r3 v_blank
      have e : ([0, 0, 1, 0] : List (Fin 2)) +> (default : Half) = [0, 0, 1] +> default := by
        simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
      rw [e] at h
      exact h
    · have h := r4 v_blank (v_o default)
      have e : ([1, 1, 0, 0] : List (Fin 2)) +> (default : Half) = [1, 1, 0] +> default := by
        simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
      rw [e] at h
      exact h
    · have h := vn_bits (a - 3).toNat 3 (by norm_num)
      rw [show 3 + (a - 3).toNat = a.toNat by omega] at h
      exact h
  | cons t T ih =>
    intro a X HR Hs
    rw [safeb_cons] at Hs
    obtain ⟨ha, Hs⟩ := Hs
    cases t with
    | d =>
      cases HR with
      | @d _ X0 Y0 HV HR' =>
        obtain ⟨H0, L0, R0, I1, I2, I3, I4, I5⟩ := ih _ _ HR' Hs
        simp only [carry] at I4
        rw [show (2 * a - 2 - 3).toNat = 2 * (a - 3).toNat + 1 by omega] at I4
        obtain ⟨M, I4, I6⟩ := VisitN.split _ I4
        exact ⟨[1, 1, 0] +> Y0, cD +> L0, cD +> M, r6 HV, I3, r7 HV I3, vn_dbl _ I4,
          Rep.d I6.one_inv I5⟩
    | o =>
      cases HR with
      | @o _ X0 HR' =>
        obtain ⟨H0, L0, R0, I1, I2, I3, I4, I5⟩ := ih _ _ HR' Hs
        simp only [carry] at I4
        rw [show (2 * a - 3).toNat = 2 + (2 * (a - 3).toNat + 1) by omega] at I4
        obtain ⟨M2, J, I4⟩ := VisitN.split _ I4
        obtain ⟨M, I4, I6⟩ := VisitN.split _ I4
        obtain ⟨M1, J1, J⟩ := J.succ_inv
        have J2 := J.one_inv
        exact ⟨cD +> L0, cD +> M2, cD +> M, r3 I3, r4 J1 J2, r4 I3 (r4 J1 J2), vn_dbl _ I4,
          Rep.d I6.one_inv I5⟩
    | i =>
      cases HR with
      | @i _ X0 HR' =>
        obtain ⟨H0, L0, R0, I1, I2, I3, I4, I5⟩ := ih _ _ HR' Hs
        simp only [carry] at I4 Hs
        have h7 : 7 ≤ (a - 1) / 2 := safeb_head Hs
        have K : VisitN (((a - 1) / 2 - 3).toNat + 1) H0 R0 := VisitN.succ I2 I4
        rcases Int.emod_two_eq_zero_or_one a with hpar | hpar
        · refine ⟨[0, 0, 0] +> X0, [0, 1, 1] +> X0, cI +> R0, r3 (w010 X0), r2 X0,
            r4 (w010 X0) (r2 X0), ?_, ?_⟩
          · rw [show (a - 3).toNat = 2 * (((a - 1) / 2 - 3).toNat + 1) + 1 + 1 + 1 by omega]
            exact VisitN.succ (w011 X0) (VisitN.succ I1 (vn_o_odd K))
          · have hne : ¬ (a % 2 = 1) := by omega
            simp only [paint, lastA, mark, carry, ite_eq_right hne, List.cons_append]
            exact Rep.i I5
        · refine ⟨[0, 0, 0] +> X0, [0, 1, 1] +> X0, cO +> R0, r3 (w010 X0), r2 X0,
            r4 (w010 X0) (r2 X0), ?_, ?_⟩
          · rw [show (a - 3).toNat = 2 * (((a - 1) / 2 - 3).toNat + 1) + 1 + 1 by omega]
            exact VisitN.succ (w011 X0) (VisitN.succ I1 (vn_o_even K))
          · simp only [paint, lastA, mark, carry, ite_eq_left hpar, List.cons_append]
            exact Rep.o I5

/-- `p` visits of a plain word. -/
def padv : ℕ → List Letter → List Letter
  | p, [] => bits (p + 1)
  | p, .d :: w => .d :: padv (2 * p + 1) w
  | p, .o :: w => (if p % 2 = 1 then .i else .o) :: padv (p / 2) w
  | p, .i :: w => (if p % 2 = 1 then .o else .i) :: padv ((p + 1) / 2) w

theorem padv_ok (w : List Letter) : ∀ p : ℕ,
    ∃ Y, VisitN p (enc w default) Y ∧ Rep (padv p w) Y := by
  induction w with
  | nil =>
    intro p
    refine ⟨enc (bits (p + 1)) default, ?_, Rep_bitsN _ _⟩
    have h := vn_bits p 1 le_rfl
    rw [show 1 + p = p + 1 by omega] at h
    exact h
  | cons t w ih =>
    intro p
    cases t with
    | d =>
      obtain ⟨Y, H1, H2⟩ := ih (2 * p + 1)
      obtain ⟨M, H1, H3⟩ := VisitN.split _ H1
      exact ⟨cD +> M, vn_dbl _ H1, Rep.d H3.one_inv H2⟩
    | o =>
      obtain ⟨Y, H1, H2⟩ := ih (p / 2)
      by_cases hp : p % 2 = 1
      · refine ⟨cI +> Y, ?_, ?_⟩
        · rw [show p = 2 * (p / 2) + 1 by omega]
          exact vn_o_odd H1
        · simp only [padv, ite_eq_left hp]
          exact Rep.i H2
      · refine ⟨cO +> Y, ?_, ?_⟩
        · rw [show p = 2 * (p / 2) by omega]
          exact vn_o_even H1
        · simp only [padv, ite_eq_right hp]
          exact Rep.o H2
    | i =>
      obtain ⟨Y, H1, H2⟩ := ih ((p + 1) / 2)
      by_cases hp : p % 2 = 1
      · refine ⟨cO +> Y, ?_, ?_⟩
        · rw [show (p + 1) / 2 = p / 2 + 1 by omega] at H1
          rw [show p = 2 * (p / 2) + 1 by omega]
          exact vn_i_odd H1
        · simp only [padv, ite_eq_left hp]
          exact Rep.o H2
      · refine ⟨cI +> Y, ?_, ?_⟩
        · rw [show p = 2 * ((p + 1) / 2) by omega]
          exact vn_i_even H1
        · simp only [padv, ite_eq_right hp]
          exact Rep.i H2

/-! ## The batched evaluator of the visit rules -/

def strip : List (Fin 2) → List (Fin 2) → Option (List (Fin 2))
  | [], c => some c
  | _ :: _, [] => none
  | a :: p, b :: c => if a = b then strip p c else none

theorem strip_ok : ∀ (p c r : List (Fin 2)), strip p c = some r → c = p ++ r := by
  intro p
  induction p with
  | nil => intro c r h; simp only [strip, Option.some.injEq] at h; rw [h]; rfl
  | cons a p ih =>
    intro c r h
    cases c with
    | nil => simp [strip] at h
    | cons b c =>
      simp only [strip] at h
      split_ifs at h with hab
      rw [hab, ih c r h]
      rfl

def evStep (N1 N2 : ℕ) (rec : ℕ → List (Fin 2) → ℕ → Option (List (Fin 2) × ℕ))
    (n : ℕ) (c : List (Fin 2)) (k : ℕ) : Option (List (Fin 2) × ℕ) :=
  if n = 0 then some (c, k) else
  if c = [] then
    (if k + n ≤ N1 ∨ (N1 < k ∧ k + n ≤ N1 + 1 + N2) then some ([], k + n) else none)
  else if c = [1, 1, 0] then
    (if k = N1 ∧ 0 < N2 then rec (n - 1) cD (N1 + 1) else none)
  else match strip cD c with
  | some r => (rec (2 * n) r k).map (fun x => (cD ++ x.1, x.2))
  | none => match strip [1, 1, 0, 1, 1, 0, 0] c with
  | some r =>
    match rec 1 r k with
    | some (s1, k1) =>
      match rec 1 ([1, 1, 0] ++ s1) k1 with
      | some (s2, k2) => rec (n - 1) (cD ++ s2) k2
      | none => none
    | none => none
  | none => match strip cO c with
  | some r => (rec (n / 2) r k).map (fun x => ((if n % 2 = 1 then cI else cO) ++ x.1, x.2))
  | none => match strip [0, 1] c with
  | some r => rec (n - 1) ([0, 0] ++ r) k
  | none => match strip [0, 0, 0] c with
  | some r => rec (n - 1) ([0, 1, 1] ++ r) k
  | none => match strip cI c with
  | some r => (rec ((n + 1) / 2) r k).map (fun x => ((if n % 2 = 1 then cO else cI) ++ x.1, x.2))
  | none => match strip cP c with
  | some r =>
    match rec 1 r k with
    | some (s1, k1) => rec (n - 1) ([0, 1, 1, 0, 0] ++ s1) k1
    | none => none
  | none => match strip [0, 0, 1, 1, 1, 0, 0] c with
  | some r =>
    match rec 1 r k with
    | some (s1, k1) => rec (n - 1) ([0, 1, 1, 0, 1, 1, 0] ++ s1) k1
    | none => none
  | none => none

def ev (N1 N2 : ℕ) : ℕ → ℕ → List (Fin 2) → ℕ → Option (List (Fin 2) × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, n, c, k => evStep N1 N2 (ev N1 N2 fuel) n c k

/-- One round: a visit, then a new blank cell at the head. -/
def evR (N1 N2 : ℕ) (x : List (Fin 2) × ℕ) : Option (List (Fin 2) × ℕ) :=
  (ev N1 N2 1000 1 x.1 x.2).map (fun y => (0 :: y.1, y.2))

def evRn (N1 N2 : ℕ) : ℕ → List (Fin 2) × ℕ → Option (List (Fin 2) × ℕ)
  | 0, x => some x
  | j + 1, x => (evR N1 N2 x).bind (evRn N1 N2 j)

structure Chain (N1 N2 : ℕ) (T : ℕ → Half) : Prop where
  lo : ∀ k, k < N1 → Visit (T k) (T (k + 1))
  mid : 0 < N2 → Visit ([1, 1, 0] +> T N1) (cD +> T (N1 + 1))
  hi : ∀ k, N1 < k → k < N1 + 1 + N2 → Visit (T k) (T (k + 1))

theorem chain_run {N1 N2 : ℕ} {T : ℕ → Half} (HT : Chain N1 N2 T) (n : ℕ) :
    ∀ k, (k + n ≤ N1 ∨ (N1 < k ∧ k + n ≤ N1 + 1 + N2)) → VisitN n (T k) (T (k + n)) := by
  induction n with
  | zero => intro k _; exact VisitN.zero _
  | succ n ih =>
    intro k hc
    have h1 : Visit (T k) (T (k + 1)) := by
      rcases hc with hc | ⟨hc1, hc2⟩
      · exact HT.lo k (by omega)
      · exact HT.hi k hc1 (by omega)
    have h2 := ih (k + 1) (by omega)
    rw [show k + 1 + n = k + (n + 1) by omega] at h2
    exact VisitN.succ h1 h2

theorem evStep_sound {N1 N2 : ℕ} {T : ℕ → Half} (HT : Chain N1 N2 T)
    (rec : ℕ → List (Fin 2) → ℕ → Option (List (Fin 2) × ℕ))
    (Hrec : ∀ n c k c' k', rec n c k = some (c', k') → VisitN n (c +> T k) (c' +> T k'))
    (n : ℕ) (c : List (Fin 2)) (k : ℕ) (c' : List (Fin 2)) (k' : ℕ)
    (h : evStep N1 N2 rec n c k = some (c', k')) : VisitN n (c +> T k) (c' +> T k') := by
  unfold evStep at h
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hn
    exact VisitN.zero _
  rw [ite_eq_right hn] at h
  obtain ⟨n1, rfl⟩ : ∃ n1, n = n1 + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  by_cases hnil : c = []
  · rw [ite_eq_left hnil] at h
    subst hnil
    split_ifs at h with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact chain_run HT _ k hcond
  rw [ite_eq_right hnil] at h
  by_cases h110 : c = [1, 1, 0]
  · rw [ite_eq_left h110] at h
    subst h110
    split_ifs at h with hcond
    obtain ⟨hk, hN2⟩ := hcond
    subst hk
    exact VisitN.succ (HT.mid hN2) (Hrec _ _ _ _ _ h)
  rw [ite_eq_right h110] at h
  cases hs1 : strip cD c with
  | some r =>
    simp only [hs1] at h
    rw [strip_ok _ _ _ hs1]
    cases hr : rec (2 * (n1 + 1)) r k with
    | none => simp [hr] at h
    | some v =>
      obtain ⟨r', k''⟩ := v
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [app_assoc', app_assoc']
      exact vn_dbl _ (Hrec _ _ _ _ _ hr)
  | none =>
  simp only [hs1] at h
  cases hs2 : strip [1, 1, 0, 1, 1, 0, 0] c with
  | some r =>
    simp only [hs2] at h
    rw [strip_ok _ _ _ hs2]
    cases hr1 : rec 1 r k with
    | none => simp [hr1] at h
    | some v1 =>
      obtain ⟨s1, k1⟩ := v1
      simp only [hr1] at h
      split at h
      · rename_i s2 k2 hr2
        have E1 := (Hrec _ _ _ _ _ hr1).one_inv
        have E2 : Visit ([1, 1, 0] +> (s1 +> T k1)) (s2 +> T k2) := (Hrec _ _ _ _ _ hr2).one_inv
        have E3 : VisitN n1 ([1, 1, 0, 0] +> (s2 +> T k2)) (c' +> T k') := Hrec _ _ _ _ _ h
        rw [app_assoc']
        exact VisitN.succ (r7 E1 E2) E3
      · simp at h
  | none =>
  simp only [hs2] at h
  cases hs3 : strip cO c with
  | some r =>
    simp only [hs3] at h
    rw [strip_ok _ _ _ hs3]
    cases hr : rec ((n1 + 1) / 2) r k with
    | none => simp [hr] at h
    | some v =>
      obtain ⟨r', k''⟩ := v
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have E := Hrec _ _ _ _ _ hr
      by_cases hpar : (n1 + 1) % 2 = 1
      · rw [ite_eq_left hpar, app_assoc', app_assoc']
        rw [show n1 + 1 = 2 * ((n1 + 1) / 2) + 1 by omega]
        exact vn_o_odd E
      · rw [ite_eq_right hpar, app_assoc', app_assoc']
        rw [show n1 + 1 = 2 * ((n1 + 1) / 2) by omega]
        exact vn_o_even E
  | none =>
  simp only [hs3] at h
  cases hs4 : strip [0, 1] c with
  | some r =>
    simp only [hs4] at h
    rw [strip_ok _ _ _ hs4]
    have E : VisitN n1 ([0, 0] +> (r +> T k)) (c' +> T k') := Hrec _ _ _ _ _ h
    rw [app_assoc']
    exact VisitN.succ (r1 _) E
  | none =>
  simp only [hs4] at h
  cases hs5 : strip [0, 0, 0] c with
  | some r =>
    simp only [hs5] at h
    rw [strip_ok _ _ _ hs5]
    have E : VisitN n1 ([0, 1, 1] +> (r +> T k)) (c' +> T k') := Hrec _ _ _ _ _ h
    rw [app_assoc']
    exact VisitN.succ (r2 _) E
  | none =>
  simp only [hs5] at h
  cases hs6 : strip cI c with
  | some r =>
    simp only [hs6] at h
    rw [strip_ok _ _ _ hs6]
    cases hr : rec ((n1 + 1 + 1) / 2) r k with
    | none => simp [hr] at h
    | some v =>
      obtain ⟨r', k''⟩ := v
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have E := Hrec _ _ _ _ _ hr
      by_cases hpar : (n1 + 1) % 2 = 1
      · rw [ite_eq_left hpar, app_assoc', app_assoc']
        rw [show (n1 + 1 + 1) / 2 = (n1 + 1) / 2 + 1 by omega] at E
        rw [show n1 + 1 = 2 * ((n1 + 1) / 2) + 1 by omega]
        exact vn_i_odd E
      · rw [ite_eq_right hpar, app_assoc', app_assoc']
        rw [show n1 + 1 = 2 * ((n1 + 1 + 1) / 2) by omega]
        exact vn_i_even E
  | none =>
  simp only [hs6] at h
  cases hs7 : strip cP c with
  | some r =>
    simp only [hs7] at h
    rw [strip_ok _ _ _ hs7]
    cases hr1 : rec 1 r k with
    | none => simp [hr1] at h
    | some v1 =>
      obtain ⟨s1, k1⟩ := v1
      simp only [hr1] at h
      have E1 := (Hrec _ _ _ _ _ hr1).one_inv
      have E2 : VisitN n1 ([0, 1, 1, 0, 0] +> (s1 +> T k1)) (c' +> T k') := Hrec _ _ _ _ _ h
      rw [app_assoc']
      exact VisitN.succ (r5 E1) E2
  | none =>
  simp only [hs7] at h
  cases hs8 : strip [0, 0, 1, 1, 1, 0, 0] c with
  | some r =>
    simp only [hs8] at h
    rw [strip_ok _ _ _ hs8]
    cases hr1 : rec 1 r k with
    | none => simp [hr1] at h
    | some v1 =>
      obtain ⟨s1, k1⟩ := v1
      simp only [hr1] at h
      have E1 := (Hrec _ _ _ _ _ hr1).one_inv
      have E2 : VisitN n1 ([0, 1, 1, 0, 1, 1, 0] +> (s1 +> T k1)) (c' +> T k') := Hrec _ _ _ _ _ h
      rw [app_assoc']
      exact VisitN.succ (r6 E1) E2
  | none =>
  simp [hs8] at h

theorem ev_sound {N1 N2 : ℕ} {T : ℕ → Half} (HT : Chain N1 N2 T) (fuel : ℕ) :
    ∀ n c k c' k', ev N1 N2 fuel n c k = some (c', k') → VisitN n (c +> T k) (c' +> T k') := by
  induction fuel with
  | zero => intro n c k c' k' h; simp [ev] at h
  | succ fuel ih =>
    intro n c k c' k' h
    exact evStep_sound HT _ ih n c k c' k' h

theorem round_top {X Y : Half} (H : Visit X Y) : (top X) [tm]⊢⁺ top ((0 : Fin 2) >> Y) := by
  have h1 := H ([1, 1, 1] +> default)
  have h2 := hround Y default
  have e1 : ([1, 1, 1, 0, 0] : List (Fin 2)) +> (default : Half) = [1, 1, 1] +> default := by
    simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
  have e2 : ([1, 1, 1, 0] : List (Fin 2)) +> (default : Half) = [1, 1, 1] +> default := by
    simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
  rw [e1, e2] at h2
  exact ReachesStar.trans_plus h1 h2

def repP : ℕ → Half → Half
  | 0, X => X
  | m + 1, X => cP +> repP m X

def repP' : ℕ → Half → Half
  | 0, X => X
  | m + 1, X => [0, 1, 1, 0, 0] +> repP' m X

theorem repP_shift (m : ℕ) (X : Half) : repP m (cP +> X) = repP (m + 1) X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change cP +> repP m (cP +> X) = cP +> repP (m + 1) X
    rw [ih]

theorem cons_rep (m : ℕ) (Y : Half) : (0 : Fin 2) >> repP' m Y = repP m ((0 : Fin 2) >> Y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (0 : Fin 2) >> ([0, 1, 1, 0, 0] +> repP' m Y) = cP +> repP m ((0 : Fin 2) >> Y)
    rw [← ih]
    rfl

theorem visit_rep (m : ℕ) : ∀ {X Y : Half}, Visit X Y → Visit (repP m X) (repP' m Y) := by
  induction m with
  | zero => intro X Y h; exact h
  | succ m ih => intro X Y h; exact r5 (ih h)

theorem repP_flatten (m : ℕ) (X : Half) : repP m X = (List.replicate m cP).flatten +> X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change cP +> repP m X = (cP ++ (List.replicate m cP).flatten) +> X
    rw [ih, app_assoc']

section Eval

variable {N1 N2 : ℕ} {T : ℕ → Half}

theorem reach_evR (HT : Chain N1 N2 T) (m : ℕ) {x y : List (Fin 2) × ℕ}
    (h : evR N1 N2 x = some y) :
    (top (repP m (x.1 +> T x.2))) [tm]⊢⁺ top (repP m (y.1 +> T y.2)) := by
  unfold evR at h
  cases he : ev N1 N2 1000 1 x.1 x.2 with
  | none => simp [he] at h
  | some z =>
    obtain ⟨c', k'⟩ := z
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst h
    have hv := (ev_sound HT 1000 1 x.1 x.2 c' k' he).one_inv
    have R := round_top (visit_rep m hv)
    rw [cons_rep] at R
    exact R

theorem reach_evRn (HT : Chain N1 N2 T) (m : ℕ) : ∀ (j : ℕ) (x z : List (Fin 2) × ℕ),
    evRn N1 N2 (j + 1) x = some z →
    (top (repP m (x.1 +> T x.2))) [tm]⊢⁺ top (repP m (z.1 +> T z.2)) := by
  intro j
  induction j with
  | zero =>
    intro x z h
    rw [evRn] at h
    cases hy : evR N1 N2 x with
    | none => simp [hy] at h
    | some y =>
      simp only [hy, Option.bind_some, evRn, Option.some.injEq] at h
      subst h
      exact reach_evR HT m hy
  | succ j ih =>
    intro x z h
    rw [evRn] at h
    cases hy : evR N1 N2 x with
    | none => simp [hy] at h
    | some y =>
      simp only [hy, Option.bind_some] at h
      exact ReachesPlus.trans (reach_evR HT m hy) (ih y z h)

end Eval

/-! ## Four rounds -/

def glue (N1 : ℕ) (f1 f2 : ℕ → Half) (k : ℕ) : Half := if k ≤ N1 then f1 k else f2 (k - (N1 + 1))

def Epoch (N1 N2 : ℕ) (B0 B1 : Half) : Prop :=
  ∃ X Lt, VisitN N1 B0 X ∧ Visit ([1, 1, 0] +> X) (cD +> Lt) ∧ VisitN N2 Lt B1

theorem epoch {N1 N2 : ℕ} {F0 : List (Fin 2)}
    (hrun : evRn N1 N2 4 (F0, 0) = some (cP ++ F0, N1 + 1 + N2)) (m : ℕ) {B0 B1 : Half}
    (hE : Epoch N1 N2 B0 B1) : (top (repP m (F0 +> B0))) [tm]⊢⁺ top (repP (m + 1) (F0 +> B1)) := by
  obtain ⟨X, Lt, E1, E2, E3⟩ := hE
  obtain ⟨f1, F10, F1n, F1s⟩ := VisitN.seq _ E1
  obtain ⟨f2, F20, F2n, F2s⟩ := VisitN.seq _ E3
  have HT : Chain N1 N2 (glue N1 f1 f2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simp only [glue, ite_eq_left hk.le, ite_eq_left (show k + 1 ≤ N1 by omega)]
      exact F1s k hk
    · intro _
      simp only [glue, ite_eq_left (le_refl N1), ite_eq_right (show ¬ (N1 + 1 ≤ N1) by omega),
        Nat.sub_self]
      rw [F1n, F20]
      exact E2
    · intro k hk1 hk2
      simp only [glue, ite_eq_right (show ¬ (k ≤ N1) by omega),
        ite_eq_right (show ¬ (k + 1 ≤ N1) by omega)]
      rw [show k + 1 - (N1 + 1) = (k - (N1 + 1)) + 1 by omega]
      exact F2s _ (by omega)
  have R := reach_evRn HT m 3 _ _ hrun
  have T0 : glue N1 f1 f2 0 = B0 := by simp only [glue, ite_eq_left (Nat.zero_le N1)]; exact F10
  have Tend : glue N1 f1 f2 (N1 + 1 + N2) = B1 := by
    simp only [glue, ite_eq_right (show ¬ (N1 + 1 + N2 ≤ N1) by omega)]
    rw [show N1 + 1 + N2 - (N1 + 1) = N2 by omega]
    exact F2n
  simp only at R
  rw [T0, Tend, app_assoc', repP_shift] at R
  exact R

/-! ## Computations -/

def Fc : List (Fin 2) := [
  0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0,
  0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1,
  0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0]

/-- The counter at top-level visit 48, as a word. -/
def W12 : List Letter := [
  .o, .d, .d, .o, .d, .d, .d, .d, .d, .o, .d, .d, .o, .o, .d, .d, .o, .d, .o, .o, .d, .o, .d, .o,
  .d, .d, .d, .o, .d, .d, .o, .d, .o, .o, .o, .d, .d, .d, .d, .o, .d, .o, .d, .d, .o, .d, .o, .d,
  .d, .d, .d, .d, .o, .d, .d, .o, .d, .o, .i, .i, .d, .o, .i, .o, .i, .i, .i, .d, .d, .o, .i, .i,
  .i, .i, .i, .i, .i, .i, .o, .o, .o, .i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .o, .i, .i, .i]

theorem front_run : evRn 2047 253952 4 (Fc, 0) = some (cP ++ Fc, 2047 + 1 + 253952) := by
  decide +kernel

def base_in : List (Fin 2) := [0, 0, 1, 1, 1] ++ List.replicate 604 0

def base_pre : List (Fin 2) := (List.replicate 11 cP).flatten ++ (Fc ++ encl W12)

def base_out : List (Fin 2) := base_pre ++ List.replicate 128 0

theorem base_run : evRn 0 0 44 (base_in, 1) = some (base_out, 1) := by
  decide +kernel

theorem chain_blank : Chain 0 0 (fun _ => default) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; omega
  · intro h; omega
  · intro k hk1 hk2; omega

theorem base_reach :
    (init [] : Cfg (Fin 2) (Fin 6)) [tm]⊢* top (repP 11 (Fc +> enc W12 default)) := by
  refine ReachesStar.trans hstart ?_
  apply ReachesPlus.to_star
  have R := reach_evRn chain_blank 0 43 _ _ base_run
  have e1 : base_in +> (default : Half) = [0, 0, 1, 1, 1] +> default := by
    unfold base_in
    exact app_zeros _ _
  have e2 : base_out +> (default : Half) = repP 11 (Fc +> enc W12 default) := by
    unfold base_out
    rw [app_zeros]
    unfold base_pre
    rw [app_assoc', app_assoc', repP_flatten, enc_encl]
  simp only [repP] at R
  rw [e1, e2] at R
  exact R

/-! ## The first six words -/

def T12 : List Letter := padv 2047 W12
def T13 : List Letter := advance T12
def T14 : List Letter := advance T13
def T15 : List Letter := advance T14
def T16 : List Letter := advance T15

def Good (T : List Letter) : Prop :=
  T = T12 ∨ T = T13 ∨ T = T14 ∨ T = T15 ∨ T = T16 ∨ Inv T

theorem inv17 : Inv (advance T16) := by
  refine ⟨⟨((advance T16).drop 80).take 225, by decide +kernel⟩, 60, by decide +kernel,
    by decide +kernel⟩

theorem good_step (T : List Letter) (h : Good T) : safeb a0 T = true ∧ Good (advance T) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | h
  · exact ⟨by decide +kernel, Or.inr (Or.inl rfl)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr inv17))))⟩
  · obtain ⟨h1, h2⟩ := closure T h
    exact ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))⟩

/-! ## The machine does not halt -/

public section

/-- The machine `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target := by
  rw [target_eq_tm]
  obtain ⟨Y, HV, HR⟩ := padv_ok W12 2047
  refine IsNotHalt.of_reachesPlus_invariant
    (P := fun c => ∃ m B0 T X, c = top (repP m (Fc +> B0)) ∧ VisitN 2047 B0 X ∧ Rep T X ∧ Good T)
    base_reach ⟨11, enc W12 default, T12, Y, rfl, HV, HR, Or.inl rfl⟩ ?_
  rintro c ⟨m, B0, T, X, rfl, HV, HR, HG⟩
  obtain ⟨Hs, HG'⟩ := good_step T HG
  obtain ⟨H, Lt, R', -, -, I3, I4, I5⟩ := visit_main T a0 X HR Hs
  rw [show (a0 - 3).toNat = 253952 + 2047 by decide +kernel] at I4
  obtain ⟨B1, I4, I6⟩ := VisitN.split _ I4
  exact ⟨top (repP (m + 1) (Fc +> B1)), epoch front_run m ⟨X, Lt, HV, I3, I4⟩,
    m + 1, B1, advance T, R', rfl, I6, I5, HG'⟩

end

end BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA
