/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BusyBeaver.Basic
public import BusyBeaver.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` does not halt

A visit `Visit X Y` of a left half tape `X` starts in state `F` on the first cell of `X` and
ends in state `B` one cell to the right, with `X` replaced by `Y` and everything to the right
untouched. Seven local rules (`r1` .. `r7`) express visits of longer half tapes through visits of
shorter ones. With the 4-cell letters `D = 1100`, `o = 0110`, `i = 0010`, a visit acts on a
word over `{o, i}` as a binary increment, and `V (D X) = D (V (V X))`.

At the top level the tape is `X <F] 111` and one round maps `X` to `0 (V X)` (`hround`). With
`P = 00110` and a fixed 90-cell front `Fc`, four rounds map `P^m Fc B` to `P^(m+1) Fc B'`, where
`S = V^2047 B`, `V (110 S) = D L` and `B' = V^253952 L` (`epoch`; the rounds are run by the
evaluator `ev`).

A half tape is represented by a word over `{D, o, i}` in which each `D` also records one pending
visit of the rest (`Rep`). `visit_main` shows that if `T` represents `S` and the integer
rewriting `paint`/`lastA` started at `a` keeps `a ≥ 7` at every cut (`safeb`), then
`V (110 S) = D L` exists and `V^(a-3) L` is represented by the rewritten word followed by the
binary digits of the last integer. Starting each epoch at `a = 256002` gives the word map
`advance`.

The first five words `T12` .. `T16` are safe by computation. From the sixth on the words
satisfy `Inv`: a fixed prefix of 80 letters, a fixed suffix of 32 letters and a linear balance
condition, which is closed under `advance` and implies safety (`closure`).
-/

open Relation Turing BusyBeaver SixState

namespace BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE

@[expose] public section

/-- Machine `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` (Turing machine transition table). -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE"

/-- Target machine on `Fin 2 → Fin 6`. -/
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

end

/-- Transition function for `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE`. -/
private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

private theorem target_tm_eq_target : target_tm = target := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

local macro "tm_step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default]
  apply step_stepStar_stepPlus (by rfl)
  try simp only [Turing.Tape.move, Tape.write, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head,
    default_tail]))

local macro "tm_finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, multiStep_zero]
  try rfl))

/-! ## Visits and the local rules -/

/-- A left half tape. -/
private abbrev Side := ListBlank (Fin 2)

/-- A visit of the left half tape `X`: from the head on its first cell in state `F` to the head
one cell to the right in state `B`, leaving `Y`. -/
private def Visit (X Y : Side) : Prop :=
  ∀ r : Side, (X <{{F}} r) [target_tm]⊢* (Y {{B}}> r)

private theorem r1 (X : Side) : Visit ([0, 1] +> X) ([0, 0] +> X) := by
  intro r; iterate 3 tm_step
  tm_finish

private theorem r2 (X : Side) : Visit ([0, 0, 0] +> X) ([0, 1, 1] +> X) := by
  intro r; iterate 5 tm_step
  tm_finish

private theorem r3 {X Y : Side} (H : Visit X Y) :
    Visit ([0, 0, 1, 0] +> X) ([0, 1, 1, 0] +> Y) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{F}} ([1, 1, 0, 1] +> r)) ?_ (ReachesStar.trans (H _) ?_)
  · iterate 6 tm_step
    tm_finish
  · iterate 6 tm_step
    tm_finish

private theorem r4 {X Y Z : Side} (H1 : Visit X Y) (H2 : Visit Y Z) :
    Visit ([1, 1, 0, 0] +> X) ([1, 1, 0, 0] +> Z) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{F}} ([1, 1, 0, 0] +> r)) ?_ (ReachesStar.trans (H1 _) ?_)
  · iterate 8 tm_step
    tm_finish
  refine ReachesStar.trans (c₂ := Y <{{F}} ([1, 1, 1, 0] +> r)) ?_ (ReachesStar.trans (H2 _) ?_)
  · iterate 9 tm_step
    tm_finish
  · iterate 6 tm_step
    tm_finish

private theorem r5 {X Y : Side} (H : Visit X Y) :
    Visit ([0, 0, 1, 1, 0] +> X) ([0, 1, 1, 0, 0] +> Y) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{F}} ([1, 1, 1, 0, 1] +> r)) ?_
    (ReachesStar.trans (H _) ?_)
  · iterate 5 tm_step
    tm_finish
  · iterate 7 tm_step
    tm_finish

private theorem r6 {X Y : Side} (H : Visit X Y) :
    Visit ([0, 0, 1, 1, 1, 0, 0] +> X) ([0, 1, 1, 0, 1, 1, 0] +> Y) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{F}} ([1, 1, 0, 1, 1, 0, 1] +> r)) ?_
    (ReachesStar.trans (H _) ?_)
  · iterate 11 tm_step
    tm_finish
  · iterate 11 tm_step
    tm_finish

private theorem r7 {X Y Z : Side} (H1 : Visit X Y) (H2 : Visit ([1, 1, 0] +> Y) Z) :
    Visit ([1, 1, 0, 1, 1, 0, 0] +> X) ([1, 1, 0, 0] +> Z) := by
  intro r
  refine ReachesStar.trans (c₂ := X <{{F}} ([1, 1, 0, 1, 1, 0, 0] +> r)) ?_
    (ReachesStar.trans (H1 _) ?_)
  · iterate 13 tm_step
    tm_finish
  refine ReachesStar.trans (c₂ := ([1, 1, 0] +> Y) <{{F}} ([1, 1, 1, 0] +> r)) ?_
    (ReachesStar.trans (H2 _) ?_)
  · rw [← Turing.ListBlank.cons_head_tail Y]
    generalize Y.head = y
    generalize Y.tail = Y'
    match y with
    | 0 =>
      iterate 14 tm_step
      tm_finish
    | 1 =>
      iterate 14 tm_step
      tm_finish
  · iterate 6 tm_step
    tm_finish

private theorem hround (Y Z : Side) :
    (Y {{B}}> ([1, 1, 1, 0, 0] +> Z)) [target_tm]⊢⁺
      (((0 : Fin 2) >> Y) <{{F}} ([1, 1, 1, 0] +> Z)) := by
  iterate 10 tm_step
  tm_finish

private theorem hstart :
    (init []) [target_tm]⊢*
      (([0, 0, 1, 1, 1] +> (default : Side)) <{{F}} ([1, 1, 1] +> (default : Side))) := by
  rw [init_nil]
  iterate 48 tm_step
  tm_finish

/-! ## Words and the carry -/

/-- The three 4-cell letters `D = 1100`, `o = 0110`, `i = 0010`. -/
private inductive Letter
  | d
  | o
  | i
  deriving DecidableEq

private def carry (a : ℤ) : Letter → ℤ
  | .d => 2 * a - 2
  | .o => 2 * a
  | .i => (a - 1) / 2

private def mark (a : ℤ) : Letter → Letter
  | .i => if a % 2 = 1 then .o else .i
  | _ => .d

private def lastA (a : ℤ) : List Letter → ℤ
  | [] => a
  | t :: w => lastA (carry a t) w

private def paint (a : ℤ) : List Letter → List Letter
  | [] => []
  | t :: w => mark a t :: paint (carry a t) w

private def safeb (a : ℤ) : List Letter → Bool
  | [] => decide (7 ≤ a)
  | t :: w => decide (7 ≤ a) && safeb (carry a t) w

private def turn (a : ℤ) : Letter → ℕ
  | .i => if a % 2 = 1 then 1 else 0
  | _ => 0

private def turns (a : ℤ) : List Letter → ℕ
  | [] => 0
  | t :: w => turn a t + turns (carry a t) w

/-- Binary digits of `n`, lowest first, without the leading one (`f` is fuel). -/
private def bitsF : ℕ → ℕ → List Letter
  | 0, _ => []
  | f + 1, n => if n ≤ 1 then [] else (if n % 2 = 1 then .i else .o) :: bitsF f (n / 2)

private def bitsZ (a : ℤ) : List Letter := bitsF a.toNat a.toNat

/-- The lowest `k` binary digits of `r`. -/
private def low : ℕ → ℤ → List Letter
  | 0, _ => []
  | k + 1, r => (if r % 2 = 1 then .i else .o) :: low k (r / 2)

private theorem safeb_nil (a : ℤ) : safeb a [] = true ↔ 7 ≤ a := by
  simp [safeb]

private theorem safeb_cons (a : ℤ) (t : Letter) (w : List Letter) :
    safeb a (t :: w) = true ↔ 7 ≤ a ∧ safeb (carry a t) w = true := by
  simp [safeb]

private theorem safeb_head {a : ℤ} {w : List Letter} (h : safeb a w = true) : 7 ≤ a := by
  cases w with
  | nil => exact (safeb_nil a).1 h
  | cons t w => exact ((safeb_cons a t w).1 h).1

private theorem lastA_append (a : ℤ) (u v : List Letter) :
    lastA a (u ++ v) = lastA (lastA a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons t u ih => exact ih _

private theorem paint_append (a : ℤ) (u v : List Letter) :
    paint a (u ++ v) = paint a u ++ paint (lastA a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons t u ih => simp only [List.cons_append, paint, lastA, ih]

private theorem turns_append (a : ℤ) (u v : List Letter) :
    turns a (u ++ v) = turns a u + turns (lastA a u) v := by
  induction u generalizing a with
  | nil => simp [turns, lastA]
  | cons t u ih => simp only [List.cons_append, turns, lastA, ih]; omega

private theorem safeb_append {a : ℤ} {u v : List Letter} (h : safeb a (u ++ v) = true) :
    safeb a u = true ∧ safeb (lastA a u) v = true := by
  induction u generalizing a with
  | nil => exact ⟨(safeb_nil a).2 (safeb_head h), h⟩
  | cons t u ih =>
    rw [List.cons_append, safeb_cons] at h
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨(safeb_cons a t u).2 ⟨h.1, h1⟩, h2⟩

/-! ## Integer state `(q, p, x)`: scale `p / q` and balance `x / q` -/

private structure St where
  q : ℤ
  p : ℤ
  x : ℤ

private def stp (s : St) : Letter → St
  | .d => ⟨s.q, 2 * s.p, 2 * s.x⟩
  | .o => ⟨s.q, 2 * s.p, 2 * s.x - 2 * s.q⟩
  | .i => ⟨2 * s.q, s.p, s.x - 4 * s.q⟩

private def run (s : St) : List Letter → St
  | [] => s
  | t :: w => run (stp s t) w

private theorem run_append (s : St) (u v : List Letter) : run s (u ++ v) = run (run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons t u ih => exact ih _

private theorem stp_q_pos {s : St} (t : Letter) (h : 0 < s.q) : 0 < (stp s t).q := by
  cases t <;> simp only [stp] <;> omega

private theorem run_q_pos (w : List Letter) : ∀ s : St, 0 < s.q → 0 < (run s w).q := by
  induction w with
  | nil => intro s h; exact h
  | cons t w ih => intro s h; exact ih _ (stp_q_pos t h)

private theorem x_pos_back (w : List Letter) :
    ∀ s : St, 0 < s.q → 0 < (run s w).x → 0 < s.x := by
  induction w with
  | nil => intro s _ h; exact h
  | cons t w ih =>
    intro s hq hx
    have h1 := ih _ (stp_q_pos t hq) hx
    cases t <;> simp only [stp] at h1 <;> omega

private theorem half_bounds (a : ℤ) : a - 2 ≤ 2 * ((a - 1) / 2) ∧ 2 * ((a - 1) / 2) ≤ a - 1 := by
  omega

private theorem safe_of_bal (w : List Letter) : ∀ (a : ℤ) (s : St), 0 < s.q → 0 < (run s w).x →
    7 ≤ a → 5 * s.x + 2 * s.q ≤ a * s.q → safeb a w = true := by
  induction w with
  | nil => intro a s _ _ ha _; exact (safeb_nil a).2 ha
  | cons t w ih =>
    intro a s hq hx ha hb
    refine (safeb_cons a t w).2 ⟨ha, ?_⟩
    have hx1 : 0 < (stp s t).x := x_pos_back w (stp s t) (stp_q_pos t hq) hx
    refine ih _ (stp s t) (stp_q_pos t hq) hx ?_ ?_
    · cases t with
      | d => simp only [carry]; omega
      | o => simp only [carry]; omega
      | i =>
        simp only [stp] at hx1
        simp only [carry]
        have h22 : 22 < a := by
          by_contra hc
          have hc := not_lt.mp hc
          nlinarith [mul_le_mul_of_nonneg_right hc hq.le]
        omega
    · cases t with
      | d => simp only [carry, stp]; nlinarith
      | o => simp only [carry, stp]; nlinarith
      | i =>
        simp only [carry, stp] at hx1 ⊢
        have h2 := (half_bounds a).1
        nlinarith [mul_le_mul_of_nonneg_right h2 hq.le]

/-- The fixed part `8388378848` of the last carry. -/
private def bconst : ℤ := 8388378848

private theorem lower (w : List Letter) : ∀ (a : ℤ) (s : St), 0 < s.q → safeb a w = true →
    bconst * s.p + s.x + 2 * s.q ≤ a * s.q →
    bconst * (run s w).p + (run s w).x + 2 * (run s w).q ≤ lastA a w * (run s w).q := by
  induction w with
  | nil => intro a s _ _ hb; exact hb
  | cons t w ih =>
    intro a s hq hs hb
    rw [safeb_cons] at hs
    refine ih _ _ (stp_q_pos t hq) hs.2 ?_
    cases t with
    | d => simp only [carry, stp]; nlinarith
    | o => simp only [carry, stp]; nlinarith
    | i =>
      simp only [carry, stp]
      have h2 := (half_bounds a).1
      nlinarith [mul_le_mul_of_nonneg_right h2 hq.le]

private theorem upper (w : List Letter) : ∀ (a : ℤ) (s : St), 0 < s.q → safeb a w = true →
    a * s.q < (bconst + 1) * s.p →
    lastA a w * (run s w).q < (bconst + 1) * (run s w).p := by
  induction w with
  | nil => intro a s _ _ hb; exact hb
  | cons t w ih =>
    intro a s hq hs hb
    rw [safeb_cons] at hs
    refine ih _ _ (stp_q_pos t hq) hs.2 ?_
    cases t with
    | d => simp only [carry, stp]; nlinarith
    | o => simp only [carry, stp]; nlinarith
    | i =>
      simp only [carry, stp]
      have h2 := (half_bounds a).2
      nlinarith [mul_le_mul_of_nonneg_right h2 hq.le]

/-- Old word read from `s`, painted word read from `u`; `f = 2^(turns so far)`. -/
private theorem amplify (w : List Letter) : ∀ (a : ℤ) (s u : St) (f : ℤ), 0 < u.q → 1 ≤ f →
    safeb a w = true → s.q = f * u.q → u.p = f * s.p →
    f * (s.x + a * s.q - bconst * s.p - 2 * s.q) ≤ 2 * u.x →
    (run s w).q = f * 2 ^ turns a w * (run u (paint a w)).q ∧
    (run u (paint a w)).p = f * 2 ^ turns a w * (run s w).p ∧
    f * 2 ^ turns a w *
      ((run s w).x + lastA a w * (run s w).q - bconst * (run s w).p - 2 * (run s w).q)
      ≤ 2 * (run u (paint a w)).x := by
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
      rw [hq]
      have h1 : u.q ≤ f * u.q := le_mul_of_one_le_left hu.le hf
      have h2 : f * u.q ≤ f * (f * u.q) := le_mul_of_one_le_left (by linarith) hf
      linarith
    cases t with
    | d =>
      simp only [paint, mark, turns, turn, lastA, run, zero_add]
      exact ih _ (stp s .d) (stp u .d) f (stp_q_pos _ hu) hf hs
        (by simp only [stp]; exact hq) (by simp only [stp]; rw [hp]; ring)
        (by simp only [carry, stp]; nlinarith)
    | o =>
      simp only [paint, mark, turns, turn, lastA, run, zero_add]
      exact ih _ (stp s .o) (stp u .d) f (stp_q_pos _ hu) hf hs
        (by simp only [stp]; exact hq) (by simp only [stp]; rw [hp]; ring)
        (by simp only [carry, stp]; nlinarith)
    | i =>
      by_cases ho : a % 2 = 1
      · simp only [paint, mark, turns, turn, lastA, run, carry, ho, ite_true]
        have hc : a = 2 * ((a - 1) / 2) + 1 := by omega
        obtain ⟨h1, h2, h3⟩ := ih ((a - 1) / 2) (stp s .i) (stp u .o) (2 * f)
          (stp_q_pos _ hu) (by omega) hs
          (by simp only [stp]; rw [hq]; ring) (by simp only [stp]; rw [hp]; ring)
          (by
            simp only [stp]
            set c := (a - 1) / 2
            rw [hc] at hb
            nlinarith)
        refine ⟨?_, ?_, ?_⟩
        · rw [h1, pow_add]; ring
        · rw [h2, pow_add]; ring
        · rw [pow_add]
          calc f * (2 ^ 1 * 2 ^ turns ((a - 1) / 2) w) * _
              = 2 * f * 2 ^ turns ((a - 1) / 2) w * _ := by ring
            _ ≤ _ := h3
      · simp only [paint, mark, turns, turn, lastA, run, carry, ho, ite_false, zero_add]
        have hc : a = 2 * ((a - 1) / 2) + 2 := by omega
        exact ih _ (stp s .i) (stp u .i) f (stp_q_pos _ hu) hf hs
          (by simp only [stp]; rw [hq]; ring) (by simp only [stp]; exact hp)
          (by
            simp only [stp]
            set c := (a - 1) / 2
            rw [hc] at hb
            nlinarith)

private theorem turn_ooii (a : ℤ) : 1 ≤ turns a [.o, .o, .i, .i] := by
  simp only [turns, turn, carry]
  have h : (2 * (2 * a) - 1) / 2 % 2 = 1 := by omega
  simp [h]

private theorem turns_block (a : ℤ) (u : List Letter) : 1 ≤ turns a (u ++ [.o, .o, .i, .i]) := by
  rw [turns_append]
  have := turn_ooii (lastA a u)
  omega

/-! ## Binary digits -/

private theorem bitsF_stable : ∀ (f g n : ℕ), n ≤ f → n ≤ g → bitsF f n = bitsF g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have : n = 0 := by omega
    subst this
    cases g <;> simp [bitsF]
  | succ f ih =>
    intro g n hf hg
    by_cases h1 : n ≤ 1
    · cases g <;> simp [bitsF, h1]
    · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [bitsF, h1, ite_false]
      rw [ih g (n / 2) (by omega) (by omega)]

private theorem bitsZ_one : bitsZ 1 = [] := rfl

private theorem bitsZ_double {x : ℤ} (hx : 0 < x) : bitsZ (2 * x) = .o :: bitsZ x := by
  unfold bitsZ
  have e : (2 * x).toNat = 2 * x.toNat := by omega
  rw [e]
  obtain ⟨f, hf⟩ : ∃ f, 2 * x.toNat = f + 1 := ⟨2 * x.toNat - 1, by omega⟩
  rw [hf, bitsF]
  have h1 : ¬ (f + 1 ≤ 1) := by omega
  have h2 : ¬ ((f + 1) % 2 = 1) := by omega
  have h3 : (f + 1) / 2 = x.toNat := by omega
  simp only [h1, h2, ite_false, h3]
  rw [bitsF_stable f x.toNat x.toNat (by omega) le_rfl]

private theorem bitsZ_sdouble {x : ℤ} (hx : 0 < x) : bitsZ (2 * x + 1) = .i :: bitsZ x := by
  unfold bitsZ
  have e : (2 * x + 1).toNat = 2 * x.toNat + 1 := by omega
  rw [e, bitsF]
  have h1 : ¬ (2 * x.toNat + 1 ≤ 1) := by omega
  have h2 : (2 * x.toNat + 1) % 2 = 1 := by omega
  have h3 : (2 * x.toNat + 1) / 2 = x.toNat := by omega
  simp only [h1, h2, ite_false, ite_true, h3]
  rw [bitsF_stable (2 * x.toNat) x.toNat x.toNat (by omega) le_rfl]

private theorem split_bits (k : ℕ) : ∀ (c r : ℤ), 0 < c → 0 ≤ r → r < 2 ^ k →
    bitsZ (c * 2 ^ k + r) = low k r ++ bitsZ c := by
  induction k with
  | zero =>
    intro c r _ h0 h1
    have : r = 0 := by simp at h1; omega
    subst this
    simp [low]
  | succ k ih =>
    intro c r hc h0 h1
    have hP : 0 < (2 : ℤ) ^ k := by positivity
    have h1' : r < 2 * 2 ^ k := by rw [pow_succ] at h1; linarith
    have hy : 0 < c * 2 ^ k + r / 2 := by
      have := mul_pos hc hP
      omega
    by_cases ho : r % 2 = 1
    · have e : c * 2 ^ (k + 1) + r = 2 * (c * 2 ^ k + r / 2) + 1 := by
        rw [pow_succ]; have : r = 2 * (r / 2) + 1 := by omega
        linarith
      rw [e, bitsZ_sdouble hy, ih c (r / 2) hc (by omega) (by omega)]
      simp [low, ho]
    · have e : c * 2 ^ (k + 1) + r = 2 * (c * 2 ^ k + r / 2) := by
        rw [pow_succ]; have : r = 2 * (r / 2) := by omega
        linarith
      rw [e, bitsZ_double hy, ih c (r / 2) hc (by omega) (by omega)]
      simp [low, ho]

private theorem bal_low (k : ℕ) : ∀ (u : ℤ) (s : St), 0 < s.q → 0 ≤ u →
    (17 * u + 13) * s.q ≤ s.x → 13 * (run s (low k u)).q ≤ (run s (low k u)).x := by
  induction k with
  | zero => intro u s hq hu hb; simp only [low, run]; nlinarith
  | succ k ih =>
    intro u s hq hu hb
    simp only [low, run]
    by_cases ho : u % 2 = 1
    · simp only [ho, ite_true]
      refine ih (u / 2) _ (stp_q_pos _ hq) (by omega) ?_
      simp only [stp]
      have e : u = 2 * (u / 2) + 1 := by omega
      set c := u / 2
      rw [e] at hb
      nlinarith
    · simp only [ho, ite_false]
      refine ih (u / 2) _ (stp_q_pos _ hq) (by omega) ?_
      simp only [stp]
      have e : u = 2 * (u / 2) := by omega
      have hc : 0 ≤ u / 2 := by omega
      set c := u / 2
      rw [e] at hb
      nlinarith

private theorem scale_low (k : ℕ) : ∀ (u : ℤ) (s : St) (j : ℕ), s.p = 2 ^ (k + j) * s.q →
    ∃ j' : ℕ, (run s (low k u)).p = 2 ^ j' * (run s (low k u)).q := by
  induction k with
  | zero => intro u s j h; exact ⟨j, by simpa [low, run] using h⟩
  | succ k ih =>
    intro u s j h
    simp only [low, run]
    by_cases ho : u % 2 = 1
    · simp only [ho, ite_true]
      refine ih (u / 2) _ j ?_
      simp only [stp]
      rw [h, show k + 1 + j = (k + j) + 1 by omega, pow_succ]; ring
    · simp only [ho, ite_false]
      refine ih (u / 2) _ (j + 2) ?_
      simp only [stp]
      rw [h, show k + (j + 2) = (k + 1 + j) + 1 by omega, pow_succ]; ring

/-! ## The invariant and its closure -/

private def a0 : ℤ := 256002
private def s0 : St := ⟨32768, 1, 229152⟩

private def Qw : List Letter := [
  .i, .d, .d, .i, .d, .d, .d, .d, .d, .i, .d, .d, .i, .i, .d, .d, .i, .d, .i, .i, .d, .i, .d, .i,
  .d, .d, .d, .i, .d, .d, .i, .d, .i, .i, .i, .d, .d, .d, .d, .i, .d, .i, .d, .d, .i, .d, .i, .d,
  .d, .d, .d, .d, .i, .d, .d, .i, .d, .i, .d, .i, .d, .i, .d, .d, .i, .i, .d, .d, .d, .i, .d, .d,
  .d, .d, .d, .d, .d, .d, .i, .d]

private def tau : List Letter := [
  .o, .o, .o, .o, .o, .i, .i, .i, .o, .o, .o, .o, .o, .o, .o, .i, .o, .o, .i, .i, .i, .i, .i, .i,
  .i, .i, .o, .o, .i, .i, .i, .i]

private def advance (T : List Letter) : List Letter := paint a0 T ++ bitsZ (lastA a0 T)

private def Inv (T : List Letter) : Prop :=
  (∃ mid, T = Qw ++ mid ++ tau) ∧
  ∃ K : ℕ, (run s0 T).p = 2 ^ K * (run s0 T).q ∧ 4 * (run s0 T).q ≤ (run s0 T).x

private theorem tau_bits : bitsZ bconst = tau := by decide +kernel

private theorem tau_turns (a : ℤ) : 3 ≤ turns a tau := by
  have e : tau = ([.o, .o, .o] ++ [.o, .o, .i, .i]) ++
      (([.i, .o, .o, .o, .o, .o, .o, .o, .i] ++ [.o, .o, .i, .i]) ++
      (([.i, .i, .i, .i, .i, .i] ++ [.o, .o, .i, .i]) ++ [.i, .i])) := rfl
  have e1 := turns_append a ([.o, .o, .o] ++ [.o, .o, .i, .i])
    (([.i, .o, .o, .o, .o, .o, .o, .o, .i] ++ [.o, .o, .i, .i]) ++
      (([.i, .i, .i, .i, .i, .i] ++ [.o, .o, .i, .i]) ++ [.i, .i]))
  have e2 := turns_append (lastA a ([.o, .o, .o] ++ [.o, .o, .i, .i]))
    ([.i, .o, .o, .o, .o, .o, .o, .o, .i] ++ [.o, .o, .i, .i])
    (([.i, .i, .i, .i, .i, .i] ++ [.o, .o, .i, .i]) ++ [.i, .i])
  have e3 := turns_append (lastA (lastA a ([.o, .o, .o] ++ [.o, .o, .i, .i]))
    ([.i, .o, .o, .o, .o, .o, .o, .o, .i] ++ [.o, .o, .i, .i]))
    ([.i, .i, .i, .i, .i, .i] ++ [.o, .o, .i, .i]) [.i, .i]
  rw [e]
  have h1 := turns_block a [.o, .o, .o]
  have h2 := turns_block (lastA a ([.o, .o, .o] ++ [.o, .o, .i, .i]))
    [.i, .o, .o, .o, .o, .o, .o, .o, .i]
  have h3 := turns_block (lastA (lastA a ([.o, .o, .o] ++ [.o, .o, .i, .i]))
    ([.i, .o, .o, .o, .o, .o, .o, .o, .i] ++ [.o, .o, .i, .i])) [.i, .i, .i, .i, .i, .i]
  omega

private theorem run_tau (s : St) :
    run s tau = ⟨65536 * s.q, 65536 * s.p, 65536 * s.x - 553344 * s.q⟩ := by
  obtain ⟨q, p, x⟩ := s
  simp only [tau, run, stp, St.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

private theorem Qw_paint : paint a0 Qw = Qw := by decide +kernel

private theorem Qw_upper : lastA a0 Qw * (run s0 Qw).q < (bconst + 1) * (run s0 Qw).p := by
  decide +kernel

private theorem closure (T : List Letter) (hT : Inv T) :
    safeb a0 T = true ∧ Inv (advance T) := by
  obtain ⟨⟨mid, ET⟩, K, Hp, Hx⟩ := hT
  have Hq0 : 0 < s0.q := by decide
  have Hqe : 0 < (run s0 T).q := run_q_pos T s0 Hq0
  have Hsafe : safeb a0 T = true :=
    safe_of_bal T a0 s0 Hq0 (by omega) (by decide) (by decide)
  refine ⟨Hsafe, ?_⟩
  have Hlow := lower T a0 s0 Hq0 Hsafe (by decide)
  have Hup : lastA a0 T * (run s0 T).q < (bconst + 1) * (run s0 T).p := by
    have Hs := Hsafe
    rw [ET, List.append_assoc] at Hs ⊢
    obtain ⟨_, Hs2⟩ := safeb_append Hs
    rw [lastA_append, run_append]
    exact upper _ _ _ (run_q_pos _ _ Hq0) Hs2 Qw_upper
  set A := lastA a0 T with hA
  set q := (run s0 T).q with hq
  set PK : ℤ := 2 ^ K with hPK
  have HPK : 0 < PK := by positivity
  set r := A - bconst * PK with hr
  have Hr6 : 6 ≤ r := by
    rw [Hp] at Hlow
    by_contra hc
    have hc := not_le.mp hc
    have : r * q ≤ 5 * q := mul_le_mul_of_nonneg_right (by omega) Hqe.le
    simp only [hr] at this
    nlinarith
  have HrP : r < PK := by
    rw [Hp] at Hup
    by_contra hc
    have hc := not_lt.mp hc
    have : PK * q ≤ r * q := mul_le_mul_of_nonneg_right hc Hqe.le
    simp only [hr] at this
    nlinarith
  -- the painted word
  obtain ⟨Hq', Hp', Hamp⟩ := amplify T a0 s0 s0 1 Hq0 le_rfl Hsafe (by ring) (by ring)
    (by simp only [bconst, a0, s0]; norm_num)
  rw [← hA] at Hamp
  set c := turns a0 T with hc
  have Hc : 3 ≤ c := by
    rw [hc, ET, turns_append]
    have := tau_turns (lastA a0 (Qw ++ mid))
    omega
  set Fv : ℤ := 2 ^ c with hFv
  have HFv : 8 ≤ Fv := by
    rw [hFv]
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) Hc
  set ue := run s0 (paint a0 T) with hue
  have Hque : 0 < ue.q := run_q_pos _ _ Hq0
  rw [one_mul] at Hq' Hp' Hamp
  rw [← hq] at Hq' Hamp
  have Hbal : (17 * r + 13) * ue.q ≤ ue.x := by
    have E1 : (r + 2) * q ≤ (run s0 T).x + A * q - bconst * (run s0 T).p - 2 * q := by
      rw [Hp]; simp only [hr]; nlinarith
    have E2 : Fv * ((r + 2) * q) ≤ 2 * ue.x := by
      calc Fv * ((r + 2) * q) ≤ Fv * ((run s0 T).x + A * q - bconst * (run s0 T).p - 2 * q) :=
            mul_le_mul_of_nonneg_left E1 (by omega)
        _ ≤ 2 * ue.x := Hamp
    rw [Hq'] at E2
    have E3 : 64 ≤ Fv * Fv := by nlinarith
    have E4 : 0 ≤ (r + 2) * ue.q := by nlinarith
    have E5 : 64 * ((r + 2) * ue.q) ≤ Fv * ((r + 2) * (Fv * ue.q)) := by nlinarith
    have E6 : 0 ≤ (15 * r + 51) * ue.q := by nlinarith
    nlinarith
  -- the new word
  have EA : A = bconst * PK + r := by simp only [hr]; ring
  have Ebits : bitsZ A = low K r ++ tau := by
    rw [EA, hPK, split_bits K bconst r (by decide) (by omega) (by omega), tau_bits]
  have Eadv : advance T = paint a0 T ++ low K r ++ tau := by
    simp only [advance]
    rw [← hA, Ebits, List.append_assoc]
  refine ⟨⟨paint (lastA a0 Qw) (mid ++ tau) ++ low K r, ?_⟩, ?_⟩
  · rw [Eadv]
    rw [ET, show Qw ++ mid ++ tau = Qw ++ (mid ++ tau) from List.append_assoc _ _ _,
      paint_append, Qw_paint]
    simp only [List.append_assoc]
  · rw [Eadv, run_append, run_append, ← hue]
    set u1 := run ue (low K r) with hu1
    have Hq1 : 0 < u1.q := run_q_pos _ _ Hque
    have Hb1 : 13 * u1.q ≤ u1.x := bal_low K r ue Hque (by omega) Hbal
    have Hsc : ue.p = 2 ^ (K + (c + c)) * ue.q := by
      rw [Hp', Hp, Hq', pow_add, pow_add, ← hFv, ← hPK]
      ring
    obtain ⟨j', Hs1⟩ := scale_low K r ue (c + c) Hsc
    rw [← hu1] at Hs1
    refine ⟨j', ?_, ?_⟩
    · rw [run_tau]; simp only; rw [Hs1]; ring
    · rw [run_tau]; simp only; omega

/-! ## Iterated visits -/

private inductive VisitN : ℕ → Side → Side → Prop
  | zero (X : Side) : VisitN 0 X X
  | succ {n : ℕ} {X Y Z : Side} : Visit X Y → VisitN n Y Z → VisitN (n + 1) X Z

private theorem VisitN.trans {a b : ℕ} {X Y Z : Side} (h1 : VisitN a X Y) (h2 : VisitN b Y Z) :
    VisitN (a + b) X Z := by
  induction h1 with
  | zero => rw [Nat.zero_add]; exact h2
  | succ hv _ ih => rw [Nat.add_right_comm]; exact VisitN.succ hv (ih h2)

private theorem VisitN.one {X Y : Side} (h : Visit X Y) : VisitN 1 X Y :=
  VisitN.succ h (VisitN.zero Y)

private theorem VisitN.snoc {n : ℕ} {X Y Z : Side} (h1 : VisitN n X Y) (h2 : Visit Y Z) :
    VisitN (n + 1) X Z :=
  h1.trans (VisitN.one h2)

private theorem VisitN.succ_inv {n : ℕ} {X Z : Side} (h : VisitN (n + 1) X Z) :
    ∃ Y, Visit X Y ∧ VisitN n Y Z := by
  cases h with
  | succ hv hn => exact ⟨_, hv, hn⟩

private theorem VisitN.zero_inv {X Z : Side} (h : VisitN 0 X Z) : Z = X := by
  cases h
  rfl

private theorem VisitN.one_inv {X Z : Side} (h : VisitN 1 X Z) : Visit X Z := by
  obtain ⟨Y, h1, h2⟩ := h.succ_inv
  rw [h2.zero_inv]
  exact h1

private theorem VisitN.split (a : ℕ) : ∀ {b : ℕ} {X Z : Side}, VisitN (a + b) X Z →
    ∃ Y, VisitN a X Y ∧ VisitN b Y Z := by
  induction a with
  | zero => intro b X Z h; exact ⟨X, VisitN.zero X, by rwa [Nat.zero_add] at h⟩
  | succ a ih =>
    intro b X Z h
    rw [Nat.add_right_comm] at h
    obtain ⟨Y, h1, h2⟩ := h.succ_inv
    obtain ⟨Y', h3, h4⟩ := ih h2
    exact ⟨Y', VisitN.succ h1 h3, h4⟩

private theorem VisitN.seq {n : ℕ} {X Z : Side} (h : VisitN n X Z) :
    ∃ f : ℕ → Side, f 0 = X ∧ f n = Z ∧ ∀ j < n, Visit (f j) (f (j + 1)) := by
  induction h with
  | zero X => exact ⟨fun _ => X, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @succ n X Y Z hv _ ih =>
    obtain ⟨f, f0, fn, fs⟩ := ih
    refine ⟨fun j => if j = 0 then X else f (j - 1), by simp, by simpa using fn, ?_⟩
    intro j hj
    rcases j with _ | j
    · simpa [f0] using hv
    · simpa using fs j (by omega)

/-! ## Letters on the tape -/

private abbrev cD : List (Fin 2) := [1, 1, 0, 0]
private abbrev cO : List (Fin 2) := [0, 1, 1, 0]
private abbrev cI : List (Fin 2) := [0, 0, 1, 0]
private abbrev cP : List (Fin 2) := [0, 0, 1, 1, 0]

private def cells : Letter → List (Fin 2)
  | .d => cD
  | .o => cO
  | .i => cI

private def enc : List Letter → Side → Side
  | [], X => X
  | t :: w, X => cells t +> enc w X

private def encl : List Letter → List (Fin 2)
  | [] => []
  | t :: w => cells t ++ encl w

private theorem enc_encl (w : List Letter) (X : Side) : enc w X = encl w +> X := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [enc, ih, encl, listblank_append_right_assoc]

private theorem rep0_blank (n : ℕ) :
    List.replicate n (0 : Fin 2) +> (default : Side) = default := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, listblank_append_cons, ih, zero_cons_default]

private def repP : ℕ → Side → Side
  | 0, X => X
  | m + 1, X => cP +> repP m X

private theorem repP_shift (m : ℕ) (X : Side) : repP m (cP +> X) = repP (m + 1) X := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [repP] at ih ⊢; rw [ih]

private def repP' : ℕ → Side → Side
  | 0, X => X
  | m + 1, X => [0, 1, 1, 0, 0] +> repP' m X

private theorem cons_rep (m : ℕ) (Y : Side) :
    (0 : Fin 2) >> repP' m Y = repP m ((0 : Fin 2) >> Y) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [repP, repP']; rw [← ih]; rfl

private theorem visit_rep (m : ℕ) : ∀ {X Y : Side}, Visit X Y → Visit (repP m X) (repP' m Y) := by
  induction m with
  | zero => intro X Y h; exact h
  | succ m ih => intro X Y h; exact r5 (ih h)

/-! ## Doublers and digits -/

private theorem v_o (X : Side) : Visit (cO +> X) (cI +> X) := r1 ([1, 0] +> X)

private theorem v_blank : Visit (default : Side) (cO +> (default : Side)) := by
  have h := r2 (default : Side)
  have e1 : ([0, 0, 0] +> (default : Side)) = default := by
    simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
  have e2 : ([0, 1, 1] +> (default : Side)) = cO +> default := by
    simp only [cO, listblank_append_cons, listblank_append_nil, zero_cons_default]
  rwa [e1, e2] at h

private theorem vn_dbl (n : ℕ) : ∀ {X Y : Side}, VisitN (2 * n) X Y →
    VisitN n (cD +> X) (cD +> Y) := by
  induction n with
  | zero => intro X Y h; rw [VisitN.zero_inv h]; exact VisitN.zero _
  | succ n ih =>
    intro X Y h
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring] at h
    obtain ⟨X1, h1, h⟩ := h.succ_inv
    obtain ⟨X2, h2, h⟩ := h.succ_inv
    exact VisitN.succ (r4 h1 h2) (ih h)

private theorem vn_o_even {k : ℕ} {X Y : Side} (h : VisitN k X Y) :
    VisitN (2 * k) (cO +> X) (cO +> Y) := by
  induction h with
  | zero => exact VisitN.zero _
  | succ hv _ ih =>
    rw [show 2 * (_ + 1) = 2 * _ + 1 + 1 by ring]
    exact VisitN.succ (v_o _) (VisitN.succ (r3 hv) ih)

private theorem vn_i_even {k : ℕ} {X Y : Side} (h : VisitN k X Y) :
    VisitN (2 * k) (cI +> X) (cI +> Y) := by
  induction h with
  | zero => exact VisitN.zero _
  | succ hv _ ih =>
    rw [show 2 * (_ + 1) = 2 * _ + 1 + 1 by ring]
    exact VisitN.succ (r3 hv) (VisitN.succ (v_o _) ih)

private theorem vn_o_odd {k : ℕ} {X Y : Side} (h : VisitN k X Y) :
    VisitN (2 * k + 1) (cO +> X) (cI +> Y) :=
  (vn_o_even h).snoc (v_o Y)

private theorem vn_i_odd {k : ℕ} {X Y : Side} (h : VisitN (k + 1) X Y) :
    VisitN (2 * k + 1) (cI +> X) (cO +> Y) := by
  obtain ⟨X1, h1, h⟩ := h.succ_inv
  exact VisitN.succ (r3 h1) (vn_o_even h)

/-! ## The blank tape counts in binary -/

private theorem bitsF_noD : ∀ (f n : ℕ), Letter.d ∉ bitsF f n := by
  intro f
  induction f with
  | zero => intro n; simp [bitsF]
  | succ f ih =>
    intro n
    simp only [bitsF]
    split_ifs <;> simp [ih]

private inductive Rep : List Letter → Side → Prop
  | nil : Rep [] default
  | o {t : List Letter} {X : Side} : Rep t X → Rep (.o :: t) (cO +> X)
  | i {t : List Letter} {X : Side} : Rep t X → Rep (.i :: t) (cI +> X)
  | d {t : List Letter} {X Y : Side} : Visit X Y → Rep t Y → Rep (.d :: t) (cD +> X)

private theorem Rep_noD : ∀ w : List Letter, Letter.d ∉ w → Rep w (enc w default) := by
  intro w
  induction w with
  | nil => intro _; exact Rep.nil
  | cons t w ih =>
    intro h
    have hw : Letter.d ∉ w := fun hm => h (List.mem_cons_of_mem _ hm)
    cases t with
    | d => exact absurd (List.mem_cons_self) h
    | o => exact Rep.o (ih hw)
    | i => exact Rep.i (ih hw)

private theorem Rep_bits (a : ℤ) : Rep (bitsZ a) (enc (bitsZ a) default) :=
  Rep_noD _ (bitsF_noD _ _)

private theorem v_succ : ∀ (n : ℕ) (x : ℤ), x.toNat ≤ n → 1 ≤ x →
    Visit (enc (bitsZ x) default) (enc (bitsZ (x + 1)) default) := by
  intro n
  induction n with
  | zero => intro x h1 h2; omega
  | succ n ih =>
    intro x hx h1
    by_cases hx1 : x = 1
    · subst hx1
      have e1 : enc (bitsZ 1) (default : Side) = default := rfl
      have e2 : enc (bitsZ (1 + 1)) (default : Side) = cO +> default := rfl
      rw [e1, e2]
      exact v_blank
    · by_cases ho : x % 2 = 1
      · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
        have hy : 0 < y := by omega
        rw [show 2 * y + 1 + 1 = 2 * (y + 1) by ring, bitsZ_double (by omega), bitsZ_sdouble hy]
        exact r3 (ih y (by omega) (by omega))
      · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
        have hy : 0 < y := by omega
        rw [bitsZ_double hy, bitsZ_sdouble hy]
        exact v_o _

private theorem vn_bits (n : ℕ) : ∀ a : ℤ, 1 ≤ a →
    VisitN n (enc (bitsZ a) default) (enc (bitsZ (a + n)) default) := by
  induction n with
  | zero => intro a _; simpa using VisitN.zero _
  | succ n ih =>
    intro a ha
    have e : a + ((n + 1 : ℕ) : ℤ) = (a + 1) + (n : ℤ) := by push_cast; ring
    rw [e]
    exact VisitN.succ (v_succ _ a le_rfl ha) (ih (a + 1) (by omega))

/-! ## The visit lemma -/

private theorem visit_main (T : List Letter) : ∀ (a : ℤ) (X : Side), Rep T X →
    safeb a T = true →
    ∃ H Lt R', Visit ([0, 0, 1] +> X) (cO +> H) ∧ Visit H Lt ∧
      Visit ([1, 1, 0] +> X) (cD +> Lt) ∧
      VisitN (a - 3).toNat Lt R' ∧ Rep (paint a T ++ bitsZ (lastA a T)) R' := by
  induction T with
  | nil =>
    intro a X HR Hs
    cases HR
    have ha := (safeb_nil a).1 Hs
    refine ⟨cO +> default, cI +> default, enc (bitsZ a) default, ?_, v_o _, ?_, ?_, ?_⟩
    · have h := r3 v_blank
      have e : ([0, 0, 1, 0] +> (default : Side)) = [0, 0, 1] +> default := by
        simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
      rw [e] at h
      exact h
    · have h := r4 v_blank (v_o default)
      have e : ([1, 1, 0, 0] +> (default : Side)) = [1, 1, 0] +> default := by
        simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
      rw [e] at h
      exact h
    · have h := vn_bits (a - 3).toNat 3 (by norm_num)
      have e : (3 : ℤ) + ((a - 3).toNat : ℤ) = a := by omega
      have e3 : enc (bitsZ 3) (default : Side) = cI +> default := rfl
      rw [e, e3] at h
      exact h
    · exact Rep_bits a
  | cons t T ih =>
    intro a X HR Hs
    rw [safeb_cons] at Hs
    obtain ⟨ha, Hs⟩ := Hs
    have hc7 := safeb_head Hs
    cases t with
    | d =>
      cases HR with
      | @d _ X0 Y0 HV HR' =>
        obtain ⟨H0, L0, R0, I1, I2, I3, I4, I5⟩ := ih _ _ HR' Hs
        simp only [carry] at I4 hc7
        have e : (2 * a - 2 - 3).toNat = 2 * (a - 3).toNat + 1 := by omega
        rw [e] at I4
        obtain ⟨M, I4, I6⟩ := VisitN.split (2 * (a - 3).toNat) I4
        refine ⟨[1, 1, 0] +> Y0, cD +> L0, cD +> M, r6 HV, I3, r7 HV I3, vn_dbl _ I4, ?_⟩
        simp only [paint, mark, lastA, List.cons_append]
        exact Rep.d I6.one_inv I5
    | o =>
      cases HR with
      | @o _ X0 HR' =>
        obtain ⟨H0, L0, R0, I1, I2, I3, I4, I5⟩ := ih _ _ HR' Hs
        simp only [carry] at I4 hc7
        have e : (2 * a - 3).toNat = 2 + (2 * (a - 3).toNat + 1) := by omega
        rw [e] at I4
        obtain ⟨M2, J, I4⟩ := VisitN.split 2 I4
        obtain ⟨M, I4, I6⟩ := VisitN.split (2 * (a - 3).toNat) I4
        obtain ⟨M1, J1, J⟩ := J.succ_inv
        have J2 := J.one_inv
        refine ⟨cD +> L0, cD +> M2, cD +> M, r3 I3, r4 J1 J2, r4 I3 (r4 J1 J2), vn_dbl _ I4, ?_⟩
        simp only [paint, mark, lastA, List.cons_append]
        exact Rep.d I6.one_inv I5
    | i =>
      cases HR with
      | @i _ X0 HR' =>
        obtain ⟨H0, L0, R0, I1, I2, I3, I4, I5⟩ := ih _ _ HR' Hs
        simp only [carry] at I4 hc7
        have W1 : Visit ([0, 1, 1] +> X0) ([0, 0, 1] +> X0) := r1 ([1] +> X0)
        have K : VisitN (((a - 1) / 2 - 3).toNat + 1) H0 R0 := VisitN.succ I2 I4
        by_cases ho : a % 2 = 1
        · refine ⟨[0, 0, 0] +> X0, [0, 1, 1] +> X0, cO +> R0, r3 (r1 ([0] +> X0)), r2 X0,
            r4 (r1 ([0] +> X0)) (r2 X0), ?_, ?_⟩
          · have e : (a - 3).toNat = 2 * (((a - 1) / 2 - 3).toNat + 1) + 1 + 1 := by omega
            rw [e]
            exact VisitN.succ W1 (VisitN.succ I1 (vn_o_even K))
          · simp only [paint, mark, lastA, List.cons_append, ho, ite_true]
            exact Rep.o I5
        · refine ⟨[0, 0, 0] +> X0, [0, 1, 1] +> X0, cI +> R0, r3 (r1 ([0] +> X0)), r2 X0,
            r4 (r1 ([0] +> X0)) (r2 X0), ?_, ?_⟩
          · have e : (a - 3).toNat = 2 * (((a - 1) / 2 - 3).toNat + 1) + 1 + 1 + 1 := by omega
            rw [e]
            exact VisitN.succ W1 (VisitN.succ I1 (vn_o_odd K))
          · simp only [paint, mark, lastA, List.cons_append, ho, ite_false]
            exact Rep.i I5

/-! ## Plain words -/

private def padv (p : ℤ) : List Letter → List Letter
  | [] => bitsZ (p + 1)
  | .d :: w => .d :: padv (2 * p + 1) w
  | .o :: w => (if p % 2 = 1 then .i else .o) :: padv (p / 2) w
  | .i :: w => (if p % 2 = 1 then .o else .i) :: padv ((p + 1) / 2) w

/-- `p` visits of a plain word. -/
private theorem padv_ok (w : List Letter) : ∀ p : ℤ, 0 ≤ p →
    ∃ Y, VisitN p.toNat (enc w default) Y ∧ Rep (padv p w) Y := by
  induction w with
  | nil =>
    intro p hp
    refine ⟨enc (bitsZ (p + 1)) default, ?_, Rep_bits _⟩
    have h := vn_bits p.toNat 1 le_rfl
    have e : (1 : ℤ) + (p.toNat : ℤ) = p + 1 := by omega
    rw [e] at h
    exact h
  | cons t w ih =>
    intro p hp
    cases t with
    | d =>
      obtain ⟨Y, H1, H2⟩ := ih (2 * p + 1) (by omega)
      have e : (2 * p + 1).toNat = 2 * p.toNat + 1 := by omega
      rw [e] at H1
      obtain ⟨M, H1, H3⟩ := VisitN.split (2 * p.toNat) H1
      exact ⟨cD +> M, vn_dbl _ H1, Rep.d H3.one_inv H2⟩
    | o =>
      obtain ⟨Y, H1, H2⟩ := ih (p / 2) (by omega)
      by_cases ho : p % 2 = 1
      · refine ⟨cI +> Y, ?_, ?_⟩
        · have e : p.toNat = 2 * (p / 2).toNat + 1 := by omega
          rw [e]
          exact vn_o_odd H1
        · simp only [padv, ho, ite_true]
          exact Rep.i H2
      · refine ⟨cO +> Y, ?_, ?_⟩
        · have e : p.toNat = 2 * (p / 2).toNat := by omega
          rw [e]
          exact vn_o_even H1
        · simp only [padv, ho, ite_false]
          exact Rep.o H2
    | i =>
      obtain ⟨Y, H1, H2⟩ := ih ((p + 1) / 2) (by omega)
      by_cases ho : p % 2 = 1
      · refine ⟨cO +> Y, ?_, ?_⟩
        · have e : p.toNat = 2 * (p / 2).toNat + 1 := by omega
          have e2 : ((p + 1) / 2).toNat = (p / 2).toNat + 1 := by omega
          rw [e2] at H1
          rw [e]
          exact vn_i_odd H1
        · simp only [padv, ho, ite_true]
          exact Rep.o H2
      · refine ⟨cI +> Y, ?_, ?_⟩
        · have e : p.toNat = 2 * ((p + 1) / 2).toNat := by omega
          rw [e]
          exact vn_i_even H1
        · simp only [padv, ho, ite_false]
          exact Rep.i H2

/-! ## The batched evaluator of the visit rules -/

private def strip : List (Fin 2) → List (Fin 2) → Option (List (Fin 2))
  | [], c => some c
  | _ :: _, [] => none
  | a :: p, b :: c => if a = b then strip p c else none

private theorem strip_ok : ∀ (p c r : List (Fin 2)), strip p c = some r → c = p ++ r := by
  intro p
  induction p with
  | nil => intro c r h; simp only [strip, Option.some.injEq] at h; simp [h]
  | cons a p ih =>
    intro c r h
    cases c with
    | nil => simp [strip] at h
    | cons b c =>
      simp only [strip] at h
      by_cases hab : a = b
      · rw [ite_eq_left hab] at h
        subst hab
        rw [ih c r h]
        rfl
      · rw [ite_eq_right hab] at h
        simp at h

private def evStep (N1 N2 : ℕ) (rec : ℕ → List (Fin 2) → ℕ → Option (List (Fin 2) × ℕ))
    (n : ℕ) (c : List (Fin 2)) (k : ℕ) : Option (List (Fin 2) × ℕ) :=
  if n = 0 then some (c, k) else
  if c = [] then
    (if k + n ≤ N1 ∨ (N1 < k ∧ k + n ≤ N1 + 1 + N2) then some ([], k + n) else none) else
  if c = [1, 1, 0] then (if k = N1 ∧ 0 < N2 then rec (n - 1) cD (N1 + 1) else none) else
  match strip cD c with
  | some r =>
    match rec (2 * n) r k with
    | some (r', k') => some (cD ++ r', k')
    | none => none
  | none =>
  match strip [1, 1, 0, 1, 1, 0, 0] c with
  | some r =>
    match rec 1 r k with
    | some (s1, k1) =>
      match rec 1 ([1, 1, 0] ++ s1) k1 with
      | some (s2, k2) => rec (n - 1) (cD ++ s2) k2
      | none => none
    | none => none
  | none =>
  match strip cO c with
  | some r =>
    match rec (n / 2) r k with
    | some (r', k') => some ((if n % 2 = 1 then cI else cO) ++ r', k')
    | none => none
  | none =>
  match strip [0, 1] c with
  | some r => rec (n - 1) ([0, 0] ++ r) k
  | none =>
  match strip [0, 0, 0] c with
  | some r => rec (n - 1) ([0, 1, 1] ++ r) k
  | none =>
  match strip cI c with
  | some r =>
    match rec ((n + 1) / 2) r k with
    | some (r', k') => some ((if n % 2 = 1 then cO else cI) ++ r', k')
    | none => none
  | none =>
  match strip cP c with
  | some r =>
    match rec 1 r k with
    | some (s1, k1) => rec (n - 1) ([0, 1, 1, 0, 0] ++ s1) k1
    | none => none
  | none =>
  match strip [0, 0, 1, 1, 1, 0, 0] c with
  | some r =>
    match rec 1 r k with
    | some (s1, k1) => rec (n - 1) ([0, 1, 1, 0, 1, 1, 0] ++ s1) k1
    | none => none
  | none => none

private def ev (N1 N2 : ℕ) : ℕ → ℕ → List (Fin 2) → ℕ → Option (List (Fin 2) × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, n, c, k => evStep N1 N2 (ev N1 N2 fuel) n c k

/-- One round: a visit, then a new blank cell at the head. -/
private def evR (N1 N2 : ℕ) (x : List (Fin 2) × ℕ) : Option (List (Fin 2) × ℕ) :=
  match ev N1 N2 1000 1 x.1 x.2 with
  | some y => some (0 :: y.1, y.2)
  | none => none

private def evRn (N1 N2 : ℕ) : ℕ → List (Fin 2) × ℕ → Option (List (Fin 2) × ℕ)
  | 0, x => some x
  | j + 1, x =>
    match evR N1 N2 x with
    | some y => evRn N1 N2 j y
    | none => none

/-! ## Soundness of the evaluator on a chain of tapes -/

private structure Chain (N1 N2 : ℕ) (T : ℕ → Side) : Prop where
  lo : ∀ k < N1, Visit (T k) (T (k + 1))
  mid : 0 < N2 → Visit ([1, 1, 0] +> T N1) (cD +> T (N1 + 1))
  hi : ∀ k, N1 < k → k < N1 + 1 + N2 → Visit (T k) (T (k + 1))

section Eval

variable {N1 N2 : ℕ} {T : ℕ → Side}

private theorem chain_run (HT : Chain N1 N2 T) (n : ℕ) : ∀ k : ℕ,
    (k + n ≤ N1 ∨ (N1 < k ∧ k + n ≤ N1 + 1 + N2)) → VisitN n (T k) (T (k + n)) := by
  induction n with
  | zero => intro k _; exact VisitN.zero _
  | succ n ih =>
    intro k hc
    rw [show k + (n + 1) = (k + 1) + n by ring]
    refine VisitN.succ ?_ (ih (k + 1) (by omega))
    rcases hc with hc | ⟨hc1, hc2⟩
    · exact HT.lo k (by omega)
    · exact HT.hi k hc1 (by omega)

private theorem evStep_sound (HT : Chain N1 N2 T)
    (rec : ℕ → List (Fin 2) → ℕ → Option (List (Fin 2) × ℕ))
    (hrec : ∀ n c k c' k', rec n c k = some (c', k') → VisitN n (c +> T k) (c' +> T k'))
    (n : ℕ) (c : List (Fin 2)) (k : ℕ) (c' : List (Fin 2)) (k' : ℕ)
    (H : evStep N1 N2 rec n c k = some (c', k')) : VisitN n (c +> T k) (c' +> T k') := by
  unfold evStep at H
  by_cases hn : n = 0
  · rw [ite_eq_left hn, Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    rw [hn]
    exact VisitN.zero _
  rw [ite_eq_right hn] at H
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at H
  by_cases h0 : c = []
  · rw [ite_eq_left h0] at H
    subst h0
    by_cases hc : k + (m + 1) ≤ N1 ∨ (N1 < k ∧ k + (m + 1) ≤ N1 + 1 + N2)
    · rw [ite_eq_left hc, Option.some.injEq, Prod.mk.injEq] at H
      obtain ⟨rfl, rfl⟩ := H
      exact chain_run HT _ k hc
    · rw [ite_eq_right hc] at H
      simp at H
  rw [ite_eq_right h0] at H
  by_cases h110 : c = [1, 1, 0]
  · rw [ite_eq_left h110] at H
    subst h110
    by_cases hc : k = N1 ∧ 0 < N2
    · rw [ite_eq_left hc] at H
      obtain ⟨rfl, h2⟩ := hc
      exact VisitN.succ (HT.mid h2) (hrec _ _ _ _ _ H)
    · rw [ite_eq_right hc] at H
      simp at H
  rw [ite_eq_right h110] at H
  rcases hD : strip cD c with _ | r
  swap
  · simp only [hD] at H
    rw [strip_ok _ _ _ hD, listblank_append_right_assoc]
    rcases hr : rec (2 * (m + 1)) r k with _ | ⟨r', k''⟩
    · simp [hr] at H
    simp only [hr, Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    rw [listblank_append_right_assoc]
    exact vn_dbl _ (hrec _ _ _ _ _ hr)
  simp only [hD] at H
  rcases h7 : strip [1, 1, 0, 1, 1, 0, 0] c with _ | r
  swap
  · simp only [h7] at H
    rw [strip_ok _ _ _ h7, listblank_append_right_assoc]
    rcases h1 : rec 1 r k with _ | ⟨s1, k1⟩
    · simp [h1] at H
    simp only [h1] at H
    split at H
    · rename_i s2 k2 h2
      have E1 := (hrec _ _ _ _ _ h1).one_inv
      have E2 : Visit ([1, 1, 0] +> (s1 +> T k1)) (s2 +> T k2) := (hrec _ _ _ _ _ h2).one_inv
      have E3 : VisitN m (cD +> (s2 +> T k2)) (c' +> T k') := hrec _ _ _ _ _ H
      exact VisitN.succ (r7 E1 E2) E3
    · simp at H
  simp only [h7] at H
  rcases hO : strip cO c with _ | r
  swap
  · simp only [hO] at H
    rw [strip_ok _ _ _ hO, listblank_append_right_assoc]
    rcases hr : rec ((m + 1) / 2) r k with _ | ⟨r', k''⟩
    · simp [hr] at H
    simp only [hr, Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    have E := hrec _ _ _ _ _ hr
    rw [listblank_append_right_assoc]
    by_cases ho : (m + 1) % 2 = 1
    · rw [ite_eq_left ho]
      have e : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
      have h := vn_o_odd E
      rw [← e] at h
      exact h
    · rw [ite_eq_right ho]
      have e : m + 1 = 2 * ((m + 1) / 2) := by omega
      have h := vn_o_even E
      rw [← e] at h
      exact h
  simp only [hO] at H
  rcases h01 : strip [0, 1] c with _ | r
  swap
  · simp only [h01] at H
    rw [strip_ok _ _ _ h01, listblank_append_right_assoc]
    have E := hrec _ _ _ _ _ H
    rw [listblank_append_right_assoc] at E
    exact VisitN.succ (r1 _) E
  simp only [h01] at H
  rcases h000 : strip [0, 0, 0] c with _ | r
  swap
  · simp only [h000] at H
    rw [strip_ok _ _ _ h000, listblank_append_right_assoc]
    have E := hrec _ _ _ _ _ H
    rw [listblank_append_right_assoc] at E
    exact VisitN.succ (r2 _) E
  simp only [h000] at H
  rcases hI : strip cI c with _ | r
  swap
  · simp only [hI] at H
    rw [strip_ok _ _ _ hI, listblank_append_right_assoc]
    rcases hr : rec ((m + 1 + 1) / 2) r k with _ | ⟨r', k''⟩
    · simp [hr] at H
    simp only [hr, Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    have E := hrec _ _ _ _ _ hr
    rw [listblank_append_right_assoc]
    by_cases ho : (m + 1) % 2 = 1
    · rw [ite_eq_left ho]
      have e : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
      have e2 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      rw [e2] at E
      have h := vn_i_odd E
      rw [← e] at h
      exact h
    · rw [ite_eq_right ho]
      have e : m + 1 = 2 * ((m + 1 + 1) / 2) := by omega
      have h := vn_i_even E
      rw [← e] at h
      exact h
  simp only [hI] at H
  rcases hP : strip cP c with _ | r
  swap
  · simp only [hP] at H
    rw [strip_ok _ _ _ hP, listblank_append_right_assoc]
    rcases h1 : rec 1 r k with _ | ⟨s1, k1⟩
    · simp [h1] at H
    simp only [h1] at H
    have E1 := (hrec _ _ _ _ _ h1).one_inv
    have E := hrec _ _ _ _ _ H
    rw [listblank_append_right_assoc] at E
    exact VisitN.succ (r5 E1) E
  simp only [hP] at H
  rcases h6 : strip [0, 0, 1, 1, 1, 0, 0] c with _ | r
  · simp [h6] at H
  simp only [h6] at H
  rw [strip_ok _ _ _ h6, listblank_append_right_assoc]
  rcases h1 : rec 1 r k with _ | ⟨s1, k1⟩
  · simp [h1] at H
  simp only [h1] at H
  have E1 := (hrec _ _ _ _ _ h1).one_inv
  have E := hrec _ _ _ _ _ H
  rw [listblank_append_right_assoc] at E
  exact VisitN.succ (r6 E1) E

private theorem ev_sound (HT : Chain N1 N2 T) (fuel : ℕ) : ∀ (n : ℕ) (c : List (Fin 2)) (k : ℕ)
    (c' : List (Fin 2)) (k' : ℕ), ev N1 N2 fuel n c k = some (c', k') →
    VisitN n (c +> T k) (c' +> T k') := by
  induction fuel with
  | zero => intro n c k c' k' H; simp [ev] at H
  | succ fuel ih => intro n c k c' k' H; exact evStep_sound HT _ ih n c k c' k' H

/-- At the top level the tape is `X <F] 111`. -/
private def top (X : Side) : Cfg (Fin 2) (Fin 6) := X <{{F}} ([1, 1, 1] +> (default : Side))

private theorem round_top {X Y : Side} (H : Visit X Y) :
    (top X) [target_tm]⊢⁺ (top ((0 : Fin 2) >> Y)) := by
  unfold top
  refine ReachesStar.trans_plus (H _) ?_
  have h := hround Y default
  have e1 : ([1, 1, 1, 0, 0] +> (default : Side)) = [1, 1, 1] +> default := by
    simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
  have e2 : ([1, 1, 1, 0] +> (default : Side)) = [1, 1, 1] +> default := by
    simp only [listblank_append_cons, listblank_append_nil, zero_cons_default]
  rw [e1, e2] at h
  exact h

private theorem reach_evR (HT : Chain N1 N2 T) (m : ℕ) {x y : List (Fin 2) × ℕ}
    (H : evR N1 N2 x = some y) :
    (top (repP m (x.1 +> T x.2))) [target_tm]⊢⁺ (top (repP m (y.1 +> T y.2))) := by
  unfold evR at H
  rcases hz : ev N1 N2 1000 1 x.1 x.2 with _ | ⟨c', k'⟩
  · simp [hz] at H
  simp only [hz, Option.some.injEq] at H
  subst H
  have E := (ev_sound HT 1000 _ _ _ _ _ hz).one_inv
  have R := round_top (visit_rep m E)
  rw [cons_rep] at R
  exact R

private theorem reach_evRn (HT : Chain N1 N2 T) (m : ℕ) : ∀ (j : ℕ) (x z : List (Fin 2) × ℕ),
    evRn N1 N2 (j + 1) x = some z →
    (top (repP m (x.1 +> T x.2))) [target_tm]⊢⁺ (top (repP m (z.1 +> T z.2))) := by
  intro j
  induction j with
  | zero =>
    intro x z H
    change (match evR N1 N2 x with
      | some y => evRn N1 N2 0 y
      | none => none) = some z at H
    rcases hy : evR N1 N2 x with _ | y
    · simp [hy] at H
    simp only [hy] at H
    change some y = some z at H
    rw [Option.some.injEq] at H
    subst H
    exact reach_evR HT m hy
  | succ j ih =>
    intro x z H
    change (match evR N1 N2 x with
      | some y => evRn N1 N2 (j + 1) y
      | none => none) = some z at H
    rcases hy : evR N1 N2 x with _ | y
    · simp [hy] at H
    simp only [hy] at H
    exact (reach_evR HT m hy).trans (ih y z H)

end Eval

/-! ## Four rounds -/

private def Epoch (N1 N2 : ℕ) (B0 B1 : Side) : Prop :=
  ∃ X Lt, VisitN N1 B0 X ∧ Visit ([1, 1, 0] +> X) (cD +> Lt) ∧ VisitN N2 Lt B1

private def glue (N1 : ℕ) (f1 f2 : ℕ → Side) (k : ℕ) : Side :=
  if k ≤ N1 then f1 k else f2 (k - (N1 + 1))

private theorem epoch (N1 N2 : ℕ) (F0 : List (Fin 2))
    (Hrun : evRn N1 N2 4 (F0, 0) = some (cP ++ F0, N1 + 1 + N2)) :
    ∀ (m : ℕ) (B0 B1 : Side), Epoch N1 N2 B0 B1 →
    (top (repP m (F0 +> B0))) [target_tm]⊢⁺ (top (repP (m + 1) (F0 +> B1))) := by
  intro m B0 B1 ⟨X, Lt, E1, E2, E3⟩
  obtain ⟨f1, F10, F1n, F1s⟩ := E1.seq
  obtain ⟨f2, F20, F2n, F2s⟩ := E3.seq
  have HT : Chain N1 N2 (glue N1 f1 f2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simp only [glue, ite_eq_left (show k ≤ N1 by omega), ite_eq_left (show k + 1 ≤ N1 by omega)]
      exact F1s k hk
    · intro _
      simp only [glue, ite_eq_left (le_refl N1), ite_eq_right (show ¬ (N1 + 1 ≤ N1) by omega),
        Nat.sub_self, F1n, F20]
      exact E2
    · intro k hk1 hk2
      simp only [glue, ite_eq_right (show ¬ (k ≤ N1) by omega),
        ite_eq_right (show ¬ (k + 1 ≤ N1) by omega)]
      rw [show k + 1 - (N1 + 1) = (k - (N1 + 1)) + 1 by omega]
      exact F2s _ (by omega)
  have R := reach_evRn HT m 3 _ _ Hrun
  have T0 : glue N1 f1 f2 0 = B0 := by simp [glue, F10]
  have Tend : glue N1 f1 f2 (N1 + 1 + N2) = B1 := by
    simp only [glue, ite_eq_right (show ¬ (N1 + 1 + N2 ≤ N1) by omega)]
    rw [show N1 + 1 + N2 - (N1 + 1) = N2 by omega]
    exact F2n
  simp only at R
  rw [T0, Tend, listblank_append_right_assoc, repP_shift] at R
  exact R

/-! ## From the blank tape -/

/-- The front. -/
private def Fc : List (Fin 2) := [
  0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1,
  0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0,
  1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0]

/-- The counter at top-level visit 48, as a word. -/
private def W12 : List Letter := [
  .o, .d, .d, .o, .d, .d, .d, .d, .d, .o, .d, .d, .o, .o, .d, .d, .o, .d, .o, .o, .d, .o, .d, .o,
  .d, .d, .d, .o, .d, .d, .o, .d, .o, .o, .o, .d, .d, .d, .d, .o, .d, .o, .d, .d, .o, .d, .o, .d,
  .d, .d, .d, .d, .o, .d, .d, .o, .d, .o, .i, .i, .d, .o, .i, .o, .i, .i, .i, .d, .d, .o, .i, .i,
  .i, .i, .i, .i, .i, .i, .o, .o, .o, .i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .o, .i, .i, .i]

private theorem front_run :
    evRn 2047 253952 4 (Fc, 0) = some (cP ++ Fc, 2047 + 1 + 253952) := by
  decide +kernel

private def baseIn : List (Fin 2) := [0, 0, 1, 1, 1] ++ List.replicate 604 0

private def baseOut : List (Fin 2) :=
  (List.replicate 11 cP).flatten ++ Fc ++ encl W12 ++ List.replicate 128 0

private theorem base_run : evRn 0 0 44 (baseIn, 1) = some (baseOut, 1) := by
  decide +kernel

private theorem chain_blank : Chain 0 0 (fun _ => (default : Side)) :=
  ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun h => absurd h (lt_irrefl 0),
    fun _ _ h2 => absurd h2 (by omega)⟩

private theorem repP_flatten (m : ℕ) (X : Side) :
    (List.replicate m cP).flatten +> X = repP m X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, listblank_append_right_assoc, ih]
    rfl

private theorem base_reach :
    (init []) [target_tm]⊢* (top (repP 11 (Fc +> enc W12 default))) := by
  refine hstart.trans (ReachesPlus.to_star ?_)
  have R := reach_evRn chain_blank 0 43 _ _ base_run
  simp only at R
  have e1 : baseIn +> (default : Side) = [0, 0, 1, 1, 1] +> default := by
    rw [baseIn, listblank_append_right_assoc, rep0_blank]
  have e2 : baseOut +> (default : Side) = repP 11 (Fc +> enc W12 default) := by
    simp only [baseOut, listblank_append_right_assoc, rep0_blank, repP_flatten, ← enc_encl]
  rw [e1, e2] at R
  exact R

/-! ## The first six words -/

private def T12 : List Letter := padv 2047 W12
private def T13 : List Letter := advance T12
private def T14 : List Letter := advance T13
private def T15 : List Letter := advance T14
private def T16 : List Letter := advance T15

private def Good (T : List Letter) : Prop :=
  T = T12 ∨ T = T13 ∨ T = T14 ∨ T = T15 ∨ T = T16 ∨ Inv T

private theorem safe12 : safeb a0 T12 = true := by decide +kernel
private theorem safe13 : safeb a0 T13 = true := by decide +kernel
private theorem safe14 : safeb a0 T14 = true := by decide +kernel
private theorem safe15 : safeb a0 T15 = true := by decide +kernel
private theorem safe16 : safeb a0 T16 = true := by decide +kernel

private theorem inv17 : Inv (advance T16) :=
  ⟨⟨((advance T16).drop 80).take 225, by decide +kernel⟩, 60, by decide +kernel,
    by decide +kernel⟩

private theorem good_step (T : List Letter) (hG : Good T) :
    safeb a0 T = true ∧ Good (advance T) := by
  rcases hG with rfl | rfl | rfl | rfl | rfl | h
  · exact ⟨safe12, Or.inr (Or.inl rfl)⟩
  · exact ⟨safe13, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨safe14, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨safe15, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · exact ⟨safe16, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr inv17))))⟩
  · obtain ⟨h1, h2⟩ := closure T h
    exact ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))⟩

/-! ## Non-halting -/

private theorem is_does_not_halt : IsNotHalt target_tm := by
  refine IsNotHalt.of_reachesPlus_invariant (P := fun c => ∃ m B0 T X,
      c = top (repP m (Fc +> B0)) ∧ VisitN 2047 B0 X ∧ Rep T X ∧ Good T) base_reach ?_ ?_
  · obtain ⟨Y, HV, HR⟩ := padv_ok W12 2047 (by norm_num)
    exact ⟨11, enc W12 default, T12, Y, rfl, HV, HR, Or.inl rfl⟩
  · rintro c ⟨m, B0, T, X, rfl, HV, HR, HG⟩
    obtain ⟨Hs, HG'⟩ := good_step T HG
    obtain ⟨H, Lt, R', _, _, I3, I4, I5⟩ := visit_main T a0 X HR Hs
    have e : (a0 - 3).toNat = 253952 + 2047 := by decide
    rw [e] at I4
    obtain ⟨B1, I4, I6⟩ := VisitN.split 253952 I4
    exact ⟨top (repP (m + 1) (Fc +> B1)),
      epoch 2047 253952 Fc front_run m B0 B1 ⟨X, Lt, HV, I3, I4⟩,
      m + 1, B1, advance T, R', rfl, I6, I5, HG'⟩

public section

/-- The machine `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target := by
  rw [← target_tm_eq_target]
  exact is_does_not_halt

end

end BusyBeaver.M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE
