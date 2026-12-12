/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BusyBeaver.Basic
public import BusyBeaver.Bridge
import BusyBeaver.Calculi.Compat
import BusyBeaver.Calculi.ProofKit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Power

/-!
# Busy Beaver Holdout `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` Does Not Halt

Half-tapes are read from the head to the right.  A visit `V` starts in state `B` on the first
cell of a half-tape `S` and ends in state `C` one cell to the left, the left side untouched and
`S` replaced by `V(S)`.  With `D = 1100`, `o = 0110`, `i = 0010` the visits obey

  `V(01 S) = 00 S`, `V(000 S) = 011 S`, `V(i S) = o V(S)`, `V(D S) = D V(V(S))`,
  `V(00110 S) = 01100 V(S)`, `V(0011100 S) = 0110110 V(S)`, `V(1101100 S) = D V(110 V(S))`.

At the top level the left side is `111` and a round sends `U` to `0 V(U)`; four rounds send
`P^j 0011100 X` to `P^(j+1) 0011100 L` whenever `V(X) = S` and `V(110 S) = D L`, where
`P = 00110`.

A word over `{D, o, i}` represents a half-tape: `o` and `i` are themselves, and `D t` represents
`D X` when `t` represents `V(X)`.  If `T` represents `S`, then `V(110 S) = D L` and
`V^(a-3)(L)` is represented by `wOut a T ++ bits (wFin a T)`, where the reading of `T` with a
counter `a` sends `a` to `2a - 2`, `2a`, `(a - 1) / 2` on `D`, `o`, `i` (`access`), provided the
counter stays at least `3`, and at least `7` before an `i`.  From the blank tape the machine runs
through `P^j 0011100 X_e` with `V(X_e)` represented by `T_e = Phi^e(oo)`, `Phi` reading from
`a = 4`.  The side condition is checked by kernel computation for `e < 25` and proved for
`e ≥ 25` by an invariant on words (`closure`): a fixed prefix `Q` and suffix `tau = bits b`, and a
rational lower bound `xrun` run along the word.
-/

open Mathlib Relation Nat Turing BusyBeaver SixState

namespace BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE

@[expose] public section

/-- Machine `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` (Turing machine transition table). -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE"

/-- Target machine on `Fin 2 → Fin 6`. -/
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

end

/-- Transition function for `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE`. -/
private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)

/-! ## Visits

A visit enters a half-tape `s` (read to the right) in state `B` on its first cell and leaves it
in state `C` one cell to the left, the left side untouched and `s` replaced by `s'`. -/

private def Visit (s s' : ListBlank (Fin 2)) : Prop :=
  ∀ l : ListBlank (Fin 2),
    ReachesPlus target_tm ⟨some 1, ⟨s.head, l, s.tail⟩⟩ ⟨some 2, ⟨l.head, l.tail, s'⟩⟩

private theorem visit_app {s s' : ListBlank (Fin 2)} (H : Visit s s') (L : ListBlank (Fin 2))
    {c : Cfg (Fin 2) (Fin 6)} (h : ReachesStar target_tm ⟨some 2, ⟨L.head, L.tail, s'⟩⟩ c) :
    ReachesStar target_tm ⟨some 1, ⟨s.head, L, s.tail⟩⟩ c :=
  ReachesStar.trans (H L).to_star h

private theorem visit_app_cons {a : Fin 2} {s s' : ListBlank (Fin 2)} (H : Visit (a >> s) s')
    (L : ListBlank (Fin 2)) {c : Cfg (Fin 2) (Fin 6)}
    (h : ReachesStar target_tm ⟨some 2, ⟨L.head, L.tail, s'⟩⟩ c) :
    ReachesStar target_tm ⟨some 1, ⟨a, L, s⟩⟩ c := by
  have h1 := (H L).to_star
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1
  exact h1.trans h

macro "vstep" : tactic => `(tactic| (
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  execute))

private theorem v01 (s : ListBlank (Fin 2)) :
    Visit ((0 : Fin 2) >> (1 : Fin 2) >> s) ((0 : Fin 2) >> (0 : Fin 2) >> s) := by
  intro l; vstep

private theorem v000 (s : ListBlank (Fin 2)) :
    Visit ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> s)
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s) := by
  intro l; vstep

private theorem v0010 {s s' : ListBlank (Fin 2)} (H : Visit s s') :
    Visit ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s)
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s') := by
  intro l; vstep
  refine visit_app H _ ?_
  vstep

private theorem v1100 {s s1 s2 : ListBlank (Fin 2)} (H1 : Visit s s1) (H2 : Visit s1 s2) :
    Visit ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> s)
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> s2) := by
  intro l; vstep
  refine visit_app H1 _ ?_
  vstep
  refine visit_app H2 _ ?_
  vstep

private theorem v00110 {s s' : ListBlank (Fin 2)} (H : Visit s s') :
    Visit ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s)
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> s') := by
  intro l; vstep
  refine visit_app H _ ?_
  vstep

private theorem v0011100 {s s' : ListBlank (Fin 2)} (H : Visit s s') :
    Visit ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> s)
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
        (1 : Fin 2) >> (0 : Fin 2) >> s') := by
  intro l; vstep
  refine visit_app H _ ?_
  vstep

private theorem v1101100 {s s1 s2 : ListBlank (Fin 2)} (H1 : Visit s s1)
    (H2 : Visit ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s1) s2) :
    Visit ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> s)
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> s2) := by
  intro l; vstep
  refine visit_app H1 _ ?_
  refine ReachesStar.trans
    (c₂ := ⟨some 1, ⟨(1 : Fin 2), (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l,
      (1 : Fin 2) >> (0 : Fin 2) >> s1⟩⟩) ?_ ?_
  · vstep
  refine visit_app_cons H2 _ ?_
  vstep

/-! ## The top level -/

private def oS (s : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s
private def iS (s : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s
private def dS (s : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> s
private def Gw (s : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
    (0 : Fin 2) >> (0 : Fin 2) >> s
private def Pc (s : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s
private def Rc (s : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> s

private def Pj : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, u => u
  | j + 1, u => Pj j (Pc u)

private def Rj : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, y => y
  | j + 1, y => Rj j (Rc y)

/-- The left side is `111`; the head is in state `B` on the first cell of `u`. -/
private def top (u : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 1, ⟨u.head, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, u.tail⟩⟩

private theorem round {u y : ListBlank (Fin 2)} (H : Visit u y) :
    ReachesPlus target_tm (top u) (top ((0 : Fin 2) >> y)) := by
  unfold top
  refine ReachesPlus.trans_star (H _) ?_
  vstep

private theorem visitP (j : ℕ) :
    ∀ {u y : ListBlank (Fin 2)}, Visit u y → Visit (Pj j u) (Rj j y) := by
  induction j with
  | zero => intro u y H; exact H
  | succ j ih => intro u y H; exact ih (v00110 H)

private theorem P_rot (j : ℕ) :
    ∀ y : ListBlank (Fin 2), (0 : Fin 2) >> Rj j y = Pj j ((0 : Fin 2) >> y) := by
  induction j with
  | zero => intro y; rfl
  | succ j ih => intro y; simp only [Rj, Pj]; rw [ih]; rfl

private theorem roundP (j : ℕ) {u y : ListBlank (Fin 2)} (H : Visit u y) :
    ReachesPlus target_tm (top (Pj j u)) (top (Pj j ((0 : Fin 2) >> y))) := by
  rw [← P_rot]; exact round (visitP j H)

/-- Four rounds: `P^j G x`, `P^(j+1) 110 s`, `P^(j+1) 0 D l`, `P^(j+1) 000100 l`, `P^(j+1) G l`. -/
private theorem epoch (j : ℕ) {x s l : ListBlank (Fin 2)} (Hx : Visit x s)
    (Hs : Visit ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s) (dS l)) :
    ReachesPlus target_tm (top (Pj j (Gw x))) (top (Pj (j + 1) (Gw l))) := by
  have r1 := roundP j (v0011100 Hx)
  have r2 := roundP j (v00110 Hs)
  have r3 := roundP j (v00110 (v01 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)))
  have r4 := roundP j (v00110 (v000 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l)))
  exact r1.trans (r2.trans (r3.trans r4))

private theorem start :
    ReachesStar target_tm (init []) (top (Pj 0 (Gw (iS default)))) := by
  rw [init_nil]
  simp only [top, Pj, Gw, iS]
  vstep

/-! ## Words over `D`, `o`, `i` and the reading of a counter -/

private inductive Letter
  | D
  | o
  | i
  deriving DecidableEq

private def stepa (a : ℕ) : Letter → ℕ
  | .D => 2 * a - 2
  | .o => 2 * a
  | .i => (a - 1) / 2

private def stepo (a : ℕ) : Letter → Letter
  | .i => if a % 2 = 0 then .i else .o
  | _ => .D

/-- Whether an `i` is rewritten to `o`. -/
private def flip (a : ℕ) : Letter → ℕ
  | .i => if a % 2 = 0 then 0 else 1
  | _ => 0

private def okc (a : ℕ) : Letter → Prop
  | .i => 7 ≤ a
  | _ => 3 ≤ a

private def legal : ℕ → List Letter → Prop
  | a, [] => 3 ≤ a
  | a, c :: t => okc a c ∧ legal (stepa a c) t

private def legalb : ℕ → List Letter → Bool
  | a, [] => decide (3 ≤ a)
  | a, c :: t =>
    (match c with
      | .i => decide (7 ≤ a)
      | _ => decide (3 ≤ a)) && legalb (stepa a c) t

private def wOut : ℕ → List Letter → List Letter
  | _, [] => []
  | a, c :: t => stepo a c :: wOut (stepa a c) t

private def wFin : ℕ → List Letter → ℕ
  | a, [] => a
  | a, c :: t => wFin (stepa a c) t

private def wCnt : ℕ → List Letter → ℕ
  | _, [] => 0
  | a, c :: t => flip a c + wCnt (stepa a c) t

private def bitsF : ℕ → ℕ → List Letter
  | 0, _ => []
  | f + 1, a => if a < 2 then [] else (if a % 2 = 0 then .o else .i) :: bitsF f (a / 2)

/-- Binary digits of `a`, lowest first, without the leading `1`; `0` is `o`, `1` is `i`. -/
private def bits (a : ℕ) : List Letter := bitsF a a

private def Phi (T : List Letter) : List Letter := wOut 4 T ++ bits (wFin 4 T)

private theorem legalb_ok : ∀ (T : List Letter) (a : ℕ), legalb a T = true → legal a T := by
  intro T
  induction T with
  | nil => intro a h; simpa [legalb, legal] using h
  | cons c t ih =>
    intro a h
    simp only [legalb, Bool.and_eq_true] at h
    refine ⟨?_, ih _ h.2⟩
    cases c <;> simpa [okc] using h.1

private theorem legal_app : ∀ (T1 : List Letter) (a : ℕ) (T2 : List Letter),
    legal a T1 → legal (wFin a T1) T2 → legal a (T1 ++ T2) := by
  intro T1
  induction T1 with
  | nil => intro a T2 _ h2; exact h2
  | cons c t ih => intro a T2 h1 h2; exact ⟨h1.1, ih _ _ h1.2 h2⟩

private theorem legal_suffix : ∀ (T1 : List Letter) (a : ℕ) (T2 : List Letter),
    legal a (T1 ++ T2) → legal (wFin a T1) T2 := by
  intro T1
  induction T1 with
  | nil => intro a T2 h; exact h
  | cons c t ih => intro a T2 h; exact ih _ _ h.2

private theorem wOut_app : ∀ (T1 : List Letter) (a : ℕ) (T2 : List Letter),
    wOut a (T1 ++ T2) = wOut a T1 ++ wOut (wFin a T1) T2 := by
  intro T1
  induction T1 with
  | nil => intro a T2; rfl
  | cons c t ih => intro a T2; simp [wOut, wFin, ih]

private theorem wFin_app : ∀ (T1 : List Letter) (a : ℕ) (T2 : List Letter),
    wFin a (T1 ++ T2) = wFin (wFin a T1) T2 := by
  intro T1
  induction T1 with
  | nil => intro a T2; rfl
  | cons c t ih => intro a T2; simp [wFin, ih]

private theorem wCnt_app : ∀ (T1 : List Letter) (a : ℕ) (T2 : List Letter),
    wCnt (wFin a T1) T2 ≤ wCnt a (T1 ++ T2) := by
  intro T1
  induction T1 with
  | nil => intro a T2; exact le_refl _
  | cons c t ih =>
    intro a T2
    have := ih (stepa a c) T2
    simp only [List.cons_append, wFin, wCnt] at *
    omega

/-! ## Height of a word and the rational lower bound -/

private def hs : Letter → ℤ
  | .i => -1
  | _ => 1

private def hsum : List Letter → ℤ
  | [] => 0
  | c :: t => hs c + hsum t

private theorem hsum_app : ∀ T1 T2 : List Letter, hsum (T1 ++ T2) = hsum T1 + hsum T2 := by
  intro T1
  induction T1 with
  | nil => intro T2; simp [hsum]
  | cons c t ih => intro T2; simp only [List.cons_append, hsum, ih]; ring

private theorem hsum_out : ∀ (T : List Letter) (a : ℕ),
    hsum (wOut a T) = hsum T + 2 * (wCnt a T : ℤ) := by
  intro T
  induction T with
  | nil => intro a; simp [hsum, wOut, wCnt]
  | cons c t ih =>
    intro a
    simp only [wOut, wCnt, hsum, ih]
    cases c with
    | D => simp [stepo, flip, hs]; ring
    | o => simp [stepo, flip, hs]; ring
    | i =>
      by_cases h : a % 2 = 0
      · simp [stepo, flip, hs, h]; ring
      · simp [stepo, flip, hs, h]; ring

private def xs (x : ℚ) : Letter → ℚ
  | .D => 2 * x
  | .o => 2 * x - 2
  | .i => x / 2 - 2

private def xrun (x : ℚ) : List Letter → ℚ
  | [] => x
  | c :: t => xrun (xs x c) t

private theorem xrun_app : ∀ (T1 : List Letter) (x : ℚ) (T2 : List Letter),
    xrun x (T1 ++ T2) = xrun (xrun x T1) T2 := by
  intro T1
  induction T1 with
  | nil => intro x T2; rfl
  | cons c t ih => intro x T2; simp [xrun, ih]

private theorem xrun_pos : ∀ (T : List Letter) (x : ℚ), 0 < xrun x T → 0 < x := by
  intro T
  induction T with
  | nil => intro x h; exact h
  | cons c t ih =>
    intro x h
    have h1 := ih _ h
    cases c <;> simp only [xs] at h1 <;> linarith

/-- `xrun` is affine with slope `2 ^ hsum T`. -/
private theorem xrun_add : ∀ (T : List Letter) (y z : ℚ),
    xrun (y + z) T = xrun y T + (2 : ℚ) ^ hsum T * z := by
  intro T
  induction T with
  | nil => intro y z; simp [xrun, hsum]
  | cons c t ih =>
    intro y z
    cases c with
    | D =>
      simp only [xrun, xs, hsum, hs]
      rw [show 2 * (y + z) = 2 * y + 2 * z by ring, ih, zpow_add₀ (two_ne_zero), zpow_one]
      ring
    | o =>
      simp only [xrun, xs, hsum, hs]
      rw [show 2 * (y + z) - 2 = (2 * y - 2) + 2 * z by ring, ih, zpow_add₀ (two_ne_zero),
        zpow_one]
      ring
    | i =>
      simp only [xrun, xs, hsum, hs]
      rw [show (y + z) / 2 - 2 = (y / 2 - 2) + z / 2 by ring, ih, zpow_add₀ (two_ne_zero),
        zpow_neg_one]
      ring

/-- Exact evaluation of `xrun` on a dyadic start value, for the finite checks. -/
private def xzs : ℤ × ℤ → Letter → ℤ × ℤ
  | (X, P), .D => (2 * X, P)
  | (X, P), .o => (2 * X - 2 * P, P)
  | (X, P), .i => (X - 4 * P, 2 * P)

private def xzrun (p : ℤ × ℤ) : List Letter → ℤ × ℤ
  | [] => p
  | c :: t => xzrun (xzs p c) t

private theorem xzrun_spec : ∀ (T : List Letter) (X P : ℤ), 0 < P →
    0 < (xzrun (X, P) T).2 ∧ xrun ((X : ℚ) / P) T = (xzrun (X, P) T).1 / (xzrun (X, P) T).2 := by
  intro T
  induction T with
  | nil => intro X P hP; exact ⟨hP, rfl⟩
  | cons c t ih =>
    intro X P hP
    have hP' : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
    cases c with
    | D =>
      obtain ⟨h1, h2⟩ := ih (2 * X) P hP
      refine ⟨h1, ?_⟩
      simp only [xzrun, xzs, xrun, xs] at *
      rw [← h2]; congr 1; push_cast; field_simp
    | o =>
      obtain ⟨h1, h2⟩ := ih (2 * X - 2 * P) P hP
      refine ⟨h1, ?_⟩
      simp only [xzrun, xzs, xrun, xs] at *
      rw [← h2]; congr 1; push_cast; field_simp
    | i =>
      obtain ⟨h1, h2⟩ := ih (X - 4 * P) (2 * P) (by omega)
      refine ⟨h1, ?_⟩
      simp only [xzrun, xzs, xrun, xs] at *
      rw [← h2]; congr 1; push_cast; field_simp; ring

/-! ## The invariant of one reading

`m` is the scale `2 ^ e`, `B * m` the leading part of the counter, `y` the lower bound run on
the output, and `f` is `4 ^ (number of i rewritten to o)`. -/

private def J (B : ℚ) (a : ℕ) (x m y f : ℚ) : Prop :=
  5 * x + 2 ≤ a ∧ x + 2 ≤ a - B * m ∧ (a : ℚ) < (B + 1) * m ∧
    f * (x + a - B * m - 2) ≤ 2 * y ∧ 1 ≤ f

private theorem J_step {B : ℚ} {a : ℕ} {x m y f : ℚ} (c : Letter) (hJ : J B a x m y f)
    (hp : 0 < xs x c) :
    okc a c ∧ J B (stepa a c) (xs x c) (m * 2 ^ hs c) (xs y (stepo a c)) (f * 4 ^ flip a c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hJ
  cases c with
  | D =>
    simp only [xs] at hp
    have ha : (2 : ℚ) < a := by linarith
    have ha' : 2 < a := by exact_mod_cast ha
    have hc : ((2 * a - 2 : ℕ) : ℚ) = 2 * (a : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨show 3 ≤ a by omega, ?_⟩
    simp only [stepa, stepo, xs, flip, hs, zpow_one, pow_zero, mul_one]
    unfold J; rw [hc]
    refine ⟨by linarith, by linarith, by linarith, by nlinarith, h5⟩
  | o =>
    simp only [xs] at hp
    have ha : (2 : ℚ) < a := by linarith
    have ha' : 2 < a := by exact_mod_cast ha
    have hc : ((2 * a : ℕ) : ℚ) = 2 * (a : ℚ) := by push_cast; ring
    refine ⟨show 3 ≤ a by omega, ?_⟩
    simp only [stepa, stepo, xs, flip, hs, zpow_one, pow_zero, mul_one]
    unfold J; rw [hc]
    refine ⟨by linarith, by linarith, by linarith, by nlinarith, h5⟩
  | i =>
    simp only [xs] at hp
    have ha : (22 : ℚ) < a := by linarith
    have ha' : 22 < a := by exact_mod_cast ha
    refine ⟨show 7 ≤ a by omega, ?_⟩
    simp only [stepa, stepo, flip, hs, xs]
    rw [zpow_neg_one]
    by_cases hev : a % 2 = 0
    · have he : a = 2 * ((a - 1) / 2) + 2 := by omega
      have hq : (a : ℚ) = 2 * (((a - 1) / 2 : ℕ) : ℚ) + 2 := by exact_mod_cast he
      simp only [hev, ite_true, pow_zero, mul_one]
      set A' : ℚ := (((a - 1) / 2 : ℕ) : ℚ)
      rw [hq] at h1 h2 h3 h4
      refine ⟨by linarith, by linarith, by linarith, by nlinarith, h5⟩
    · have he : a = 2 * ((a - 1) / 2) + 1 := by omega
      have hq : (a : ℚ) = 2 * (((a - 1) / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast he
      simp only [hev, ite_false, pow_one]
      set A' : ℚ := (((a - 1) / 2 : ℕ) : ℚ)
      rw [hq] at h1 h2 h3 h4
      refine ⟨by linarith, by linarith, by linarith, by nlinarith, by linarith⟩

private theorem J_run (B : ℚ) : ∀ (U : List Letter) (a : ℕ) (x : ℚ) (e : ℤ) (y f : ℚ),
    J B a x ((2 : ℚ) ^ e) y f → 0 < xrun x U →
    legal a U ∧ J B (wFin a U) (xrun x U) ((2 : ℚ) ^ (e + hsum U)) (xrun y (wOut a U))
      (f * 4 ^ wCnt a U) := by
  intro U
  induction U with
  | nil =>
    intro a x e y f hJ hp
    simp only [xrun] at hp
    refine ⟨?_, ?_⟩
    · obtain ⟨h1, -⟩ := hJ
      have ha : (2 : ℚ) < a := by linarith
      have ha' : 2 < a := by exact_mod_cast ha
      exact show 3 ≤ a by omega
    · simpa [wFin, xrun, wOut, wCnt, hsum] using hJ
  | cons c t ih =>
    intro a x e y f hJ hp
    simp only [xrun] at hp
    have hp1 := xrun_pos t _ hp
    obtain ⟨hok, hJ'⟩ := J_step c hJ hp1
    rw [← zpow_add₀ two_ne_zero] at hJ'
    obtain ⟨hl, hJ''⟩ := ih _ _ _ _ _ hJ' hp
    refine ⟨⟨hok, hl⟩, ?_⟩
    simp only [wFin, xrun, wOut, wCnt, hsum]
    rw [show e + (hs c + hsum t) = e + hs c + hsum t by ring, pow_add, ← mul_assoc]
    exact hJ''

/-! ## Rewritings forced by the residue of the counter

`Knows s v a`: `a + [s]` is a multiple of `2 ^ v`.  `lbK` counts the `i` read at an odd counter
that this knowledge forces. -/

private def lbK : Bool → ℕ → List Letter → ℕ
  | _, _, [] => 0
  | _, _, .D :: t => lbK false 1 t
  | s, v, .o :: t => if s then lbK false 1 t else lbK false (v + 1) t
  | _, 0, .i :: t => lbK false 0 t
  | s, v + 1, .i :: t => if s then lbK true v t + 1 else lbK true v t

private def Knows (s : Bool) (v a : ℕ) : Prop :=
  ∃ u, a + (if s then 1 else 0) = 2 ^ v * u

private theorem lbK_ok : ∀ (T : List Letter) (s : Bool) (v a : ℕ),
    legal a T → Knows s v a → lbK s v T ≤ wCnt a T := by
  intro T
  induction T with
  | nil => intro s v a _ _; simp [lbK]
  | cons c t ih =>
    intro s v a hl hk
    cases c with
    | D =>
      have h3 : 3 ≤ a := hl.1
      have := ih false 1 (stepa a .D) hl.2 ⟨a - 1, by simp [stepa]; omega⟩
      simp only [lbK, wCnt]; omega
    | o =>
      cases s with
      | true =>
        have := ih false 1 (stepa a .o) hl.2 ⟨a, by simp [stepa]⟩
        simp only [lbK, wCnt]; simp; omega
      | false =>
        obtain ⟨u, hu⟩ := hk
        have := ih false (v + 1) (stepa a .o) hl.2 ⟨u, by
          simp only [stepa, Bool.false_eq_true, ↓reduceIte, add_zero] at hu ⊢
          rw [hu]; ring⟩
        simp only [lbK, wCnt]; simp; omega
    | i =>
      have h7 : 7 ≤ a := hl.1
      cases v with
      | zero =>
        have := ih false 0 (stepa a .i) hl.2 ⟨stepa a .i, by simp⟩
        simp only [lbK, wCnt]; omega
      | succ v =>
        obtain ⟨u, hu⟩ := hk
        have hw : a + (if s then 1 else 0) = 2 * (2 ^ v * u) := by rw [hu]; ring
        set w := 2 ^ v * u with hwdef
        have hk' : Knows true v (stepa a .i) := ⟨u, by
          simp only [stepa, ite_true]
          rw [← hwdef]
          cases s <;> simp at hw <;> omega⟩
        have := ih true v (stepa a .i) hl.2 hk'
        cases s with
        | true =>
          have hodd : a % 2 ≠ 0 := by simp at hw; omega
          simp only [lbK, wCnt, flip, hodd, ite_true, ite_false]; omega
        | false =>
          simp only [lbK, wCnt, Bool.false_eq_true, ite_false]; omega

/-! ## Binary digits -/

private theorem bitsF_stable : ∀ (f g a : ℕ), a ≤ f → a ≤ g → bitsF f a = bitsF g a := by
  intro f
  induction f with
  | zero =>
    intro g a hf _
    obtain rfl : a = 0 := by omega
    cases g <;> simp [bitsF]
  | succ f ih =>
    intro g a hf hg
    cases g with
    | zero => obtain rfl : a = 0 := by omega
              simp [bitsF]
    | succ g =>
      simp only [bitsF]
      split_ifs with h
      · rfl
      · rw [ih g (a / 2) (by omega) (by omega)]
      · rw [ih g (a / 2) (by omega) (by omega)]

private theorem bits_step {a : ℕ} (h : 2 ≤ a) :
    bits a = (if a % 2 = 0 then .o else .i) :: bits (a / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  unfold bits
  simp only [bitsF, show ¬ (n + 1 < 2) by omega, ↓reduceIte]
  rw [bitsF_stable n ((n + 1) / 2) ((n + 1) / 2) (by omega) le_rfl]

private def lowbits : ℕ → ℕ → List Letter
  | 0, _ => []
  | k + 1, r => (if r % 2 = 0 then .o else .i) :: lowbits k (r / 2)

private theorem bits_split : ∀ (k r b : ℕ), r < 2 ^ k → 1 ≤ b →
    bits (b * 2 ^ k + r) = lowbits k r ++ bits b := by
  intro k
  induction k with
  | zero => intro r b hr _; obtain rfl : r = 0 := by simpa using hr
            simp [lowbits]
  | succ k ih =>
    intro r b hr hb
    have hP : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [pow_succ] at hr
    have hw : 1 ≤ b * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    set w := b * 2 ^ k with hwdef
    have he : b * 2 ^ (k + 1) + r = 2 * w + r := by rw [pow_succ, hwdef]; ring
    rw [he, bits_step (by omega)]
    simp only [lowbits, List.cons_append]
    have h1 : (2 * w + r) % 2 = r % 2 := by omega
    have h2 : (2 * w + r) / 2 = b * 2 ^ k + r / 2 := by rw [← hwdef]; omega
    rw [h1, h2, ih (r / 2) b (by omega) hb]

private theorem low_h : ∀ (k r : ℕ), -(k : ℤ) ≤ hsum (lowbits k r) := by
  intro k
  induction k with
  | zero => intro r; simp [lowbits, hsum]
  | succ k ih =>
    intro r
    have := ih (r / 2)
    simp only [lowbits, hsum]
    split_ifs <;> simp only [hs] <;> push_cast <;> omega

private def Mc : ℚ := 17592186044416

private theorem low_y : ∀ (k u : ℕ) (y : ℚ), u < 2 ^ k → (Mc + 4) * u + Mc ≤ y →
    Mc ≤ xrun y (lowbits k u) := by
  intro k
  induction k with
  | zero =>
    intro u y hu hy
    obtain rfl : u = 0 := by simpa using hu
    simpa [lowbits, xrun, Mc] using hy
  | succ k ih =>
    intro u y hu hy
    rw [pow_succ] at hu
    simp only [lowbits, xrun]
    apply ih (u / 2) _ (by omega)
    unfold Mc at hy ⊢
    by_cases hev : u % 2 = 0
    · have he : u = 2 * (u / 2) := by omega
      have hq : (u : ℚ) = 2 * ((u / 2 : ℕ) : ℚ) := by exact_mod_cast he
      have h0 : (0 : ℚ) ≤ ((u / 2 : ℕ) : ℚ) := Nat.cast_nonneg _
      simp only [hev, ite_true, xs]
      rw [hq] at hy
      linarith
    · have he : u = 2 * (u / 2) + 1 := by omega
      have hq : (u : ℚ) = 2 * ((u / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast he
      simp only [hev, ite_false, xs]
      rw [hq] at hy
      linarith

/-! ## Closure of the invariant under `Phi` -/

private def Inv (Qw tau : List Letter) (x0 : ℚ) (T : List Letter) : Prop :=
  ∃ U0, T = Qw ++ U0 ++ tau ∧ 4 ≤ xrun x0 T ∧ 384 ≤ hsum T

private theorem closure (Qw tau : List Letter) (aQ bb xQz : ℕ) (x0 : ℚ)
    (HQout : wOut 4 Qw = Qw) (HQfin : wFin 4 Qw = aQ) (HQleg : legal 4 Qw)
    (HQh : hsum Qw = 464) (HQx : xrun x0 Qw = xQz)
    (HaQ : aQ = bb * 2 ^ 80 + xQz + 2) (HxQ : 0 < xQz ∧ xQz + 2 < 2 ^ 80) (Hbb : 4 ≤ bb)
    (Htau : tau = bits bb) (Htauh : hsum tau = -40)
    (Htaux : ∀ y, Mc ≤ y → 4 ≤ xrun y tau) (Htauc : 28 ≤ lbK false 0 tau)
    (T : List Letter) (hT : Inv Qw tau x0 T) :
    legal 4 T ∧ Inv Qw tau x0 (Phi T) := by
  obtain ⟨U0, rfl, Hx, Hh⟩ := hT
  rw [List.append_assoc] at Hx Hh ⊢
  set U := U0 ++ tau with hU
  rw [xrun_app, HQx] at Hx
  rw [hsum_app, HQh] at Hh
  have HJ0 : J (bb : ℚ) aQ (xQz : ℚ) ((2 : ℚ) ^ (80 : ℤ)) xQz 1 := by
    have h80 : (2 : ℚ) ^ (80 : ℤ) = (2 : ℚ) ^ (80 : ℕ) := zpow_natCast 2 80
    have hx1 : (0 : ℚ) < xQz := by exact_mod_cast HxQ.1
    have hx2 : (xQz : ℚ) + 2 < 2 ^ 80 := by exact_mod_cast HxQ.2
    have hb4 : (4 : ℚ) ≤ bb := by exact_mod_cast Hbb
    have h2p : (2 : ℚ) ^ (80 : ℕ) = 1208925819614629174706176 := by norm_num
    unfold J
    rw [h80, HaQ, h2p]
    push_cast
    rw [h2p] at hx2
    refine ⟨by nlinarith, by linarith, by linarith, by linarith, le_rfl⟩
  obtain ⟨HlegU, HJ1⟩ := J_run (bb : ℚ) U aQ xQz 80 xQz 1 HJ0 (by linarith)
  have Hc : 28 ≤ wCnt aQ U := by
    have h1 := wCnt_app U0 aQ tau
    have h2 := lbK_ok tau false 0 (wFin aQ U0) (legal_suffix U0 aQ tau HlegU) ⟨wFin aQ U0, by simp⟩
    rw [← hU] at h1
    omega
  set A := wFin aQ U with hA
  set xe := xrun (xQz : ℚ) U with hxe
  set ye := xrun (xQz : ℚ) (wOut aQ U) with hye
  set c := wCnt aQ U with hc
  have hk : 0 ≤ 80 + hsum U := by linarith
  obtain ⟨kn, hkn⟩ : ∃ kn : ℕ, (kn : ℤ) = 80 + hsum U := ⟨(80 + hsum U).toNat, by omega⟩
  obtain ⟨J1, J2, J3, J4, J5⟩ := HJ1
  have hPk : (2 : ℚ) ^ (80 + hsum U) = ((2 ^ kn : ℕ) : ℚ) := by
    rw [← hkn, zpow_natCast]; push_cast; rfl
  rw [hPk] at J2 J3 J4
  set P := 2 ^ kn with hP
  have HA1 : bb * P + 6 ≤ A := by
    have : ((bb * P + 6 : ℕ) : ℚ) ≤ A := by push_cast; linarith
    exact_mod_cast this
  have HA2 : A < (bb + 1) * P := by
    have : (A : ℚ) < ((bb + 1) * P : ℕ) := by push_cast; linarith
    exact_mod_cast this
  set r := A - bb * P with hr
  have hmul : (bb + 1) * P = bb * P + P := by ring
  have hrP : r < 2 ^ kn := by rw [← hP]; omega
  have hrq : (r : ℚ) = A - bb * P := by
    rw [hr, Nat.cast_sub (by omega)]; push_cast; ring
  have hbits : bits A = lowbits kn r ++ tau := by
    rw [Htau, ← bits_split kn r bb hrP (by omega)]
    congr 1
    rw [← hP]; omega
  refine ⟨legal_app Qw 4 U HQleg (by rw [HQfin]; exact HlegU), ?_⟩
  unfold Phi
  rw [wOut_app, wFin_app, HQout, HQfin, ← hA, hbits]
  refine ⟨wOut aQ U ++ lowbits kn r, by simp only [List.append_assoc], ?_, ?_⟩
  · rw [xrun_app, xrun_app, xrun_app, HQx, ← hye]
    apply Htaux
    apply low_y kn r ye hrP
    have hr6 : (6 : ℚ) ≤ r := by
      have : 6 ≤ r := by omega
      exact_mod_cast this
    have h4 : (4 : ℚ) ^ 28 ≤ (4 : ℚ) ^ c := pow_le_pow_right₀ (by norm_num) Hc
    have hpc : (0 : ℚ) < (4 : ℚ) ^ c := by positivity
    have e1 : (1 : ℚ) * 4 ^ c * (xe + A - bb * P - 2) = 4 ^ c * (xe + r - 2) := by
      rw [hrq]; ring
    rw [e1] at J4
    have H1 : (4 : ℚ) ^ 28 * (r + 2) ≤ 4 ^ c * (r + 2) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have H2 : (4 : ℚ) ^ c * (r + 2) ≤ 4 ^ c * (xe + r - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hpc.le
    unfold Mc
    norm_num at H1
    linarith
  · rw [hsum_app, hsum_app, hsum_app, HQh, hsum_out, Htauh]
    have := low_h kn r
    omega

/-! ## The words `T_e` and the constants of the invariant -/

private def Tn : ℕ → List Letter
  | 0 => [.o, .o]
  | n + 1 => Phi (Tn n)

private def cQw : List Letter := (Tn 24).take 1296
private def caQ : ℕ := wFin 4 cQw
private def cbb : ℕ := (caQ - 2) / 2 ^ 80
private def cxQz : ℕ := caQ - 2 - cbb * 2 ^ 80
private def ctau : List Letter := bits cbb
private def cU25 : List Letter := ((Tn 25).drop 1296).take 1246

private theorem Q_out : wOut 4 cQw = cQw := by decide +kernel
private theorem Q_legb : legalb 4 cQw = true := by decide +kernel
private theorem Q_h : hsum cQw = 464 := by decide +kernel
private theorem a_Q : caQ = cbb * 2 ^ 80 + cxQz + 2 := by decide +kernel
private theorem x_Q : 0 < cxQz ∧ cxQz + 2 < 2 ^ 80 := by decide +kernel
private theorem b_4 : 4 ≤ cbb := by decide +kernel
private theorem tau_h : hsum ctau = -40 := by decide +kernel
private theorem tau_c : 28 ≤ lbK false 0 ctau := by decide +kernel
private theorem T25_split : Tn 25 = cQw ++ cU25 ++ ctau := by decide +kernel
private theorem T25_h : 384 ≤ hsum (Tn 25) := by decide +kernel

private theorem xzrun_spec' (T : List Letter) (p : ℤ × ℤ) (hp : 0 < p.2) :
    0 < (xzrun p T).2 ∧ xrun ((p.1 : ℚ) / p.2) T = (xzrun p T).1 / (xzrun p T).2 := by
  obtain ⟨X, P⟩ := p
  exact xzrun_spec T X P hp

private def D384 : ℤ := 2 ^ 384

/-- The start value `x0 = 2 - b / 2 ^ 384` as a dyadic pair. -/
private def cX0 : ℤ × ℤ := (2 * D384 - (cbb : ℤ), D384)

private def cx0 : ℚ := (cX0.1 : ℚ) / (cX0.2 : ℚ)

private theorem cX0_pos : 0 < cX0.2 := by
  change 0 < D384
  unfold D384
  positivity

private theorem cx0_eq : cx0 = (cX0.1 : ℚ) / (cX0.2 : ℚ) := rfl

private theorem Q_xz : (xzrun cX0 cQw).1 = (cxQz : ℤ) * (xzrun cX0 cQw).2 := by decide +kernel

private theorem Q_x : xrun cx0 cQw = cxQz := by
  obtain ⟨hpos, h⟩ := xzrun_spec' cQw cX0 cX0_pos
  have hne : ((xzrun cX0 cQw).2 : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [cx0_eq, h, Q_xz, Int.cast_mul, Int.cast_natCast, mul_div_assoc, div_self hne, mul_one]

private theorem T25_xz : 4 * (xzrun cX0 (Tn 25)).2 ≤ (xzrun cX0 (Tn 25)).1 := by decide +kernel

private theorem T25_x : 4 ≤ xrun cx0 (Tn 25) := by
  obtain ⟨hpos, h⟩ := xzrun_spec' (Tn 25) cX0 cX0_pos
  have hpos' : (0 : ℚ) < (xzrun cX0 (Tn 25)).2 := by exact_mod_cast hpos
  rw [cx0_eq, h, le_div_iff₀ hpos']
  exact_mod_cast T25_xz

private theorem tau_xz : -12 * (xzrun (0, 1) ctau).2 ≤ (xzrun (0, 1) ctau).1 := by decide +kernel

private theorem tau_x : ∀ y, Mc ≤ y → 4 ≤ xrun y ctau := by
  intro y hy
  have h1 := xrun_add ctau 0 y
  rw [zero_add, tau_h] at h1
  obtain ⟨hpos, h2⟩ := xzrun_spec' ctau (0, 1) (by norm_num)
  have hpos' : (0 : ℚ) < (xzrun (0, 1) ctau).2 := by exact_mod_cast hpos
  simp only [Int.cast_zero, Int.cast_one, zero_div] at h2
  rw [h1, h2]
  have hq : (-12 : ℚ) ≤ ((xzrun (0, 1) ctau).1 : ℚ) / (xzrun (0, 1) ctau).2 := by
    rw [le_div_iff₀ hpos']; exact_mod_cast tau_xz
  have h40 : (2 : ℚ) ^ (-40 : ℤ) = 1 / 1099511627776 := by
    rw [show (-40 : ℤ) = -((40 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; norm_num
  rw [h40]
  unfold Mc at hy
  linarith

private def allLegal : ℕ → List Letter → Bool
  | 0, _ => true
  | n + 1, T => legalb 4 T && allLegal n (Phi T)

private theorem allLegal_ok : ∀ (n : ℕ) (T : List Letter), allLegal n T = true →
    ∀ m, m < n → legal 4 (Phi^[m] T) := by
  intro n
  induction n with
  | zero => intro T _ m hm; omega
  | succ n ih =>
    intro T h m hm
    simp only [allLegal, Bool.and_eq_true] at h
    cases m with
    | zero => exact legalb_ok _ _ h.1
    | succ m => rw [Function.iterate_succ_apply]; exact ih _ h.2 m (by omega)

private theorem Tn_iter : ∀ n, Tn n = Phi^[n] [.o, .o] := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

private theorem all25 : allLegal 25 [.o, .o] = true := by decide +kernel

private theorem legal_small (n : ℕ) (h : n < 25) : legal 4 (Tn n) := by
  rw [Tn_iter]; exact allLegal_ok 25 _ all25 n h

private theorem Good_closed (T : List Letter) (h : Inv cQw ctau cx0 T) :
    legal 4 T ∧ Inv cQw ctau cx0 (Phi T) :=
  closure cQw ctau caQ cbb cxQz cx0 Q_out rfl (legalb_ok _ _ Q_legb) Q_h Q_x a_Q x_Q b_4 rfl
    tau_h tau_x tau_c T h

private theorem Good_from : ∀ m, Inv cQw ctau cx0 (Tn (25 + m))
  | 0 => ⟨cU25, T25_split, T25_x, T25_h⟩
  | m + 1 => by
    have := (Good_closed _ (Good_from m)).2
    rw [show 25 + (m + 1) = (25 + m) + 1 by omega]
    exact this

private theorem legal_all (n : ℕ) : legal 4 (Tn n) := by
  rcases Nat.lt_or_ge n 25 with h | h
  · exact legal_small n h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 25 + m := ⟨n - 25, by omega⟩
    exact (Good_closed _ (Good_from m)).1

/-! ## Words representing half-tapes

The empty word represents the blank half-tape; `o t`, `i t` represent `oS X`, `iS X` when `t`
represents `X`; `D t` represents `dS X` when `t` represents `V(X)`. -/

private inductive Rep : List Letter → ListBlank (Fin 2) → Prop
  | nil : Rep [] default
  | o {t : List Letter} {x : ListBlank (Fin 2)} : Rep t x → Rep (.o :: t) (oS x)
  | i {t : List Letter} {x : ListBlank (Fin 2)} : Rep t x → Rep (.i :: t) (iS x)
  | D {t : List Letter} {x y : ListBlank (Fin 2)} : Visit x y → Rep t y → Rep (.D :: t) (dS x)

private inductive Visits : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2) → Prop
  | zero (s : ListBlank (Fin 2)) : Visits 0 s s
  | succ {n : ℕ} {s s1 s2 : ListBlank (Fin 2)} : Visit s s1 → Visits n s1 s2 → Visits (n + 1) s s2

private theorem Visits.inv_zero {s s2 : ListBlank (Fin 2)} (h : Visits 0 s s2) : s = s2 := by
  cases h; rfl

private theorem Visits.inv_succ {n : ℕ} {s s2 : ListBlank (Fin 2)} (h : Visits (n + 1) s s2) :
    ∃ s1, Visit s s1 ∧ Visits n s1 s2 := by
  cases h with
  | succ h1 h2 => exact ⟨_, h1, h2⟩

private theorem visits_split : ∀ (n m : ℕ) (s s2 : ListBlank (Fin 2)), Visits (n + m) s s2 →
    ∃ s1, Visits n s s1 ∧ Visits m s1 s2 := by
  intro n
  induction n with
  | zero => intro m s s2 h; exact ⟨s, .zero s, by simpa using h⟩
  | succ n ih =>
    intro m s s2 h
    rw [show n + 1 + m = (n + m) + 1 by omega] at h
    obtain ⟨s1, h1, h2⟩ := h.inv_succ
    obtain ⟨s3, h3, h4⟩ := ih m s1 s2 h2
    exact ⟨s3, .succ h1 h3, h4⟩

private theorem visits_one {s s' : ListBlank (Fin 2)} (h : Visits 1 s s') : Visit s s' := by
  obtain ⟨s1, h1, h2⟩ := h.inv_succ
  rw [← h2.inv_zero] at *
  exact h1

private theorem visits_D : ∀ (n : ℕ) (s s' : ListBlank (Fin 2)), Visits (2 * n) s s' →
    Visits n (dS s) (dS s') := by
  intro n
  induction n with
  | zero => intro s s' h; rw [show s = s' from h.inv_zero]; exact .zero _
  | succ n ih =>
    intro s s' h
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring] at h
    obtain ⟨s1, h1, h2⟩ := h.inv_succ
    obtain ⟨s2, h3, h4⟩ := h2.inv_succ
    exact .succ (v1100 h1 h3) (ih _ _ h4)

private theorem visits_o : ∀ (n : ℕ) (z z' : ListBlank (Fin 2)), Visits n z z' →
    Visits (2 * n) (oS z) (oS z') := by
  intro n
  induction n with
  | zero => intro z z' h; rw [show z = z' from h.inv_zero]; exact .zero _
  | succ n ih =>
    intro z z' h
    obtain ⟨z1, h1, h2⟩ := h.inv_succ
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    exact .succ (v01 ((1 : Fin 2) >> (0 : Fin 2) >> z)) (.succ (v0010 h1) (ih _ _ h2))

private theorem visits_app {n m : ℕ} {s s1 s2 : ListBlank (Fin 2)} (h1 : Visits n s s1)
    (h2 : Visits m s1 s2) : Visits (n + m) s s2 := by
  induction h1 with
  | zero => simpa using h2
  | @succ k a b c h _ ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega]
    exact .succ h (ih h2)

private theorem visits_o1 (n : ℕ) {z z' : ListBlank (Fin 2)} (h : Visits n z z') :
    Visits (2 * n + 1) (oS z) (iS z') :=
  visits_app (visits_o n z z' h) (.succ (v01 ((1 : Fin 2) >> (0 : Fin 2) >> z')) (.zero _))

private theorem eps_o : Visit default (oS default) := by
  have h := v000 ((0 : Fin 2) >> default)
  simp only [zero_cons_default] at h
  unfold oS
  simp only [zero_cons_default]
  exact h

private theorem Rep.inv_nil {s : ListBlank (Fin 2)} (h : Rep [] s) : s = default := by
  cases h; rfl

private theorem Rep.inv_o {t : List Letter} {s : ListBlank (Fin 2)} (h : Rep (.o :: t) s) :
    ∃ x, s = oS x ∧ Rep t x := by
  cases h with
  | o h => exact ⟨_, rfl, h⟩

private theorem Rep.inv_i {t : List Letter} {s : ListBlank (Fin 2)} (h : Rep (.i :: t) s) :
    ∃ x, s = iS x ∧ Rep t x := by
  cases h with
  | i h => exact ⟨_, rfl, h⟩

private theorem Rep.inv_D {t : List Letter} {s : ListBlank (Fin 2)} (h : Rep (.D :: t) s) :
    ∃ x y, s = dS x ∧ Visit x y ∧ Rep t y := by
  cases h with
  | D h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

/-- The binary counter: one visit adds one to the number written by `bits`. -/
private theorem counter_succ : ∀ (a : ℕ) (s : ListBlank (Fin 2)), 1 ≤ a → Rep (bits a) s →
    ∃ s', Visit s s' ∧ Rep (bits (a + 1)) s' := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro s ha hr
    rcases Nat.lt_or_ge a 2 with h1 | h2
    · obtain rfl : a = 1 := by omega
      have hs : s = default := Rep.inv_nil (by simpa [bits, bitsF] using hr)
      subst hs
      refine ⟨oS default, eps_o, ?_⟩
      have : bits 2 = [.o] := by decide
      rw [this]; exact .o .nil
    · rw [bits_step h2] at hr
      rw [bits_step (by omega)]
      by_cases hev : a % 2 = 0
      · simp only [hev, ite_true] at hr
        obtain ⟨x, rfl, hx⟩ := hr.inv_o
        have e1 : (a + 1) % 2 ≠ 0 := by omega
        have e2 : (a + 1) / 2 = a / 2 := by omega
        simp only [e1, ite_false, e2]
        exact ⟨iS x, v01 ((1 : Fin 2) >> (0 : Fin 2) >> x), .i hx⟩
      · simp only [hev, ite_false] at hr
        obtain ⟨x, rfl, hx⟩ := hr.inv_i
        have e1 : (a + 1) % 2 = 0 := by omega
        have e2 : (a + 1) / 2 = a / 2 + 1 := by omega
        simp only [e1, ite_true, e2]
        obtain ⟨x', hv, hx'⟩ := ih (a / 2) (by omega) x (by omega) hx
        exact ⟨oS x', v0010 hv, .o hx'⟩

private theorem counter : ∀ (n a : ℕ) (s : ListBlank (Fin 2)), 1 ≤ a → Rep (bits a) s →
    ∃ s', Visits n s s' ∧ Rep (bits (a + n)) s' := by
  intro n
  induction n with
  | zero => intro a s _ h; exact ⟨s, .zero s, h⟩
  | succ n ih =>
    intro a s ha h
    obtain ⟨s1, hv, hr⟩ := counter_succ a s ha h
    obtain ⟨s2, hn, hr2⟩ := ih (a + 1) s1 (by omega) hr
    exact ⟨s2, .succ hv hn, by rw [show a + (n + 1) = a + 1 + n by omega]; exact hr2⟩

/-! ## The access lemma -/

/-- If `T` represents `s` and the reading of `T` from `a` is legal, then
`V(110 s) = D L` and `V^(a-3)(L)` is represented by `wOut a T ++ bits (wFin a T)`. -/
private theorem access : ∀ (T : List Letter) (a : ℕ) (s : ListBlank (Fin 2)), legal a T → Rep T s →
    ∃ h l, Visit ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s) (oS h) ∧ Visit h l ∧
      Visit ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> s) (dS l) ∧
      ∃ s', Visits (a - 3) l s' ∧ Rep (wOut a T ++ bits (wFin a T)) s' := by
  intro T
  induction T with
  | nil =>
    intro a s hl hr
    have ha : 3 ≤ a := hl
    obtain rfl := hr.inv_nil
    refine ⟨oS default, iS default, ?_, v01 ((1 : Fin 2) >> (0 : Fin 2) >> default), ?_, ?_⟩
    · have e : ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default) = iS default := by
        simp only [iS, zero_cons_default]
      rw [e]; exact v0010 eps_o
    · have e : ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default) = dS default := by
        simp only [dS, zero_cons_default]
      rw [e]; exact v1100 eps_o (v01 ((1 : Fin 2) >> (0 : Fin 2) >> default))
    · obtain ⟨s', hn, hs⟩ := counter (a - 3) 3 (iS default) (by omega) (by
        have : bits 3 = [.i] := by decide
        rw [this]; exact .i .nil)
      refine ⟨s', hn, ?_⟩
      rw [show 3 + (a - 3) = a by omega] at hs
      simpa [wOut, wFin] using hs
  | cons c t ih =>
    intro a s hl hr
    obtain ⟨hok, hl⟩ := hl
    cases c with
    | D =>
      have ha : 3 ≤ a := hok
      obtain ⟨x, y, rfl, hxy, hy⟩ := hr.inv_D
      obtain ⟨h, l, -, -, V3, s', Vn, Rn⟩ := ih (stepa a .D) y hl hy
      rw [show stepa a .D - 3 = 2 * (a - 3) + 1 by simp only [stepa]; omega] at Vn
      obtain ⟨s2, Va, Vb⟩ := visits_split (2 * (a - 3)) 1 l s' Vn
      refine ⟨(1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> y, dS l, v0011100 hxy, V3,
        v1101100 hxy V3,
        dS s2,
        visits_D _ _ _ Va, ?_⟩
      exact .D (visits_one Vb) Rn
    | o =>
      have ha : 3 ≤ a := hok
      obtain ⟨x, rfl, hx⟩ := hr.inv_o
      obtain ⟨h, l, -, -, V3, s', Vn, Rn⟩ := ih (stepa a .o) x hl hx
      rw [show stepa a .o - 3 = 2 + (2 * (a - 3) + 1) by simp only [stepa]; omega] at Vn
      obtain ⟨m, V2, Vn⟩ := visits_split 2 (2 * (a - 3) + 1) l s' Vn
      obtain ⟨s2, Va, Vb⟩ := visits_split (2 * (a - 3)) 1 m s' Vn
      have Vm : Visit (dS l) (dS m) := visits_one (visits_D 1 l m V2)
      refine ⟨dS l, dS m, v0010 V3, Vm, v1100 V3 Vm, dS s2, visits_D _ _ _ Va, ?_⟩
      exact .D (visits_one Vb) Rn
    | i =>
      have ha : 7 ≤ a := hok
      obtain ⟨x, rfl, hx⟩ := hr.inv_i
      obtain ⟨h, l, V1, V2, -, s', Vn, Rn⟩ := ih (stepa a .i) x hl hx
      refine ⟨(0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> x,
        (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> x,
        v0010 (v01 ((0 : Fin 2) >> x)),
        v000 x, v1100 (v01 ((0 : Fin 2) >> x)) (v000 x), ?_⟩
      have Vh : Visits (stepa a .i - 3 + 1) h s' := .succ V2 Vn
      by_cases hev : a % 2 = 0
      · refine ⟨iS s', ?_, ?_⟩
        · rw [show a - 3 = 1 + (1 + (2 * (stepa a .i - 3 + 1) + 1)) by simp only [stepa]; omega]
          exact visits_app (.succ (v01 ((1 : Fin 2) >> x)) (.zero _))
            (visits_app (.succ V1 (.zero _)) (visits_o1 _ Vh))
        · simp only [wOut, wFin, stepo, hev, ite_true, List.cons_append]
          exact .i Rn
      · refine ⟨oS s', ?_, ?_⟩
        · rw [show a - 3 = 1 + (1 + 2 * (stepa a .i - 3 + 1)) by simp only [stepa]; omega]
          exact visits_app (.succ (v01 ((1 : Fin 2) >> x)) (.zero _))
            (visits_app (.succ V1 (.zero _)) (visits_o _ _ _ Vh))
        · simp only [wOut, wFin, stepo, hev, ite_false, List.cons_append]
          exact .o Rn

/-! ## Non-halting -/

private theorem is_does_not_halt : IsNotHalt target_tm := by
  refine IsNotHalt.of_reachesPlus_invariant
    (P := fun c => ∃ j x s n, c = top (Pj j (Gw x)) ∧ Visit x s ∧ Rep (Tn n) s) start
    ⟨0, iS default, oS (oS default), 0, rfl, v0010 eps_o, .o (.o .nil)⟩ ?_
  rintro c ⟨j, x, s, n, rfl, Hx, Hr⟩
  obtain ⟨h, l, -, -, V3, s', Vn, Rn⟩ := access (Tn n) 4 s (legal_all n) Hr
  exact ⟨_, epoch j Hx V3, j + 1, l, s', n + 1, rfl, visits_one Vn, Rn⟩

private theorem target_tm_eq_target : target_tm = target := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

public section

/-- The machine `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target := by
  rw [← target_tm_eq_target]
  exact is_does_not_halt

end

end BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE
