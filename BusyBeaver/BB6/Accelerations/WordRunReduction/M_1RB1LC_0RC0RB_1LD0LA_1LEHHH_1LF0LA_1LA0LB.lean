/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.WordRunReduction.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Busy Beaver Holdout `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

/-! ## Section 1: Binary Counter Primitives and Tape Encodings -/

private abbrev zB := ListBlank (Fin 2)

private def ones1 : List (Fin 2) := [1]
private def zeros1 : List (Fin 2) := [0]
private def twos1 : List (Fin 2) := [1, 1]
private def zo : List (Fin 2) := [1, 0]
private def ones5 : List (Fin 2) := [1, 1, 1, 1, 1]
private def ld0 : List (Fin 2) := [0, 0, 0, 0, 0]
private def ld1 : List (Fin 2) := [0, 0, 0, 0, 1]

private def bit1 (b : Bool) : Fin 2 := if b then 1 else 0
private def lblock (b : Bool) : List (Fin 2) := if b then ld1 else ld0
private def rbit (b : Bool) : List (Fin 2) := if b then [1, 1] else [0, 1]

private def ldataOn : List Bool → zB → zB
  | [], l => l
  | b :: z, l => lblock b +> ldataOn z l

private def ldata (z : List Bool) : zB := ldataOn z default

private def rdataOn : List Bool → zB → zB
  | [], r => r
  | b :: w, r => rbit b +> rdataOn w r

private def rdata (w : List Bool) : zB := rdataOn w ([1] +> default)

private def valB : List Bool → ℕ
  | [] => 0
  | false :: t => 2 * valB t
  | true :: t => 2 * valB t + 1

private def remB : List Bool → ℕ
  | [] => 0
  | false :: t => 2 * remB t + 1
  | true :: t => 2 * remB t

private def incB : List Bool → List Bool
  | [] => []
  | false :: t => true :: t
  | true :: t => false :: incB t

private def incB_grow : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incB_grow t

private def addNatB : ℕ → List Bool → List Bool
  | _, [] => []
  | n, false :: wt => decide (n % 2 = 1) :: addNatB (n / 2) wt
  | n, true :: wt => decide (n % 2 = 0) :: addNatB ((n + 1) / 2) wt

private def trimB : List Bool → List Bool
  | [] => []
  | b :: rest =>
      let t := trimB rest
      match b, t with
      | false, [] => []
      | _, _ => b :: t

private def splitLeadingFalse : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: rest =>
      let p := splitLeadingFalse rest
      (p.1 + 1, p.2)
  | true :: rest => (0, rest)

private def wTailInc (steps : ℕ) : List Bool → List Bool
  | [] => []
  | w0 :: w_hi => w0 :: addNatB steps w_hi

private theorem pow2_pos (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem zero1_default : ([0] : List (Fin 2)) +> (default : zB) = default := by
  simp [ListBlank.append]

private theorem zero5_default : ld0 +> (default : zB) = default := by
  simp [ld0, ListBlank.append]

private theorem ldataOn_append (u v : List Bool) (L : zB) :
    ldataOn (u ++ v) L = ldataOn u (ldataOn v L) := by
  induction u with
  | nil => rfl
  | cons b us ih => simp only [List.cons_append, ldataOn, ih]

private theorem rdataOn_append (u v : List Bool) (R : zB) :
    rdataOn (u ++ v) R = rdataOn u (rdataOn v R) := by
  induction u with
  | nil => rfl
  | cons b us ih => simp only [List.cons_append, rdataOn, ih]

private theorem rdata_append (u v : List Bool) :
    rdata (u ++ v) = rdataOn u (rdata v) := rdataOn_append u v ([1] +> default)

private theorem ldata_trimB : ∀ z : List Bool, ldata (trimB z) = ldata z
  | [] => rfl
  | false :: rest => by
      have ih := ldata_trimB rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil =>
          rw [h] at ih
          change default = ld0 +> ldata rest
          rw [← ih]; exact zero5_default.symm
      | cons b t =>
          rw [h] at ih
          change ld0 +> ldata (b :: t) = ld0 +> ldata rest
          rw [ih]
  | true :: rest => by
      have ih := ldata_trimB rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil =>
          rw [h] at ih
          change ld1 +> ldata [] = ld1 +> ldata rest
          rw [ih]
      | cons b t =>
          rw [h] at ih
          change ld1 +> ldata (b :: t) = ld1 +> ldata rest
          rw [ih]

private theorem trimB_cons_true (t : List Bool) : trimB (true :: t) = true :: trimB t := rfl

private theorem trimB_tail_eq (b : Bool) (t : List Bool) (hz : trimB (b :: t) = b :: t) :
    trimB t = t := by
  cases b
  · dsimp only [trimB] at hz
    cases h : trimB t with
    | nil => rw [h] at hz; nomatch hz
    | cons b' ts =>
        rw [h] at hz
        exact (List.cons.inj hz).2
  · rw [trimB_cons_true] at hz
    exact (List.cons.inj hz).2

private theorem trimB_idemp : ∀ z : List Bool, trimB (trimB z) = trimB z
  | [] => rfl
  | false :: rest => by
      have ih := trimB_idemp rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => rfl
      | cons b t =>
          rw [h] at ih
          change trimB (false :: b :: t) = false :: b :: t
          unfold trimB
          rw [ih]
  | true :: rest => by
      rw [trimB_cons_true, trimB_cons_true, trimB_idemp rest]

private theorem trimB_append_cons_true (u : List Bool) (v : List Bool) (hv : trimB v = v) :
    trimB (u ++ true :: v) = u ++ true :: v := by
  induction u with
  | nil => rw [List.nil_append, trimB_cons_true, hv]
  | cons b us ih =>
      simp only [List.cons_append]
      cases b
      · dsimp only [trimB]; rw [ih]
        cases us <;> rfl
      · rw [trimB_cons_true, ih]

private theorem trimB_length_le : ∀ z : List Bool, (trimB z).length ≤ z.length
  | [] => le_rfl
  | false :: rest => by
      have ih := trimB_length_le rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => simp
      | cons b t => rw [h] at ih; simp only [List.length_cons] at ih ⊢; omega
  | true :: rest => by
      rw [trimB_cons_true]; simp only [List.length_cons]; have := trimB_length_le rest; omega

private theorem valB_add_remB : ∀ w : List Bool, valB w + remB w = 2 ^ w.length - 1
  | [] => rfl
  | false :: t => by
      have ih := valB_add_remB t
      have hp := pow2_pos t.length
      simp only [valB, remB, List.length_cons, Nat.pow_succ]
      omega
  | true :: t => by
      have ih := valB_add_remB t
      have hp := pow2_pos t.length
      simp only [valB, remB, List.length_cons, Nat.pow_succ]
      omega

private theorem valB_lt_pow (w : List Bool) : valB w < 2 ^ w.length := by
  have h := valB_add_remB w; have hp := pow2_pos w.length; omega

private theorem remB_lt_pow (w : List Bool) : remB w < 2 ^ w.length := by
  have h := valB_add_remB w; have hp := pow2_pos w.length; omega

private theorem valB_append (u v : List Bool) :
    valB (u ++ v) = valB u + 2 ^ u.length * valB v := by
  induction u with
  | nil => simp [valB]
  | cons b us ih =>
      cases b <;> simp only [List.cons_append, valB, List.length_cons, Nat.pow_succ, ih] <;> ring

private theorem valB_replicate_false : ∀ k : ℕ, valB (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, valB, valB_replicate_false k]

private theorem valB_replicate_true : ∀ k : ℕ, valB (List.replicate k true) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      have hp := pow2_pos k
      simp only [List.replicate_succ, valB, valB_replicate_true k, Nat.pow_succ]
      omega

private theorem remB_replicate_false : ∀ k : ℕ, remB (List.replicate k false) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      have hp := pow2_pos k
      simp only [List.replicate_succ, remB, remB_replicate_false k, Nat.pow_succ]
      omega

private theorem remB_replicate_true : ∀ k : ℕ, remB (List.replicate k true) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, remB, remB_replicate_true k]

private theorem remB_replicate_false_append (k : ℕ) (w : List Bool) :
    remB (List.replicate k false ++ w) + 1 = 2 ^ k * (remB w + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, remB, Nat.pow_succ]
      linarith

private theorem remB_eq_zero_iff : ∀ w : List Bool, remB w = 0 ↔ w = List.replicate w.length true
  | [] => by simp [remB]
  | false :: t => by
      simp only [remB, List.length_cons, List.replicate_succ]
      constructor
      · intro h; omega
      · intro h; injection h with h1; nomatch h1
  | true :: t => by
      simp only [remB, List.length_cons, List.replicate_succ]
      constructor
      · intro h
        have ht : remB t = 0 := by omega
        exact congrArg (true :: ·) ((remB_eq_zero_iff t).mp ht)
      · intro h
        injection h with _ h2
        have ht := (remB_eq_zero_iff t).mpr h2
        omega

private theorem incB_length : ∀ w : List Bool, (incB w).length = w.length
  | [] => rfl
  | false :: _ => rfl
  | true :: t => by simp [incB, incB_length t]

private theorem remB_incB_of_pos : ∀ w : List Bool, 0 < remB w → remB (incB w) + 1 = remB w
  | [], h => by simp [remB] at h
  | false :: t, _ => by simp [incB, remB]
  | true :: t, h => by
      simp only [remB] at h
      have ih := remB_incB_of_pos t (by omega)
      simp only [incB, remB]
      omega

private theorem valB_incB_of_pos (w : List Bool) (h : 0 < remB w) :
    valB (incB w) = valB w + 1 := by
  have h1 := valB_add_remB w
  have h2 := valB_add_remB (incB w)
  have h3 := remB_incB_of_pos w h
  rw [incB_length] at h2
  omega

private theorem incB_grow_ne_nil : ∀ z : List Bool, incB_grow z ≠ []
  | [] => by simp [incB_grow]
  | false :: _ => by simp [incB_grow]
  | true :: _ => by simp [incB_grow]

private theorem trimB_incB_grow : ∀ z : List Bool, trimB z = z → trimB (incB_grow z) = incB_grow z
  | [], _ => rfl
  | false :: t, hz => by
      have ht := trimB_tail_eq false t hz
      simp only [incB_grow, trimB_cons_true, ht]
  | true :: t, hz => by
      rw [trimB_cons_true] at hz
      injection hz with _ ht
      have ih := trimB_incB_grow t ht
      have hne := incB_grow_ne_nil t
      simp only [incB_grow, trimB, ih]
      cases h : incB_grow t with
      | nil => exact absurd h hne
      | cons _ _ => rfl

private theorem valB_incB_grow : ∀ z : List Bool, valB (incB_grow z) = valB z + 1
  | [] => rfl
  | false :: t => by simp [incB_grow, valB]
  | true :: t => by simp only [incB_grow, valB, valB_incB_grow t]; ring

private theorem incB_grow_length_le : ∀ z : List Bool, (incB_grow z).length ≤ z.length + 1
  | [] => le_rfl
  | false :: _ => by simp [incB_grow]
  | true :: t => by simp only [incB_grow, List.length_cons]; have := incB_grow_length_le t; omega

private theorem addNatB_zero : ∀ w : List Bool, addNatB 0 w = w
  | [] => rfl
  | false :: wt => by simp [addNatB, addNatB_zero wt]
  | true :: wt => by simp [addNatB, addNatB_zero wt]

private theorem addNatB_succ : ∀ (n : ℕ) (w : List Bool),
    addNatB (n + 1) w = incB (addNatB n w)
  | _, [] => rfl
  | n, false :: wt => by
      dsimp only [addNatB]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 = 1 := by omega
        have h2 : n % 2 ≠ 1 := by omega
        have h3 : (n + 1) / 2 = n / 2 := by omega
        simp [h1, h2, h3, incB]
      · have h1 : (n + 1) % 2 = 0 := by omega
        have h2 : n % 2 = 1 := by omega
        have h3 : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [h1, h2, h3, incB, addNatB_succ (n / 2) wt]
  | n, true :: wt => by
      dsimp only [addNatB]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 = 1 := by omega
        have h2 : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
        simp [h, h1, h2, incB, addNatB_succ ((n + 1) / 2) wt]
      · have h1 : (n + 1) % 2 = 0 := by omega
        have h2 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
        simp [h, h1, h2, incB]

private theorem addNatB_length : ∀ (n : ℕ) (w : List Bool), (addNatB n w).length = w.length
  | 0, w => by rw [addNatB_zero]
  | n + 1, w => by rw [addNatB_succ, incB_length, addNatB_length n w]

private theorem remB_addNatB : ∀ (n : ℕ) (w : List Bool), n ≤ remB w →
    remB (addNatB n w) = remB w - n
  | 0, w, _ => by simp [addNatB_zero]
  | n + 1, w, hn => by
      have ih := remB_addNatB n w (by omega)
      have hpos : 0 < remB (addNatB n w) := by omega
      rw [addNatB_succ, show remB (incB (addNatB n w)) = remB (addNatB n w) - 1 by
        have := remB_incB_of_pos _ hpos; omega]
      omega

private theorem valB_addNatB (n : ℕ) (w : List Bool) (hn : n ≤ remB w) :
    valB (addNatB n w) = valB w + n := by
  have h1 := valB_add_remB w
  have h2 := valB_add_remB (addNatB n w)
  have h3 := remB_addNatB n w hn
  rw [addNatB_length] at h2
  omega

private theorem addNatB_remB_eq_ones (w : List Bool) :
    addNatB (remB w) w = List.replicate w.length true := by
  have h0 : remB (addNatB (remB w) w) = 0 := by rw [remB_addNatB _ w le_rfl]; omega
  rw [← addNatB_length (remB w) w]
  exact (remB_eq_zero_iff _).mp h0

private theorem addNatB_pow2_sub1_zeros (a : ℕ) :
    addNatB (2 ^ a - 1) (List.replicate a false) = List.replicate a true := by
  have hr := remB_replicate_false a
  rw [← hr, addNatB_remB_eq_ones, List.length_replicate]

private theorem splitLeadingFalse_spec : ∀ z : List Bool, trimB z = z → z ≠ [] →
    let p := splitLeadingFalse z
    z = List.replicate p.1 false ++ true :: p.2 ∧ trimB p.2 = p.2 ∧ p.1 + 1 + p.2.length = z.length
  | [], _, hne => absurd rfl hne
  | true :: rest, hz, _ => by
      rw [trimB_cons_true] at hz
      injection hz with _ hr
      exact ⟨rfl, hr, by simp [splitLeadingFalse]; omega⟩
  | false :: rest, hz, _ => by
      have hne_r : rest ≠ [] := by
        intro h; subst h; simp [trimB] at hz
      have htr := trimB_tail_eq false rest hz
      have ih := splitLeadingFalse_spec rest htr hne_r
      rcases ih with ⟨heq, htrim, hlen⟩
      refine ⟨?_, htrim, ?_⟩
      · simp only [splitLeadingFalse, List.replicate_succ, List.cons_append]
        exact congrArg (false :: ·) heq
      · simp only [splitLeadingFalse, List.length_cons] at hlen ⊢; omega

private theorem valB_trimB : ∀ z : List Bool, valB (trimB z) = valB z
  | [] => rfl
  | false :: rest => by
      have ih := valB_trimB rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => rw [h] at ih; simp [valB, ← ih]
      | cons b t => rw [h] at ih; simp [valB, ih]
  | true :: rest => by
      rw [trimB_cons_true]; simp [valB, valB_trimB rest]

private theorem wTailInc_length (steps : ℕ) : ∀ w : List Bool, (wTailInc steps w).length = w.length
  | [] => rfl
  | _ :: wt => by simp [wTailInc, addNatB_length]

private theorem remB_wTailInc_tail (steps : ℕ) : ∀ w : List Bool, steps ≤ remB w.tail →
    remB (wTailInc steps w).tail = remB w.tail - steps
  | [], _ => by simp [wTailInc, remB]
  | _ :: wt, h => by simp only [wTailInc, List.tail_cons]; exact remB_addNatB steps wt h

private theorem remB_cons_ge (b : Bool) (wt : List Bool) :
    2 * remB wt ≤ remB (b :: wt) := by
  cases b <;> simp [remB]

private theorem remB_wTailInc_ge (steps : ℕ) (w : List Bool) (hw : 1 ≤ w.length)
    (hs : steps ≤ remB w.tail) :
    2 * (remB w.tail - steps) ≤ remB (wTailInc steps w) := by
  cases w with
  | nil => simp at hw
  | cons w0 wt =>
      simp only [wTailInc, List.tail_cons] at hs ⊢
      have := remB_cons_ge w0 (addNatB steps wt)
      rw [remB_addNatB steps wt hs] at this
      exact this

/-! ## Section 2: 3-Mode Word-Run Stack System (`TokL`: 3, `TokR`: 3, Kraft < 1) -/

private inductive WordMode where
  | B0
  | CL
  | FL
  deriving DecidableEq

private inductive TokL where
  | L0
  | L1
  | L01
  deriving DecidableEq

private inductive TokR where
  | R0
  | R1
  | R5
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L0 => [0, 0, 0, 0, 0]
    | .L1 => [0, 0, 0, 0, 1]
    | .L01 => [0, 1]
  stride
    | .L0 => 0
    | .L1 => 1
    | .L01 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0, 1]
    | .R1 => [1, 1]
    | .R5 => [1, 1, 1, 1, 1]
  stride
    | .R0 => 1
    | .R1 => 1
    | .R5 => 1
  offset _ := 1
  base := [1]
  regWord i := i.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .B0 => 1
  | .CL => 2
  | .FL => 5

private def vL : WordMode → HalfTapeView (Fin 2)
  | .B0 => .id [0]
  | _ => .id []

private def vR : WordMode → HalfTapeView (Fin 2)
  | .B0 => .id []
  | .CL => .id [1]
  | .FL => .id [1, 1, 1, 1]

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .B0 => (applyView (vL .B0) (encHalf specL s.regsL s.L)) {{qMode .B0}}>
      (applyView (vR .B0) (encHalf specR s.regsR s.R))
  | .CL => (applyView (vL .CL) (encHalf specL s.regsL s.L)) <{{qMode .CL}}
      (applyView (vR .CL) (encHalf specR s.regsR s.R))
  | .FL => (applyView (vL .FL) (encHalf specL s.regsL s.L)) <{{qMode .FL}}
      (applyView (vR .FL) (encHalf specR s.regsR s.R))

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : zB := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : zB := encHalf specR Fin.elim0 R

private theorem evalCfg_B0 (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.B0, rL, rR, L, R⟩ = ([0] +> eL L) {{1}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_CL (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.CL, rL, rR, L, R⟩ = (eL L) <{{2}} ([1] +> eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_FL (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.FL, rL, rR, L, R⟩ = (eL L) <{{5}} ([1, 1, 1, 1] +> eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private def pushRun {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d') :: rest =>
      if t = t' then (t, d' + k + 1) :: rest
      else (t, k) :: (t', d') :: rest

private theorem encHalf_pushRun {Tok : Type*} [DecidableEq Tok] {numRegs : ℕ}
    (spec : WordStackSpec (Fin 2) Tok numRegs)
    {t : Tok} (hs : spec.stride t = 1) (ho : spec.offset t = 1)
    (regs : Fin numRegs → ℕ) (k : ℕ) (xs : List (Tok × ℕ)) :
    encHalf spec regs (pushRun t k xs) = ((spec.word t) ^ (k + 1)) +> encHalf spec regs xs := by
  cases xs with
  | nil => simp [pushRun, encHalf, hs, ho]
  | cons f rest =>
      rcases f with ⟨t', d'⟩
      dsimp only [pushRun]
      split
      · rename_i heq; subst heq
        simp only [encHalf, hs, ho, one_mul]
        rw [show d' + k + 1 + 1 = (k + 1) + (d' + 1) by omega, list_pow_split, append_assoc_blank]
      · simp [encHalf, hs, ho]

private def encLDataL : List Bool → List (TokL × ℕ)
  | [] => []
  | false :: rest =>
      match encLDataL rest with
      | [] => []
      | r => (.L0, 0) :: r
  | true :: rest => pushRun .L1 0 (encLDataL rest)

private def decLDataL : List (TokL × ℕ) → List Bool
  | [] => []
  | (.L0, _) :: rest => false :: decLDataL rest
  | (.L1, d) :: rest => List.replicate (d + 1) true ++ decLDataL rest
  | _ :: rest => decLDataL rest

private def encRDataR : List Bool → List (TokR × ℕ)
  | [] => []
  | false :: wt => pushRun .R0 0 (encRDataR wt)
  | true :: wt => pushRun .R1 0 (encRDataR wt)

private def decRDataR : List (TokR × ℕ) → List Bool
  | [] => []
  | (.R0, d) :: rest => List.replicate (d + 1) false ++ decRDataR rest
  | (.R1, d) :: rest => List.replicate (d + 1) true ++ decRDataR rest
  | _ :: rest => decRDataR rest

private def countLeadingL0 : List (TokL × ℕ) → ℕ
  | (.L0, _) :: rest => countLeadingL0 rest + 1
  | _ => 0

private theorem mem_pushRun {Tok : Type*} [DecidableEq Tok] {t : Tok} {n : ℕ}
    {L : List (Tok × ℕ)} {f : Tok × ℕ} (hf : f ∈ pushRun t n L) :
    f.1 = t ∨ ∃ g ∈ L, f.1 = g.1 := by
  cases L with
  | nil => simp [pushRun] at hf; subst hf; exact Or.inl rfl
  | cons g r =>
      rcases g with ⟨t', d'⟩
      dsimp only [pushRun] at hf
      split at hf
      · simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact Or.inl rfl
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
      · simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact Or.inl rfl
        · exact Or.inr ⟨f, List.mem_cons.mpr hf, rfl⟩

private theorem encLDataL_only_L01 : ∀ (z : List Bool) (f : TokL × ℕ),
    f ∈ encLDataL z → f.1 = .L0 ∨ f.1 = .L1 := by
  intro z
  induction z with
  | nil => intro f hf; nomatch hf
  | cons b rest ih =>
      intro f hf
      cases b
      · dsimp only [encLDataL] at hf
        cases h : encLDataL rest with
        | nil => rw [h] at hf; nomatch hf
        | cons g r =>
            rw [h] at hf
            simp only [List.mem_cons] at hf
            rcases hf with rfl | hf
            · exact Or.inl rfl
            · exact ih f (by rw [h]; exact List.mem_cons.mpr hf)
      · dsimp only [encLDataL] at hf
        rcases mem_pushRun hf with h1 | ⟨g, hg, hfg⟩
        · exact Or.inr h1
        · rw [hfg]; exact ih g hg

private theorem encRDataR_only_R01 : ∀ (w : List Bool) (f : TokR × ℕ),
    f ∈ encRDataR w → f.1 = .R0 ∨ f.1 = .R1 := by
  intro w
  induction w with
  | nil => intro f hf; nomatch hf
  | cons b wt ih =>
      intro f hf
      cases b
      · dsimp only [encRDataR] at hf
        rcases mem_pushRun hf with h1 | ⟨g, hg, hfg⟩
        · exact Or.inl h1
        · rw [hfg]; exact ih g hg
      · dsimp only [encRDataR] at hf
        rcases mem_pushRun hf with h1 | ⟨g, hg, hfg⟩
        · exact Or.inr h1
        · rw [hfg]; exact ih g hg

private theorem eL_encLDataL : ∀ z : List Bool, eL (encLDataL z) = ldata z
  | [] => rfl
  | false :: rest => by
      have ih := eL_encLDataL rest
      dsimp only [encLDataL]
      cases h : encLDataL rest with
      | nil =>
          rw [h] at ih
          change default = ld0 +> ldata rest
          rw [← ih]; exact zero5_default.symm
      | cons f r =>
          rw [h] at ih
          change ld0 +> eL (f :: r) = ld0 +> ldata rest
          rw [ih]
  | true :: rest => by
      dsimp only [eL, encLDataL]
      rw [encHalf_pushRun specL rfl rfl Fin.elim0 0 (encLDataL rest)]
      exact congrArg (ld1 +> ·) (eL_encLDataL rest)

private theorem eR_encRDataR : ∀ w : List Bool, eR (encRDataR w) = rdata w
  | [] => rfl
  | false :: wt => by
      dsimp only [eR, encRDataR]
      rw [encHalf_pushRun specR rfl rfl Fin.elim0 0 (encRDataR wt)]
      exact congrArg ([0, 1] +> ·) (eR_encRDataR wt)
  | true :: wt => by
      dsimp only [eR, encRDataR]
      rw [encHalf_pushRun specR rfl rfl Fin.elim0 0 (encRDataR wt)]
      exact congrArg ([1, 1] +> ·) (eR_encRDataR wt)

private theorem encLDataL_eq_nil_iff : ∀ z : List Bool, encLDataL z = [] ↔ trimB z = []
  | [] => by simp [encLDataL, trimB]
  | false :: rest => by
      have ih := encLDataL_eq_nil_iff rest
      dsimp only [encLDataL, trimB]
      cases h1 : encLDataL rest <;> cases h2 : trimB rest
      · simp
      · rw [ih.mp h1] at h2; nomatch h2
      · rw [ih.mpr h2] at h1; nomatch h1
      · simp
  | true :: rest => by
      rw [trimB_cons_true]
      dsimp only [encLDataL, pushRun]
      cases encLDataL rest with
      | nil => simp
      | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp

private theorem decLDataL_pushRun_L1 (L : List (TokL × ℕ)) (k : ℕ)
    (h01 : ∀ f ∈ L, f.1 = .L0 ∨ f.1 = .L1) :
    decLDataL (pushRun .L1 k L) = List.replicate (k + 1) true ++ decLDataL L := by
  cases L with
  | nil => simp [pushRun, decLDataL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rcases h01 (t, d) List.mem_cons_self with rfl | rfl
      · simp [pushRun, decLDataL]
      · simp only [pushRun, ↓reduceIte, decLDataL]
        rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega,
          List.replicate_add, List.append_assoc]

private theorem decLDataL_encLDataL : ∀ z : List Bool, decLDataL (encLDataL z) = trimB z
  | [] => rfl
  | false :: rest => by
      have ih := decLDataL_encLDataL rest
      dsimp only [encLDataL, trimB]
      cases h1 : encLDataL rest with
      | nil =>
          have h2 := (encLDataL_eq_nil_iff rest).mp h1
          rw [h2]; rfl
      | cons f r =>
          rw [h1] at ih
          have hne : trimB rest ≠ [] := fun h2 => by
            have := (encLDataL_eq_nil_iff rest).mpr h2
            rw [h1] at this; nomatch this
          cases h2 : trimB rest with
          | nil => exact absurd h2 hne
          | cons b t => rw [h2] at ih; simp [decLDataL, ih]
  | true :: rest => by
      dsimp only [encLDataL]
      rw [decLDataL_pushRun_L1 _ 0 (encLDataL_only_L01 rest), decLDataL_encLDataL rest,
        trimB_cons_true]
      rfl

private theorem decRDataR_pushRun_R0 (R : List (TokR × ℕ))
    (h01 : ∀ f ∈ R, f.1 = .R0 ∨ f.1 = .R1) :
    decRDataR (pushRun .R0 0 R) = false :: decRDataR R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rcases h01 (t, d) List.mem_cons_self with rfl | rfl
      · simp [pushRun, decRDataR, List.replicate_succ]
      · simp [pushRun, decRDataR]

private theorem decRDataR_pushRun_R1 (R : List (TokR × ℕ))
    (h01 : ∀ f ∈ R, f.1 = .R0 ∨ f.1 = .R1) :
    decRDataR (pushRun .R1 0 R) = true :: decRDataR R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rcases h01 (t, d) List.mem_cons_self with rfl | rfl
      · simp [pushRun, decRDataR]
      · simp [pushRun, decRDataR, List.replicate_succ]

private theorem decRDataR_encRDataR : ∀ w : List Bool, decRDataR (encRDataR w) = w
  | [] => rfl
  | false :: wt => by
      dsimp only [encRDataR]
      rw [decRDataR_pushRun_R0 _ (encRDataR_only_R01 wt), decRDataR_encRDataR wt]
  | true :: wt => by
      dsimp only [encRDataR]
      rw [decRDataR_pushRun_R1 _ (encRDataR_only_R01 wt), decRDataR_encRDataR wt]

private theorem encLDataL_replicate_false_cons_true (k : ℕ) (z : List Bool) :
    encLDataL (List.replicate k false ++ true :: z) =
    List.replicate k (.L0, 0) ++ pushRun .L1 0 (encLDataL z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, encLDataL, ih]
      cases k with
      | zero =>
          dsimp only [List.replicate, List.nil_append, pushRun]
          cases encLDataL z with
          | nil => rfl
          | cons f r => rcases f with ⟨t, d⟩; cases t <;> rfl
      | succ _ => rfl

private theorem encLDataL_replicate_true (d : ℕ) (z : List Bool)
    (hz : z = [] ∨ ∃ t, z = false :: t) :
    encLDataL (List.replicate (d + 1) true ++ z) = (.L1, d) :: encLDataL z := by
  induction d with
  | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        encLDataL, pushRun]
      rcases hz with rfl | ⟨t, rfl⟩
      · rfl
      · dsimp only [encLDataL]; cases encLDataL t <;> rfl
  | succ d ih =>
      change pushRun .L1 0 (encLDataL (List.replicate (d + 1) true ++ z)) = (.L1, d + 1)
        :: encLDataL z
      rw [ih]; rfl

private theorem encLDataL_head_case (z : List Bool) (hzt : trimB z = z) :
    (z = [] ∧ encLDataL z = []) ∨
    (∃ (d : ℕ) (z_hi : List Bool), trimB z_hi = z_hi ∧ (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧
      z = List.replicate (d + 1) true ++ z_hi ∧ encLDataL z = (.L1, d) :: encLDataL z_hi) ∨
    (∃ zt : List Bool, trimB zt = zt ∧ zt ≠ [] ∧ z = false :: zt ∧
      encLDataL z = (.L0, 0) :: encLDataL zt) := by
  cases z with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons b rest =>
      cases b
      · have hne : rest ≠ [] := fun h => by subst h; simp [trimB] at hzt
        have htr := trimB_tail_eq false rest hzt
        have hne_enc : encLDataL rest ≠ [] := fun h =>
          hne (htr ▸ (encLDataL_eq_nil_iff rest).mp h)
        refine Or.inr (Or.inr ⟨rest, htr, hne, rfl, ?_⟩)
        dsimp only [encLDataL]
        cases h : encLDataL rest with
        | nil => exact absurd h hne_enc
        | cons _ _ => rfl
      · rw [trimB_cons_true] at hzt
        injection hzt with _ htr
        have ih := encLDataL_head_case rest htr
        rcases ih with ⟨rfl, _⟩ | ⟨d, z_hi, hz_hi_t, hz_hi_f, rfl, _⟩ | ⟨zt, hzt', hne, rfl, _⟩
        · exact Or.inr (Or.inl ⟨0, [], rfl, Or.inl rfl, rfl, rfl⟩)
        · refine Or.inr (Or.inl ⟨d + 1, z_hi, hz_hi_t, hz_hi_f, ?_, ?_⟩)
          · simp [List.replicate_succ]
          · exact encLDataL_replicate_true (d + 1) z_hi hz_hi_f
        · refine Or.inr (Or.inl ⟨0, false :: zt, ?_, Or.inr ⟨zt, rfl⟩, rfl, ?_⟩)
          · dsimp only [trimB]; rw [hzt']; cases zt with
            | nil => exact absurd rfl hne
            | cons _ _ => rfl
          · exact encLDataL_replicate_true 0 (false :: zt) (Or.inr ⟨zt, rfl⟩)

private theorem encLDataL_pushRun_L1_rep (a : ℕ) (z_rest : List Bool) :
    pushRun .L1 a (pushRun .L1 0 (encLDataL z_rest)) =
    encLDataL (List.replicate (a + 1) true ++ true :: z_rest) := by
  induction a with
  | zero =>
      change pushRun .L1 0 (pushRun .L1 0 (encLDataL z_rest)) =
        pushRun .L1 0 (pushRun .L1 0 (encLDataL z_rest))
      rfl
  | succ a ih =>
      rw [List.replicate_succ, List.cons_append]
      change pushRun .L1 (a + 1) (pushRun .L1 0 (encLDataL z_rest)) =
        pushRun .L1 0 (encLDataL (List.replicate (a + 1) true ++ true :: z_rest))
      rw [← ih]
      cases encLDataL z_rest with
      | nil => simp [pushRun]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => simp [pushRun]
          | L1 => simp [pushRun]; omega
          | L01 => simp [pushRun]

private theorem countLeadingL0_replicate_append (a : ℕ) (z_rest : List Bool) :
    countLeadingL0 (List.replicate a (.L0, 0) ++ pushRun .L1 0 (encLDataL z_rest)) = a := by
  induction a with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, pushRun]
      cases encLDataL z_rest with
      | nil => rfl
      | cons f r => rcases f with ⟨t, d⟩; cases t <;> rfl
  | succ a ih => simp [List.replicate_succ, countLeadingL0, ih]

private theorem encRDataR_cons_false_head (w : List Bool) :
    ∃ d r, encRDataR (false :: w) = (.R0, d) :: r := by
  dsimp only [encRDataR, pushRun]
  cases encRDataR w with
  | nil => exact ⟨0, [], rfl⟩
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp

private theorem pushRun_R5_encRDataR_false (d : ℕ) (w : List Bool) :
    pushRun .R5 d (encRDataR (false :: w)) = (.R5, d) :: encRDataR (false :: w) := by
  rcases encRDataR_cons_false_head w with ⟨d', r, hr⟩
  rw [hr]; rfl

/-! ### MergedRunFrames, AnchoredFrames, and Bit-Length Lemmas -/

private theorem mrgL_pushRun (t : TokL) (ht : 1 ≤ specL.stride t) (n : ℕ) :
    ∀ L : List (TokL × ℕ), MergedRunFrames specL L → MergedRunFrames specL (pushRun t n L)
  | [], _ => fun hs => by omega
  | (t', d') :: rest, hm => by
      dsimp only [pushRun]
      split
      · rename_i heq; subst heq
        cases rest with
        | nil => exact fun hs => by omega
        | cons _ _ => exact ⟨fun hs => by omega, hm.2.1, hm.2.2⟩
      · rename_i hne
        exact ⟨fun hs => by omega, fun _ => hne, hm⟩

private theorem mrgR_pushRun (t : TokR) (ht : 1 ≤ specR.stride t) (n : ℕ) :
    ∀ R : List (TokR × ℕ), MergedRunFrames specR R → MergedRunFrames specR (pushRun t n R)
  | [], _ => fun hs => by omega
  | (t', d') :: rest, hm => by
      dsimp only [pushRun]
      split
      · rename_i heq; subst heq
        cases rest with
        | nil => exact fun hs => by omega
        | cons _ _ => exact ⟨fun hs => by omega, hm.2.1, hm.2.2⟩
      · rename_i hne
        exact ⟨fun hs => by omega, fun _ => hne, hm⟩

private theorem mrgL_encLDataL : ∀ z : List Bool, MergedRunFrames specL (encLDataL z)
  | [] => trivial
  | false :: rest => by
      have ih := mrgL_encLDataL rest
      dsimp only [encLDataL]
      cases h : encLDataL rest with
      | nil => trivial
      | cons f r => rw [h] at ih; exact mergedRunFrames_cons_fixed rfl ih
  | true :: rest => mrgL_pushRun .L1 (by decide) 0 (encLDataL rest) (mrgL_encLDataL rest)

private theorem mrgR_encRDataR : ∀ w : List Bool, MergedRunFrames specR (encRDataR w)
  | [] => trivial
  | false :: wt => mrgR_pushRun .R0 (by decide) 0 (encRDataR wt) (mrgR_encRDataR wt)
  | true :: wt => mrgR_pushRun .R1 (by decide) 0 (encRDataR wt) (mrgR_encRDataR wt)

private theorem mrgR_R5_encRDataR_false (d : ℕ) (w : List Bool) :
    MergedRunFrames specR ((.R5, d) :: encRDataR (false :: w)) := by
  have hm := mrgR_encRDataR (false :: w)
  rcases encRDataR_cons_false_head w with ⟨d', r, hr⟩
  rw [hr] at hm ⊢
  exact ⟨fun hs => by simp [specR] at hs, fun _ => by decide, hm⟩

private theorem anchoredL_pushRun_nz (t : TokL) (ht : ∃ x ∈ specL.word t, x ≠ 0) (n : ℕ) :
    ∀ L : List (TokL × ℕ), AnchoredFrames specL L → AnchoredFrames specL (pushRun t n L)
  | [], _ => Or.inl ht
  | (t', d') :: rest, ha => by
      dsimp only [pushRun]
      split
      · rename_i heq; subst heq
        cases rest <;> exact ha
      · exact ha

private theorem anchoredL_encLDataL : ∀ z : List Bool, AnchoredFrames specL (encLDataL z)
  | [] => trivial
  | false :: rest => by
      have ih := anchoredL_encLDataL rest
      dsimp only [encLDataL]
      cases h : encLDataL rest with
      | nil => trivial
      | cons f r => rw [h] at ih; exact ih
  | true :: rest =>
      anchoredL_pushRun_nz .L1 ⟨1, by decide, by decide⟩ 0 (encLDataL rest)
        (anchoredL_encLDataL rest)

private theorem anchoredL_L01_cons (L : List (TokL × ℕ)) (ha : AnchoredFrames specL L) :
    AnchoredFrames specL ((.L01, 0) :: L) := by
  cases L with
  | nil => exact Or.inl ⟨1, by decide, by decide⟩
  | cons _ _ => exact ha

private theorem anchoredR_all : ∀ R : List (TokR × ℕ), AnchoredFrames specR R
  | [] => trivial
  | [_] => Or.inr ⟨1, by decide, by decide⟩
  | _ :: f₂ :: rest => anchoredR_all (f₂ :: rest)

private theorem stackBitLen_pushRun_L1 (k : ℕ) (L : List (TokL × ℕ)) :
    stackBitLen specL (pushRun .L1 k L) = 5 * (k + 1) + stackBitLen specL L := by
  cases L with
  | nil => simp [pushRun, stackBitLen, frameBitLen, specL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simp [pushRun, stackBitLen, frameBitLen, specL]
      | L1 => simp [pushRun, stackBitLen, frameBitLen, specL]; ring
      | L01 => simp [pushRun, stackBitLen, frameBitLen, specL]

private theorem stackBitLen_pushRun_R0 (R : List (TokR × ℕ)) :
    stackBitLen specR (pushRun .R0 0 R) = 2 + stackBitLen specR R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simp [pushRun, stackBitLen, frameBitLen, specR]; ring
      | R1 => simp [pushRun, stackBitLen, frameBitLen, specR]
      | R5 => simp [pushRun, stackBitLen, frameBitLen, specR]

private theorem stackBitLen_pushRun_R1 (R : List (TokR × ℕ)) :
    stackBitLen specR (pushRun .R1 0 R) = 2 + stackBitLen specR R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simp [pushRun, stackBitLen, frameBitLen, specR]
      | R1 => simp [pushRun, stackBitLen, frameBitLen, specR]; ring
      | R5 => simp [pushRun, stackBitLen, frameBitLen, specR]

private theorem stackBitLen_encLDataL : ∀ z : List Bool, trimB z = z →
    stackBitLen specL (encLDataL z) = 5 * z.length
  | [], _ => rfl
  | false :: rest, hz => by
      have hne : rest ≠ [] := fun h => by subst h; simp [trimB] at hz
      have htr := trimB_tail_eq false rest hz
      have hne_enc : encLDataL rest ≠ [] := fun h =>
        hne (htr ▸ (encLDataL_eq_nil_iff rest).mp h)
      have ih := stackBitLen_encLDataL rest htr
      dsimp only [encLDataL]
      cases h : encLDataL rest with
      | nil => exact absurd h hne_enc
      | cons f r =>
          rw [h] at ih
          change 5 + stackBitLen specL (f :: r) = 5 * (rest.length + 1)
          omega
  | true :: rest, hz => by
      rw [trimB_cons_true] at hz; injection hz with _ htr
      dsimp only [encLDataL]
      rw [stackBitLen_pushRun_L1, stackBitLen_encLDataL rest htr, List.length_cons]
      omega

private theorem stackBitLen_encRDataR : ∀ w : List Bool,
    stackBitLen specR (encRDataR w) = 2 * w.length
  | [] => rfl
  | false :: wt => by
      dsimp only [encRDataR]
      rw [stackBitLen_pushRun_R0, stackBitLen_encRDataR wt, List.length_cons]; omega
  | true :: wt => by
      dsimp only [encRDataR]
      rw [stackBitLen_pushRun_R1, stackBitLen_encRDataR wt, List.length_cons]; omega

private theorem frameBitLen_pos_L (f : TokL × ℕ) : 1 ≤ frameBitLen specL f := by
  rcases f with ⟨t, d⟩
  cases t with
  | L0 => simp [frameBitLen, specL]
  | L1 => simp [frameBitLen, specL]; omega
  | L01 => simp [frameBitLen, specL]

private theorem frameBitLen_pos_R (f : TokR × ℕ) : 1 ≤ frameBitLen specR f := by
  rcases f with ⟨t, d⟩; cases t <;> simp [frameBitLen, specR] <;> omega

private theorem not_popsTop_L_of_le {L L' : List (TokL × ℕ)}
    (hle : stackBitLen specL L ≤ stackBitLen specL L') : ¬ PopsTop L L' := by
  rintro ⟨f, rfl⟩
  have hp := frameBitLen_pos_L f
  simp only [stackBitLen] at hle
  omega

private theorem not_popsTop_R_of_le {R R' : List (TokR × ℕ)}
    (hle : stackBitLen specR R ≤ stackBitLen specR R') : ¬ PopsTop R R' := by
  rintro ⟨f, rfl⟩
  have hp := frameBitLen_pos_R f
  simp only [stackBitLen] at hle
  omega

private theorem topFrameBitLen_le_stackBitLen_L : ∀ L : List (TokL × ℕ),
    topFrameBitLen specL L ≤ stackBitLen specL L
  | [] => le_rfl
  | f :: _ => by simp [topFrameBitLen, stackBitLen]

/-! ### ValidState Definition -/

private def ValidMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .B0 =>
      (∃ z w : List Bool,
        trimB z = z ∧ z ≠ [] ∧ 1 ≤ w.length ∧
        L = encLDataL z ∧ R = encRDataR (false :: w) ∧
        valB z + remB w.tail < 2 ^ w.length) ∨
      (∃ (d : ℕ) (z_hi w : List Bool),
        trimB z_hi = z_hi ∧ 1 ≤ w.length ∧
        L = encLDataL (true :: z_hi) ∧ R = (.R5, d) :: encRDataR (false :: w) ∧
        2 ^ (d + 1) * (1 + 2 * valB z_hi) + remB w.tail < 2 ^ w.length)
  | .CL =>
      (∃ z w : List Bool,
        trimB z = z ∧ z ≠ [] ∧ 1 ≤ w.length ∧
        L = encLDataL z ∧ R = encRDataR (false :: w) ∧
        valB z + remB w.tail + 1 < 2 ^ w.length) ∨
      (∃ (d : ℕ) (z_hi w : List Bool),
        trimB z_hi = z_hi ∧ (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧ 1 ≤ w.length ∧
        L = encLDataL z_hi ∧ R = (.R5, d) :: encRDataR (false :: w) ∧
        (2 ^ (d + 1) - 1) + 2 ^ (d + 1) * valB z_hi + remB w.tail + 1 < 2 ^ w.length) ∨
      (∃ w : List Bool, L = [(.L01, 0)] ∧ R = encRDataR w)
  | .FL =>
      ∃ z_hi w : List Bool,
        trimB z_hi = z_hi ∧ (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧ 1 ≤ w.length ∧
        L = (.L01, 0) :: encLDataL z_hi ∧ R = encRDataR (false :: w) ∧
        (1 + 2 * valB z_hi) + remB w.tail + 1 < 2 ^ w.length

private def ValidState (s : Sys) : Prop := ValidMode s.mode s.L s.R

private theorem validState_merged_anchored (s : Sys) (hv : ValidState s) :
    MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
    AnchoredFrames specL s.L ∧ AnchoredFrames specR s.R := by
  refine ⟨?_, ?_, ?_, anchoredR_all s.R⟩
  · cases hm : s.mode <;> simp only [ValidState, ValidMode, hm] at hv
    · rcases hv with ⟨z, _, _, _, _, hL, _⟩ | ⟨_, z_hi, _, _, _, hL, _⟩ <;>
        (rw [hL]; exact mrgL_encLDataL _)
    · rcases hv with ⟨z, _, _, _, _, hL, _⟩ | ⟨_, z_hi, _, _, _, _, hL, _⟩ | ⟨_, hL, _⟩
      · rw [hL]; exact mrgL_encLDataL z
      · rw [hL]; exact mrgL_encLDataL z_hi
      · rw [hL]; exact fun _ => rfl
    · rcases hv with ⟨z_hi, _, _, _, _, hL, _⟩
      rw [hL]; exact mergedRunFrames_cons_fixed rfl (mrgL_encLDataL z_hi)
  · cases hm : s.mode <;> simp only [ValidState, ValidMode, hm] at hv
    · rcases hv with ⟨_, w, _, _, _, _, hR, _⟩ | ⟨d, _, w, _, _, _, hR, _⟩
      · rw [hR]; exact mrgR_encRDataR _
      · rw [hR]; exact mrgR_R5_encRDataR_false d w
    · rcases hv with ⟨_, w, _, _, _, _, hR, _⟩ | ⟨d, _, w, _, _, _, _, hR, _⟩ | ⟨w, _, hR⟩
      · rw [hR]; exact mrgR_encRDataR _
      · rw [hR]; exact mrgR_R5_encRDataR_false d w
      · rw [hR]; exact mrgR_encRDataR w
    · rcases hv with ⟨_, w, _, _, _, _, hR, _⟩
      rw [hR]; exact mrgR_encRDataR _
  · cases hm : s.mode <;> simp only [ValidState, ValidMode, hm] at hv
    · rcases hv with ⟨z, _, _, _, _, hL, _⟩ | ⟨_, z_hi, _, _, _, hL, _⟩ <;>
        (rw [hL]; exact anchoredL_encLDataL _)
    · rcases hv with ⟨z, _, _, _, _, hL, _⟩ | ⟨_, z_hi, _, _, _, _, hL, _⟩ | ⟨_, hL, _⟩
      · rw [hL]; exact anchoredL_encLDataL z
      · rw [hL]; exact anchoredL_encLDataL z_hi
      · rw [hL]; exact Or.inl ⟨1, by decide, by decide⟩
    · rcases hv with ⟨z_hi, _, _, _, _, hL, _⟩
      rw [hL]; exact anchoredL_L01_cons _ (anchoredL_encLDataL z_hi)

/-! ### Computable Closed-Form Seam Resolver & Macro-Transition `stepMacro` -/

private def resolveP13Empty (pad : ℕ) (k : ℕ) (w : List Bool) : List Bool × List Bool :=
  let q := k / 2
  if k % 2 = 0 then
    ([true], List.replicate (5 * q + pad) false ++ true :: w)
  else
    ([true], true :: List.replicate (5 * q + 2 + pad) false ++ true :: w)

private def resolveP13 : ℕ → ℕ → ℕ → List Bool → List Bool → List Bool × List Bool
  | 0, pad, k, _, w => resolveP13Empty pad k w
  | fuel + 1, pad, k, z, w =>
      match trimB z with
      | [] => resolveP13Empty pad k w
      | b :: zt =>
          let q := k / 2
          if k % 2 = 0 then
            let w_mid := List.replicate (5 * q + pad) false ++ true :: w
            let p4 := fun (k4 : ℕ) (z4 w4 : List Bool) =>
              let w_n := wTailInc (2 ^ (k4 + 1)) w4
              match trimB z4 with
              | [] => resolveP13Empty 1 (k4 + 1) w_n
              | false :: ztt =>
                  let k' := k4 + 1
                  let q' := k' / 2
                  if k' % 2 = 0 then
                    (incB_grow ztt, List.replicate (5 * q' + 1) false ++ true :: w_n)
                  else
                    resolveP13 fuel 0 0 ztt (List.replicate (5 * q' + 3) false ++ true :: w_n)
              | true :: ztt =>
                  let k' := k4 + 1
                  let q' := k' / 2
                  let zi := incB_grow ztt
                  if k' % 2 = 0 then
                    (zi, List.replicate (5 * q' + 1) true ++ false :: w_n)
                  else
                    let w_r := List.replicate (5 * q' + 3) false ++ true :: w_n
                    let ps := splitLeadingFalse zi
                    let w_r2 := wTailInc (2 ^ (ps.1 + 1) - 1) w_r
                    resolveP13 fuel 0 (ps.1 + 1) ps.2 w_r2
            if b then
              p4 0 zt w_mid
            else
              match trimB zt with
              | [] => ([true], w_mid)
              | zt' =>
                  let ps := splitLeadingFalse zt'
                  let w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  p4 (ps.1 + 1) ps.2 w_next
          else
            let w_mid := true :: List.replicate (5 * q + 2 + pad) false ++ true :: w
            if b then
              resolveP13 fuel 1 0 zt w_mid
            else
              match trimB zt with
              | [] => ([true], w_mid)
              | zt' =>
                  let ps := splitLeadingFalse zt'
                  let w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  resolveP13 fuel 1 (ps.1 + 1) ps.2 w_next

private def resolveP4Top (fuel : ℕ) (k4 : ℕ) (z4 w4 : List Bool) : List Bool × List Bool :=
  let w_n := wTailInc (2 ^ (k4 + 1)) w4
  match trimB z4 with
  | [] => resolveP13Empty 1 (k4 + 1) w_n
  | false :: ztt =>
      let k' := k4 + 1
      let q' := k' / 2
      if k' % 2 = 0 then
        (incB_grow ztt, List.replicate (5 * q' + 1) false ++ true :: w_n)
      else
        resolveP13 fuel 0 0 ztt (List.replicate (5 * q' + 3) false ++ true :: w_n)
  | true :: ztt =>
      let k' := k4 + 1
      let q' := k' / 2
      let zi := incB_grow ztt
      if k' % 2 = 0 then
        (zi, List.replicate (5 * q' + 1) true ++ false :: w_n)
      else
        let w_r := List.replicate (5 * q' + 3) false ++ true :: w_n
        let ps := splitLeadingFalse zi
        let w_r2 := wTailInc (2 ^ (ps.1 + 1) - 1) w_r
        resolveP13 fuel 0 (ps.1 + 1) ps.2 w_r2

private def resolveOverflow (z : List Bool) (w0 : Bool) (N : ℕ) : Sys :=
  let zt := trimB z
  let ps := splitLeadingFalse zt
  let a := ps.1
  let z_rest := ps.2
  if w0 then
    if a + 1 = N then
      let w2 :=
        if N % 2 = 1 then
          let q := N / 2
          List.replicate (5 * q + 1) false ++ List.replicate (2 * q + 2) true ++ [false]
        else
          let q := N / 2 - 1
          true :: List.replicate (5 * q + 3) false ++ List.replicate (2 * q + 3) true ++ [false]
      mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))
    else
      let w_next := wTailInc (2 ^ (a + 1) - 1) (List.replicate N false)
      let res := resolveP13 (z_rest.length + 1) 0 (a + 1) z_rest w_next
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))
  else
    if a + 1 = N then
      if N % 2 = 0 then
        let q := N / 2
        let w_halt := List.replicate (5 * q + 1) false ++ [true, false]
          ++ List.replicate (2 * q) true
        mkSys .CL [(.L01, 0)] (encRDataR w_halt)
      else
        let q := N / 2
        let w2 := [true, true] ++ List.replicate (5 * q + 2) false ++ [true, false] ++
          List.replicate (2 * q + 1) true
        mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))
    else if 1 ≤ a then
      let w_next := wTailInc (2 ^ a - 1) (true :: List.replicate N false)
      let res := resolveP4Top (z_rest.length + 1) a z_rest w_next
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))
    else
      let res := resolveP4Top (z_rest.length + 1) 0 z_rest (true :: List.replicate N false)
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .B0 =>
      match s.R with
      | (.R5, d) :: rr =>
          some (mkSys .B0 (List.replicate (d + 1) (.L0, 0) ++ s.L) rr)
      | _ =>
          match decRDataR s.R with
          | false :: w0 :: w_hi =>
              let rem := remB w_hi
              if 0 < rem then
                let a := countLeadingL0 s.L
                if 1 ≤ a then
                  let steps := 2 ^ a - 1
                  if steps ≤ rem then
                    some (mkSys .B0 (pushRun .L1 (a - 1) (s.L.drop a))
                      (encRDataR (false :: w0 :: addNatB steps w_hi)))
                  else
                    let z := decLDataL s.L
                    let z_next := addNatB rem (List.replicate a false) ++ z.drop a
                    some (mkSys .B0 (encLDataL z_next)
                      (encRDataR (false :: w0 :: List.replicate w_hi.length true)))
                else
                  some (mkSys .CL s.L (encRDataR (false :: w0 :: incB w_hi)))
              else
                some (resolveOverflow (decLDataL s.L) w0 (w_hi.length + 1))
          | _ => none
  | .CL =>
      match s.L with
      | [] => some (mkSys .B0 [(.L1, 0)] s.R)
      | (.L01, _) :: _ => none
      | (.L1, 0) :: lr => some (mkSys .FL ((.L01, 0) :: lr) s.R)
      | (.L1, d + 1) :: lr => some (mkSys .CL lr (pushRun .R5 (d + 1) s.R))
      | (.L0, _) :: lr => some (mkSys .B0 (pushRun .L1 0 lr) s.R)
  | .FL =>
      match s.L with
      | (.L01, 0) :: lr => some (mkSys .CL lr (pushRun .R5 0 s.R))
      | _ => none

/-! ## Section 3: Raw TM Execution Helpers & Parametric Counter/Sweep Lemmas -/

private theorem chk_eq {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : zB)
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound n q ls rs q' ls' rs' l r hbl hbr hc

private theorem chk {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : zB)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false false n q q' ls rs ls' rs' l r (fun h => nomatch h) (fun h => nomatch h) h₁ h₂ hc

private theorem chkL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (r : zB)
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r))
    (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true false n q q' ls rs ls' rs' default r (fun _ => rfl) (fun h => nomatch h) h₁ h₂ hc

private theorem chkR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l : zB)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default))
    (hc : checkHeadRight false true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false true n q q' ls rs ls' rs' l default (fun h => nomatch h) (fun _ => rfl) h₁ h₂ hc

private theorem chkLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default))
    (hc : checkHeadRight true true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true true n q q' ls rs ls' rs' default default (fun _ => rfl) (fun _ => rfl) h₁ h₂ hc

private theorem step_to_HL (q q' : Fin 6) (x w : Fin 2) (rs : List (Fin 2)) (l r : zB)
    (hm : target_tm q x = some (some q', Stmt.write w Dir.left)) :
    ((l {{q}}> ((x :: rs) +> r)) [target_tm]⊢^{1} (l <{{q'}} ((w :: rs) +> r))) := by
  simp [multiStep, step, hm, Turing.Tape.write, Turing.Tape.move, ListBlank.append]

private theorem ms_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h₁ : c₁ [target_tm]⊢^{m} c₂) (h₂ : c₂ [target_tm]⊢^{n} c₃) :
    c₁ [target_tm]⊢^{m + n} c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h₁ h₂

private theorem exists_ms_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {k₁ k₂ : ℕ}
    (h₁ : ∃ n, k₁ ≤ n ∧ c₁ [target_tm]⊢^{n} c₂)
    (h₂ : ∃ n, k₂ ≤ n ∧ c₂ [target_tm]⊢^{n} c₃) :
    ∃ n, k₁ + k₂ ≤ n ∧ c₁ [target_tm]⊢^{n} c₃ := by
  rcases h₁ with ⟨n₁, hn₁, hr₁⟩
  rcases h₂ with ⟨n₂, hn₂, hr₂⟩
  exact ⟨n₁ + n₂, by omega, ms_trans hr₁ hr₂⟩

private theorem chk_to_HL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q q₁ q' : Fin 6)
    (x w : Fin 2) (ls rs ls' rs' : List (Fin 2)) (l r : zB)
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) <{{q'}} ((w :: rs') +> r))
    (hc : checkHeadRight bl br target_tm m q ls rs q₁ ls' (x :: rs') = true)
    (hm : target_tm q₁ x = some (some q', Stmt.write w Dir.left)) :
    c₁ [target_tm]⊢^{m + 1} c₂ :=
  h₂ ▸ ms_trans (chk_eq bl br m q q₁ ls rs ls' (x :: rs') l r hbl hbr h₁ rfl hc)
    (step_to_HL q₁ q' x w rs' (ls' +> l) r hm)

/-! ### Elementary Parametric Sweeps -/

private theorem ones1_pow_five (k : ℕ) : ones5 ^ k = ones1 ^ (5 * k) := by
  have h5 : ones5 = ones1 ^ 5 := rfl
  rw [h5, list_pow_mul]

private theorem zeros1_pow_five (k : ℕ) (L : zB) :
    ((zeros1 ^ (5 * k)) +> L) = ldataOn (List.replicate k false) L := by
  induction k with
  | zero => simp [ldataOn]
  | succ k ih =>
      rw [show 5 * (k + 1) = 5 + 5 * k by ring, list_pow_split, append_assoc_blank, ih]
      rfl

private theorem twos1_pow_eq (k : ℕ) : twos1 ^ k = ones1 ^ (2 * k) := by
  have h2 : twos1 = ones1 ^ 2 := rfl
  rw [h2, list_pow_mul]

private theorem zo_pow_cons_one (k : ℕ) (R : zB) :
    ((zo ^ k) +> ([1] +> R)) = [1] +> rdataOn (List.replicate k false) R := by
  induction k with
  | zero => simp [rdataOn]
  | succ k ih =>
      rw [Counter.pow_succ_list, append_assoc_blank, ih]
      rfl

private theorem ones1_pow_rdata_true (k : ℕ) (R : zB) :
    ((ones1 ^ (2 * k)) +> R) = rdataOn (List.replicate k true) R := by
  induction k with
  | zero => simp [rdataOn]
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, list_pow_split, append_assoc_blank, ih]
      rfl

private theorem ones1_pow_succ_right (m : ℕ) (L : zB) :
    (ones1 ^ m) +> ([1] +> L) = (ones1 ^ (m + 1)) +> L := by
  change (ones1 ^ m) +> (ones1 +> L) = _
  rw [← append_assoc_blank, ← Counter.pow_succ_right]

private theorem zeros1_pow_succ_right (m : ℕ) (L : zB) :
    (zeros1 ^ m) +> ([0] +> L) = (zeros1 ^ (m + 1)) +> L := by
  change (zeros1 ^ m) +> (zeros1 +> L) = _
  rw [← append_assoc_blank, ← Counter.pow_succ_right]

private theorem zo_pow_succ_right (m : ℕ) (R : zB) :
    (zo ^ m) +> ([1, 0] +> R) = (zo ^ (m + 1)) +> R := by
  change (zo ^ m) +> (zo +> R) = _
  rw [← append_assoc_blank, ← Counter.pow_succ_right]

private theorem b_sweep1_right : ∀ (m : ℕ) (L R : zB),
    (L {{1}}> ((ones1 ^ m) +> R)) [target_tm]⊢^{m} (((zeros1 ^ m) +> L) {{1}}> R)
  | 0, L, R => by simp
  | m + 1, L, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 : (L {{1}}> ([1] +> ((ones1 ^ m) +> R))) [target_tm]⊢^{1}
          (([0] +> L) {{1}}> ((ones1 ^ m) +> R)) :=
        chk 1 1 1 [] [1] [0] [] L ((ones1 ^ m) +> R) rfl rfl (by decide)
      have h2 := b_sweep1_right m ([0] +> L) R
      rw [zeros1_pow_succ_right] at h2
      have h := ms_trans h1 h2
      rw [Nat.add_comm 1 m] at h
      exact h

private theorem b_sweep5_R5 (k : ℕ) (L R : zB) :
    (([0] +> L) {{1}}> ((ones5 ^ k) +> R)) [target_tm]⊢^{5 * k}
      (([0] +> ldataOn (List.replicate k false) L) {{1}}> R) := by
  rw [ones1_pow_five]
  have h := b_sweep1_right (5 * k) ([0] +> L) R
  have heq : (zeros1 ^ (5 * k)) +> ([0] +> L) = [0] +> ((zeros1 ^ (5 * k)) +> L) := by
    rw [zeros1_pow_succ_right, Counter.pow_succ_list, append_assoc_blank]; rfl
  rw [heq, zeros1_pow_five] at h
  exact h

private theorem b_push1_to_L : ∀ (m : ℕ) (L R : zB),
    (L {{1}}> ([0] +> ((ones1 ^ m) +> R))) [target_tm]⊢^{3 * m}
      (((ones1 ^ m) +> L) {{1}}> ([0] +> R))
  | 0, L, R => by simp
  | m + 1, L, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 : (L {{1}}> ([0, 1] +> ((ones1 ^ m) +> R))) [target_tm]⊢^{3}
          (([1] +> L) {{1}}> ([0] +> ((ones1 ^ m) +> R))) :=
        chk 3 1 1 [] [0, 1] [1] [0] L ((ones1 ^ m) +> R) rfl rfl (by decide)
      have h2 := b_push1_to_L m ([1] +> L) R
      rw [ones1_pow_succ_right] at h2
      rw [show 3 * (m + 1) = 3 + 3 * m by ring]
      exact ms_trans h1 h2

private theorem c_pop11_step (L R : zB) :
    (([1, 1] +> L) <{{2}} R) [target_tm]⊢^{2} (L <{{2}} ([1, 0] +> R)) :=
  chk_to_HL false false 1 2 0 2 1 1 [1] [1] [] [0] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 2 1 [1] [] L R) rfl (by decide) rfl

private theorem c_pop11_to_R : ∀ (k : ℕ) (L R : zB),
    (((twos1 ^ k) +> L) <{{2}} R) [target_tm]⊢^{2 * k} (L <{{2}} ((zo ^ k) +> R))
  | 0, L, R => by simp
  | k + 1, L, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := c_pop11_step ((twos1 ^ k) +> L) R
      have h2 := c_pop11_to_R k L ([1, 0] +> R)
      rw [zo_pow_succ_right] at h2
      rw [show 2 * (k + 1) = 2 + 2 * k by ring]
      exact ms_trans h1 h2

private theorem b_hit00_11 (L R : zB) :
    (([1, 1] +> L) {{1}}> ([0, 0] +> R)) [target_tm]⊢^{5} (L <{{2}} ([1, 0, 1, 1] +> R)) :=
  chk_to_HL false false 4 1 0 2 1 1 [1, 1] [0, 0] [] [0, 1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h) rfl rfl (by decide) rfl

private theorem b_hit00_11_default (L : zB) :
    (([1, 1] +> L) {{1}}> ([0] +> default)) [target_tm]⊢^{5} (L <{{2}}
      ([1, 0, 1, 1] +> default)) := by
  have h := b_hit00_11 L default
  have hz : ([0, 0] : List (Fin 2)) +> (default : zB) = [0] +> default :=
    congrArg ([0] +> ·) zero1_default
  rw [hz] at h
  exact h

private theorem c_pop_L1_to_FL (L R : zB) :
    ((ld1 +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{3} (([0, 1] +> L) <{{5}} ([1, 1, 1, 1] +> R)) :=
  chk_to_HL false false 2 2 4 5 0 1 [0, 0, 0, 1] [0, 1] [0, 1] [1, 1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 2 0 [0, 0, 0, 1] [1] L R) rfl (by decide) rfl

private theorem fl_L01_to_CL (L R : zB) :
    (([0, 1] +> L) <{{5}} ([1, 1, 1, 1] +> R)) [target_tm]⊢^{2} (L <{{2}} ([1] +> (ones5 +> R))) :=
  chk_to_HL false false 1 5 0 2 1 1 [1] [0, 1, 1, 1, 1] [] [1, 1, 1, 1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 5 0 [1] [1, 1, 1, 1] L R) rfl (by decide) rfl

private theorem c_pop_L1_step (L R : zB) :
    ((ld1 +> L) <{{2}} R) [target_tm]⊢^{5} (L <{{2}} (ones5 +> R)) :=
  chk_to_HL false false 4 2 0 2 1 1 [0, 0, 0, 1] [0] [] [1, 1, 1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 2 0 [0, 0, 0, 1] [] L R) rfl (by decide) rfl

private theorem c_pop_L1_rep : ∀ (k : ℕ) (L R : zB),
    (ldataOn (List.replicate k true) L <{{2}} R) [target_tm]⊢^{5 * k} (L <{{2}} ((ones5 ^ k) +> R))
  | 0, L, R => by simp [ldataOn]
  | k + 1, L, R => by
      simp only [List.replicate_succ, ldataOn, lblock]
      have h1 := c_pop_L1_step (ldataOn (List.replicate k true) L) R
      have h2 := c_pop_L1_rep k L (ones5 +> R)
      rw [← append_assoc_blank (ones5 ^ k) ones5 R, ← Counter.pow_succ_right] at h2
      rw [show 5 * (k + 1) = 5 + 5 * k by ring]
      exact ms_trans h1 h2

private theorem ones5_pow_cons_one (k : ℕ) (R : zB) :
    ((ones5 ^ k) +> ([1] +> R)) = [1] +> ((ones5 ^ k) +> R) := by
  rw [ones1_pow_five, ones1_pow_succ_right, Counter.pow_succ_list, append_assoc_blank]; rfl

private theorem ones5_pow_101 (k : ℕ) (R : zB) :
    ((ones5 ^ k) +> ([1, 0, 1] +> R)) = [1] +> ((ones5 ^ k) +> ([0, 1] +> R)) :=
  ones5_pow_cons_one k ([0, 1] +> R)

private theorem zo_pow_10111 (r : ℕ) (w : List Bool) :
    (zo ^ r) +> ([1, 0, 1, 1, 1] +> rdata w) =
      [1, 0, 1] +> rdata (List.replicate r false ++ true :: w) := by
  have hx : ([1, 0, 1, 1, 1] : List (Fin 2)) +> rdata w = [1] +> ([0, 1] +> ([1, 1] +> rdata w)) :=
    rfl
  rw [hx, zo_pow_cons_one, rdata_append]
  have haux : ∀ m : ℕ, rdataOn (List.replicate m false) ([0, 1] +> ([1, 1] +> rdata w)) =
      [0, 1] +> rdataOn (List.replicate m false) (rdata (true :: w)) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
        simp only [List.replicate_succ, rdataOn, rbit]
        exact congrArg ([0, 1] +> ·) ih
  exact congrArg ([1] +> ·) (haux r)

private theorem zo_pow_1011_default (N : ℕ) :
    (zo ^ N) +> ([1, 0, 1, 1] +> (default : zB)) = [1, 0, 1] +> rdata (List.replicate N false) := by
  have hx : ([1, 0, 1, 1] : List (Fin 2)) +> (default : zB) = [1] +> ([0, 1] +> ([1] +> default)) :=
    rfl
  rw [hx, zo_pow_cons_one]
  have haux : ∀ m : ℕ, rdataOn (List.replicate m false) ([0, 1] +> ([1] +> default)) =
      [0, 1] +> rdata (List.replicate m false) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
        simp only [List.replicate_succ, rdata, rdataOn, rbit] at ih ⊢
        exact congrArg ([0, 1] +> ·) ih
  exact congrArg ([1] +> ·) (haux N)

private theorem c_hit_L0 (L R : zB) :
    ((ld0 +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{10} (([0] +> (ld1 +> L)) {{1}}> R) :=
  chk 10 2 1 [0, 0, 0, 0] [0, 1] [0, 0, 0, 0, 0, 1] [] L R
    (cfg_headLeft_eq_headRight 2 0 [0, 0, 0, 0] [1] L R) rfl (by decide)

private theorem c_hit_default (R : zB) :
    (default <{{2}} ([1] +> R)) [target_tm]⊢^{10} (([0] +> (ld1 +> default)) {{1}}> R) := by
  have h := c_hit_L0 default R
  rw [zero5_default] at h
  exact h

private theorem carry_ldata_clean : ∀ (z : List Bool) (R : zB),
    ∃ n, 10 ≤ n ∧ (ldata z <{{2}} ([1] +> R)) [target_tm]⊢^{n}
      (([0] +> ldata (incB_grow z)) {{1}}> R)
  | [], R => ⟨10, le_rfl, c_hit_default R⟩
  | false :: zt, R => ⟨10, le_rfl, c_hit_L0 (ldata zt) R⟩
  | true :: zt, R => by
      have h1 : (ldata (true :: zt) <{{2}} ([1] +> R)) [target_tm]⊢^{5}
          (ldata zt <{{2}} ([1] +> (ones5 +> R))) := by
        have h := c_pop_L1_step (ldata zt) ([1] +> R)
        have hcomm : ones5 +> ([1] +> R) = [1] +> (ones5 +> R) := rfl
        rw [hcomm] at h
        exact h
      rcases carry_ldata_clean zt (ones5 +> R) with ⟨n2, hn2, h2⟩
      have h3 := b_sweep5_R5 1 (ldata (incB_grow zt)) R
      simp only [List.replicate_one, ldataOn, lblock, pow_one_list] at h3
      exact ⟨5 + n2 + 5, by omega, ms_trans (ms_trans h1 h2) h3⟩

/-! ### Normal R-Counter Increment & General Counter-Run Lemmas -/

private theorem split_incB : ∀ w_hi : List Bool, 0 < remB w_hi →
    ∃ (a : ℕ) (w_rest : List Bool),
      w_hi = List.replicate a true ++ false :: w_rest ∧
      incB w_hi = List.replicate a false ++ true :: w_rest
  | [], h => by simp [remB] at h
  | false :: wt, _ => ⟨0, wt, rfl, rfl⟩
  | true :: wt, h => by
      simp only [remB] at h
      rcases split_incB wt (by omega) with ⟨a, wr, hw, hi⟩
      exact ⟨a + 1, wr, by simp [List.replicate_succ, hw], by simp [incB, List.replicate_succ, hi]⟩

private theorem b0_inc_R (L : zB) (w0 : Bool) (w_hi : List Bool) (hrem : 0 < remB w_hi) :
    ∃ n, 24 ≤ n ∧
      (([0] +> L) {{1}}> ([0, 1] +> rdata (w0 :: w_hi))) [target_tm]⊢^{n}
        (L <{{2}} ([1, 0, 1] +> rdata (w0 :: incB w_hi))) := by
  rcases split_incB w_hi hrem with ⟨a, wr, hw, hi⟩
  rw [hi, hw]
  cases w0
  · -- w0 = false
    have hR_in : [0, 1] +> rdata (false :: (List.replicate a true ++ false :: wr)) =
        [0, 1, 0, 1] +> ((ones1 ^ (2 * a)) +> rdata (false :: wr)) := by
      change [0, 1, 0, 1] +> rdata (List.replicate a true ++ false :: wr) = _
      rw [rdata_append, ← ones1_pow_rdata_true]
    rw [hR_in]
    have h1 : (([0] +> L) {{1}}> ([0, 1, 0, 1] +> ((ones1 ^ (2 * a)) +> rdata (false :: wr))))
        [target_tm]⊢^{17}
        (([1, 1, 1, 1] +> L) {{1}}> ([0] +> ((ones1 ^ (2 * a)) +> rdata (false :: wr)))) :=
      chk 17 1 1 [0] [0, 1, 0, 1] [1, 1, 1, 1] [0] L _ rfl rfl (by decide)
    have h2 := b_push1_to_L (2 * a) ([1, 1, 1, 1] +> L) (rdata (false :: wr))
    have hL2 : (ones1 ^ (2 * a)) +> ([1, 1, 1, 1] +> L) = [1, 1] +> ((twos1 ^ (a + 1)) +> L) := by
      have h4 : ([1, 1, 1, 1] : List (Fin 2)) +> L = (twos1 ^ 2) +> L := rfl
      rw [← twos1_pow_eq, h4, ← append_assoc_blank, ← list_pow_split,
        show a + 2 = 1 + (a + 1) by omega, list_pow_split, append_assoc_blank]
      rfl
    rw [hL2] at h2
    have h3 := b_hit00_11 ((twos1 ^ (a + 1)) +> L) ([1] +> rdata wr)
    have h4 := c_pop11_to_R (a + 1) L ([1, 0, 1, 1, 1] +> rdata wr)
    have hR4 : (zo ^ (a + 1)) +> ([1, 0, 1, 1, 1] +> rdata wr) =
        [1, 0, 1] +> rdata (false :: (List.replicate a false ++ true :: wr)) := by
      rw [zo_pow_10111, List.replicate_succ, List.cons_append]
    rw [hR4] at h4
    exact ⟨17 + 3 * (2 * a) + 5 + 2 * (a + 1), by omega,
      ms_trans (ms_trans (ms_trans h1 h2) h3) h4⟩
  · -- w0 = true
    have hR_in : [0, 1] +> rdata (true :: (List.replicate a true ++ false :: wr)) =
        [0, 1, 1, 1] +> ((ones1 ^ (2 * a)) +> rdata (false :: wr)) := by
      change [0, 1, 1, 1] +> rdata (List.replicate a true ++ false :: wr) = _
      rw [rdata_append, ← ones1_pow_rdata_true]
    rw [hR_in]
    have h1 : (([0] +> L) {{1}}> ([0, 1, 1, 1] +> ((ones1 ^ (2 * a)) +> rdata (false :: wr))))
        [target_tm]⊢^{9}
        (([1, 1, 1, 0] +> L) {{1}}> ([0] +> ((ones1 ^ (2 * a)) +> rdata (false :: wr)))) :=
      chk 9 1 1 [0] [0, 1, 1, 1] [1, 1, 1, 0] [0] L _ rfl rfl (by decide)
    have h2 := b_push1_to_L (2 * a) ([1, 1, 1, 0] +> L) (rdata (false :: wr))
    have hL2 : (ones1 ^ (2 * a)) +> ([1, 1, 1, 0] +> L) =
        [1, 1] +> ((twos1 ^ a) +> ([1, 0] +> L)) := by
      have h31 : ([1, 1, 1, 0] : List (Fin 2)) +> L = (twos1 ^ 1) +> ([1, 0] +> L) := rfl
      rw [← twos1_pow_eq, h31, ← append_assoc_blank, ← list_pow_split,
        show a + 1 = 1 + a by omega, list_pow_split, append_assoc_blank]
      rfl
    rw [hL2] at h2
    have h3 := b_hit00_11 ((twos1 ^ a) +> ([1, 0] +> L)) ([1] +> rdata wr)
    have h4 := c_pop11_to_R a ([1, 0] +> L) ([1, 0, 1, 1, 1] +> rdata wr)
    rw [zo_pow_10111] at h4
    have h5 : (([1, 0] +> L) <{{2}} ([1, 0, 1] +> rdata (List.replicate a false ++ true :: wr)))
        [target_tm]⊢^{10}
        (L <{{2}} ([1, 0, 1] +> rdata (true :: (List.replicate a false ++ true :: wr)))) :=
      chk_to_HL false false 9 2 0 2 1 1 [0] [1, 1, 0, 1] [] [0, 1, 1, 1] L _
        (fun h => nomatch h) (fun h => nomatch h)
        (cfg_headLeft_eq_headRight 2 1 [0] [1, 0, 1] L _) rfl (by decide) rfl
    exact ⟨9 + 3 * (2 * a) + 5 + 2 * a + 10, by omega,
      ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5⟩

private theorem conf_step_on (c : List Bool) (L : zB) (w0 : Bool) (w_hi : List Bool)
    (hc : 0 < remB c) (hw : 0 < remB w_hi) :
    ∃ n, 34 ≤ n ∧
      (([0] +> ldataOn c L) {{1}}> ([0, 1] +> rdata (w0 :: w_hi))) [target_tm]⊢^{n}
        (([0] +> ldataOn (incB c) L) {{1}}> ([0, 1] +> rdata (w0 :: incB w_hi))) := by
  rcases split_incB c hc with ⟨k, ct, hceq, hinc⟩
  rw [hinc, hceq, ldataOn_append, ldataOn_append]
  rcases b0_inc_R (ldataOn (List.replicate k true) (ldataOn (false :: ct) L)) w0 w_hi hw with
    ⟨n1, hn1, h1⟩
  have h2 := c_pop_L1_rep k (ld0 +> ldataOn ct L) ([1, 0, 1] +> rdata (w0 :: incB w_hi))
  have hcomm : (ones5 ^ k) +> ([1, 0, 1] +> rdata (w0 :: incB w_hi)) =
      [1] +> ((ones5 ^ k) +> ([0, 1] +> rdata (w0 :: incB w_hi))) := ones5_pow_cons_one k _
  rw [hcomm] at h2
  have h3 := c_hit_L0 (ldataOn ct L) ((ones5 ^ k) +> ([0, 1] +> rdata (w0 :: incB w_hi)))
  have h4 := b_sweep5_R5 k (ld1 +> ldataOn ct L) ([0, 1] +> rdata (w0 :: incB w_hi))
  exact ⟨n1 + 5 * k + 10 + 5 * k, by omega,
    ms_trans (ms_trans (ms_trans h1 h2) h3) h4⟩

private theorem conf_iter_on : ∀ (m : ℕ) (c : List Bool) (L : zB) (w0 : Bool) (w_hi : List Bool),
    m ≤ remB c → m ≤ remB w_hi →
    ∃ n, 34 * m ≤ n ∧
      (([0] +> ldataOn c L) {{1}}> ([0, 1] +> rdata (w0 :: w_hi))) [target_tm]⊢^{n}
        (([0] +> ldataOn (addNatB m c) L) {{1}}> ([0, 1] +> rdata (w0 :: addNatB m w_hi)))
  | 0, c, L, w0, w_hi, _, _ => ⟨0, by omega, by simp [addNatB_zero]⟩
  | m + 1, c, L, w0, w_hi, hc, hw => by
      rcases conf_iter_on m c L w0 w_hi (by omega) (by omega) with ⟨n1, hn1, h1⟩
      have hc' : 0 < remB (addNatB m c) := by rw [remB_addNatB m c (by omega)]; omega
      have hw' : 0 < remB (addNatB m w_hi) := by rw [remB_addNatB m w_hi (by omega)]; omega
      rcases conf_step_on (addNatB m c) L w0 (addNatB m w_hi) hc' hw' with ⟨n2, hn2, h2⟩
      rw [← addNatB_succ, ← addNatB_succ] at h2
      exact ⟨n1 + n2, by omega, ms_trans h1 h2⟩

private theorem conf_carry_on (k : ℕ) (L : zB) (w0 : Bool) (w_hi : List Bool)
    (hw : 0 < remB w_hi) :
    ∃ n, 24 + 5 * k ≤ n ∧
      (([0] +> ldataOn (List.replicate k true) L) {{1}}> ([0, 1] +> rdata (w0 :: w_hi)))
        [target_tm]⊢^{n}
        (L <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> rdata (w0 :: incB w_hi)))) := by
  rcases b0_inc_R (ldataOn (List.replicate k true) L) w0 w_hi hw with ⟨n1, hn1, h1⟩
  have h2 := c_pop_L1_rep k L ([1, 0, 1] +> rdata (w0 :: incB w_hi))
  exact ⟨n1 + 5 * k, by omega, ms_trans h1 h2⟩

private theorem conf_zeros_to_seam (k : ℕ) (L : zB) (w : List Bool)
    (hw : 1 ≤ w.length) (hrem : 2 ^ k ≤ remB w.tail) :
    ∃ n, 24 ≤ n ∧
      (([0] +> ldataOn (List.replicate k false) L) {{1}}> ([0, 1] +> rdata w)) [target_tm]⊢^{n}
        (L <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> rdata (wTailInc (2 ^ k) w)))) := by
  cases w with
  | nil => simp at hw
  | cons w0 w_hi =>
      simp only [List.tail_cons] at hrem
      have hp := pow2_pos k
      have hm : 2 ^ k - 1 ≤ remB (List.replicate k false) := by rw [remB_replicate_false]
      rcases conf_iter_on (2 ^ k - 1) (List.replicate k false) L w0 w_hi hm (by omega) with
        ⟨n1, hn1, h1⟩
      rw [addNatB_pow2_sub1_zeros] at h1
      have hpos : 0 < remB (addNatB (2 ^ k - 1) w_hi) := by
        rw [remB_addNatB _ w_hi (by omega)]; omega
      rcases conf_carry_on k L w0 (addNatB (2 ^ k - 1) w_hi) hpos with ⟨n2, hn2, h2⟩
      rw [← addNatB_succ, show 2 ^ k - 1 + 1 = 2 ^ k by omega] at h2
      exact ⟨n1 + n2, by omega, ms_trans h1 h2⟩

private theorem conf_one_zeros_to_seam (a : ℕ) (L : zB) (w : List Bool)
    (hw : 1 ≤ w.length) (hrem : 2 ^ (a + 1) - 1 ≤ remB w.tail) :
    ∃ n, 24 ≤ n ∧
      (([0] +> (ld1 +> ldataOn (List.replicate a false) L)) {{1}}> ([0, 1] +> rdata w))
        [target_tm]⊢^{n}
        (L <{{2}} ((ones5 ^ (a + 1)) +> ([1, 0, 1] +> rdata (wTailInc (2 ^ (a + 1) - 1) w)))) := by
  cases w with
  | nil => simp at hw
  | cons w0 w_hi =>
      simp only [List.tail_cons] at hrem
      have hp := pow2_pos a
      have hc0 : remB (true :: List.replicate a false) = 2 ^ (a + 1) - 2 := by
        simp only [remB, remB_replicate_false, Nat.pow_succ]; omega
      have hrem_m : 2 ^ (a + 1) - 2 ≤ remB w_hi := by omega
      rcases conf_iter_on (2 ^ (a + 1) - 2) (true :: List.replicate a false) L w0 w_hi
        (by omega) hrem_m with ⟨n1, hn1, h1⟩
      have heq_c : addNatB (2 ^ (a + 1) - 2) (true :: List.replicate a false) =
          List.replicate (a + 1) true := by
        rw [← hc0, addNatB_remB_eq_ones]; simp
      rw [heq_c] at h1
      have hpos : 0 < remB (addNatB (2 ^ (a + 1) - 2) w_hi) := by
        rw [remB_addNatB _ w_hi hrem_m]; omega
      rcases conf_carry_on (a + 1) L w0 (addNatB (2 ^ (a + 1) - 2) w_hi) hpos with ⟨n2, hn2, h2⟩
      rw [← addNatB_succ, show 2 ^ (a + 1) - 2 + 1 = 2 ^ (a + 1) - 1 by
        have : 2 ≤ 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
        omega] at h2
      exact ⟨n1 + n2, by omega, ms_trans h1 h2⟩

/-! ### Unified Core Sweep Lemma (`core_sweep_C`) for All Seams & Edge Cases -/

private theorem b_sweep_odd_L (r : ℕ) (L : zB) (w : List Bool) :
    (L {{1}}> ([0] +> ((ones1 ^ (2 * r + 2)) +> ([0, 1] +> rdata w))))
      [target_tm]⊢^{8 * r + 11}
      (L <{{2}} ([1, 0, 1] +> rdata (List.replicate r false ++ true :: w))) := by
  have h1 := b_push1_to_L (2 * r + 2) L ([0, 1] +> rdata w)
  have hL : (ones1 ^ (2 * r + 2)) +> L = [1, 1] +> ((twos1 ^ r) +> L) := by
    rw [show 2 * r + 2 = 2 + 2 * r by ring, list_pow_split, append_assoc_blank, ← twos1_pow_eq]
    rfl
  rw [hL] at h1
  have h2 := b_hit00_11 ((twos1 ^ r) +> L) ([1] +> rdata w)
  have h3 := c_pop11_to_R r L ([1, 0, 1, 1, 1] +> rdata w)
  rw [zo_pow_10111] at h3
  rw [show 8 * r + 11 = 3 * (2 * r + 2) + 5 + 2 * r by ring]
  exact ms_trans (ms_trans h1 h2) h3

private theorem core_sweep_even (r : ℕ) (L : zB) (w : List Bool) :
    (([1] +> L) {{1}}> ([0] +> ((ones1 ^ (2 * r + 1)) +> ([0, 1] +> rdata w))))
      [target_tm]⊢^{8 * r + 8}
      (L <{{2}} ([1, 0, 1] +> rdata (List.replicate r false ++ true :: w))) := by
  have h1 := b_push1_to_L (2 * r + 1) ([1] +> L) ([0, 1] +> rdata w)
  have hL : (ones1 ^ (2 * r + 1)) +> ([1] +> L) = [1, 1] +> ((twos1 ^ r) +> L) := by
    rw [ones1_pow_succ_right, show 2 * r + 1 + 1 = 2 + 2 * r by ring,
      list_pow_split, append_assoc_blank, ← twos1_pow_eq]
    rfl
  rw [hL] at h1
  have h2 := b_hit00_11 ((twos1 ^ r) +> L) ([1] +> rdata w)
  have h3 := c_pop11_to_R r L ([1, 0, 1, 1, 1] +> rdata w)
  rw [zo_pow_10111] at h3
  rw [show 8 * r + 8 = 3 * (2 * r + 1) + 5 + 2 * r by ring]
  exact ms_trans (ms_trans h1 h2) h3

private theorem core_sweep_odd (r : ℕ) (L : zB) (w : List Bool) :
    (([1] +> L) {{1}}> ([0] +> ((ones1 ^ (2 * r + 2)) +> ([0, 1] +> rdata w))))
      [target_tm]⊢^{8 * r + 11}
      (([1] +> L) <{{2}} ([1, 0, 1] +> rdata (List.replicate r false ++ true :: w))) :=
  b_sweep_odd_L r ([1] +> L) w


/-! ## Section 4: Seam Resolution & Overflow Soundness -/

private theorem zeros_ldataOn_shift_gen (a b c d m n : ℕ) (L : zB)
    (h : a + 5 * m + b = c + 5 * n + d) :
    (zeros1 ^ a) +> ldataOn (List.replicate m false) ((zeros1 ^ b) +> L) =
      (zeros1 ^ c) +> ldataOn (List.replicate n false) ((zeros1 ^ d) +> L) := by
  rw [← zeros1_pow_five, ← zeros1_pow_five,
    ← append_assoc_blank, ← append_assoc_blank,
    ← append_assoc_blank, ← append_assoc_blank,
    ← list_pow_split, ← list_pow_split,
    ← list_pow_split, ← list_pow_split, h]

private theorem pow2_eq_mul_sub1 (n : ℕ) (h : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  cases n with | zero => omega | succ m => simp [Nat.pow_succ]; ring

private theorem pow2_eq_mul_sub2 (n : ℕ) (h : 2 ≤ n) : 2 ^ n = 4 * 2 ^ (n - 2) := by
  rcases n with _ | _ | m <;> try omega
  simp [Nat.pow_succ]; ring

private theorem pow2_eq_mul_sub3 (n : ℕ) (h : 3 ≤ n) : 2 ^ n = 8 * 2 ^ (n - 3) := by
  rcases n with _ | _ | _ | m <;> try omega
  simp [Nat.pow_succ]; ring

private theorem p1_entry (L R : zB) :
    (([1, 0] +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{2} (([1] +> L) {{1}}> ([0, 1] +> R)) :=
  chk 2 2 1 [0] [1, 1] [1] [0, 1] L R
    (cfg_headLeft_eq_headRight 2 1 [0] [1] L R) rfl (by decide)

private theorem p3_entry (L R : zB) :
    (([0, 0, 1, 0] +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{4} (([1] +> L) {{1}}>
      ([0, 1, 1, 1] +> R)) :=
  chk 4 2 1 [0, 1, 0] [0, 1] [1] [0, 1, 1, 1] L R
    (cfg_headLeft_eq_headRight 2 0 [0, 1, 0] [1] L R) rfl (by decide)

private theorem p31_entry (L R : zB) :
    (([0, 0, 1, 1] +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{4} (L <{{2}} ([1, 0, 1, 1, 1] +> R)) :=
  chk_to_HL false false 3 2 0 2 1 1 [0, 1, 1] [0, 1] [] [0, 1, 1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 2 0 [0, 1, 1] [1] L R) rfl (by decide) rfl

private theorem c_pop10_step (L R : zB) :
    (([1, 0] +> L) <{{2}} ([1, 0, 1] +> R)) [target_tm]⊢^{10} (L <{{2}} ([1, 0, 1, 1, 1] +> R)) :=
  chk_to_HL false false 9 2 0 2 1 1 [0] [1, 1, 0, 1] [] [0, 1, 1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 2 1 [0] [1, 0, 1] L R) rfl (by decide) rfl

private theorem p4_step (k : ℕ) (L R : zB) :
    (([0, 0, 0, 1, 0, 0, 0, 0] +> L) <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> R)))
      [target_tm]⊢^{5 * k + 18}
      (([0] +> ldataOn (List.replicate (k + 1) false) ([0, 0, 1] +> L)) {{1}}> ([0, 1] +> R)) := by
  rw [ones5_pow_101]
  have h1 : (([0, 0, 0, 1, 0, 0, 0, 0] +> L) <{{2}} ([1] +> ((ones5 ^ k) +> ([0, 1] +> R))))
      [target_tm]⊢^{10}
      (([1] +> L) {{1}}> ((ones1 ^ (5 * k + 8)) +> ([0, 1] +> R))) := by
    have ha : (ones1 ^ (5 * k + 8)) +> ([0, 1] +> R) =
        [1, 1, 1, 1, 1, 1, 1, 1] +> ((ones5 ^ k) +> ([0, 1] +> R)) := by
      rw [show 5 * k + 8 = 8 + 5 * k by omega, list_pow_split, append_assoc_blank, ← ones1_pow_five]
      rfl
    rw [ha]
    exact chk 10 2 1 [0, 0, 1, 0, 0, 0, 0] [0, 1] [1] [1, 1, 1, 1, 1, 1, 1, 1] L
      ((ones5 ^ k) +> ([0, 1] +> R))
      (cfg_headLeft_eq_headRight 2 0 [0, 0, 1, 0, 0, 0, 0] [1] L _) rfl (by decide)
  have h2 := b_sweep1_right (5 * k + 8) ([1] +> L) ([0, 1] +> R)
  have hL : (zeros1 ^ (5 * k + 8)) +> ([1] +> L) =
      [0] +> ldataOn (List.replicate (k + 1) false) ([0, 0, 1] +> L) := by
    rw [show 5 * k + 8 = 1 + (5 * (k + 1) + 2) by omega, list_pow_split, append_assoc_blank,
      list_pow_split, append_assoc_blank, zeros1_pow_five]
    rfl
  rw [hL] at h2
  rw [show 5 * k + 18 = 10 + (5 * k + 8) by omega]
  exact ms_trans h1 h2

private def seamPrefix (pad : ℕ) : List (Fin 2) :=
  if pad = 0 then [1] else [0, 0, 1]

private theorem ldata_eq_zero4_append : ∀ (b : Bool) (z : List Bool),
    lblock b +> ldata z = [0, 0, 0, 0] +> ([bit1 b] +> ldata z)
  | false, _ => rfl
  | true, _ => rfl

private theorem p13_entry_step (pad k : ℕ) (hpad : pad = 0 ∨ pad = 1) (L : zB) (w : List Bool) :
    ∃ n, 2 ≤ n ∧
      ((seamPrefix pad +> ([0] +> L)) <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> rdata w)))
        [target_tm]⊢^{n}
        (([1] +> L) {{1}}> ([0] +> ((ones1 ^ (5 * k + 2 * pad + 1)) +> ([0, 1] +> rdata w)))) := by
  rw [ones5_pow_101]
  rcases hpad with rfl | rfl
  · refine ⟨2, le_rfl, ?_⟩
    have h := p1_entry L ((ones5 ^ k) +> ([0, 1] +> rdata w))
    have hR : [0, 1] +> ((ones5 ^ k) +> ([0, 1] +> rdata w)) =
        [0] +> ((ones1 ^ (5 * k + 2 * 0 + 1)) +> ([0, 1] +> rdata w)) := by
      rw [show 5 * k + 2 * 0 + 1 = 1 + 5 * k by omega, list_pow_split, append_assoc_blank,
        ← ones1_pow_five]
      rfl
    rw [hR] at h
    exact h
  · refine ⟨4, by omega, ?_⟩
    have h := p3_entry L ((ones5 ^ k) +> ([0, 1] +> rdata w))
    have hR : [0, 1, 1, 1] +> ((ones5 ^ k) +> ([0, 1] +> rdata w)) =
        [0] +> ((ones1 ^ (5 * k + 2 * 1 + 1)) +> ([0, 1] +> rdata w)) := by
      rw [show 5 * k + 2 * 1 + 1 = 3 + 5 * k by omega, list_pow_split, append_assoc_blank,
        ← ones1_pow_five]
      rfl
    rw [hR] at h
    exact h

private theorem p13_empty_sound (pad k : ℕ) (hpad : pad = 0 ∨ pad = 1) (w : List Bool)
    (hw1 : 1 ≤ w.length) :
    let res := resolveP13Empty pad k w
    trimB res.1 = res.1 ∧ res.1 ≠ [] ∧ w.length < res.2.length ∧ res.1.length + 1 ≤ res.2.length ∧
    ∃ n, 1 ≤ n ∧
      ((seamPrefix pad +> default) <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> rdata w)))
        [target_tm]⊢^{n}
        (([0] +> ldata res.1) {{1}}> ([0, 1] +> rdata res.2)) := by
  have hz0 : seamPrefix pad +> default = seamPrefix pad +> ([0] +> default) := by
    rw [zero1_default]
  rcases p13_entry_step pad k hpad default w with ⟨n1, hn1, h1⟩
  rw [← hz0] at h1
  dsimp only [resolveP13Empty]
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hk : k = 2 * (k / 2) := by omega
    have hr : 5 * k + 2 * pad + 1 = 2 * (5 * (k / 2) + pad) + 1 := by omega
    rw [hr] at h1
    have h2 := core_sweep_even (5 * (k / 2) + pad) default w
    have h3 := c_hit_default ([0, 1] +> rdata (List.replicate (5 * (k / 2) + pad) false ++ true
      :: w))
    refine ⟨rfl, by decide, ?_, ?_, n1 + (8 * (5 * (k / 2) + pad) + 8) + 10, by omega,
      ms_trans (ms_trans h1 h2) h3⟩
    · simp; omega
    · simp; omega
  · simp only [hev, ↓reduceIte]
    have hk : k = 2 * (k / 2) + 1 := by omega
    have hr : 5 * k + 2 * pad + 1 = 2 * (5 * (k / 2) + 2 + pad) + 2 := by omega
    rw [hr] at h1
    have h2 := core_sweep_odd (5 * (k / 2) + 2 + pad) default w
    have hL1 : ([1] : List (Fin 2)) +> (default : zB) = [1, 0] +> default := by
      change [1] +> default = [1] +> ([0] +> default); rw [zero1_default]
    have h2' : (([1] +> default) {{1}}> ([0] +> ((ones1 ^ (2 * (5 * (k / 2) + 2 + pad) + 2)) +>
      ([0, 1] +> rdata w))))
        [target_tm]⊢^{8 * (5 * (k / 2) + 2 + pad) + 11}
        (([1, 0] +> default) <{{2}} ([1, 0, 1] +> rdata (List.replicate
          (5 * (k / 2) + 2 + pad) false ++ true :: w))) := by
      conv_rhs => rw [← hL1]
      exact h2
    have h3 := c_pop10_step default (rdata (List.replicate (5 * (k / 2) + 2 + pad) false ++ true
      :: w))
    have h4 := c_hit_default ([0, 1] +> rdata (true :: List.replicate (5 * (k / 2) + 2 + pad) false
      ++ true :: w))
    refine ⟨rfl, by decide, ?_, ?_, n1 + (8 * (5 * (k / 2) + 2 + pad) + 11) + 10 + 10, by omega,
      ms_trans (ms_trans (ms_trans h1 h2') h3) h4⟩
    · simp; omega
    · simp; omega

private def InvP13 (pad k : ℕ) (z w : List Bool) : Prop :=
  (pad = 0 ∨ pad = 1) ∧
  1 ≤ w.length ∧
  z.length + 1 ≤ w.length ∧
  2 ^ z.length ≤ remB w + 1 ∧
  (pad = 0 → k = 0 → 2 ^ (z.length + 1) ≤ remB w + 1)

private def InvP4 (k4 : ℕ) (z4 w4 : List Bool) : Prop :=
  1 ≤ w4.length ∧
  z4.length + 1 ≤ w4.length ∧
  2 ^ (k4 + 1) + 2 ^ z4.length ≤ remB w4.tail + 1

private theorem pow2_le_pow2 {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem resolveP4_core_sound (fuel : ℕ)
    (ih : ∀ (pad k : ℕ) (z w : List Bool),
      z.length ≤ fuel → InvP13 pad k z w →
      let res := resolveP13 fuel pad k z w
      trimB res.1 = res.1 ∧ res.1 ≠ [] ∧ w.length < res.2.length ∧ res.1.length + 1 ≤ res.2.length ∧
      ∃ n, 1 ≤ n ∧
        ((seamPrefix pad +> ldata z) <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> rdata w)))
          [target_tm]⊢^{n}
          (([0] +> ldata res.1) {{1}}> ([0, 1] +> rdata res.2)))
    (k4 : ℕ) (z4 w4 : List Bool) (hzf : z4.length ≤ fuel + 1) (hinv : InvP4 k4 z4 w4) :
    let res := resolveP4Top fuel k4 z4 w4
    trimB res.1 = res.1 ∧ res.1 ≠ [] ∧ w4.length < res.2.length ∧ res.1.length + 1 ≤ res.2.length ∧
    ∃ n, 1 ≤ n ∧
      (([0, 0, 0, 1] +> ldata z4) <{{2}} ((ones5 ^ k4) +> ([1, 0, 1] +> rdata w4)))
        [target_tm]⊢^{n}
        (([0] +> ldata res.1) {{1}}> ([0, 1] +> rdata res.2)) := by
  rcases hinv with ⟨hw4, hzw4, hrem4⟩
  have h1z : 1 ≤ 2 ^ z4.length := pow2_pos z4.length
  have hstep_rem : 2 ^ (k4 + 1) ≤ remB w4.tail := by omega
  have hwn_len : (wTailInc (2 ^ (k4 + 1)) w4).length = w4.length := wTailInc_length _ w4
  have hwn_rem_tail : remB (wTailInc (2 ^ (k4 + 1)) w4).tail = remB w4.tail - 2 ^ (k4 + 1) :=
    remB_wTailInc_tail _ w4 hstep_rem
  have hwn_rem : 2 * (remB w4.tail - 2 ^ (k4 + 1)) ≤ remB (wTailInc (2 ^ (k4 + 1)) w4) :=
    remB_wTailInc_ge _ w4 hw4 hstep_rem
  dsimp only [resolveP4Top]
  rw [← ldata_trimB z4]
  have htrim_len : (trimB z4).length ≤ z4.length := trimB_length_le z4
  have htrim_id : trimB (trimB z4) = trimB z4 := trimB_idemp z4
  cases hzt : trimB z4 with
  | nil =>
      -- P4 with empty trimmed z4: [0,0,0,1] +> default = [0,0,0,1,0,0,0,0] +> default
      have h04 : ([0, 0, 0, 1] : List (Fin 2)) +> (default : zB) = [0, 0, 0, 1, 0, 0, 0,
        0] +> default := by
        change [0, 0, 0, 1] +> default = [0, 0, 0, 1] +> ([0] +> ([0] +> ([0] +> ([0] +> default))))
        simp only [zero1_default]
      have h1 := p4_step k4 default (rdata w4)
      rw [← h04] at h1
      rcases conf_zeros_to_seam (k4 + 1) ([0, 0, 1] +> default) w4 hw4 hstep_rem with ⟨n2, hn2, h2⟩
      rcases p13_empty_sound 1 (k4 + 1) (Or.inr rfl) (wTailInc (2 ^ (k4 + 1)) w4)
        (hwn_len ▸ hw4) with
        ⟨htr, hne, hwl, hzl, n3, hn3, h3⟩
      rw [hwn_len] at hwl
      exact ⟨htr, hne, hwl, hzl, (5 * k4 + 18) + n2 + n3, by omega,
        ms_trans (ms_trans h1 h2) h3⟩
  | cons b ztt =>
      rw [hzt] at htrim_len htrim_id
      have hztt_len : ztt.length + 1 ≤ z4.length := by simpa using htrim_len
      have hztt_trim : trimB ztt = ztt := trimB_tail_eq b ztt htrim_id
      have h1 := p4_step k4 ([bit1 b] +> ldata ztt) (rdata w4)
      have hL_eq : [0, 0, 0, 1, 0, 0, 0, 0] +> ([bit1 b] +> ldata ztt) =
          [0, 0, 0, 1] +> ldata (b :: ztt) := by
        change [0, 0, 0, 1] +> ([0, 0, 0, 0] +> ([bit1 b] +> ldata ztt)) = _
        rw [← ldata_eq_zero4_append]; rfl
      rw [hL_eq] at h1
      rcases conf_zeros_to_seam (k4 + 1) ([0, 0, 1, bit1 b] +> ldata ztt) w4 hw4 hstep_rem with
        ⟨n2, hn2, h2⟩
      cases b
      · -- b = false: [0, 0, 1, 0] +> ldata ztt -> P30(k4 + 1)
        have h3 := p3_entry (ldata ztt) ((ones5 ^ (k4 + 1)) +> ([0,
          1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4)))
        rw [← ones5_pow_101] at h3
        by_cases hev : (k4 + 1) % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hq : 5 * (k4 + 1) + 3 = 2 * (5 * ((k4 + 1) / 2) + 1) + 1 := by omega
          have hR3 : [0, 1, 1, 1] +> ((ones5 ^ (k4 + 1)) +> ([0, 1] +> rdata
            (wTailInc (2 ^ (k4 + 1)) w4))) =
              [0] +> ((ones1 ^ (2 * (5 * ((k4 + 1) / 2) + 1) + 1)) +>
                ([0, 1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4))) := by
            conv_rhs =>
              rw [← hq, show 5 * (k4 + 1) + 3 = 3 + 5 * (k4 + 1) by omega, list_pow_split,
                append_assoc_blank, ← ones1_pow_five]
            rfl
          rw [hR3] at h3
          have h4 := core_sweep_even (5 * ((k4 + 1) / 2) + 1) (ldata ztt)
            (wTailInc (2 ^ (k4 + 1)) w4)
          rcases carry_ldata_clean ztt ([0, 1] +> rdata (List.replicate
            (5 * ((k4 + 1) / 2) + 1) false ++ true :: wTailInc (2 ^ (k4 + 1)) w4)) with
            ⟨n5, hn5, h5⟩
          have hinc_len := incB_grow_length_le ztt
          refine ⟨trimB_incB_grow ztt hztt_trim, incB_grow_ne_nil ztt, ?_, ?_,
            (5 * k4 + 18) + n2 + 4 + (8 * (5 * ((k4 + 1) / 2) + 1) + 8) + n5, by omega,
            ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5⟩
          · simp [hwn_len]; omega
          · simp [hwn_len]; omega
        · simp only [hev, ↓reduceIte]
          have hq : 5 * (k4 + 1) + 3 = 2 * (5 * ((k4 + 1) / 2) + 3) + 2 := by omega
          have hR3 : [0, 1, 1, 1] +> ((ones5 ^ (k4 + 1)) +> ([0, 1] +> rdata
            (wTailInc (2 ^ (k4 + 1)) w4))) =
              [0] +> ((ones1 ^ (2 * (5 * ((k4 + 1) / 2) + 3) + 2)) +>
                ([0, 1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4))) := by
            conv_rhs =>
              rw [← hq, show 5 * (k4 + 1) + 3 = 3 + 5 * (k4 + 1) by omega, list_pow_split,
                append_assoc_blank, ← ones1_pow_five]
            rfl
          rw [hR3] at h3
          have h4 := core_sweep_odd (5 * ((k4 + 1) / 2) + 3) (ldata ztt)
            (wTailInc (2 ^ (k4 + 1)) w4)
          let w_new := List.replicate (5 * ((k4 + 1) / 2) + 3) false ++ true
            :: wTailInc (2 ^ (k4 + 1)) w4
          have hinv_new : InvP13 0 0 ztt w_new := by
            refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_⟩
            · simp [w_new, hwn_len]; omega
            · simp [w_new, hwn_len]; omega
            · have hrb : remB w_new + 1 = 2 ^ (5 * ((k4 + 1) / 2)
                + 3) * (2 * remB (wTailInc (2 ^ (k4 + 1)) w4) + 1) := by
                simp only [w_new, remB_replicate_false_append, remB]
              have hp3 : 8 ≤ 2 ^ (5 * ((k4 + 1) / 2) + 3) := by
                have := pow2_le_pow2 (a := 3) (b := 5 * ((k4 + 1) / 2) + 3) (by omega)
                norm_num at this; exact this
              have hpz : 2 ^ (ztt.length + 1) ≤ 2 ^ z4.length := pow2_le_pow2 hztt_len
              have hpz0 := pow2_pos ztt.length
              have h2r : 2 ^ ztt.length ≤ 2 * remB (wTailInc (2 ^ (k4 + 1)) w4) + 1 := by
                rw [Nat.pow_succ] at hpz; omega
              nlinarith
            · intro _ _
              have hrb : remB w_new + 1 = 2 ^ (5 * ((k4 + 1) / 2)
                + 3) * (2 * remB (wTailInc (2 ^ (k4 + 1)) w4) + 1) := by
                simp only [w_new, remB_replicate_false_append, remB]
              have hp3 : 8 ≤ 2 ^ (5 * ((k4 + 1) / 2) + 3) := by
                have := pow2_le_pow2 (a := 3) (b := 5 * ((k4 + 1) / 2) + 3) (by omega)
                norm_num at this; exact this
              have hpz : 2 ^ (ztt.length + 1) ≤ 2 ^ z4.length := pow2_le_pow2 hztt_len
              have hpz0 := pow2_pos ztt.length
              have h2r : 2 ^ (ztt.length + 1) ≤ 2 * remB (wTailInc (2 ^ (k4 + 1)) w4) + 1 := by
                rw [Nat.pow_succ] at hpz ⊢; omega
              nlinarith
          rcases ih 0 0 ztt w_new (by omega) hinv_new with ⟨htr, hne, hwl, hzl, n5, hn5, h5⟩
          simp only [seamPrefix, ↓reduceIte, ListBlank.append] at h5
          have hwl' : w4.length < (resolveP13 fuel 0 0 ztt w_new).2.length := by
            have : w4.length ≤ w_new.length := by simp [w_new, hwn_len]; omega
            omega
          exact ⟨htr, hne, hwl', hzl,
            (5 * k4 + 18) + n2 + 4 + (8 * (5 * ((k4 + 1) / 2) + 3) + 11) + n5, by omega,
            ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5⟩
      · -- b = true: [0, 0, 1, 1] +> ldata ztt -> P31(k4 + 1)
        have h3 := p31_entry (ldata ztt) ((ones5 ^ (k4 + 1)) +> ([0,
          1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4)))
        rw [← ones5_pow_101] at h3
        rcases carry_ldata_clean ztt ([0, 1, 1, 1] +> ((ones5 ^ (k4 + 1)) +>
          ([0, 1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4)))) with
          ⟨n4, hn4, h4⟩
        by_cases hev : (k4 + 1) % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hR4 : [0, 1, 1, 1] +> ((ones5 ^ (k4 + 1)) +> ([0, 1] +> rdata
            (wTailInc (2 ^ (k4 + 1)) w4))) =
              [0, 1] +> rdata (List.replicate (5 * ((k4 + 1) / 2) + 1) true ++ false
                :: wTailInc (2 ^ (k4 + 1)) w4) := by
            have hq : 2 * (5 * ((k4 + 1) / 2) + 1) = 2 + 5 * (k4 + 1) := by omega
            conv_rhs =>
              rw [rdata_append, ← ones1_pow_rdata_true, hq, list_pow_split,
                append_assoc_blank, ← ones1_pow_five]
            rfl
          have h4' : (ldata ztt <{{2}} ([1, 0, 1, 1, 1] +> ((ones5 ^ (k4 + 1)) +>
            ([0, 1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4)))))
              [target_tm]⊢^{n4}
              (([0] +> ldata (incB_grow ztt)) {{1}}> ([0, 1] +> rdata
                (List.replicate (5 * ((k4 + 1) / 2) + 1) true ++ false
                  :: wTailInc (2 ^ (k4 + 1)) w4))) := by
            conv_rhs => rw [← hR4]
            exact h4
          have hinc_len := incB_grow_length_le ztt
          refine ⟨trimB_incB_grow ztt hztt_trim, incB_grow_ne_nil ztt, ?_, ?_,
            (5 * k4 + 18) + n2 + 4 + n4, by omega,
            ms_trans (ms_trans (ms_trans h1 h2) h3) h4'⟩
          · simp [hwn_len]; omega
          · simp [hwn_len]; omega
        · simp only [hev, ↓reduceIte]
          have hq : 5 * (k4 + 1) + 3 = 2 * (5 * ((k4 + 1) / 2) + 3) + 2 := by omega
          have hR4 : [0, 1, 1, 1] +> ((ones5 ^ (k4 + 1)) +> ([0, 1] +> rdata
            (wTailInc (2 ^ (k4 + 1)) w4))) =
              [0] +> ((ones1 ^ (2 * (5 * ((k4 + 1) / 2) + 3) + 2)) +>
                ([0, 1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4))) := by
            conv_rhs =>
              rw [← hq, show 5 * (k4 + 1) + 3 = 3 + 5 * (k4 + 1) by omega, list_pow_split,
                append_assoc_blank, ← ones1_pow_five]
            rfl
          have h4' : (ldata ztt <{{2}} ([1, 0, 1, 1, 1] +> ((ones5 ^ (k4 + 1)) +>
            ([0, 1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4)))))
              [target_tm]⊢^{n4}
              (([0] +> ldata (incB_grow ztt)) {{1}}> ([0] +> ((ones1 ^
                (2 * (5 * ((k4 + 1) / 2) + 3) + 2)) +> ([0, 1] +> rdata
                  (wTailInc (2 ^ (k4 + 1)) w4))))) := by
            conv_rhs => rw [← hR4]
            exact h4
          set zi := incB_grow ztt
          set w_r := List.replicate (5 * ((k4 + 1) / 2) + 3) false ++ true
            :: wTailInc (2 ^ (k4 + 1)) w4
          have h5 := b_sweep_odd_L (5 * ((k4 + 1) / 2) + 3) ([0] +> ldata zi)
            (wTailInc (2 ^ (k4 + 1)) w4)
          have hzi_trim : trimB zi = zi := trimB_incB_grow ztt hztt_trim
          have hzi_ne : zi ≠ [] := incB_grow_ne_nil ztt
          have hzi_len : zi.length ≤ z4.length := by
            have : zi.length ≤ ztt.length + 1 := incB_grow_length_le ztt
            omega
          rcases splitLeadingFalse_spec zi hzi_trim hzi_ne with ⟨hzi_eq, hz2_trim, hzi_split_len⟩
          set ps := splitLeadingFalse zi
          have hL5 : [0] +> ldata zi = ld0 +> ldataOn (List.replicate ps.1 false)
            ([1] +> ldata ps.2) := by
            rw [hzi_eq, ldata, ldataOn_append]
            exact zeros_ldataOn_shift_gen 1 4 5 0 ps.1 ps.1 ([1] +> ldata ps.2) (by omega)
          have h5' : (([0] +> ldata zi) {{1}}> ([0] +> ((ones1 ^ (2 * (5 * ((k4 + 1) / 2) + 3) + 2))
            +> ([0, 1] +> rdata (wTailInc (2 ^ (k4 + 1)) w4)))))
              [target_tm]⊢^{8 * (5 * ((k4 + 1) / 2) + 3) + 11}
              ((ld0 +> ldataOn (List.replicate ps.1 false) ([1] +> ldata ps.2)) <{{2}}
                ([1, 0, 1] +> rdata w_r)) := by
            conv_rhs => rw [← hL5]
            exact h5
          have h6 := c_hit_L0 (ldataOn (List.replicate ps.1 false) ([1] +> ldata ps.2))
            ([0, 1] +> rdata w_r)
          have hwr_len : 1 ≤ w_r.length := by simp [w_r]; omega
          have hwr_tail_rem : remB w_r.tail + 1 =
              2 ^ (5 * ((k4 + 1) / 2) + 2) * (2 * remB (wTailInc (2 ^ (k4 + 1)) w4) + 1) := by
            have hpos : 5 * ((k4 + 1) / 2) + 3 = (5 * ((k4 + 1) / 2) + 2) + 1 := by omega
            have heq : w_r.tail = List.replicate (5 * ((k4 + 1) / 2) + 2) false ++ true
              :: wTailInc (2 ^ (k4 + 1)) w4 := by
              dsimp only [w_r]
              rw [hpos, List.replicate_succ, List.cons_append, List.tail_cons]
            rw [heq, remB_replicate_false_append]; simp [remB]
          have hp2 : 4 ≤ 2 ^ (5 * ((k4 + 1) / 2) + 2) := by
            have := pow2_le_pow2 (a := 2) (b := 5 * ((k4 + 1) / 2) + 2) (by omega)
            norm_num at this; exact this
          have hp_z4 : 2 ≤ 2 ^ z4.length := by
            have := pow2_le_pow2 (a := 1) (b := z4.length) (by omega)
            norm_num at this; exact this
          have hrem_sub : 2 ^ z4.length - 1 ≤ remB w4.tail - 2 ^ (k4 + 1) := by omega
          have h2r_z4 : 2 * 2 ^ z4.length ≤ 2 * remB (wTailInc (2 ^ (k4 + 1)) w4) + 1 := by omega
          have hwr_tail_ge : 8 * 2 ^ z4.length ≤ remB w_r.tail + 1 := by nlinarith
          have hp_ps : 2 ^ (ps.1 + 1) ≤ 2 ^ z4.length := pow2_le_pow2 (by omega)
          have hp_ps1 := pow2_pos (ps.1 + 1)
          have hps_rem : 2 ^ (ps.1 + 1) - 1 ≤ remB w_r.tail := by omega
          rcases conf_one_zeros_to_seam ps.1 ([1] +> ldata ps.2) w_r hwr_len hps_rem with ⟨n7, hn7,
            h7⟩
          set w_r2 := wTailInc (2 ^ (ps.1 + 1) - 1) w_r
          have hinv_r2 : InvP13 0 (ps.1 + 1) ps.2 w_r2 := by
            refine ⟨Or.inl rfl, ?_, ?_, ?_, fun _ h0 => by omega⟩
            · rw [wTailInc_length]; exact hwr_len
            · rw [wTailInc_length]; simp [w_r, hwn_len]; omega
            · have hge : 2 * (remB w_r.tail - (2 ^ (ps.1 + 1) - 1)) ≤ remB w_r2 :=
                remB_wTailInc_ge (2 ^ (ps.1 + 1) - 1) w_r hwr_len hps_rem
              have hpz2 : 2 ^ ps.2.length ≤ 2 ^ z4.length := pow2_le_pow2 (by omega)
              omega
          rcases ih 0 (ps.1 + 1) ps.2 w_r2 (by omega) hinv_r2 with ⟨htr, hne, hwl, hzl, n8, hn8, h8⟩
          simp only [seamPrefix, ↓reduceIte] at h8
          have hwl' : w4.length < (resolveP13 fuel 0 (ps.1 + 1) ps.2 w_r2).2.length := by
            have : w4.length ≤ w_r2.length := by rw [wTailInc_length]; simp [w_r, hwn_len]; omega
            omega
          have h_all := ms_trans (ms_trans (ms_trans (ms_trans (ms_trans
            (ms_trans (ms_trans h1 h2) h3) h4') h5') h6) h7) h8
          refine ⟨htr, hne, hwl', hzl, _, ?_, h_all⟩
          omega

private theorem resolveP13_sound : ∀ (fuel pad k : ℕ) (z w : List Bool),
    z.length ≤ fuel → InvP13 pad k z w →
    let res := resolveP13 fuel pad k z w
    trimB res.1 = res.1 ∧ res.1 ≠ [] ∧ w.length < res.2.length ∧ res.1.length + 1 ≤ res.2.length ∧
    ∃ n, 1 ≤ n ∧
      ((seamPrefix pad +> ldata z) <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> rdata w)))
        [target_tm]⊢^{n}
        (([0] +> ldata res.1) {{1}}> ([0, 1] +> rdata res.2))
  | 0, pad, k, z, w, hzf, hinv => by
      have hz : z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hz
      exact p13_empty_sound pad k hinv.1 w hinv.2.1
  | fuel + 1, pad, k, z, w, hzf, hinv => by
      rcases hinv with ⟨hpad, hw1, hzw, hrem, hrem0⟩
      dsimp only [resolveP13]
      rw [← ldata_trimB z]
      have htrim_len : (trimB z).length ≤ z.length := trimB_length_le z
      have htrim_id : trimB (trimB z) = trimB z := trimB_idemp z
      cases hzt : trimB z with
      | nil => exact p13_empty_sound pad k hpad w hw1
      | cons b zt =>
          rw [hzt] at htrim_len htrim_id
          have hzt_len : zt.length + 1 ≤ z.length := by simpa using htrim_len
          have hzt_trim : trimB zt = zt := trimB_tail_eq b zt htrim_id
          -- Entry step consumes first zero of lblock b, leaving [0, 0, 0, bit1 b] +> ldata zt!
          have hLb : seamPrefix pad +> ldata (b :: zt) =
              seamPrefix pad +> ([0] +> ([0, 0, 0, bit1 b] +> ldata zt)) := by
            cases b <;> rfl
          rw [hLb]
          rcases p13_entry_step pad k hpad ([0, 0, 0, bit1 b] +> ldata zt) w with ⟨n1, hn1, h1⟩
          by_cases hev : k % 2 = 0
          · -- k even
            simp only [hev, ↓reduceIte]
            have hr : 5 * k + 2 * pad + 1 = 2 * (5 * (k / 2) + pad) + 1 := by omega
            rw [hr] at h1
            have h2 := core_sweep_even (5 * (k / 2) + pad) ([0, 0, 0, bit1 b] +> ldata zt) w
            set w_mid := List.replicate (5 * (k / 2) + pad) false ++ true :: w
            have hwm_len : 1 ≤ w_mid.length := by simp [w_mid]; omega
            have hwm_tail_rem : 2 * 2 ^ z.length ≤ remB w_mid.tail + 2 := by
              by_cases h0 : 5 * (k / 2) + pad = 0
              · have hp0 : pad = 0 := by omega
                have hk0 : k = 0 := by omega
                have h5 := hrem0 hp0 hk0
                have hmt : w_mid.tail = w := by simp [w_mid, h0]
                rw [hmt]
                rw [Nat.pow_succ] at h5
                omega
              · have hpos : 5 * (k / 2) + pad = (5 * (k / 2) + pad - 1) + 1 := by omega
                have hmt : w_mid.tail = List.replicate (5 * (k / 2) + pad - 1) false ++ true
                  :: w := by
                  dsimp only [w_mid]
                  conv_lhs => rw [hpos, List.replicate_succ, List.cons_append, List.tail_cons]
                rw [hmt]
                have hrb := remB_replicate_false_append (5 * (k / 2) + pad - 1) (true :: w)
                simp only [remB] at hrb
                have hp_pos := pow2_pos (5 * (k / 2) + pad - 1)
                have h1 : 2 * remB w + 1 ≤ remB (List.replicate (5 * (k / 2) + pad - 1) false
                  ++ true :: w) + 1 := by
                  nlinarith
                omega
            cases b
            · -- b = false: [0,0,0,0] +> ldata zt
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hzt_trim]
              cases zt with
              | nil =>
                  simp [trimB] at htrim_id
              | cons b2 zt2 =>
                  rcases splitLeadingFalse_spec (b2 :: zt2) hzt_trim (List.cons_ne_nil b2 zt2) with
                    ⟨hzt_sp, hz2_trim, hzt_sp_len⟩
                  set ps := splitLeadingFalse (b2 :: zt2)
                  have hL2 : [0, 0, 0, bit1 false] +> ldata (b2 :: zt2) =
                      ld0 +> ldataOn (List.replicate ps.1 false) ([0, 0, 0, 1] +> ldata ps.2) := by
                    rw [hzt_sp, ldata, ldataOn_append]
                    exact zeros_ldataOn_shift_gen 4 4 5 3 ps.1 ps.1 ([1] +> ldata ps.2) (by omega)
                  have h2' : (([1] +> ([0, 0, 0, bit1 false] +> ldata (b2 :: zt2))) {{1}}>
                      ([0] +> ((ones1 ^ (2 * (5 * (k / 2) + pad) + 1)) +> ([0, 1] +> rdata w))))
                      [target_tm]⊢^{8 * (5 * (k / 2) + pad) + 8}
                      ((ld0 +> ldataOn (List.replicate ps.1 false)
                        ([0, 0, 0, 1] +> ldata ps.2)) <{{2}}
                        ([1, 0, 1] +> rdata w_mid)) := by
                    conv_rhs => rw [← hL2]
                    exact h2
                  have h3 := c_hit_L0 (ldataOn (List.replicate ps.1 false)
                    ([0, 0, 0, 1] +> ldata ps.2))
                      ([0, 1] +> rdata w_mid)
                  have hbound : 3 * 2 ^ (ps.1 + 1) + 2 ^ ps.2.length ≤ 2 * 2 ^ z.length := by
                    have hlen_z : ps.1 + 1 + ps.2.length + 1 ≤ z.length := by omega
                    cases hz2 : ps.2.length with
                    | zero =>
                        have h1 : 2 ^ (ps.1 + 1) ≤ 2 ^ (z.length - 1) := pow2_le_pow2 (by omega)
                        have h2 : 2 ≤ 2 ^ (z.length - 1) := by
                          have := pow2_le_pow2 (a := 1) (b := z.length - 1) (by omega)
                          norm_num at this; exact this
                        have h3 := pow2_eq_mul_sub1 z.length (by omega)
                        simp only [Nat.pow_zero]; omega
                    | succ m =>
                        have h1 : 2 ^ (ps.1 + 1) ≤ 2 ^ (z.length - 2) := pow2_le_pow2 (by omega)
                        have h2 : 2 ^ (m + 1) ≤ 2 ^ (z.length - 2) := pow2_le_pow2 (by omega)
                        have h3 := pow2_eq_mul_sub2 z.length (by omega)
                        omega
                  have hp_a := pow2_pos (ps.1 + 1)
                  have hp_z2 := pow2_pos ps.2.length
                  have hrem_a : 2 ^ (ps.1 + 1) - 1 ≤ remB w_mid.tail := by omega
                  rcases conf_one_zeros_to_seam ps.1 ([0, 0, 0, 1] +> ldata ps.2) w_mid hwm_len
                    hrem_a with
                    ⟨n4, hn4, h4⟩
                  set w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  have hinv_p4 : InvP4 (ps.1 + 1) ps.2 w_next := by
                    refine ⟨by rw [wTailInc_length]; exact hwm_len, ?_, ?_⟩
                    · rw [wTailInc_length]; simp [w_mid]; omega
                    · rw [remB_wTailInc_tail _ w_mid hrem_a]
                      have hpow : 2 ^ (ps.1 + 1 + 1) = 2 * 2 ^ (ps.1 + 1) := by
                        rw [Nat.pow_succ]; ring
                      omega
                  rcases resolveP4_core_sound fuel (resolveP13_sound fuel) (ps.1 + 1) ps.2 w_next
                    (by omega) hinv_p4 with ⟨htr, hne, hwl, hzl, n5, hn5, h5⟩
                  have hwl' : w.length < (resolveP4Top fuel (ps.1 + 1) ps.2 w_next).2.length := by
                    have : w.length ≤ w_next.length := by rw [wTailInc_length]; simp [w_mid]; omega
                    omega
                  have h_all := ms_trans (ms_trans (ms_trans (ms_trans h1 h2') h3) h4) h5
                  refine ⟨htr, hne, hwl', hzl, _, ?_, h_all⟩
                  omega
            · -- b = true: [0,0,0,1] +> ldata zt -> direct P4(0)
              simp only [↓reduceIte]
              have hinv_p4 : InvP4 0 zt w_mid := by
                refine ⟨hwm_len, by simp [w_mid]; omega, ?_⟩
                have hpz : 2 ^ (zt.length + 1) ≤ 2 ^ z.length := pow2_le_pow2 hzt_len
                have hpz0 := pow2_pos zt.length
                rw [Nat.pow_succ] at hpz
                omega
              rcases resolveP4_core_sound fuel (resolveP13_sound fuel) 0 zt w_mid
                (by omega) hinv_p4 with ⟨htr, hne, hwl, hzl, n3, hn3, h3⟩
              simp only [ListBlank.append] at h3
              have hwl' : w.length < (resolveP4Top fuel 0 zt w_mid).2.length := by
                have : w.length ≤ w_mid.length := by simp [w_mid]; omega
                omega
              exact ⟨htr, hne, hwl', hzl, n1 + (8 * (5 * (k / 2) + pad) + 8) + n3, by omega,
                ms_trans (ms_trans h1 h2) h3⟩
          · -- k odd
            simp only [hev, ↓reduceIte]
            have hr : 5 * k + 2 * pad + 1 = 2 * (5 * (k / 2) + 2 + pad) + 2 := by omega
            rw [hr] at h1
            have h2 := core_sweep_odd (5 * (k / 2) + 2 + pad) ([0, 0, 0, bit1 b] +> ldata zt) w
            have h3 := c_pop10_step ([0, 0, bit1 b] +> ldata zt)
                (rdata (List.replicate (5 * (k / 2) + 2 + pad) false ++ true :: w))
            set w_mid := true :: List.replicate (5 * (k / 2) + 2 + pad) false ++ true :: w
            have hwm_len : 1 ≤ w_mid.length := by simp [w_mid]
            have hwm_tail_rem : 4 * (2 * 2 ^ z.length - 1) ≤ remB w_mid.tail + 1 := by
              have hmt : w_mid.tail = List.replicate (5 * (k / 2) + 2 + pad) false ++ true :: w :=
                rfl
              rw [hmt]
              have hrb := remB_replicate_false_append (5 * (k / 2) + 2 + pad) (true :: w)
              simp only [remB] at hrb
              have hp2 : 4 ≤ 2 ^ (5 * (k / 2) + 2 + pad) := by
                have := pow2_le_pow2 (a := 2) (b := 5 * (k / 2) + 2 + pad) (by omega)
                norm_num at this; exact this
              have hpz0 := pow2_pos z.length
              have h2r : 2 * 2 ^ z.length - 1 ≤ 2 * remB w + 1 := by omega
              nlinarith
            cases b
            · -- b = false: [0,0,0] +> ldata zt -> c_hit_L0 -> conf_one_zeros_to_seam -> P3(a+1)
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hzt_trim]
              cases zt with
              | nil => simp [trimB] at htrim_id
              | cons b2 zt2 =>
                  rcases splitLeadingFalse_spec (b2 :: zt2) hzt_trim (List.cons_ne_nil b2 zt2) with
                    ⟨hzt_sp, hz2_trim, hzt_sp_len⟩
                  set ps := splitLeadingFalse (b2 :: zt2)
                  have hL3 : [0, 0, bit1 false] +> ldata (b2 :: zt2) =
                      ld0 +> ldataOn (List.replicate ps.1 false) ([0, 0, 1] +> ldata ps.2) := by
                    rw [hzt_sp, ldata, ldataOn_append]
                    exact zeros_ldataOn_shift_gen 3 4 5 2 ps.1 ps.1 ([1] +> ldata ps.2) (by omega)
                  have h3' : (([1, 0] +> ([0, 0, bit1 false] +> ldata (b2 :: zt2))) <{{2}}
                      ([1, 0, 1] +> rdata (List.replicate (5 * (k / 2) + 2 + pad) false ++ true
                        :: w)))
                      [target_tm]⊢^{10}
                      ((ld0 +> ldataOn (List.replicate ps.1 false) ([0, 0, 1] +> ldata ps.2)) <{{2}}
                        ([1, 0, 1, 1, 1] +> rdata (List.replicate (5 * (k / 2) + 2 + pad) false
                          ++ true :: w))) := by
                    conv_rhs => rw [← hL3]
                    exact h3
                  have h4 := c_hit_L0 (ldataOn (List.replicate ps.1 false)
                    ([0, 0, 1] +> ldata ps.2))
                      ([0, 1] +> rdata w_mid)
                  have hp_a : 2 ^ (ps.1 + 1) ≤ 2 ^ z.length := pow2_le_pow2 (by omega)
                  have hpz := pow2_pos z.length
                  have hrem_a : 2 ^ (ps.1 + 1) - 1 ≤ remB w_mid.tail := by omega
                  rcases conf_one_zeros_to_seam ps.1 ([0, 0, 1] +> ldata ps.2) w_mid hwm_len
                    hrem_a with
                    ⟨n5, hn5, h5⟩
                  set w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  have hinv_n : InvP13 1 (ps.1 + 1) ps.2 w_next := by
                    refine ⟨Or.inr rfl, by rw [wTailInc_length]; exact hwm_len, ?_, ?_, fun h0 => by
                      omega⟩
                    · rw [wTailInc_length]; simp [w_mid]; omega
                    · have hge : 2 * (remB w_mid.tail - (2 ^ (ps.1 + 1) - 1)) ≤ remB w_next :=
                        remB_wTailInc_ge (2 ^ (ps.1 + 1) - 1) w_mid hwm_len hrem_a
                      have hpz2 : 2 ^ ps.2.length ≤ 2 ^ z.length := pow2_le_pow2 (by omega)
                      omega
                  rcases resolveP13_sound fuel 1 (ps.1 + 1) ps.2 w_next (by omega) hinv_n with
                    ⟨htr, hne, hwl, hzl, n6, hn6, h6⟩
                  simp only [seamPrefix, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h6
                  have hwl' : w.length < (resolveP13 fuel 1 (ps.1 + 1) ps.2 w_next).2.length := by
                    have : w.length ≤ w_next.length := by rw [wTailInc_length]; simp [w_mid]; omega
                    omega
                  have h_all := ms_trans (ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3') h4) h5)
                    h6
                  refine ⟨htr, hne, hwl', hzl, _, ?_, h_all⟩
                  omega
            · -- b = true: [0,0,1] +> ldata zt -> P3(0)
              simp only [↓reduceIte]
              have hinv_n : InvP13 1 0 zt w_mid := by
                refine ⟨Or.inr rfl, hwm_len, by simp [w_mid]; omega, ?_, fun h0 => by omega⟩
                have hpz : 2 ^ zt.length ≤ 2 ^ z.length := pow2_le_pow2 (by omega)
                have hwm_r := remB_cons_ge true w_mid.tail
                change 2 * remB w_mid.tail ≤ remB w_mid at hwm_r
                have hp0 := pow2_pos z.length
                omega
              rcases resolveP13_sound fuel 1 0 zt w_mid (by omega) hinv_n with
                ⟨htr, hne, hwl, hzl, n4, hn4, h4⟩
              simp only [seamPrefix, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
                ListBlank.append] at h4
              have hwl' : w.length < (resolveP13 fuel 1 0 zt w_mid).2.length := by
                have : w.length ≤ w_mid.length := by simp [w_mid]; omega
                omega
              exact ⟨htr, hne, hwl', hzl,
                n1 + (8 * (5 * (k / 2) + 2 + pad) + 11) + 10 + n4, by omega,
                ms_trans (ms_trans (ms_trans h1 h2) h3) h4⟩

private theorem resolveP4Top_sound (fuel k4 : ℕ) (z4 w4 : List Bool)
    (hzf : z4.length ≤ fuel + 1) (hinv : InvP4 k4 z4 w4) :
    let res := resolveP4Top fuel k4 z4 w4
    trimB res.1 = res.1 ∧ res.1 ≠ [] ∧ w4.length < res.2.length ∧ res.1.length + 1 ≤ res.2.length ∧
    ∃ n, 1 ≤ n ∧
      (([0, 0, 0, 1] +> ldata z4) <{{2}} ((ones5 ^ k4) +> ([1, 0, 1] +> rdata w4)))
        [target_tm]⊢^{n}
        (([0] +> ldata res.1) {{1}}> ([0, 1] +> rdata res.2)) :=
  resolveP4_core_sound fuel (resolveP13_sound fuel) k4 z4 w4 hzf hinv

/-! ### Entry Overflows & Edge Cases (`z = 0^(N-1) 1`) -/

private theorem b0_overflow_w1 (N : ℕ) (L : zB) :
    (([0] +> L) {{1}}> ([0, 1] +> rdata (List.replicate N true)))
      [target_tm]⊢^{8 * N + 11}
      (([0] +> L) <{{2}} ([1, 0, 1] +> rdata (List.replicate N false))) := by
  have hR0 : [0, 1] +> rdata (List.replicate N true) =
      [0] +> ((ones1 ^ (2 * N + 2)) +> default) := by
    rw [rdata, ← ones1_pow_rdata_true]
    conv_rhs =>
      rw [show 2 * N + 2 = 1 + (2 * N + 1) by omega, list_pow_split, append_assoc_blank,
        show 2 * N + 1 = 2 * N + 1 by rfl]
      rhs
      rw [list_pow_split, append_assoc_blank]
    rfl
  rw [hR0]
  have h1 := b_push1_to_L (2 * N + 2) ([0] +> L) default
  have hL1 : (ones1 ^ (2 * N + 2)) +> ([0] +> L) = [1, 1] +> ((twos1 ^ N) +> ([0] +> L)) := by
    rw [show 2 * N + 2 = 2 + 2 * N by ring, list_pow_split, append_assoc_blank, ← twos1_pow_eq]
    rfl
  rw [hL1] at h1
  have h2 := b_hit00_11_default ((twos1 ^ N) +> ([0] +> L))
  have h3 := c_pop11_to_R N ([0] +> L) ([1, 0, 1, 1] +> default)
  rw [zo_pow_1011_default] at h3
  rw [show 8 * N + 11 = 3 * (2 * N + 2) + 5 + 2 * N by ring]
  exact ms_trans (ms_trans h1 h2) h3

private theorem b0_overflow_w0 (M : ℕ) (L : zB) :
    (([0] +> L) {{1}}> ([0, 1] +> rdata (false :: List.replicate M true)))
      [target_tm]⊢^{8 * (M + 1) + 19}
      (([1] +> L) <{{2}} ([1, 0, 1] +> rdata (List.replicate (M + 1) false))) := by
  have hR0 : [0, 1] +> rdata (false :: List.replicate M true) =
      [0, 1, 0, 1] +> ((ones1 ^ (2 * M + 1)) +> default) := by
    change [0, 1, 0, 1] +> rdataOn (List.replicate M true) ([1] +> default) = _
    rw [← ones1_pow_rdata_true, Counter.pow_succ_right, append_assoc_blank]; rfl
  rw [hR0]
  have h1 : (([0] +> L) {{1}}> ([0, 1, 0, 1] +> ((ones1 ^ (2 * M + 1)) +> default)))
      [target_tm]⊢^{17}
      (([1, 1, 1, 1] +> L) {{1}}> ([0] +> ((ones1 ^ (2 * M + 1)) +> default))) :=
    chk 17 1 1 [0] [0, 1, 0, 1] [1, 1, 1, 1] [0] L _ rfl rfl (by decide)
  have h2 := b_push1_to_L (2 * M + 1) ([1, 1, 1, 1] +> L) default
  have hL2 : (ones1 ^ (2 * M + 1)) +> ([1, 1, 1, 1] +> L) =
      [1, 1] +> ((twos1 ^ (M + 1)) +> ([1] +> L)) := by
    have h4 : ([1, 1, 1, 1] : List (Fin 2)) +> L = (ones1 ^ 4) +> L := rfl
    rw [h4, ← append_assoc_blank, ← list_pow_split,
      show 2 * M + 1 + 4 = 2 + (2 * (M + 1) + 1) by omega,
      list_pow_split, append_assoc_blank, list_pow_split, append_assoc_blank, ← twos1_pow_eq]
    rfl
  rw [hL2] at h2
  have h3 := b_hit00_11_default ((twos1 ^ (M + 1)) +> ([1] +> L))
  have h4 := c_pop11_to_R (M + 1) ([1] +> L) ([1, 0, 1, 1] +> default)
  rw [zo_pow_1011_default] at h4
  rw [show 8 * (M + 1) + 19 = 17 + 3 * (2 * M + 1) + 5 + 2 * (M + 1) by ring]
  exact ms_trans (ms_trans (ms_trans h1 h2) h3) h4

private theorem w1_edge_entry (k : ℕ) (R : zB) :
    (([0, 0, 0, 1, 1] +> default) <{{2}} ((ones5 ^ k) +> ([1, 0, 1] +> R)))
      [target_tm]⊢^{5}
      (default {{1}}> ([0] +> ((ones1 ^ (5 * k + 4)) +> ([0, 1] +> R)))) := by
  rw [ones5_pow_101]
  have h := chk 5 2 1 [0, 0, 1, 1] [0, 1] [0] [0, 1, 1, 1, 1] default ((ones5 ^ k) +> ([0, 1] +> R))
      (cfg_headLeft_eq_headRight 2 0 [0, 0, 1, 1] [1] default _) rfl (by decide)
  rw [zero1_default] at h
  have hR : [0, 1, 1, 1, 1] +> ((ones5 ^ k) +> ([0, 1] +> R)) =
      [0] +> ((ones1 ^ (5 * k + 4)) +> ([0, 1] +> R)) := by
    rw [show 5 * k + 4 = 4 + 5 * k by omega, list_pow_split, append_assoc_blank, ← ones1_pow_five]
    rfl
  rw [hR] at h
  exact h

private theorem w0_edge_odd_finish (w : List Bool) :
    (([1, 0, 1] +> default) <{{2}} ([1, 0, 1] +> rdata w))
      [target_tm]⊢^{30}
      (([0] +> ldata [true]) {{1}}> ([0, 1] +> rdata (true :: true :: w))) :=
  chkL 30 2 1 [0, 1] [1, 1, 0, 1] [0, 0, 0, 0, 0, 1] [0, 1, 1, 1, 1, 1] (rdata w)
    (cfg_headLeft_eq_headRight 2 1 [0, 1] [1, 0, 1] default (rdata w)) rfl (by decide)

private theorem addNatB_pow2_zeros_tail (M : ℕ) :
    addNatB (2 ^ M) (List.replicate (M + 1) false) = List.replicate M false ++ [true] := by
  induction M with
  | zero => rfl
  | succ j ihj =>
      rw [Nat.pow_succ, List.replicate_succ]
      change decide ((2 ^ j * 2) % 2 = 1) :: addNatB ((2 ^ j * 2) / 2)
        (List.replicate (j + 1) false) = _
      have hd : (2 ^ j * 2) / 2 = 2 ^ j := by omega
      have hm : ¬ (2 ^ j * 2) % 2 = 1 := by omega
      conv_rhs => rw [List.replicate_succ, List.cons_append]
      simp only [hm, decide_false, hd, ihj]

private theorem addNatB_pow2_sub1_one_zeros (M : ℕ) :
    addNatB (2 ^ M - 1) (true :: List.replicate M false) = List.replicate M false ++ [true] := by
  cases M with
  | zero => rfl
  | succ k =>
      have hp := pow2_pos k
      have hsub : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [hsub]
      change decide ((2 * (2 ^ k - 1) + 1) % 2 = 0) ::
          addNatB ((2 * (2 ^ k - 1) + 1 + 1) / 2) (List.replicate (k + 1) false) = _
      have hdiv : (2 * (2 ^ k - 1) + 1 + 1) / 2 = 2 ^ k := by omega
      have hmod0 : ¬ (2 * (2 ^ k - 1) + 1) % 2 = 0 := by omega
      conv_rhs => rw [List.replicate_succ, List.cons_append]
      simp only [hmod0, decide_false, hdiv, addNatB_pow2_zeros_tail]

private theorem addNatB_pow2_sub1_zeros_ext (M : ℕ) :
    addNatB (2 ^ M - 1) (List.replicate (M + 1) false) = List.replicate M true ++ [false] := by
  induction M with
  | zero => rfl
  | succ j ihj =>
      have hp := pow2_pos j
      have hsub : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [hsub, List.replicate_succ]
      change decide ((2 * (2 ^ j - 1) + 1) % 2 = 1) ::
          addNatB ((2 * (2 ^ j - 1) + 1) / 2) (List.replicate (j + 1) false) = _
      have hm : (2 * (2 ^ j - 1) + 1) % 2 = 1 := by omega
      have hd : (2 * (2 ^ j - 1) + 1) / 2 = 2 ^ j - 1 := by omega
      conv_rhs => rw [List.replicate_succ, List.cons_append]
      simp only [hm, decide_true, hd, ihj]

private theorem w1_edge_sound (N : ℕ) (hN : 1 ≤ N) :
    let w2 :=
      if N % 2 = 1 then
        List.replicate (5 * (N / 2) + 1) false ++ List.replicate (2 * (N / 2) + 2) true ++ [false]
      else
        true :: List.replicate (5 * (N / 2 - 1) + 3) false ++ List.replicate
          (2 * (N / 2 - 1) + 3) true ++ [false]
    N < w2.length ∧ 2 ≤ w2.length ∧
    ∃ n, 5 * N + 11 ≤ n ∧
      (([0] +> ldata (List.replicate (N - 1) false ++ [true])) {{1}}>
        ([0, 1] +> rdata (List.replicate N true)))
        [target_tm]⊢^{n}
        (([0] +> ldata [true]) {{1}}> ([0, 1] +> rdata w2)) := by
  cases N with
  | zero => omega
  | succ M =>
      cases M with
      | zero =>
          -- N = 1: concrete 100 steps!
          refine ⟨by decide, by decide, 100, by decide, ?_⟩
          exact chkLR 100 1 1 [0, 0, 0, 0, 0, 1] [0, 1, 1, 1, 1] [0, 0, 0, 0, 0, 1]
            [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1] rfl rfl (by decide)
      | succ K =>
          -- N = K + 2 ≥ 2
          have h1_raw := b0_overflow_w1 (K + 2) (ldata (List.replicate (K + 1) false ++ [true]))
          have hL1 : [0] +> ldata (List.replicate (K + 1) false ++ [true]) =
              ld0 +> ldataOn (List.replicate (K + 1) false) ([1] +> default) := by
            rw [ldata, ldataOn_append]
            exact zeros_ldataOn_shift_gen 1 4 5 0 (K + 1) (K + 1) ([1] +> default) (by omega)
          have h1 : (([0] +> ldata (List.replicate (K + 1) false ++ [true])) {{1}}>
              ([0, 1] +> rdata (List.replicate (K + 2) true)))
              [target_tm]⊢^{8 * (K + 2) + 11}
              ((ld0 +> ldataOn (List.replicate (K + 1) false) ([1] +> default)) <{{2}}
                ([1, 0, 1] +> rdata (List.replicate (K + 2) false))) := by
            conv_rhs => rw [← hL1]
            exact h1_raw
          have h2 := c_hit_L0 (ldataOn (List.replicate (K + 1) false) ([1] +> default))
              ([0, 1] +> rdata (List.replicate (K + 2) false))
          -- Step B: conf_iter_on (2^(K+1) - 1) on c = true :: 0^(K+1), w = false :: 0^(K+1)
          have hrem_c : 2 ^ (K + 1) - 1 ≤ remB (true :: List.replicate (K + 1) false) := by
            simp only [remB, remB_replicate_false]
            have := pow2_pos (K + 1); omega
          have hrem_w : 2 ^ (K + 1) - 1 ≤ remB (List.replicate (K + 1) false) := by
            rw [remB_replicate_false]
          rcases conf_iter_on (2 ^ (K + 1) - 1) (true :: List.replicate (K + 1) false)
              ([1] +> default) false (List.replicate (K + 1) false) hrem_c hrem_w with ⟨n3, hn3, h3⟩
          rw [addNatB_pow2_sub1_one_zeros, addNatB_pow2_sub1_zeros] at h3
          have hL3 : ldataOn (List.replicate (K + 1) false ++ [true]) ([1] +> default) =
              ldataOn (List.replicate (K + 1) false) ([0, 0, 0, 0, 1, 1] +> default) := by
            rw [ldataOn_append]; rfl
          rw [hL3] at h3
          -- Step C: b0_overflow_w0 (K+1) + p1_entry + core_sweep_even 0 + c_hit_L0
          have h4 := b0_overflow_w0 (K + 1) (ldataOn (List.replicate (K + 1) false)
            ([0, 0, 0, 0, 1, 1] +> default))
          have hL4 : [1] +> ldataOn (List.replicate (K + 1) false) ([0, 0, 0, 0, 1, 1] +> default) =
              [1, 0] +> (ld0 +> ldataOn (List.replicate K false) ([0, 0, 0, 1, 1] +> default)) := by
            exact congrArg ([1] +> ·)
              (zeros_ldataOn_shift_gen 0 4 6 3 (K + 1) K ([1, 1] +> default) (by omega))
          rw [hL4] at h4
          have h5 := p1_entry (ld0 +> ldataOn (List.replicate K false) ([0, 0, 0, 1, 1] +> default))
              ([0, 1] +> rdata (List.replicate (K + 2) false))
          have h6 := core_sweep_even 0 (ld0 +> ldataOn (List.replicate K false)
            ([0, 0, 0, 1, 1] +> default))
              (List.replicate (K + 2) false)
          simp only [List.replicate_zero, List.nil_append] at h6
          have h7 := c_hit_L0 (ldataOn (List.replicate K false) ([0, 0, 0, 1, 1] +> default))
              ([0, 1] +> rdata (true :: List.replicate (K + 2) false))
          -- Step D: conf_one_zeros_to_seam K
          have hrem_d : 2 ^ (K + 1) - 1 ≤ remB (true :: List.replicate (K + 2) false).tail := by
            simp only [List.tail_cons, remB_replicate_false]
            have := pow2_le_pow2 (a := K + 1) (b := K + 2) (by omega); omega
          rcases conf_one_zeros_to_seam K ([0, 0, 0, 1, 1] +> default)
              (true :: List.replicate (K + 2) false) (by simp) hrem_d with ⟨n8, hn8, h8⟩
          have hw8 : wTailInc (2 ^ (K + 1) - 1) (true :: List.replicate (K + 2) false) =
              List.replicate (K + 2) true ++ [false] := by
            rw [wTailInc, addNatB_pow2_sub1_zeros_ext (K + 1)]
            conv_rhs => rw [List.replicate_succ, List.cons_append]
          rw [hw8] at h8
          -- Step E: w1_edge_entry (K+1) + sweep
          have h9 := w1_edge_entry (K + 1) (rdata (List.replicate (K + 2) true ++ [false]))
          by_cases hodd : (K + 2) % 2 = 1
          · simp only [hodd, ↓reduceIte]
            set q := (K + 2) / 2
            have hK : K + 2 = 2 * q + 1 := by omega
            have h5k : 5 * (K + 1) + 4 = 2 * (5 * q + 1) + 2 := by omega
            rw [h5k] at h9
            have h10 := b_sweep_odd_L (5 * q + 1) default (List.replicate (K + 2) true ++ [false])
            have h11 := c_hit_default ([0, 1] +> rdata (List.replicate (5 * q + 1) false ++ true
              :: (List.replicate (K + 2) true ++ [false])))
            have hw2_eq : List.replicate (5 * q + 1) false ++ true
              :: (List.replicate (K + 2) true ++ [false]) =
                List.replicate (5 * q + 1) false ++ List.replicate (2 * q + 2) true ++ [false] := by
              rw [hK, show List.replicate (2 * q + 2) true = true
                :: List.replicate (2 * q + 1) true by rfl]
              simp only [List.cons_append, List.append_assoc]
            have h11' : (default <{{2}} ([1] +> ([0, 1] +> rdata (List.replicate (5 * q + 1) false
              ++ true :: (List.replicate (K + 2) true ++ [false])))))
                [target_tm]⊢^{10}
                (([0] +> (ld1 +> default)) {{1}}> ([0, 1] +> rdata
                  (List.replicate (5 * q + 1) false ++ List.replicate (2 * q + 2) true
                    ++ [false]))) := by
              conv_rhs => rw [← hw2_eq]
              exact h11
            have h_all := ms_trans (ms_trans (ms_trans (ms_trans (ms_trans
              (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5) h6) h7) h8) h9)
                h10) h11'
            refine ⟨by simp; omega, by simp; omega, _, ?_, h_all⟩
            omega
          · simp only [hodd, ↓reduceIte]
            set q := (K + 2) / 2 - 1
            have hK : K + 2 = 2 * q + 2 := by omega
            have h5k : 5 * (K + 1) + 4 = 2 * (5 * q + 3) + 3 := by omega
            rw [h5k] at h9
            have h10 := b_push1_to_L (2 * (5 * q + 3) + 3) default
              ([0, 1] +> rdata (List.replicate (K + 2) true ++ [false]))
            have hL10 : (ones1 ^ (2 * (5 * q + 3) + 3)) +> (default : zB) =
                [1, 1] +> ((twos1 ^ (5 * q + 3)) +> ([1, 0] +> default)) := by
              rw [show 2 * (5 * q + 3) + 3 = 2 + (2 * (5 * q + 3) + 1) by omega,
                list_pow_split, append_assoc_blank, list_pow_split, append_assoc_blank,
                  ← twos1_pow_eq]
              change [1, 1] +> ((twos1 ^ (5 * q + 3)) +> ([1] +> default)) =
                [1, 1] +> ((twos1 ^ (5 * q + 3)) +> ([1] +> ([0] +> default)))
              rw [zero1_default]
            rw [hL10] at h10
            have h11 := b_hit00_11 ((twos1 ^ (5 * q + 3)) +> ([1, 0] +> default))
                ([1] +> rdata (List.replicate (K + 2) true ++ [false]))
            have h12 := c_pop11_to_R (5 * q + 3) ([1, 0] +> default)
                ([1, 0, 1, 1, 1] +> rdata (List.replicate (K + 2) true ++ [false]))
            rw [zo_pow_10111] at h12
            have h13 := c_pop10_step default
                (rdata (List.replicate (5 * q + 3) false ++ true :: (List.replicate (K + 2) true
                  ++ [false])))
            have h14 := c_hit_default ([0, 1] +> rdata (true :: List.replicate (5 * q + 3) false
              ++ true :: (List.replicate (K + 2) true ++ [false])))
            have hw2_eq : true :: List.replicate (5 * q + 3) false ++ true
              :: (List.replicate (K + 2) true ++ [false]) =
                true :: List.replicate (5 * q + 3) false ++ List.replicate (2 * q + 3) true
                  ++ [false] := by
              rw [hK, show List.replicate (2 * q + 3) true = true
                :: List.replicate (2 * q + 2) true by rfl]
              simp only [List.cons_append, List.append_assoc]
            have h14' : (default <{{2}} ([1] +> ([0, 1] +> rdata (true
              :: List.replicate (5 * q + 3) false ++ true :: (List.replicate (K + 2) true
                ++ [false])))))
                [target_tm]⊢^{10}
                (([0] +> (ld1 +> default)) {{1}}> ([0, 1] +> rdata
                  (true :: List.replicate (5 * q + 3) false ++ List.replicate (2 * q + 3) true
                    ++ [false]))) := by
              conv_rhs => rw [← hw2_eq]
              exact h14
            have h_all := ms_trans (ms_trans (ms_trans (ms_trans (ms_trans
              (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans
                (ms_trans (ms_trans h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14'
            refine ⟨by simp; omega, by simp; omega, _, ?_, h_all⟩
            omega

private theorem w0_edge_sound (N : ℕ) (hN : 1 ≤ N) :
    let s' :=
      if N % 2 = 0 then
        let q := N / 2
        let w_halt := List.replicate (5 * q + 1) false ++ [true, false]
          ++ List.replicate (2 * q) true
        mkSys .CL [(.L01, 0)] (encRDataR w_halt)
      else
        let q := N / 2
        let w2 := [true, true] ++ List.replicate (5 * q + 2) false ++ [true, false]
          ++ List.replicate (2 * q + 1) true
        mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))
    ValidState s' ∧ stackBitLen specR (encRDataR (false :: false :: List.replicate (N - 1) true))
      < stackBitLen specR s'.R ∧
    ∃ n, 5 * N + 19 ≤ n ∧
      (([0] +> ldata (List.replicate (N - 1) false ++ [true])) {{1}}>
        ([0, 1] +> rdata (false :: List.replicate (N - 1) true)))
        [target_tm]⊢^{n} evalCfg s' := by
  cases N with
  | zero => omega
  | succ M =>
      cases M with
      | zero =>
          -- N = 1 (odd, q = 0): concrete 214 = 70 + 70 + 74 steps!
          refine ⟨?_, by decide, 214, by decide, ?_⟩
          · refine Or.inl ⟨[true], [true, true, false, false, true, false, true],
              rfl, by decide, by decide, rfl, rfl, by decide⟩
          · change (([0, 0, 0, 0, 0, 1] +> default) {{1}}> ([0, 1, 0, 1, 1] +> default))
                [target_tm]⊢^{214}
                (([0, 0, 0, 0, 0, 1] +> default) {{1}}> ([0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1,
                  1, 1, 1] +> default))
            have hA := chkLR 70 1 0 [0, 0, 0, 0, 0, 1] [0, 1, 0, 1, 1]
              [0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 1, 0, 1, 1, 1, 1] rfl rfl (by decide)
            have hB := chkLR 70 0 1 [0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 1, 0, 1, 1, 1, 1]
              [1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] [0, 1, 0, 1, 1] rfl rfl (by decide)
            have hC := chkLR 74 1 1 [1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] [0, 1, 0, 1, 1]
              [0, 0, 0, 0, 0, 1] [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1] rfl rfl (by
                decide)
            rw [show (214 : ℕ) = 70 + 70 + 74 by decide]
            exact ms_trans (ms_trans hA hB) hC
      | succ K =>
          -- N = K + 2 ≥ 2
          have h1 := b0_overflow_w0 (K + 1) (ldata (List.replicate (K + 1) false ++ [true]))
          have hL1 : [1] +> ldata (List.replicate (K + 1) false ++ [true]) =
              [1, 0] +> (ld0 +> ldataOn (List.replicate K false) ([0, 0, 0, 1] +> default)) := by
            rw [ldata, ldataOn_append]
            exact congrArg ([1] +> ·)
              (zeros_ldataOn_shift_gen 0 4 6 3 (K + 1) K ([1] +> default) (by omega))
          rw [hL1] at h1
          have h2 := p1_entry (ld0 +> ldataOn (List.replicate K false) ([0, 0, 0, 1] +> default))
              ([0, 1] +> rdata (List.replicate (K + 2) false))
          have h3 := core_sweep_even 0 (ld0 +> ldataOn (List.replicate K false)
            ([0, 0, 0, 1] +> default))
              (List.replicate (K + 2) false)
          simp only [List.replicate_zero, List.nil_append] at h3
          have h4 := c_hit_L0 (ldataOn (List.replicate K false) ([0, 0, 0, 1] +> default))
              ([0, 1] +> rdata (true :: List.replicate (K + 2) false))
          -- conf_one_zeros_to_seam K
          have hrem4 : 2 ^ (K + 1) - 1 ≤ remB (true :: List.replicate (K + 2) false).tail := by
            simp only [List.tail_cons, remB_replicate_false]
            have := pow2_le_pow2 (a := K + 1) (b := K + 2) (by omega); omega
          rcases conf_one_zeros_to_seam K ([0, 0, 0, 1] +> default)
              (true :: List.replicate (K + 2) false) (by simp) hrem4 with ⟨n5, hn5, h5⟩
          have hw5 : wTailInc (2 ^ (K + 1) - 1) (true :: List.replicate (K + 2) false) =
              List.replicate (K + 2) true ++ [false] := by
            rw [wTailInc, addNatB_pow2_sub1_zeros_ext (K + 1)]
            conv_rhs => rw [List.replicate_succ, List.cons_append]
          rw [hw5] at h5
          -- p4_step (K+1) on default
          have h04 : ([0, 0, 0, 1] : List (Fin 2)) +> (default : zB) = [0, 0, 0, 1, 0, 0, 0,
            0] +> default := by
            change [0, 0, 0, 1] +> default = [0, 0, 0, 1] +> ([0] +>
              ([0] +> ([0] +> ([0] +> default))))
            simp only [zero1_default]
          have h6 := p4_step (K + 1) default (rdata (List.replicate (K + 2) true ++ [false]))
          rw [← h04] at h6
          -- conf_iter_on (2^(K+1)) on c = 0^(K+2), w = true :: (1^(K+1) ++ [false])
          have hrem_c6 : 2 ^ (K + 1) ≤ remB (List.replicate (K + 2) false) := by
            rw [remB_replicate_false]
            have := pow2_pos (K + 1)
            have hp2 : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [Nat.pow_succ]; ring
            omega
          have hrem_w6 : 2 ^ (K + 1) ≤ remB (List.replicate (K + 1) true ++ [false]) := by
            have hrem_ones_false : ∀ m : ℕ, remB (List.replicate m true ++ [false]) = 2 ^ m := by
              intro m; induction m with
              | zero => rfl
              | succ j ihj => simp [List.replicate_succ, remB, ihj, Nat.pow_succ]; ring
            rw [hrem_ones_false]
          have hw6_eq : List.replicate (K + 2) true ++ [false] =
              true :: (List.replicate (K + 1) true ++ [false]) := by
            simp [List.replicate_succ]
          rw [hw6_eq] at h6
          rcases conf_iter_on (2 ^ (K + 1)) (List.replicate (K + 2) false) ([0, 0, 1] +> default)
              true (List.replicate (K + 1) true ++ [false]) hrem_c6 hrem_w6 with ⟨n7, hn7, h7⟩
          rw [addNatB_pow2_zeros_tail] at h7
          have hw7_eq : addNatB (2 ^ (K + 1)) (List.replicate (K + 1) true ++ [false]) =
              List.replicate (K + 2) true := by
            have hrem_ones_false : ∀ m : ℕ, remB (List.replicate m true ++ [false]) = 2 ^ m := by
              intro m; induction m with
              | zero => rfl
              | succ j ihj => simp [List.replicate_succ, remB, ihj, Nat.pow_succ]; ring
            have hlen : (List.replicate (K + 1) true ++ [false]).length = K + 2 := by simp
            rw [← hrem_ones_false (K + 1), addNatB_remB_eq_ones, hlen]
          rw [hw7_eq] at h7
          have hw7_cons : true :: List.replicate (K + 2) true = List.replicate (K + 3) true := by
            simp [List.replicate_succ]
          rw [hw7_cons] at h7
          -- b0_overflow_w1 (K+3) + c_hit_L0
          have h8_raw := b0_overflow_w1 (K + 3)
              (ldataOn (List.replicate (K + 1) false ++ [true]) ([0, 0, 1] +> default))
          have hL8 : [0] +> ldataOn (List.replicate (K + 1) false ++ [true]) ([0, 0, 1] +> default)
            =
              ld0 +> ldataOn (List.replicate (K + 1) false) ([1, 0, 0, 1] +> default) := by
            rw [ldataOn_append]
            exact zeros_ldataOn_shift_gen 1 4 5 0 (K + 1) (K + 1) ([1, 0, 0, 1] +> default) (by
              omega)
          have h8 : (([0] +> ldataOn (List.replicate (K + 1) false ++ [true])
            ([0, 0, 1] +> default)) {{1}}>
              ([0, 1] +> rdata (List.replicate (K + 3) true)))
              [target_tm]⊢^{8 * (K + 3) + 11}
              ((ld0 +> ldataOn (List.replicate (K + 1) false) ([1, 0, 0, 1] +> default)) <{{2}}
                ([1, 0, 1] +> rdata (List.replicate (K + 3) false))) := by
            conv_rhs => rw [← hL8]
            exact h8_raw
          have h9 := c_hit_L0 (ldataOn (List.replicate (K + 1) false) ([1, 0, 0, 1] +> default))
              ([0, 1] +> rdata (List.replicate (K + 3) false))
          -- conf_one_zeros_to_seam (K+1) on w = 0^(K+3)
          have hrem9 : 2 ^ (K + 2) - 1 ≤ remB (List.replicate (K + 3) false).tail := by
            have htl : (List.replicate (K + 3) false).tail = List.replicate (K + 2) false := rfl
            rw [htl, remB_replicate_false]
          rcases conf_one_zeros_to_seam (K + 1) ([1, 0, 0, 1] +> default)
              (List.replicate (K + 3) false) (by simp) hrem9 with ⟨n10, hn10, h10⟩
          have hw10 : wTailInc (2 ^ (K + 2) - 1) (List.replicate (K + 3) false) =
              false :: List.replicate (K + 2) true := by
            change wTailInc (2 ^ (K + 2) - 1) (false :: List.replicate (K + 2) false) = _
            rw [wTailInc, addNatB_pow2_sub1_zeros]
          rw [hw10] at h10
          -- p1_entry on [1, 0, 0, 1] +> default
          have h11 := p1_entry ([0, 1] +> default)
              ((ones5 ^ (K + 2)) +> ([0, 1] +> rdata (false :: List.replicate (K + 2) true)))
          rw [← ones5_pow_101] at h11
          by_cases hev : (K + 2) % 2 = 0
          · simp only [hev, ↓reduceIte]
            set q := (K + 2) / 2
            have hK : K + 2 = 2 * q := by omega
            have hR11 : [0, 1] +> ((ones5 ^ (K + 2)) +> ([0, 1] +> rdata
              (false :: List.replicate (K + 2) true))) =
                [0] +> ((ones1 ^ (2 * (5 * q) + 1)) +> ([0, 1] +> rdata
                  (false :: List.replicate (K + 2) true))) := by
              conv_rhs =>
                rw [show 2 * (5 * q) + 1 = 1 + 5 * (K + 2) by omega, list_pow_split,
                  append_assoc_blank, ← ones1_pow_five]
              rfl
            rw [hR11] at h11
            have h12 := core_sweep_even (5 * q) ([0, 1] +> default)
              (false :: List.replicate (K + 2) true)
            set w_halt := List.replicate (5 * q + 1) false ++ [true, false]
              ++ List.replicate (2 * q) true
            have hR12 : [1, 0, 1] +> rdata (List.replicate (5 * q) false ++ true :: false
              :: List.replicate (K + 2) true) =
                [1] +> eR (encRDataR w_halt) := by
              rw [eR_encRDataR]
              have hweq : w_halt = false :: (List.replicate (5 * q) false ++ true :: false
                :: List.replicate (K + 2) true) := by
                dsimp only [w_halt]
                rw [hK, List.replicate_succ, List.cons_append, List.cons_append, List.append_assoc]
                rfl
              rw [hweq]; rfl
            rw [hR12] at h12
            have h_all := ms_trans (ms_trans (ms_trans (ms_trans (ms_trans
              (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5) h6) h7)
                h8) h9) h10) h11) h12
            have h_exec : (([0] +> ldata (List.replicate (K + 2 - 1) false ++ [true])) {{1}}>
                ([0, 1] +> rdata (false :: List.replicate (K + 2 - 1) true)))
                [target_tm]⊢^{8 * (K + 1 + 1) + 19 + 2 + (8 * 0 + 8) + 10 + n5 + (5 * (K + 1) + 18)
                  + n7 + (8 * (K + 3) + 11) + 10 + n10 + 2 + (8 * (5 * q) + 8)}
                evalCfg (mkSys .CL [(.L01, 0)] (encRDataR w_halt)) := by
              rw [evalCfg_CL]; exact h_all
            refine ⟨Or.inr (Or.inr ⟨w_halt, rfl, rfl⟩), ?_, _, ?_, h_exec⟩
            · dsimp only [w_halt]
              simp only [stackBitLen_encRDataR, List.length_cons, List.length_append,
                List.length_replicate]
              omega
            · omega
          · simp only [hev, ↓reduceIte]
            set q := (K + 2) / 2
            have hK : K + 2 = 2 * q + 1 := by omega
            have hR11 : [0, 1] +> ((ones5 ^ (K + 2)) +> ([0, 1] +> rdata
              (false :: List.replicate (K + 2) true))) =
                [0] +> ((ones1 ^ (2 * (5 * q + 2) + 2)) +> ([0, 1] +> rdata
                  (false :: List.replicate (K + 2) true))) := by
              conv_rhs =>
                rw [show 2 * (5 * q + 2) + 2 = 1 + 5 * (K + 2) by omega, list_pow_split,
                  append_assoc_blank, ← ones1_pow_five]
              rfl
            rw [hR11] at h11
            have h12 := core_sweep_odd (5 * q + 2) ([0, 1] +> default)
              (false :: List.replicate (K + 2) true)
            have h13 := w0_edge_odd_finish (List.replicate (5 * q + 2) false ++ true :: false
              :: List.replicate (K + 2) true)
            set w2 := [true, true] ++ List.replicate (5 * q + 2) false ++ [true, false]
              ++ List.replicate (2 * q + 1) true
            have hw2_eq : true :: true :: (List.replicate (5 * q + 2) false ++ true :: false
              :: List.replicate (K + 2) true) = w2 := by
              simp only [w2, hK, List.cons_append, List.append_assoc, List.nil_append]
            rw [hw2_eq] at h13
            have hw2_len : 2 ≤ w2.length := by simp [w2]
            have h_all := ms_trans (ms_trans (ms_trans (ms_trans (ms_trans
              (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4)
                h5) h6) h7) h8) h9) h10) h11) h12) h13
            have h_exec : (([0] +> ldata (List.replicate (K + 2 - 1) false ++ [true])) {{1}}>
                ([0, 1] +> rdata (false :: List.replicate (K + 2 - 1) true)))
                [target_tm]⊢^{8 * (K + 1 + 1) + 19 + 2 + (8 * 0 + 8) + 10 + n5 + (5 * (K + 1) + 18)
                  + n7 + (8 * (K + 3) + 11) + 10 + n10 + 2 + (8 * (5 * q + 2) + 11) + 30}
                evalCfg (mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))) := by
              rw [evalCfg_B0, eR_encRDataR]
              exact h_all
            refine ⟨Or.inl ⟨[true], w2, rfl, by decide, by omega, rfl, rfl, ?_⟩, ?_, _, ?_, h_exec⟩
            · have hr := remB_lt_pow w2.tail
              have htl : w2.tail.length = w2.length - 1 := by simp [w2]
              rw [htl] at hr
              have hp := pow2_eq_mul_sub1 w2.length (by omega)
              have hp2 : 2 ≤ 2 ^ (w2.length - 1) := by
                have := pow2_le_pow2 (a := 1) (b := w2.length - 1) (by omega)
                norm_num at this; exact this
              simp only [valB]; omega
            · dsimp only [w2]
              simp only [stackBitLen_encRDataR, List.length_cons, List.length_append,
                List.length_replicate]
              omega
            · omega

private theorem trimB_len_le_of_valB_lt : ∀ (z : List Bool) (N : ℕ),
    trimB z = z → valB z < 2 ^ N → z.length ≤ N
  | [], _, _, _ => Nat.zero_le _
  | b :: rest, 0, hz, hv => by
      cases b
      · have hne : rest ≠ [] := fun h => by subst h; simp [trimB] at hz
        have htr : trimB rest = rest := trimB_tail_eq false rest hz
        have hpos : 0 < valB rest := by
          clear hv hz
          induction rest with
          | nil => exact absurd rfl hne
          | cons b' t' ih =>
              cases b'
              · have hne' : t' ≠ [] := fun h => by subst h; simp [trimB] at htr
                have htr' : trimB t' = t' := trimB_tail_eq false t' htr
                have := ih hne' htr'; simp [valB]; omega
              · simp [valB]
        simp [valB] at hv; omega
      · simp [valB] at hv
  | b :: rest, N + 1, hz, hv => by
      have htr : trimB rest = rest := trimB_tail_eq b rest hz
      have hvr : valB rest < 2 ^ N := by
        cases b <;> simp only [valB, Nat.pow_succ] at hv <;> omega
      have ih := trimB_len_le_of_valB_lt rest N htr hvr
      simp only [List.length_cons]; omega

private theorem validState_B0_of_len_lt (z w : List Bool)
    (htr : trimB z = z) (hne : z ≠ []) (hzw : z.length + 1 ≤ w.length) :
    ValidState (mkSys .B0 (encLDataL z) (encRDataR (false :: w))) := by
  refine Or.inl ⟨z, w, htr, hne, by omega, rfl, rfl, ?_⟩
  have hv := valB_lt_pow z
  have hr := remB_lt_pow w.tail
  have htl : w.tail.length = w.length - 1 := by cases w <;> simp at hzw ⊢
  rw [htl] at hr
  have hpz : 2 ^ z.length ≤ 2 ^ (w.length - 1) := pow2_le_pow2 (by omega)
  have hpw := pow2_eq_mul_sub1 w.length (by omega)
  omega

private theorem resolveOverflow_sound (z : List Bool) (w0 : Bool) (N : ℕ)
    (htr : trimB z = z) (hne : z ≠ []) (hN : 1 ≤ N) (hval : valB z < 2 ^ N) :
    let s' := resolveOverflow z w0 N
    ValidState s' ∧
    stackBitLen specR (encRDataR (false :: w0 :: List.replicate (N - 1) true))
      < stackBitLen specR s'.R ∧
    ∃ n, 5 * N + 11 ≤ n ∧
      (([0] +> ldata z) {{1}}> ([0, 1] +> rdata (w0 :: List.replicate (N - 1) true)))
        [target_tm]⊢^{n} evalCfg s' := by
  have hzlen : z.length ≤ N := trimB_len_le_of_valB_lt z N htr hval
  rcases splitLeadingFalse_spec z htr hne with ⟨hz_sp, hz_rest_tr, hz_sp_len⟩
  dsimp only [resolveOverflow]
  rw [htr]
  set ps := splitLeadingFalse z
  set a := ps.1
  set z_rest := ps.2
  cases w0
  · -- w0 = false
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hedge : a + 1 = N
    · simp only [hedge, ↓reduceIte]
      have hz_rest_nil : z_rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hz_eq : z = List.replicate (N - 1) false ++ [true] := by
        rw [hz_sp, hz_rest_nil, show a = N - 1 by omega]
      rw [hz_eq]
      rcases w0_edge_sound N hN with ⟨hv, hbit, n, hn, hr⟩
      exact ⟨hv, hbit, n, by omega, hr⟩
    · simp only [hedge, ↓reduceIte]
      have haN : a + 1 < N := by omega
      have h1 := b0_overflow_w0 (N - 1) (ldata z)
      rw [show N - 1 + 1 = N by omega] at h1
      by_cases ha1 : 1 ≤ a
      · -- 1 ≤ a, a + 1 < N
        simp only [ha1, ↓reduceIte]
        have hL1 : [1] +> ldata z =
            [1, 0] +> (ld0 +> ldataOn (List.replicate (a - 1) false)
              ([0, 0, 0, 1] +> ldata z_rest)) := by
          rw [hz_sp, ldata, ldataOn_append]
          exact congrArg ([1] +> ·)
            (zeros_ldataOn_shift_gen 0 4 6 3 a (a - 1) ([1] +> ldata z_rest) (by omega))
        rw [hL1] at h1
        have h2 := p1_entry (ld0 +> ldataOn (List.replicate (a - 1) false)
          ([0, 0, 0, 1] +> ldata z_rest))
            ([0, 1] +> rdata (List.replicate N false))
        have h3 := core_sweep_even 0 (ld0 +> ldataOn (List.replicate (a - 1) false)
          ([0, 0, 0, 1] +> ldata z_rest))
            (List.replicate N false)
        simp only [List.replicate_zero, List.nil_append] at h3
        have h4 := c_hit_L0 (ldataOn (List.replicate (a - 1) false) ([0, 0, 0, 1] +> ldata z_rest))
            ([0, 1] +> rdata (true :: List.replicate N false))
        have hrem4 : 2 ^ a - 1 ≤ remB (true :: List.replicate N false).tail := by
          simp only [List.tail_cons, remB_replicate_false]
          have := pow2_le_pow2 (a := a) (b := N) (by omega); omega
        rcases conf_one_zeros_to_seam (a - 1) ([0, 0, 0, 1] +> ldata z_rest)
            (true :: List.replicate N false) (by simp) (by
              rw [show a - 1 + 1 = a by omega]; exact hrem4) with
          ⟨n5, hn5, h5⟩
        rw [show a - 1 + 1 = a by omega] at h5
        set w_next := wTailInc (2 ^ a - 1) (true :: List.replicate N false)
        have hinv_p4 : InvP4 a z_rest w_next := by
          refine ⟨by rw [wTailInc_length]; simp, by rw [wTailInc_length]; simp; omega, ?_⟩
          rw [remB_wTailInc_tail _ _ hrem4]
          simp only [List.tail_cons, remB_replicate_false]
          have hp_a := pow2_pos a
          have hp_sum : 2 ^ (a + 1) + 2 ^ z_rest.length + (2 ^ a - 1) ≤ 2 ^ N := by
            have hpa : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; ring
            by_cases ha_top : a = N - 2
            · have hz1 : z_rest.length ≤ 1 := by omega
              have hpz : 2 ^ z_rest.length ≤ 2 := by
                have := pow2_le_pow2 hz1; norm_num at this; exact this
              have hpN : 2 ^ N = 4 * 2 ^ a := by
                rw [show N = a + 2 by omega, Nat.pow_succ, Nat.pow_succ]; ring
              have hp2 : 2 ≤ 2 ^ a := by
                have := pow2_le_pow2 (a := 1) (b := a) ha1; norm_num at this; exact this
              omega
            · have ha_le : a ≤ N - 3 := by omega
              have h1 : 2 ^ a ≤ 2 ^ (N - 3) := pow2_le_pow2 ha_le
              have h2 : 2 ^ z_rest.length ≤ 2 ^ (N - 2) := pow2_le_pow2 (by omega)
              have hpN := pow2_eq_mul_sub3 N (by omega)
              have hpN2 : 2 ^ (N - 2) = 2 * 2 ^ (N - 3) := by
                have h := pow2_eq_mul_sub1 (N - 2) (by omega)
                rw [show N - 2 - 1 = N - 3 by omega] at h; exact h
              omega
          omega
        rcases resolveP4Top_sound (z_rest.length + 1) a z_rest w_next (by omega) hinv_p4 with
          ⟨hres_tr, hres_ne, hres_wl, hres_zl, n6, hn6, h6⟩
        have hres_wl' : N < (resolveP4Top (z_rest.length + 1) a z_rest w_next).2.length := by
          have : w_next.length = N + 1 := by rw [wTailInc_length]; simp
          omega
        have h_all := ms_trans (ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5) h6
        have h_exec : (([0] +> ldata z) {{1}}> ([0, 1] +> rdata (false
          :: List.replicate (N - 1) true)))
            [target_tm]⊢^{8 * N + 19 + 2 + (8 * 0 + 8) + 10 + n5 + n6}
            evalCfg (mkSys .B0 (encLDataL (resolveP4Top (z_rest.length + 1) a z_rest w_next).1)
              (encRDataR (false :: (resolveP4Top (z_rest.length + 1) a z_rest w_next).2))) := by
          rw [evalCfg_B0, eL_encLDataL, eR_encRDataR]; exact h_all
        refine ⟨validState_B0_of_len_lt _ _ hres_tr hres_ne hres_zl, ?_, _, ?_, h_exec⟩
        · simp only [stackBitLen_encRDataR, List.length_cons, List.length_replicate]; omega
        · omega
      · -- a = 0, 1 < N
        simp only [ha1, ↓reduceIte]
        have ha0 : a = 0 := by omega
        have hL1 : [1] +> ldata z = [1, 0] +> ([0, 0, 0, 1] +> ldata z_rest) := by
          rw [hz_sp, ha0]; rfl
        rw [hL1] at h1
        have h2 := p1_entry ([0, 0, 0, 1] +> ldata z_rest) ([0, 1] +> rdata
          (List.replicate N false))
        have h3 := core_sweep_even 0 ([0, 0, 0, 1] +> ldata z_rest) (List.replicate N false)
        simp only [List.replicate_zero, List.nil_append] at h3
        have hinv_p4 : InvP4 0 z_rest (true :: List.replicate N false) := by
          refine ⟨by simp, by simp; omega, ?_⟩
          simp only [List.tail_cons, remB_replicate_false]
          have hpz : 2 ^ z_rest.length ≤ 2 ^ (N - 1) := pow2_le_pow2 (by omega)
          have hp2 : 2 ≤ 2 ^ (N - 1) := by
            have := pow2_le_pow2 (a := 1) (b := N - 1) (by omega); norm_num at this; exact this
          have hpN := pow2_eq_mul_sub1 N (by omega)
          omega
        rcases resolveP4Top_sound (z_rest.length + 1) 0 z_rest (true :: List.replicate N false)
            (by omega) hinv_p4 with ⟨hres_tr, hres_ne, hres_wl, hres_zl, n4, hn4, h4⟩
        simp only [ListBlank.append] at h4
        have h_all := ms_trans (ms_trans (ms_trans h1 h2) h3) h4
        have h_exec : (([0] +> ldata z) {{1}}> ([0, 1] +> rdata (false
          :: List.replicate (N - 1) true)))
            [target_tm]⊢^{8 * N + 19 + 2 + (8 * 0 + 8) + n4}
            evalCfg (mkSys .B0 (encLDataL (resolveP4Top (z_rest.length + 1) 0 z_rest
              (true :: List.replicate N false)).1)
              (encRDataR (false :: (resolveP4Top (z_rest.length + 1) 0 z_rest
                (true :: List.replicate N false)).2))) := by
          rw [evalCfg_B0, eL_encLDataL, eR_encRDataR]; exact h_all
        refine ⟨validState_B0_of_len_lt _ _ hres_tr hres_ne hres_zl, ?_, _, ?_, h_exec⟩
        · simp only [stackBitLen_encRDataR, List.length_cons, List.length_replicate] at hres_wl ⊢;
          omega
        · omega
  · -- w0 = true
    simp only [↓reduceIte]
    have hR_rep : true :: List.replicate (N - 1) true = List.replicate N true := by
      cases N with | zero => omega | succ M => simp [List.replicate_succ]
    rw [hR_rep]
    by_cases hedge : a + 1 = N
    · simp only [hedge, ↓reduceIte]
      have hz_rest_nil : z_rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hz_eq : z = List.replicate (N - 1) false ++ [true] := by
        rw [hz_sp, hz_rest_nil, show a = N - 1 by omega]
      rw [hz_eq]
      rcases w1_edge_sound N hN with ⟨hwl, hw2, n, hn, hr⟩
      refine ⟨validState_B0_of_len_lt [true] _ rfl (by decide) (by simpa using hw2), ?_,
        n, hn, ?_⟩
      · simp only [stackBitLen_encRDataR, List.length_cons, List.length_replicate]; omega
      · rw [evalCfg_B0, eR_encRDataR]
        exact hr
    · simp only [hedge, ↓reduceIte]
      have haN : a + 1 < N := by omega
      have h1_raw := b0_overflow_w1 N (ldata z)
      have hL1 : [0] +> ldata z = ld0 +> ldataOn (List.replicate a false)
        ([1] +> ldata z_rest) := by
        rw [hz_sp, ldata, ldataOn_append]
        exact zeros_ldataOn_shift_gen 1 4 5 0 a a ([1] +> ldata z_rest) (by omega)
      have h1 : (([0] +> ldata z) {{1}}> ([0, 1] +> rdata (List.replicate N true)))
          [target_tm]⊢^{8 * N + 11}
          ((ld0 +> ldataOn (List.replicate a false) ([1] +> ldata z_rest)) <{{2}}
            ([1, 0, 1] +> rdata (List.replicate N false))) := by
        conv_rhs => rw [← hL1]
        exact h1_raw
      have h2 := c_hit_L0 (ldataOn (List.replicate a false) ([1] +> ldata z_rest))
          ([0, 1] +> rdata (List.replicate N false))
      have hrem2 : 2 ^ (a + 1) - 1 ≤ remB (List.replicate N false).tail := by
        have htl : (List.replicate N false).tail = List.replicate (N - 1) false := by
          cases N with | zero => omega | succ M => simp [List.replicate_succ]
        rw [htl, remB_replicate_false]
        have := pow2_le_pow2 (a := a + 1) (b := N - 1) (by omega); omega
      rcases conf_one_zeros_to_seam a ([1] +> ldata z_rest) (List.replicate N false)
          (by simp; omega) hrem2 with ⟨n3, hn3, h3⟩
      set w_next := wTailInc (2 ^ (a + 1) - 1) (List.replicate N false)
      have hinv13 : InvP13 0 (a + 1) z_rest w_next := by
        refine ⟨Or.inl rfl, by rw [wTailInc_length]; simp; omega,
          by rw [wTailInc_length]; simp; omega, ?_, fun _ h0 => by omega⟩
        have hrep : List.replicate N false = false :: List.replicate (N - 1) false := by
          cases N with | zero => omega | succ M => rfl
        have hpa_le : 2 ^ (a + 1) ≤ 2 ^ (N - 1) := pow2_le_pow2 (by omega)
        have hrem_tl : 2 ^ (a + 1) - 1 ≤ remB (List.replicate (N - 1) false) := by
          rw [remB_replicate_false]; omega
        have hrem_wn : remB w_next = 2 * (2 ^ (N - 1) - 1 - (2 ^ (a + 1) - 1)) + 1 := by
          dsimp only [w_next]
          rw [hrep, wTailInc, remB, remB_addNatB _ _ hrem_tl, remB_replicate_false]
        have hp_a := pow2_pos (a + 1)
        have hp_N := pow2_eq_mul_sub1 N (by omega)
        have hbound : 2 ^ z_rest.length + 2 * 2 ^ (a + 1) ≤ 2 ^ N + 2 := by
          by_cases ha_top : a + 1 = N - 1
          · have hz1 : z_rest.length ≤ 1 := by omega
            have hpz : 2 ^ z_rest.length ≤ 2 := by
              have := pow2_le_pow2 hz1; norm_num at this; exact this
            have hpa_eq : 2 ^ (a + 1) = 2 ^ (N - 1) := congrArg (2 ^ ·) ha_top
            omega
          · have h1 : 2 ^ (a + 1) ≤ 2 ^ (N - 2) := pow2_le_pow2 (by omega)
            have h2 : 2 ^ z_rest.length ≤ 2 ^ (N - 1) := pow2_le_pow2 (by omega)
            have hpN2 : 2 ^ (N - 1) = 2 * 2 ^ (N - 2) := by
              have h := pow2_eq_mul_sub1 (N - 1) (by omega)
              rw [show N - 1 - 1 = N - 2 by omega] at h; exact h
            omega
        omega
      rcases resolveP13_sound (z_rest.length + 1) 0 (a + 1) z_rest w_next (by omega) hinv13 with
        ⟨hres_tr, hres_ne, hres_wl, hres_zl, n4, hn4, h4⟩
      simp only [seamPrefix, ↓reduceIte] at h4
      have hres_wl' : N < (resolveP13 (z_rest.length + 1) 0 (a + 1) z_rest w_next).2.length := by
        have : w_next.length = N := by rw [wTailInc_length]; simp
        omega
      have h_all := ms_trans (ms_trans (ms_trans h1 h2) h3) h4
      have h_exec : (([0] +> ldata z) {{1}}> ([0, 1] +> rdata (List.replicate N true)))
          [target_tm]⊢^{8 * N + 11 + 10 + n3 + n4}
          evalCfg (mkSys .B0 (encLDataL (resolveP13 (z_rest.length + 1) 0 (a + 1) z_rest w_next).1)
            (encRDataR (false :: (resolveP13 (z_rest.length + 1) 0 (a + 1) z_rest w_next).2))) := by
        rw [evalCfg_B0, eL_encLDataL, eR_encRDataR]; exact h_all
      refine ⟨validState_B0_of_len_lt _ _ hres_tr hres_ne hres_zl, ?_, _, ?_, h_exec⟩
      · simp only [stackBitLen_encRDataR, List.length_cons, List.length_replicate]; omega
      · omega


/-! ## Section 5: Macro Soundness (`word_run_step_sound`) & Halting Boundary
(`stepMacro_none_halts`) -/

private theorem stackBitLen_append_L (xs ys : List (TokL × ℕ)) :
    stackBitLen specL (xs ++ ys) = stackBitLen specL xs + stackBitLen specL ys := by
  induction xs with
  | nil => simp [stackBitLen]
  | cons f r ih => simp only [List.cons_append, stackBitLen, ih]; omega

private theorem stackBitLen_replicate_L0 (k : ℕ) :
    stackBitLen specL (List.replicate k (.L0, 0)) = 5 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ]
      change frameBitLen specL (.L0, 0) + stackBitLen specL (List.replicate k (.L0, 0))
        = 5 * (k + 1)
      rw [ih]
      simp [frameBitLen, specL]
      omega

private theorem eL_replicate_L0_append (k : ℕ) (L : List (TokL × ℕ)) :
    eL (List.replicate k (.L0, 0) ++ L) = ldataOn (List.replicate k false) (eL L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append]
      have h1 : eL ((.L0, 0) :: (List.replicate k (.L0, 0) ++ L)) =
          ld0 +> eL (List.replicate k (.L0, 0) ++ L) := by
        simp only [eL, encHalf, specL, Nat.zero_mul, Nat.zero_add, pow_one_list]; rfl
      rw [h1, ih]; rfl

private theorem stackBitLen_pushRun_R5 (k : ℕ) (R : List (TokR × ℕ)) :
    stackBitLen specR (pushRun .R5 k R) = 5 * (k + 1) + stackBitLen specR R := by
  cases R with
  | nil => simp [pushRun, stackBitLen, frameBitLen, specR]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simp [pushRun, stackBitLen, frameBitLen, specR]
      | R1 => simp [pushRun, stackBitLen, frameBitLen, specR]
      | R5 => simp [pushRun, stackBitLen, frameBitLen, specR]; ring

private theorem valB_replicate_false_append (k : ℕ) (z : List Bool) :
    valB (List.replicate k false ++ z) = 2 ^ k * valB z := by
  rw [valB_append, valB_replicate_false, List.length_replicate, Nat.zero_add]

private theorem valB_replicate_true_append (k : ℕ) (z : List Bool) :
    valB (List.replicate k true ++ z) = (2 ^ k - 1) + 2 ^ k * valB z := by
  rw [valB_append, valB_replicate_true, List.length_replicate]

private theorem not_popsTop_same_len {Tok : Type*} {xs ys : List (Tok × ℕ)}
    (h : xs.length = ys.length) :
    ¬ PopsTop xs ys := by
  rintro ⟨f, hf⟩
  have := congrArg List.length hf
  simp at this
  omega

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s)
    (hstep : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨m, rL, rR, L, R⟩
  have hrL : rL = Fin.elim0 := fin0_eq rL
  have hrR : rR = Fin.elim0 := fin0_eq rR
  subst hrL; subst hrR
  cases m with
  | B0 =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨z, w, hzt, hzne, hw1, rfl, rfl, hinv⟩ | ⟨d, z_hi, w, hzt, hw1, rfl, rfl, hinv⟩
      · -- B0 Case 1: L = encLDataL z, R = encRDataR (false :: w)
        rcases encRDataR_cons_false_head w with ⟨dR, rr, hRhead⟩
        cases w with
        | nil => simp at hw1
        | cons w0 w_hi =>
            dsimp only [stepMacro] at hstep
            rw [hRhead] at hstep
            dsimp only at hstep
            rw [← hRhead, decRDataR_encRDataR] at hstep
            by_cases hrem : 0 < remB w_hi
            · simp only [hrem, ↓reduceIte] at hstep
              rcases splitLeadingFalse_spec z hzt hzne with ⟨hz_sp, hz2_tr, hz_sp_len⟩
              set a := (splitLeadingFalse z).1
              set z_rest := (splitLeadingFalse z).2
              have hL_eq : encLDataL z = List.replicate a (.L0, 0)
                ++ pushRun .L1 0 (encLDataL z_rest) := by
                rw [hz_sp]; exact encLDataL_replicate_false_cons_true a z_rest
              have ha_eq : countLeadingL0 (encLDataL z) = a := by
                rw [hL_eq]; exact countLeadingL0_replicate_append a z_rest
              rw [ha_eq] at hstep
              by_cases ha1 : 1 ≤ a
              · simp only [ha1, ↓reduceIte] at hstep
                by_cases hle : 2 ^ a - 1 ≤ remB w_hi
                · -- Jump 2^a - 1 counter steps
                  simp only [hle, ↓reduceIte, Option.some.injEq] at hstep
                  subst hstep
                  have hdrop : (encLDataL z).drop a = pushRun .L1 0 (encLDataL z_rest) := by
                    rw [hL_eq, List.drop_append_of_le_length (by simp), List.drop_replicate]
                    simp
                  let z' := List.replicate a true ++ true :: z_rest
                  have hL'_eq : pushRun .L1 (a - 1) ((encLDataL z).drop a) = encLDataL z' := by
                    rw [hdrop, encLDataL_pushRun_L1_rep (a - 1) z_rest, show a - 1 + 1 = a by omega]
                  have hz'_tr : trimB z' = z' := trimB_append_cons_true _ _ hz2_tr
                  have hz'_ne : z' ≠ [] := by simp [z']
                  have hz'_len : z'.length = z.length := by simp [z']; omega
                  have hz'_val : valB z' = (2 ^ a - 1) + valB z := by
                    have h1 : valB z = 2 ^ a * valB (true :: z_rest) := by
                      rw [hz_sp, valB_replicate_false_append]
                    have h2 : valB z' = (2 ^ a - 1) + 2 ^ a * valB (true :: z_rest) :=
                      valB_replicate_true_append a (true :: z_rest)
                    omega
                  have hv' : ValidState (mkSys .B0 (pushRun .L1 (a - 1) ((encLDataL z).drop a))
                      (encRDataR (false :: w0 :: addNatB (2 ^ a - 1) w_hi))) := by
                    refine Or.inl ⟨z', w0 :: addNatB (2 ^ a - 1) w_hi, hz'_tr, hz'_ne,
                      by simp, hL'_eq, rfl, ?_⟩
                    simp only [List.tail_cons, List.length_cons, addNatB_length] at hinv ⊢
                    rw [remB_addNatB _ w_hi hle, hz'_val]
                    omega
                  refine ⟨hv', ?_⟩
                  have hrem_c : 2 ^ a - 1 ≤ remB (List.replicate a false) := by
                    rw [remB_replicate_false]
                  rcases conf_iter_on (2 ^ a - 1) (List.replicate a false) (ldata (true :: z_rest))
                      w0 w_hi hrem_c hle with ⟨n, hn, hrun⟩
                  rw [addNatB_pow2_sub1_zeros] at hrun
                  have h2a : 1 ≤ 2 ^ a - 1 := by
                    have := pow2_le_pow2 (a := 1) (b := a) ha1; norm_num at this; omega
                  refine ⟨n, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
                  · intro hpop
                    refine absurd hpop (not_popsTop_L_of_le ?_)
                    rw [hL'_eq, stackBitLen_encLDataL z hzt, stackBitLen_encLDataL z' hz'_tr,
                      hz'_len]
                  · intro hpop
                    refine absurd hpop (not_popsTop_R_of_le ?_)
                    simp only [stackBitLen_encRDataR, List.length_cons, addNatB_length]; omega
                  · rw [evalCfg_B0, evalCfg_B0, hL'_eq, eL_encLDataL, eL_encLDataL,
                      eR_encRDataR, eR_encRDataR]
                    have hLs : ldata z = ldataOn (List.replicate a false)
                      (ldata (true :: z_rest)) := by
                      rw [hz_sp, ldata, ldataOn_append]; rfl
                    have hLe : ldata z' = ldataOn (List.replicate a true)
                      (ldata (true :: z_rest)) := by
                      rw [ldata, ldataOn_append]; rfl
                    rw [hLs, hLe]
                    exact hrun
                · -- Jump remB w_hi < 2^a - 1 counter steps (reach R overflow boundary)
                  simp only [hle, ↓reduceIte, Option.some.injEq] at hstep
                  subst hstep
                  have hdec : decLDataL (encLDataL z) = z := by rw [decLDataL_encLDataL, hzt]
                  have hdrop_z : z.drop a = true :: z_rest := by
                    rw [hz_sp, List.drop_append_of_le_length (by simp), List.drop_replicate]; simp
                  let z_next := addNatB (remB w_hi) (List.replicate a false) ++ z.drop a
                  have hzn_tr : trimB z_next = z_next := by
                    rw [show z_next = addNatB (remB w_hi) (List.replicate a false) ++ true
                      :: z_rest by
                      simp [z_next, hdrop_z]]
                    exact trimB_append_cons_true _ _ hz2_tr
                  have hzn_ne : z_next ≠ [] := by simp [z_next, hdrop_z]
                  have hzn_len : z_next.length = z.length := by
                    simp [z_next, hdrop_z, addNatB_length]; omega
                  have hrem_c : remB w_hi ≤ remB (List.replicate a false) := by
                    rw [remB_replicate_false]; omega
                  have hzn_val : valB z_next = remB w_hi + valB z := by
                    have h1 : valB z = 2 ^ a * valB (true :: z_rest) := by
                      rw [hz_sp, valB_replicate_false_append]
                    have h2 : valB z_next = valB (addNatB (remB w_hi) (List.replicate a false)) +
                        2 ^ a * valB (true :: z_rest) := by
                      simp only [z_next, hdrop_z, valB_append, addNatB_length,
                        List.length_replicate]
                    rw [valB_addNatB _ _ hrem_c, valB_replicate_false, Nat.zero_add] at h2
                    omega
                  have hv' : ValidState (mkSys .B0 (encLDataL (addNatB (remB w_hi)
                    (List.replicate a false) ++ (decLDataL (encLDataL z)).drop a))
                      (encRDataR (false :: w0 :: List.replicate w_hi.length true))) := by
                    rw [hdec]
                    refine Or.inl ⟨z_next, w0 :: List.replicate w_hi.length true, hzn_tr, hzn_ne,
                      by simp, rfl, rfl, ?_⟩
                    simp only [List.tail_cons, List.length_cons, List.length_replicate,
                      remB_replicate_true] at hinv ⊢
                    omega
                  refine ⟨hv', ?_⟩
                  rcases conf_iter_on (remB w_hi) (List.replicate a false) (ldata (true :: z_rest))
                      w0 w_hi hrem_c le_rfl with ⟨n, hn, hrun⟩
                  rw [addNatB_remB_eq_ones] at hrun
                  refine ⟨n, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
                  · intro hpop
                    refine absurd hpop (not_popsTop_L_of_le ?_)
                    rw [hdec, stackBitLen_encLDataL z hzt, stackBitLen_encLDataL z_next hzn_tr,
                      hzn_len]
                  · intro hpop
                    refine absurd hpop (not_popsTop_R_of_le ?_)
                    simp only [stackBitLen_encRDataR, List.length_cons, List.length_replicate];
                    omega
                  · rw [evalCfg_B0, evalCfg_B0, hdec, eL_encLDataL, eL_encLDataL,
                      eR_encRDataR, eR_encRDataR]
                    have hLs : ldata z = ldataOn (List.replicate a false)
                      (ldata (true :: z_rest)) := by
                      rw [hz_sp, ldata, ldataOn_append]; rfl
                    have hLe : ldata z_next = ldataOn (addNatB (remB w_hi) (List.replicate a false))
                      (ldata (true :: z_rest)) := by
                      simp only [z_next, hdrop_z, ldata, ldataOn_append]
                    rw [hLs, hLe]
                    exact hrun
              · -- a = 0: single R-counter increment -> CL
                simp only [ha1, ↓reduceIte, Option.some.injEq] at hstep
                subst hstep
                have hv' : ValidState (mkSys .CL (encLDataL z) (encRDataR
                  (false :: w0 :: incB w_hi))) := by
                  refine Or.inl ⟨z, w0 :: incB w_hi, hzt, hzne, by simp, rfl, rfl, ?_⟩
                  simp only [List.tail_cons, List.length_cons, incB_length] at hinv ⊢
                  have hri := remB_incB_of_pos w_hi hrem
                  omega
                refine ⟨hv', ?_⟩
                rcases b0_inc_R (ldata z) w0 w_hi hrem with ⟨n, hn, hrun⟩
                refine ⟨n, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
                · exact fun hpop => absurd hpop (not_popsTop_L_of_le le_rfl)
                · intro hpop
                  refine absurd hpop (not_popsTop_R_of_le ?_)
                  simp only [stackBitLen_encRDataR, List.length_cons, incB_length]; omega
                · rw [evalCfg_B0, evalCfg_CL, eL_encLDataL, eR_encRDataR, eR_encRDataR]
                  exact hrun
            · -- remB w_hi = 0: overflow!
              simp only [hrem, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              have hrem0 : remB w_hi = 0 := by omega
              have hw_ones : w_hi = List.replicate w_hi.length true :=
                (remB_eq_zero_iff w_hi).mp hrem0
              have hdec : decLDataL (encLDataL z) = z := by rw [decLDataL_encLDataL, hzt]
              rw [hdec]
              simp only [List.tail_cons, hrem0, Nat.add_zero, List.length_cons] at hinv
              rcases resolveOverflow_sound z w0 (w_hi.length + 1) hzt hzne (by omega) hinv with
                ⟨hv', hRlt, n, hn, hrun⟩
              have hzlen : z.length ≤ w_hi.length + 1 := trimB_len_le_of_valB_lt z _ hzt hinv
              refine ⟨hv', n, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
              · intro _
                have h1 := topFrameBitLen_le_stackBitLen_L (encLDataL z)
                rw [stackBitLen_encLDataL z hzt] at h1
                change topFrameBitLen specL (encLDataL z) ≤ n
                omega
              · intro hpop
                refine absurd hpop (not_popsTop_R_of_le ?_)
                dsimp only [mkSys]
                conv_lhs => rw [hw_ones]
                simp only [Nat.add_sub_cancel] at hRlt
                omega
              · rw [evalCfg_B0, eL_encLDataL, eR_encRDataR]
                conv_lhs => rw [hw_ones]
                simp only [Nat.add_sub_cancel] at hrun
                exact hrun
      · -- B0 Case 2: L = encLDataL (true :: z_hi), R = (.R5, d) :: encRDataR (false :: w)
        dsimp only [stepMacro] at hstep
        injection hstep with hs'
        subst hs'
        let z' := List.replicate (d + 1) false ++ true :: z_hi
        have hL'_eq : List.replicate (d + 1) (.L0, 0) ++ encLDataL (true :: z_hi) = encLDataL z' :=
          (encLDataL_replicate_false_cons_true (d + 1) z_hi).symm
        have hz'_tr : trimB z' = z' := trimB_append_cons_true _ _ hzt
        have hz'_ne : z' ≠ [] := by simp [z']
        have hv' : ValidState (mkSys .B0 (List.replicate (d + 1) (.L0, 0)
          ++ encLDataL (true :: z_hi))
            (encRDataR (false :: w))) := by
          refine Or.inl ⟨z', w, hz'_tr, hz'_ne, hw1, hL'_eq, rfl, ?_⟩
          have hval : valB z' = 2 ^ (d + 1) * (1 + 2 * valB z_hi) := by
            rw [valB_replicate_false_append]; simp only [valB]; ring
          rw [hval]; exact hinv
        refine ⟨hv', 5 * (d + 1), ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
        · intro hpop
          refine absurd hpop (not_popsTop_L_of_le ?_)
          dsimp only [mkSys]
          rw [stackBitLen_append_L]; omega
        · intro _
          dsimp only [mkSys]
          simp only [topFrameBitLen, frameBitLen, specR, List.length_cons, List.length_nil]; omega
        · rw [evalCfg_B0, evalCfg_B0, eL_replicate_L0_append]
          have hR_rep : eR ((.R5, d) :: encRDataR (false :: w)) =
              (ones5 ^ (d + 1)) +> eR (encRDataR (false :: w)) := by
            simp only [eR, encHalf, specR, show 1 * d + 1 = d + 1 by omega]; rfl
          rw [hR_rep]
          exact b_sweep5_R5 (d + 1) (eL (encLDataL (true :: z_hi))) (eR (encRDataR (false :: w)))
  | CL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨z, w, hzt, hzne, hw1, rfl, rfl, hinv⟩ |
        ⟨d, z_hi, w, hzt, hz0, hw1, rfl, rfl, hinv⟩ | ⟨w, rfl, rfl⟩
      · -- CL Case 1: L = encLDataL z, R = encRDataR (false :: w)
        rcases encLDataL_head_case z hzt with ⟨rfl, _⟩ |
          ⟨d, z_hi, hzhi_tr, hzhi_f, rfl, hL_eq⟩ | ⟨zt, hzt_tr, hzt_ne, rfl, hL_eq⟩
        · exact absurd rfl hzne
        · -- L = (.L1, d) :: encLDataL z_hi
          cases d with
          | zero =>
              dsimp only [stepMacro] at hstep
              rw [hL_eq] at hstep
              injection hstep with hs'
              subst hs'
              have hv' : ValidState (mkSys .FL ((.L01, 0) :: encLDataL z_hi)
                (encRDataR (false :: w))) := by
                refine ⟨z_hi, w, hzhi_tr, hzhi_f, hw1, rfl, rfl, ?_⟩
                dsimp only [List.replicate, List.cons_append, List.nil_append] at hinv
                simp only [valB] at hinv
                omega
              refine ⟨hv', 3, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
              · rw [hL_eq]; intro hpop; exact absurd hpop (not_popsTop_same_len rfl)
              · exact fun hpop => absurd hpop (not_popsTop_R_of_le le_rfl)
              · rw [evalCfg_CL, evalCfg_FL, hL_eq]
                exact c_pop_L1_to_FL (eL (encLDataL z_hi)) (eR (encRDataR (false :: w)))
          | succ d' =>
              dsimp only [stepMacro] at hstep
              rw [hL_eq] at hstep
              injection hstep with hs'
              subst hs'
              have hR'_eq : pushRun .R5 (d' + 1) (encRDataR (false :: w)) =
                  (.R5, d' + 1) :: encRDataR (false :: w) := pushRun_R5_encRDataR_false (d' + 1) w
              have hv' : ValidState (mkSys .CL (encLDataL z_hi) (pushRun .R5 (d' + 1)
                (encRDataR (false :: w)))) := by
                refine Or.inr (Or.inl ⟨d' + 1, z_hi, w, hzhi_tr, hzhi_f, hw1, rfl, hR'_eq, ?_⟩)
                rw [valB_replicate_true_append] at hinv
                exact hinv
              refine ⟨hv', 5 * (d' + 2), ⟨by omega, fun _ _ => by omega, fun _ _ => by
                omega, ?_, ?_⟩, ?_⟩
              · rw [hL_eq]; intro _;
                simp only [topFrameBitLen, frameBitLen, specL, List.length_cons, List.length_nil];
                omega
              · intro hpop
                refine absurd hpop (not_popsTop_R_of_le ?_)
                dsimp only [mkSys]
                rw [stackBitLen_pushRun_R5]; omega
              · rw [evalCfg_CL, evalCfg_CL, hL_eq, hR'_eq]
                have hL_rep : eL ((.L1, d' + 1) :: encLDataL z_hi) =
                    ldataOn (List.replicate (d' + 2) true) (eL (encLDataL z_hi)) := by
                  rw [← hL_eq, eL_encLDataL, ldata, ldataOn_append, eL_encLDataL]; rfl
                have hR_rep : eR ((.R5, d' + 1) :: encRDataR (false :: w)) =
                    (ones5 ^ (d' + 2)) +> eR (encRDataR (false :: w)) := by
                  simp only [eR, encHalf, specR, show 1 * (d' + 1) + 1 = d' + 2 by omega]; rfl
                rw [hL_rep, hR_rep]
                have hrun := c_pop_L1_rep (d' + 2) (eL (encLDataL z_hi))
                  ([1] +> eR (encRDataR (false :: w)))
                rw [ones5_pow_cons_one] at hrun
                exact hrun
        · -- L = (.L0, 0) :: encLDataL zt
          dsimp only [stepMacro] at hstep
          rw [hL_eq] at hstep
          injection hstep with hs'
          subst hs'
          have hv' : ValidState (mkSys .B0 (pushRun .L1 0 (encLDataL zt))
            (encRDataR (false :: w))) := by
            refine Or.inl ⟨true :: zt, w, by rw [trimB_cons_true, hzt_tr], List.cons_ne_nil true zt,
              hw1, rfl, rfl, ?_⟩
            simp only [valB] at hinv ⊢; omega
          refine ⟨hv', 10, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
          · rw [hL_eq]
            intro hpop
            refine absurd hpop (not_popsTop_L_of_le ?_)
            dsimp only [mkSys]
            rw [stackBitLen_pushRun_L1]
            simp only [stackBitLen, frameBitLen, specL, List.length_cons, List.length_nil]; omega
          · exact fun hpop => absurd hpop (not_popsTop_R_of_le le_rfl)
          · rw [evalCfg_CL, evalCfg_B0, hL_eq]
            have hL' : eL (pushRun .L1 0 (encLDataL zt)) = ld1 +> eL (encLDataL zt) := by
              change eL (encLDataL (true :: zt)) = _; rw [eL_encLDataL, eL_encLDataL]; rfl
            rw [hL']
            exact c_hit_L0 (eL (encLDataL zt)) (eR (encRDataR (false :: w)))
      · -- CL Case 2: L = encLDataL z_hi, R = (.R5, d) :: encRDataR (false :: w),
        -- z_hi = [] or false :: zt
        rcases hz0 with rfl | ⟨zt, rfl⟩
        · dsimp only [encLDataL, stepMacro] at hstep
          injection hstep with hs'
          subst hs'
          have hv' : ValidState (mkSys .B0 [(.L1, 0)] ((.R5, d) :: encRDataR (false :: w))) := by
            refine Or.inr ⟨d, [], w, rfl, hw1, rfl, rfl, ?_⟩
            simp only [valB, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hinv ⊢
            have hp := pow2_pos (d + 1); omega
          refine ⟨hv', 10, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
          · rintro ⟨f, hf⟩; nomatch hf
          · exact fun hpop => absurd hpop (not_popsTop_R_of_le le_rfl)
          · rw [evalCfg_CL, evalCfg_B0]
            exact c_hit_default (eR ((.R5, d) :: encRDataR (false :: w)))
        · have hzt_ne : zt ≠ [] := fun h => by subst h; simp [trimB] at hzt
          have hzt_tr : trimB zt = zt := trimB_tail_eq false zt hzt
          have hne_enc : encLDataL zt ≠ [] := fun h =>
            hzt_ne (hzt_tr ▸ (encLDataL_eq_nil_iff zt).mp h)
          have hL_eq : encLDataL (false :: zt) = (.L0, 0) :: encLDataL zt := by
            dsimp only [encLDataL]
            cases h : encLDataL zt with
            | nil => exact absurd h hne_enc
            | cons _ _ => rfl
          dsimp only [stepMacro] at hstep
          rw [hL_eq] at hstep
          injection hstep with hs'
          subst hs'
          have hv' : ValidState (mkSys .B0 (pushRun .L1 0 (encLDataL zt))
            ((.R5, d) :: encRDataR (false :: w))) := by
            refine Or.inr ⟨d, zt, w, hzt_tr, hw1, rfl, rfl, ?_⟩
            have hp := pow2_pos (d + 1)
            simp only [valB] at hinv
            have hmul : 2 ^ (d + 1) * (1 + 2 * valB zt) = 2 ^ (d + 1)
              + 2 ^ (d + 1) * (2 * valB zt) := by ring
            omega
          refine ⟨hv', 10, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
          · rw [hL_eq]
            intro hpop
            refine absurd hpop (not_popsTop_L_of_le ?_)
            dsimp only [mkSys]
            rw [stackBitLen_pushRun_L1]
            simp only [stackBitLen, frameBitLen, specL, List.length_cons, List.length_nil]; omega
          · exact fun hpop => absurd hpop (not_popsTop_R_of_le le_rfl)
          · rw [evalCfg_CL, evalCfg_B0, hL_eq]
            have hL' : eL (pushRun .L1 0 (encLDataL zt)) = ld1 +> eL (encLDataL zt) := by
              change eL (encLDataL (true :: zt)) = _; rw [eL_encLDataL, eL_encLDataL]; rfl
            rw [hL']
            exact c_hit_L0 (eL (encLDataL zt)) (eR ((.R5, d) :: encRDataR (false :: w)))
      · -- CL Case 3: L = [(.L01, 0)] -> stepMacro = none
        simp [stepMacro] at hstep
  | FL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨z_hi, w, hzhi_tr, hzhi_f, hw1, rfl, rfl, hinv⟩
      dsimp only [stepMacro] at hstep
      injection hstep with hs'
      subst hs'
      have hR'_eq : pushRun .R5 0 (encRDataR (false :: w)) = (.R5, 0) :: encRDataR (false :: w) :=
        pushRun_R5_encRDataR_false 0 w
      have hv' : ValidState (mkSys .CL (encLDataL z_hi) (pushRun .R5 0
        (encRDataR (false :: w)))) := by
        refine Or.inr (Or.inl ⟨0, z_hi, w, hzhi_tr, hzhi_f, hw1, rfl, hR'_eq, ?_⟩)
        simpa using hinv
      refine ⟨hv', 2, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, ?_⟩
      · intro _; simp only [topFrameBitLen, frameBitLen, specL]; decide
      · intro hpop
        refine absurd hpop (not_popsTop_R_of_le ?_)
        dsimp only [mkSys]
        rw [stackBitLen_pushRun_R5]; omega
      · rw [evalCfg_FL, evalCfg_CL, hR'_eq]
        exact fl_L01_to_CL (eL (encLDataL z_hi)) (eR (encRDataR (false :: w)))

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, rL, rR, L, R⟩
  have hrL : rL = Fin.elim0 := fin0_eq rL
  have hrR : rR = Fin.elim0 := fin0_eq rR
  subst hrL; subst hrR
  cases m with
  | B0 =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨z, w, _, _, hw1, rfl, rfl, _⟩ | ⟨d, z_hi, w, _, _, rfl, rfl, _⟩
      · rcases encRDataR_cons_false_head w with ⟨dR, rr, hRhead⟩
        cases w with
        | nil => simp at hw1
        | cons w0 w_hi =>
            dsimp only [stepMacro] at hsm
            rw [hRhead] at hsm
            dsimp only at hsm
            rw [← hRhead, decRDataR_encRDataR] at hsm
            by_cases hrem : 0 < remB w_hi
            · simp only [hrem, ↓reduceIte] at hsm
              by_cases ha : 1 ≤ countLeadingL0 (encLDataL z)
              · simp only [ha, ↓reduceIte] at hsm
                by_cases hle : 2 ^ countLeadingL0 (encLDataL z) - 1 ≤ remB w_hi <;>
                  simp [hle] at hsm
              · simp [ha] at hsm
            · simp [hrem] at hsm
      · simp [stepMacro] at hsm
  | CL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨z, w, hzt, hzne, _, rfl, rfl, _⟩ |
        ⟨d, z_hi, w, hzt, hz0, _, rfl, rfl, _⟩ | ⟨w, rfl, rfl⟩
      · rcases encLDataL_head_case z hzt with ⟨rfl, _⟩ | ⟨d, _, _, _, _, hL⟩ | ⟨_, _, _, _, hL⟩
        · exact absurd rfl hzne
        · rw [hL] at hsm; cases d <;> simp [stepMacro] at hsm
        · rw [hL] at hsm; simp [stepMacro] at hsm
      · rcases hz0 with rfl | ⟨zt, rfl⟩
        · simp [encLDataL, stepMacro] at hsm
        · have hzt_ne : zt ≠ [] := fun h => by subst h; simp [trimB] at hzt
          have hzt_tr : trimB zt = zt := trimB_tail_eq false zt hzt
          have hne_enc : encLDataL zt ≠ [] := fun h =>
            hzt_ne (hzt_tr ▸ (encLDataL_eq_nil_iff zt).mp h)
          cases h : encLDataL zt with
          | nil => exact absurd h hne_enc
          | cons _ _ => simp [encLDataL, h, stepMacro] at hsm
      · -- CL with L = [(.L01, 0)]: 1 raw step (C0 -> 1LD) reaches D:1 (halted!)
        refine ⟨1, default {{3}}> ([1, 1, 1] +> eR (encRDataR w)), by decide, by decide, ?_, ?_⟩
        · rw [evalCfg_CL]
          exact chkL 1 2 3 [1] [0, 1] [] [1, 1, 1] (eR (encRDataR w))
            (cfg_headLeft_eq_headRight 2 0 [1] [1] default (eR (encRDataR w))) rfl (by decide)
        · simp [step, target_tm, ListBlank.append]
  | FL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨_, _, _, _, _, rfl, rfl, _⟩
      simp [stepMacro] at hsm

/-! ## Section 6: Orbit Checkpoints (`s₀` .. `s109`), Depth Family, and Unbounded Run-Drain
Family -/

private def altWord : ℕ → List Bool
  | 0 => [false, true]
  | n + 1 => false :: true :: altWord n

private theorem encRDataR_altWord_len : ∀ n : ℕ, 2 * n + 2 ≤ (encRDataR (altWord n)).length ∧
    ∃ r, encRDataR (altWord n) = (.R0, 0) :: r
  | 0 => ⟨by decide, [(.R1, 0)], rfl⟩
  | n + 1 => by
      rcases encRDataR_altWord_len n with ⟨ih, r, hr⟩
      have heq : encRDataR (altWord (n + 1)) = (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: r := by
        simp only [altWord, encRDataR, hr, pushRun]; rfl
      refine ⟨?_, (.R1, 0) :: (.R0, 0) :: r, heq⟩
      rw [heq]; rw [hr] at ih; simp at ih ⊢; omega

private def sDepth (D : ℕ) : Sys := mkSys .B0 [(.L1, 0)] (encRDataR (false :: altWord D))

private theorem valid_sDepth (D : ℕ) : ValidState (sDepth D) := by
  have hlen : 2 ≤ (altWord D).length := by cases D <;> simp [altWord]
  exact validState_B0_of_len_lt [true] (altWord D) rfl (by decide) hlen

private theorem depth_sDepth (D : ℕ) : D ≤ (sDepth D).L.length + (sDepth D).R.length := by
  rcases encRDataR_altWord_len D with ⟨h2, r, hr⟩
  have heq : encRDataR (false :: altWord D) = (.R0, 1) :: r := by
    simp only [encRDataR, hr, pushRun]; rfl
  change D ≤ 1 + (encRDataR (false :: altWord D)).length
  rw [heq]; rw [hr] at h2; simp at h2 ⊢; omega

private def sFam (d : ℕ) : Sys :=
  mkSys .B0 [(.L1, 0)] ((.R5, d) :: encRDataR (false :: List.replicate (d + 3) true))

private theorem valid_sFam (d : ℕ) : ValidState (sFam d) := by
  refine Or.inr ⟨d, [], List.replicate (d + 3) true, rfl, by simp, rfl, rfl, ?_⟩
  have htl : (List.replicate (d + 3) true).tail = List.replicate (d + 2) true := by
    simp [List.replicate_succ]
  rw [htl, remB_replicate_true, List.length_replicate]
  simp only [valB, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  have hp := pow2_pos (d + 1)
  have hpow : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by
    rw [show d + 3 = (d + 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; ring
  omega

private def s₀ : Sys := mkSys .B0 [(.L1, 0)] [(.R0, 0), (.R1, 0)]
private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s32 : Sys := mkSys .B0 [(.L1, 0)] [(.R5, 3), (.R0, 0), (.R1, 3), (.R0, 1), (.R1, 1),
    (.R0, 0), (.R1, 1), (.R0, 0), (.R1, 0), (.R0, 1)]
private def s64 : Sys := mkSys .B0 [(.L1, 10)] [(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 0),
    (.R1, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0)]
private def s65 : Sys := mkSys .CL [(.L1, 10)] [(.R0, 0), (.R1, 3), (.R0, 0), (.R1, 0), (.R0, 0),
    (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0)]
private def s67 : Sys := mkSys .B0 [(.L1, 0)] [(.R5, 10), (.R0, 0), (.R1, 3), (.R0, 0), (.R1, 0),
    (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0)]
private def s70 : Sys := mkSys .CL [(.L1, 11)] [(.R0, 0), (.R1, 3), (.R0, 0), (.R1, 0), (.R0, 0),
    (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 0), (.R1, 1), (.R0, 0)]
private def s90 : Sys := mkSys .B0 [(.L0, 0), (.L0, 0), (.L0, 0), (.L0, 0), (.L1, 2)] [(.R0, 2),
    (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0), (.R0, 5), (.R1, 0),
      (.R0, 0), (.R1, 3), (.R0, 9)]
private def s109 : Sys := mkSys .B0 [(.L1, 0)] [(.R5, 9), (.R0, 2), (.R1, 1), (.R0, 0), (.R1, 1),
    (.R0, 2), (.R1, 1), (.R0, 4), (.R1, 0), (.R0, 0), (.R1, 3), (.R0, 9)]

private theorem r32 : iterWordMacro stepMacro 32 s₀ = some s32 := rfl
private theorem r64 : iterWordMacro stepMacro 64 s₀ = some s64 := iterChunk (n := 32) r32 rfl
private theorem r65 : iterWordMacro stepMacro 65 s₀ = some s65 := iterChunk (n := 1) r64 rfl
private theorem r67 : iterWordMacro stepMacro 67 s₀ = some s67 := iterChunk (n := 2) r65 rfl
private theorem r70 : iterWordMacro stepMacro 70 s₀ = some s70 := iterChunk (n := 3) r67 rfl
private theorem r90 : iterWordMacro stepMacro 90 s₀ = some s90 := iterChunk (n := 20) r70 rfl
private theorem r109 : iterWordMacro stepMacro 109 s₀ = some s109 := iterChunk (n := 19) r90 rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.B0, .CL, .FL], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.L0, .L1, .L01], [.R0, .R1, .R5],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .L0 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .L1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .L01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩),
      (fun t => match t with
        | .R0 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .R1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .R5 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      match m with
      | .B0 => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .CL => Or.inr (Or.inl fun _ _ _ _ => rfl)
      | .FL => Or.inr (Or.inl fun _ _ _ _ => rfl)⟩),
    validState_merged_anchored,
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.L0, .L1, .L01] 5
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.R0, .R1, .R5] 5
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨sDepth, fun D => ⟨valid_sDepth D, depth_sDepth D⟩⟩,
    ⟨s₀, Or.inl ⟨[true], [true], rfl, by decide, by decide, rfl, rfl, by decide⟩,
    by decide,
    ⟨37, by decide,
      chkLR 37 0 1 [] [] [0, 0, 0, 0, 0, 1] [0, 1, 1, 1, 1] rfl rfl (by decide)⟩,
    ⟨64, 109, s64, s109, by decide, by decide, by decide, r64, r109,
      by decide, by decide, by decide, by decide⟩,
    ⟨65, 70, 55, 60, s65, iterVal 1 s65, s70, iterVal 1 s70,
      by decide, by decide, by decide, by decide, by decide, r65, rfl, r70, rfl,
      Or.inl ⟨fin0_eq _, ⟨(.L1, 10), rfl⟩, by decide⟩,
      Or.inl ⟨fin0_eq _, ⟨(.L1, 11), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨65, s65, iterVal 1 s65, by decide, by decide, r65, rfl,
      fin0_eq _, ⟨(.L1, 10), rfl⟩, by decide⟩),
    (fun _ => ⟨67, s67, iterVal 1 s67, by decide, by decide, r67, rfl,
      fin0_eq _, ⟨(.R5, 10), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .B0 => ⟨0, s₀, by decide, rfl, rfl⟩
      | .CL => ⟨2, iterVal 2 s₀, by decide, rfl, rfl⟩
      | .FL => ⟨3, iterVal 3 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .L1 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .L01 => ⟨3, iterVal 3 s₀, 0, by decide, rfl, by decide⟩
      | .L0 => ⟨6, iterVal 6 s₀, 0, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .R0 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .R1 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .R5 => ⟨4, iterVal 4 s₀, 0, by decide, rfl, by decide⟩),
    Or.inr ⟨.R5, sFam, by decide,
      ⟨67, s67, 10, by decide, r67, by decide, by decide⟩,
      fun d => ⟨valid_sFam d,
        ⟨d, encRDataR (false :: List.replicate (d + 3) true), le_rfl, rfl⟩,
        ⟨mkSys .B0 (List.replicate (d + 1) (.L0, 0) ++ [(.L1, 0)])
            (encRDataR (false :: List.replicate (d + 3) true)),
          rfl, ⟨(.R5, d), rfl⟩, by
            dsimp only [sFam, mkSys, topFrameBitLen, totalSystemBitLen, regsBitLenAux]
            rw [stackBitLen_append_L, stackBitLen_replicate_L0]
            simp only [stackBitLen, frameBitLen, specL, specR, List.length_cons, List.length_nil]
            omega⟩⟩⟩⟩⟩

-- END GOAL STATEMENT

end BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB
