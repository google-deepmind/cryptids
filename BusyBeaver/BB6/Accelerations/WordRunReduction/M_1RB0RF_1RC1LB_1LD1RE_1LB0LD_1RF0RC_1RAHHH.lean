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
# Busy Beaver Holdout `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

/-! ## Section 1: Binary Counter Primitives and Tape Encodings -/

private abbrev zB := ListBlank (Fin 2)

private def ones5 : List (Fin 2) := [1, 1, 1, 1, 1]
private def rd0 : List (Fin 2) := [0, 0, 0, 0, 0]
private def rd1 : List (Fin 2) := [1, 0, 0, 0, 0]

private def bit (b : Bool) : List (Fin 2) := if b then [1, 1] else [1, 0]
private def rblock (b : Bool) : List (Fin 2) := if b then rd1 else rd0

private def data : List Bool → zB
  | [] => [1, 1] +> default
  | b :: w => bit b +> data w

private def rdataOn : List Bool → zB → zB
  | [], r => r
  | b :: z, r => rblock b +> rdataOn z r

private def rdata (z : List Bool) : zB := rdataOn z default

private def Conf (w : List Bool) (R : zB) : Cfg (Fin 2) (Fin 6) :=
  ([0] +> data w) {{2}}> R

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

private def iterInc : ℕ → List Bool → List Bool
  | 0, u => u
  | n + 1, u => incB (iterInc n u)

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

private def splitLeadingTrue : List Bool → ℕ × List Bool
  | [] => (0, [])
  | true :: rest =>
      let p := splitLeadingTrue rest
      (p.1 + 1, p.2)
  | false :: rest => (0, false :: rest)

private def allFalse : List Bool → Bool
  | [] => true
  | false :: t => allFalse t
  | true :: _ => false

private theorem pow2_pos (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)

private theorem valB_add_remB : ∀ u : List Bool, valB u + remB u = 2 ^ u.length - 1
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

private theorem valB_lt (u : List Bool) : valB u < 2 ^ u.length := by
  have h := valB_add_remB u
  have hp := pow2_pos u.length
  omega

private theorem remB_le (u : List Bool) : remB u ≤ 2 ^ u.length - 1 := by
  have h := valB_add_remB u
  omega

private theorem remB_append (u v : List Bool) :
    remB (u ++ v) = 2 ^ u.length * remB v + remB u := by
  induction u with
  | nil => simp [remB]
  | cons b t ih =>
      cases b <;> simp only [List.cons_append, remB, List.length_cons, Nat.pow_succ, ih] <;> ring

private theorem valB_append (u v : List Bool) :
    valB (u ++ v) = 2 ^ u.length * valB v + valB u := by
  induction u with
  | nil => simp [valB]
  | cons b t ih =>
      cases b <;> simp only [List.cons_append, valB, List.length_cons, Nat.pow_succ, ih] <;> ring

private theorem remB_replicate_false : ∀ k : ℕ, remB (List.replicate k false) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      have ih := remB_replicate_false k
      have hp := pow2_pos k
      simp only [List.replicate_succ, remB, ih, Nat.pow_succ]
      omega

private theorem remB_replicate_true : ∀ k : ℕ, remB (List.replicate k true) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, remB, remB_replicate_true k]

private theorem valB_replicate_false : ∀ k : ℕ, valB (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, valB, valB_replicate_false k]

private theorem valB_replicate_true : ∀ k : ℕ, valB (List.replicate k true) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      have ih := valB_replicate_true k
      have hp := pow2_pos k
      simp only [List.replicate_succ, valB, ih, Nat.pow_succ]
      omega

private theorem length_incB : ∀ u : List Bool, (incB u).length = u.length
  | [] => rfl
  | false :: _ => rfl
  | true :: t => by simp [incB, length_incB t]

private theorem remB_incB : ∀ u : List Bool, 0 < remB u → remB (incB u) = remB u - 1
  | [], h => by simp [remB] at h
  | false :: t, _ => by simp [incB, remB]
  | true :: t, h => by
      simp only [remB] at h
      have ht : 0 < remB t := by omega
      simp only [incB, remB, remB_incB t ht]
      omega

private theorem length_iterInc : ∀ (n : ℕ) (u : List Bool), (iterInc n u).length = u.length
  | 0, _ => rfl
  | n + 1, u => by rw [iterInc, length_incB, length_iterInc n u]

private theorem remB_iterInc : ∀ (n : ℕ) (u : List Bool), n ≤ remB u → remB (iterInc n u)
    = remB u - n
  | 0, u, _ => by simp [iterInc]
  | n + 1, u, h => by
      have ih := remB_iterInc n u (by omega)
      rw [iterInc, remB_incB (iterInc n u) (by omega), ih]
      omega

private theorem iterInc_add (m n : ℕ) (u : List Bool) :
    iterInc (m + n) u = iterInc n (iterInc m u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, iterInc, iterInc, ih]

private theorem eq_of_remB_eq_of_length_eq : ∀ u v : List Bool,
    u.length = v.length → remB u = remB v → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: u, b :: v, hlen, hrem => by
      cases a <;> cases b <;> simp only [remB] at hrem
      · congr 1; exact eq_of_remB_eq_of_length_eq u v (by simpa using hlen) (by omega)
      · omega
      · omega
      · congr 1; exact eq_of_remB_eq_of_length_eq u v (by simpa using hlen) (by omega)

private theorem eq_replicate_true_of_remB_zero : ∀ u : List Bool,
    remB u = 0 → u = List.replicate u.length true
  | [], _ => rfl
  | false :: _, h => by simp [remB] at h
  | true :: t, h => by
      simp only [remB] at h
      have ht := eq_replicate_true_of_remB_zero t (by omega)
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons true) ht

private theorem iterInc_remB_eq (u : List Bool) :
    iterInc (remB u) u = List.replicate u.length true := by
  have h1 := eq_replicate_true_of_remB_zero (iterInc (remB u) u) (by
    rw [remB_iterInc _ _ le_rfl]; omega)
  rw [length_iterInc] at h1
  exact h1

private theorem iterInc_mul_pow2_replicate_false (a N : ℕ) (u0 : List Bool) (hN : N ≤ remB u0) :
    iterInc (2 ^ a * N) (List.replicate a false ++ u0) =
    List.replicate a false ++ iterInc N u0 := by
  have hp := pow2_pos a
  have h_rem_rep : remB (List.replicate a false ++ u0) = 2 ^ a * remB u0 + (2 ^ a - 1) := by
    rw [remB_append, List.length_replicate, remB_replicate_false]
  have h_le : 2 ^ a * N ≤ remB (List.replicate a false ++ u0) := by
    have : 2 ^ a * N ≤ 2 ^ a * remB u0 := Nat.mul_le_mul_left _ hN
    omega
  apply eq_of_remB_eq_of_length_eq
  · rw [length_iterInc, List.length_append, List.length_append, length_iterInc]
  · rw [remB_iterInc _ _ h_le, h_rem_rep, remB_append, List.length_replicate, remB_replicate_false,
      remB_iterInc _ _ hN]
    have h_dist : 2 ^ a * (remB u0 - N) = 2 ^ a * remB u0 - 2 ^ a * N :=
      Nat.mul_sub_left_distrib _ _ _
    have h_le_mul : 2 ^ a * N ≤ 2 ^ a * remB u0 := Nat.mul_le_mul_left _ hN
    omega

private theorem iterInc_odd_cons_false (M : ℕ) (u1 : List Bool) (hM : M ≤ remB u1) :
    iterInc (2 * M + 1) (false :: u1) = true :: iterInc M u1 := by
  have h_le : 2 * M + 1 ≤ remB (false :: u1) := by simp only [remB]; omega
  apply eq_of_remB_eq_of_length_eq
  · rw [length_iterInc, List.length_cons, List.length_cons, length_iterInc]
  · rw [remB_iterInc _ _ h_le, remB, remB, remB_iterInc _ _ hM]
    omega

private theorem allFalse_iff : ∀ w : List Bool, allFalse w = true ↔ w
    = List.replicate w.length false
  | [] => by simp [allFalse]
  | false :: t => by
      simp only [allFalse, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact allFalse_iff t
  | true :: _ => by simp [allFalse, List.replicate_succ]

private theorem trimB_idem : ∀ z : List Bool, trimB (trimB z) = trimB z
  | [] => rfl
  | false :: rest => by
      have ih := trimB_idem rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => rfl
      | cons b t =>
          rw [h] at ih
          change trimB (false :: b :: t) = false :: b :: t
          unfold trimB
          rw [ih]
  | true :: rest => by
      have ih := trimB_idem rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => rfl
      | cons b t =>
          rw [h] at ih
          change true :: trimB (b :: t) = true :: b :: t
          rw [ih]

private theorem trimB_length_le : ∀ z : List Bool, (trimB z).length ≤ z.length
  | [] => le_rfl
  | false :: rest => by
      have ih := trimB_length_le rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => simp
      | cons b t => rw [h] at ih; simp only [List.length_cons] at ih ⊢; omega
  | true :: rest => by
      have ih := trimB_length_le rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => rw [h] at ih; simp
      | cons b t => rw [h] at ih; simp only [List.length_cons] at ih ⊢; omega

private theorem valB_trimB : ∀ z : List Bool, valB (trimB z) = valB z
  | [] => rfl
  | false :: rest => by
      have ih := valB_trimB rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => rw [h] at ih; simp [valB] at ih ⊢; omega
      | cons b t => rw [h] at ih; simp [valB, ih]
  | true :: rest => by
      have ih := valB_trimB rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil => rw [h] at ih; simp [valB] at ih ⊢; omega
      | cons b t => rw [h] at ih; simp [valB, ih]

private theorem trimB_cons_true (z : List Bool) : trimB (true :: z) = true :: trimB z := rfl

private theorem trimB_cons_false_ne_nil {z : List Bool} (h : trimB z ≠ []) :
    trimB (false :: z) = false :: trimB z := by
  dsimp only [trimB]
  cases hz : trimB z with
  | nil => exact absurd hz h
  | cons _ _ => rfl

private theorem trimB_replicate_false : ∀ k : ℕ, trimB (List.replicate k false) = []
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, trimB, trimB_replicate_false k]

private theorem trimB_replicate_false_cons_true (k : ℕ) (z : List Bool) :
    trimB (List.replicate k false ++ true :: z) = List.replicate k false ++ true :: trimB z := by
  induction k with
  | zero => exact trimB_cons_true z
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      rw [trimB_cons_false_ne_nil (by rw [ih]; cases k <;> simp), ih]

private theorem trimB_replicate_true (k : ℕ) (z : List Bool) :
    trimB (List.replicate k true ++ z) = List.replicate k true ++ trimB z := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, trimB_cons_true, ih]

private theorem trimB_eq_nil_iff : ∀ z : List Bool, trimB z = [] ↔ z = List.replicate z.length false
  | [] => by simp [trimB]
  | false :: rest => by
      have ih := trimB_eq_nil_iff rest
      simp only [trimB, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      cases h : trimB rest with
      | nil => exact ⟨fun _ => ih.mp h, fun _ => rfl⟩
      | cons _ _ =>
          constructor
          · intro h0; nomatch h0
          · intro hr; rw [ih.mpr hr] at h; nomatch h
  | true :: rest => by
      rw [trimB_cons_true]
      simp [List.replicate_succ]

private theorem trimB_ne_nil_exists_true : ∀ z : List Bool,
    trimB z ≠ [] → ∃ k s, trimB z = List.replicate k false ++ true :: s ∧ trimB s = s
  | [], h => absurd rfl h
  | true :: rest, _ => ⟨0, trimB rest, trimB_cons_true rest, trimB_idem rest⟩
  | false :: rest, h => by
      have hne : trimB rest ≠ [] := by
        intro hr; apply h; simp [trimB, hr]
      rcases trimB_ne_nil_exists_true rest hne with ⟨k, s, hks, hs⟩
      refine ⟨k + 1, s, ?_, hs⟩
      rw [trimB_cons_false_ne_nil hne, hks]
      rfl

private theorem trimB_eq_nil_of_valB_zero {z : List Bool} (hv : valB z = 0) : trimB z = [] := by
  induction z with
  | nil => rfl
  | cons b t ih =>
      cases b
      · simp only [valB] at hv
        simp [trimB, ih (by omega)]
      · simp [valB] at hv

private theorem trimB_length_lt_of_valB_lt : ∀ (n : ℕ) (z : List Bool),
    valB z < 2 ^ n → (trimB z).length ≤ n
  | 0, z, hv => by
      have hv0 : valB z = 0 := by omega
      rw [trimB_eq_nil_of_valB_zero hv0]; exact le_rfl
  | n + 1, [], _ => Nat.zero_le _
  | n + 1, false :: t, hv => by
      simp only [valB, Nat.pow_succ] at hv
      have ih := trimB_length_lt_of_valB_lt n t (by omega)
      dsimp only [trimB]
      cases ht : trimB t with
      | nil => exact Nat.zero_le _
      | cons _ _ => rw [ht] at ih; simp only [List.length_cons] at ih ⊢; omega
  | n + 1, true :: t, hv => by
      simp only [valB, Nat.pow_succ] at hv
      have ih := trimB_length_lt_of_valB_lt n t (by omega)
      rw [trimB_cons_true, List.length_cons]
      omega

private theorem splitLeadingFalse_spec (k : ℕ) (s : List Bool) :
    splitLeadingFalse (List.replicate k false ++ true :: s) = (k, s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, splitLeadingFalse, ih]

private theorem splitLeadingTrue_spec : ∀ z : List Bool,
    let p := splitLeadingTrue z
    z = List.replicate p.1 true ++ p.2 ∧ (p.2 = [] ∨ ∃ t, p.2 = false :: t)
  | [] => ⟨rfl, Or.inl rfl⟩
  | false :: t => ⟨rfl, Or.inr ⟨t, rfl⟩⟩
  | true :: rest => by
      have ih := splitLeadingTrue_spec rest
      dsimp only [splitLeadingTrue]
      refine ⟨?_, ih.2⟩
      simp only [List.replicate_succ, List.cons_append]
      exact congrArg (List.cons true) ih.1

private theorem rdataOn_append (z1 z2 : List Bool) (r : zB) :
    rdataOn (z1 ++ z2) r = rdataOn z1 (rdataOn z2 r) := by
  induction z1 with
  | nil => rfl
  | cons b t ih => simp only [List.cons_append, rdataOn, ih]

private theorem rdata_replicate_false : ∀ k : ℕ, rdata (List.replicate k false) = default
  | 0 => rfl
  | k + 1 => by
      simp only [rdata, List.replicate_succ, rdataOn, rblock, rd0]
      change [0, 0, 0, 0, 0] +> rdata (List.replicate k false) = default
      rw [rdata_replicate_false k]
      simp [ListBlank.append]

private theorem rdata_trimB : ∀ z : List Bool, rdata (trimB z) = rdata z
  | [] => rfl
  | false :: rest => by
      have ih := rdata_trimB rest
      dsimp only [trimB]
      cases h : trimB rest with
      | nil =>
          rw [h] at ih
          change default = [0, 0, 0, 0, 0] +> rdata rest
          rw [← ih]
          simp [rdata, rdataOn, ListBlank.append]
      | cons b t =>
          rw [h] at ih
          change [0, 0, 0, 0, 0] +> rdata (b :: t) = [0, 0, 0, 0, 0] +> rdata rest
          rw [ih]
  | true :: rest => by
      have ih := rdata_trimB rest
      rw [trimB_cons_true]
      change [1, 0, 0, 0, 0] +> rdata (trimB rest) = [1, 0, 0, 0, 0] +> rdata rest
      rw [ih]

private theorem zero4_default : ([0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = default := by
  simp [ListBlank.append]

private theorem zero3_default : ([0, 0, 0] : List (Fin 2)) +> (default : zB) = default := by
  simp [ListBlank.append]

private theorem zero5_default : ([0, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = default := by
  simp [ListBlank.append]

/-! ## Section 2: 5-Mode Word-Run Stack System (`TokL`: 5, `TokR`: 4, Kraft < 1) -/

private inductive WordMode where
  | A0
  | C
  | DL
  | BL
  | C1
  deriving DecidableEq

private inductive TokL where
  | L0
  | L1
  | L5
  | Lz0
  | Lz1
  deriving DecidableEq

private inductive TokR where
  | R0
  | R1
  | R2
  | Rz4
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L0 => [1, 0]
    | .L1 => [1, 1]
    | .L5 => [1, 1, 1, 1, 1]
    | .Lz0 => [0, 1, 0]
    | .Lz1 => [0, 1, 1]
  stride
    | .L0 => 1
    | .L1 => 1
    | .L5 => 1
    | .Lz0 => 0
    | .Lz1 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0, 0, 0, 0, 0]
    | .R1 => [1, 0, 0, 0, 0]
    | .R2 => [1, 1]
    | .Rz4 => [0, 0, 0, 0]
  stride
    | .R0 => 0
    | .R1 => 1
    | .R2 => 1
    | .Rz4 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .A0 => 0
  | .C => 2
  | .DL => 3
  | .BL => 1
  | .C1 => 2

private def vL : WordMode → HalfTapeView (Fin 2)
  | .A0 => .id [1, 1, 1]
  | _ => .id []

private def vR : WordMode → HalfTapeView (Fin 2)
  | .BL => .id [1]
  | .C1 => .id [1]
  | _ => .id []

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .DL => (applyView (vL .DL) (encHalf specL s.regsL s.L)) <{{qMode .DL}}
      (applyView (vR .DL) (encHalf specR s.regsR s.R))
  | .BL => (applyView (vL .BL) (encHalf specL s.regsL s.L)) <{{qMode .BL}}
      (applyView (vR .BL) (encHalf specR s.regsR s.R))
  | m => (applyView (vL m) (encHalf specL s.regsL s.L)) {{qMode m}}>
      (applyView (vR m) (encHalf specR s.regsR s.R))

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : zB := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : zB := encHalf specR Fin.elim0 R

private theorem evalCfg_A0 (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.A0, rL, rR, L, R⟩ = ([1, 1, 1] +> eL L) {{0}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_C (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.C, rL, rR, L, R⟩ = (eL L) {{2}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_DL (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.DL, rL, rR, L, R⟩ = (eL L) <{{3}} (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_BL (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.BL, rL, rR, L, R⟩ = (eL L) <{{1}} ([1] +> eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_C1 (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.C1, rL, rR, L, R⟩ = (eL L) {{2}}> ([1] +> eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private def encDataL : List Bool → List (TokL × ℕ)
  | [] => [(.L1, 0)]
  | false :: wt => pushRun .L0 0 (encDataL wt)
  | true :: wt => pushRun .L1 0 (encDataL wt)

private def encZDataL : List Bool → List (TokL × ℕ)
  | [] => [(.Lz1, 0)]
  | false :: wt => (.Lz0, 0) :: encDataL wt
  | true :: wt => (.Lz1, 0) :: encDataL wt

private def decDataL : List (TokL × ℕ) → List Bool
  | [] => []
  | [(.L1, 0)] => []
  | [(.L1, d + 1)] => List.replicate (d + 1) true
  | (.L0, d) :: rest => List.replicate (d + 1) false ++ decDataL rest
  | (.L1, d) :: f :: rest => List.replicate (d + 1) true ++ decDataL (f :: rest)
  | _ :: rest => decDataL rest

private def decZDataL : List (TokL × ℕ) → List Bool
  | [(.Lz1, 0)] => []
  | (.Lz0, 0) :: rest => false :: decDataL rest
  | (.Lz1, 0) :: rest => true :: decDataL rest
  | _ => []

private def encRDataR : List Bool → List (TokR × ℕ)
  | [] => []
  | false :: rest =>
      match encRDataR rest with
      | [] => []
      | r => (.R0, 0) :: r
  | true :: rest => pushRun .R1 0 (encRDataR rest)

private def decRDataR : List (TokR × ℕ) → List Bool
  | [] => []
  | (.R0, _) :: rest => false :: decRDataR rest
  | (.R1, d) :: rest => List.replicate (d + 1) true ++ decRDataR rest
  | _ :: rest => decRDataR rest

private theorem encDataL_ne_nil : ∀ w : List Bool, encDataL w ≠ []
  | [] => by simp [encDataL]
  | false :: wt => by
      dsimp only [encDataL, pushRun]
      cases encDataL wt with
      | nil => simp
      | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp
  | true :: wt => by
      dsimp only [encDataL, pushRun]
      cases encDataL wt with
      | nil => simp
      | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp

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

private theorem encDataL_only_L01 : ∀ (w : List Bool) (f : TokL × ℕ),
    f ∈ encDataL w → f.1 = .L0 ∨ f.1 = .L1 := by
  intro w
  induction w with
  | nil => intro f hf; simp [encDataL] at hf; subst hf; exact Or.inr rfl
  | cons b wt ih =>
      intro f hf
      cases b
      · dsimp only [encDataL] at hf
        rcases mem_pushRun hf with h1 | ⟨g, hg, hfg⟩
        · exact Or.inl h1
        · rw [hfg]; exact ih g hg
      · dsimp only [encDataL] at hf
        rcases mem_pushRun hf with h1 | ⟨g, hg, hfg⟩
        · exact Or.inr h1
        · rw [hfg]; exact ih g hg

private theorem eL_encDataL : ∀ w : List Bool, eL (encDataL w) = data w
  | [] => rfl
  | false :: wt => by
      dsimp only [eL, encDataL]
      rw [encHalf_pushRun specL rfl rfl Fin.elim0 0 (encDataL wt)]
      exact congrArg ([1, 0] +> ·) (eL_encDataL wt)
  | true :: wt => by
      dsimp only [eL, encDataL]
      rw [encHalf_pushRun specL rfl rfl Fin.elim0 0 (encDataL wt)]
      exact congrArg ([1, 1] +> ·) (eL_encDataL wt)

private theorem eL_encZDataL : ∀ w : List Bool, eL (encZDataL w) = [0] +> data w
  | [] => rfl
  | false :: wt => by
      change [0, 1, 0] +> eL (encDataL wt) = [0] +> ([1, 0] +> data wt)
      rw [eL_encDataL wt]; rfl
  | true :: wt => by
      change [0, 1, 1] +> eL (encDataL wt) = [0] +> ([1, 1] +> data wt)
      rw [eL_encDataL wt]; rfl

private theorem eR_encRDataR : ∀ z : List Bool, eR (encRDataR z) = rdata z
  | [] => rfl
  | false :: rest => by
      have ih := eR_encRDataR rest
      dsimp only [encRDataR]
      cases h : encRDataR rest with
      | nil =>
          rw [h] at ih
          change default = [0, 0, 0, 0, 0] +> rdata rest
          rw [← ih]; exact zero5_default.symm
      | cons f r =>
          rw [h] at ih
          change [0, 0, 0, 0, 0] +> eR (f :: r) = [0, 0, 0, 0, 0] +> rdata rest
          rw [ih]
  | true :: rest => by
      dsimp only [eR, encRDataR]
      rw [encHalf_pushRun specR rfl rfl Fin.elim0 0 (encRDataR rest)]
      exact congrArg ([1, 0, 0, 0, 0] +> ·) (eR_encRDataR rest)

private theorem decDataL_pushRun_L0 (L : List (TokL × ℕ)) (hL : L ≠ [])
    (h01 : ∀ f ∈ L, f.1 = .L0 ∨ f.1 = .L1) :
    decDataL (pushRun .L0 0 L) = false :: decDataL L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rcases h01 (t, d) List.mem_cons_self with rfl | rfl
      · dsimp only [pushRun]; simp [decDataL, List.replicate_succ]
      · dsimp only [pushRun]; rfl

private theorem decDataL_pushRun_L1 (L : List (TokL × ℕ)) (hL : L ≠ [])
    (h01 : ∀ f ∈ L, f.1 = .L0 ∨ f.1 = .L1) :
    decDataL (pushRun .L1 0 L) = true :: decDataL L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rcases h01 (t, d) List.mem_cons_self with rfl | rfl
      · dsimp only [pushRun]; rfl
      · dsimp only [pushRun]
        cases rest with
        | nil =>
            cases d <;> simp [decDataL, List.replicate_succ]
        | cons f₂ r₂ =>
            simp [decDataL, List.replicate_succ]

private theorem decDataL_encDataL : ∀ w : List Bool, decDataL (encDataL w) = w
  | [] => rfl
  | false :: wt => by
      dsimp only [encDataL]
      rw [decDataL_pushRun_L0 _ (encDataL_ne_nil wt) (encDataL_only_L01 wt), decDataL_encDataL wt]
  | true :: wt => by
      dsimp only [encDataL]
      rw [decDataL_pushRun_L1 _ (encDataL_ne_nil wt) (encDataL_only_L01 wt), decDataL_encDataL wt]

private theorem decZDataL_encZDataL : ∀ w : List Bool, decZDataL (encZDataL w) = w
  | [] => rfl
  | false :: wt => by simp [encZDataL, decZDataL, decDataL_encDataL]
  | true :: wt => by
      dsimp only [encZDataL]
      cases h : encDataL wt with
      | nil => exact absurd h (encDataL_ne_nil wt)
      | cons f r =>
          dsimp only [decZDataL]
          change true :: decDataL (f :: r) = true :: wt
          rw [← h, decDataL_encDataL]

private theorem encRDataR_only_R01 : ∀ (z : List Bool) (f : TokR × ℕ),
    f ∈ encRDataR z → f.1 = .R0 ∨ f.1 = .R1 := by
  intro z
  induction z with
  | nil => intro f hf; nomatch hf
  | cons b rest ih =>
      intro f hf
      cases b
      · dsimp only [encRDataR] at hf
        cases h : encRDataR rest with
        | nil => rw [h] at hf; nomatch hf
        | cons g r =>
            rw [h] at hf
            simp only [List.mem_cons] at hf
            rcases hf with rfl | hf
            · exact Or.inl rfl
            · exact ih f (by rw [h]; exact List.mem_cons.mpr hf)
      · dsimp only [encRDataR] at hf
        rcases mem_pushRun hf with h1 | ⟨g, hg, hfg⟩
        · exact Or.inr h1
        · rw [hfg]; exact ih g hg

private theorem decRDataR_pushRun_R1 (R : List (TokR × ℕ))
    (h01 : ∀ f ∈ R, f.1 = .R0 ∨ f.1 = .R1) :
    decRDataR (pushRun .R1 0 R) = true :: decRDataR R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rcases h01 (t, d) List.mem_cons_self with rfl | rfl
      · dsimp only [pushRun]; rfl
      · dsimp only [pushRun]; simp [decRDataR, List.replicate_succ]

private theorem encRDataR_eq_nil_iff : ∀ z : List Bool, encRDataR z = [] ↔ trimB z = []
  | [] => by simp [encRDataR, trimB]
  | false :: rest => by
      have ih := encRDataR_eq_nil_iff rest
      dsimp only [encRDataR, trimB]
      cases h1 : encRDataR rest <;> cases h2 : trimB rest
      · simp
      · rw [ih.mp h1] at h2; nomatch h2
      · rw [ih.mpr h2] at h1; nomatch h1
      · simp
  | true :: rest => by
      rw [trimB_cons_true]
      dsimp only [encRDataR, pushRun]
      cases encRDataR rest with
      | nil => simp
      | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp

private theorem decRDataR_encRDataR : ∀ z : List Bool, decRDataR (encRDataR z) = trimB z
  | [] => rfl
  | false :: rest => by
      have ih := decRDataR_encRDataR rest
      dsimp only [encRDataR, trimB]
      cases h1 : encRDataR rest with
      | nil =>
          have h2 := (encRDataR_eq_nil_iff rest).mp h1
          rw [h2]; rfl
      | cons f r =>
          rw [h1] at ih
          have hne : trimB rest ≠ [] := fun h2 => by
            have := (encRDataR_eq_nil_iff rest).mpr h2
            rw [h1] at this; nomatch this
          cases h2 : trimB rest with
          | nil => exact absurd h2 hne
          | cons b t =>
              rw [h2] at ih
              simp [decRDataR, ih]
  | true :: rest => by
      dsimp only [encRDataR]
      rw [decRDataR_pushRun_R1 _ (encRDataR_only_R01 rest), decRDataR_encRDataR rest,
        trimB_cons_true]

private theorem encRDataR_trimB : ∀ z : List Bool, encRDataR (trimB z) = encRDataR z
  | [] => rfl
  | false :: rest => by
      have ih := encRDataR_trimB rest
      dsimp only [trimB, encRDataR]
      cases h2 : trimB rest with
      | nil =>
          have h1 := (encRDataR_eq_nil_iff rest).mpr h2
          rw [h1]; rfl
      | cons b t =>
          rw [h2] at ih
          dsimp only [encRDataR]
          rw [ih]
  | true :: rest => by
      rw [trimB_cons_true]
      dsimp only [encRDataR]
      rw [encRDataR_trimB rest]

private theorem encRDataR_replicate_false_cons_true (k : ℕ) (z : List Bool) :
    encRDataR (List.replicate k false ++ true :: z) =
    List.replicate k (.R0, 0) ++ pushRun .R1 0 (encRDataR z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, encRDataR, ih]
      cases k with
      | zero =>
          dsimp only [List.replicate, List.nil_append, pushRun]
          cases encRDataR z with
          | nil => rfl
          | cons f r => rcases f with ⟨t, d⟩; cases t <;> rfl
      | succ k' => rfl

private theorem encRDataR_replicate_true (d : ℕ) (z : List Bool)
    (hz : z = [] ∨ ∃ t, z = false :: t) :
    encRDataR (List.replicate (d + 1) true ++ z) = (.R1, d) :: encRDataR z := by
  induction d with
  | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        encRDataR, pushRun]
      rcases hz with rfl | ⟨t, rfl⟩
      · rfl
      · dsimp only [encRDataR]
        cases encRDataR t <;> rfl
  | succ d ih =>
      change pushRun .R1 0 (encRDataR (List.replicate (d + 1) true ++ z)) = (.R1, d + 1)
        :: encRDataR z
      rw [ih]; rfl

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
        exact ⟨fun hs => by omega, fun _ => Ne.symm hne, hm⟩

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
        exact ⟨fun hs => by omega, fun _ => Ne.symm hne, hm⟩

private theorem mrgL_encDataL : ∀ w : List Bool, MergedRunFrames specL (encDataL w)
  | [] => fun hs => nomatch hs
  | false :: wt => mrgL_pushRun .L0 (by decide) 0 (encDataL wt) (mrgL_encDataL wt)
  | true :: wt => mrgL_pushRun .L1 (by decide) 0 (encDataL wt) (mrgL_encDataL wt)

private theorem mrgL_encZDataL : ∀ w : List Bool, MergedRunFrames specL (encZDataL w)
  | [] => fun _ => rfl
  | false :: wt => mergedRunFrames_cons_fixed rfl (mrgL_encDataL wt)
  | true :: wt => mergedRunFrames_cons_fixed rfl (mrgL_encDataL wt)

private theorem mrgR_encRDataR : ∀ z : List Bool, MergedRunFrames specR (encRDataR z)
  | [] => trivial
  | false :: rest => by
      have ih := mrgR_encRDataR rest
      dsimp only [encRDataR]
      cases h : encRDataR rest with
      | nil => trivial
      | cons f r => rw [h] at ih; exact mergedRunFrames_cons_fixed rfl ih
  | true :: rest => mrgR_pushRun .R1 (by decide) 0 (encRDataR rest) (mrgR_encRDataR rest)

private theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L :=
  anchoredFrames_of_all_nonzero specL (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) L

private theorem anchoredR_pushRun_nz (t : TokR) (ht : ∃ x ∈ specR.word t, x ≠ 0) (n : ℕ) :
    ∀ R : List (TokR × ℕ), AnchoredFrames specR R → AnchoredFrames specR (pushRun t n R)
  | [], _ => Or.inl ht
  | (t', d') :: rest, ha => by
      dsimp only [pushRun]
      split
      · rename_i heq; subst heq
        cases rest with
        | nil => exact ha
        | cons _ _ => exact ha
      · exact ha

private theorem anchoredR_cons_ne_nil (f : TokR × ℕ) {R : List (TokR × ℕ)}
    (hne : R ≠ []) (ha : AnchoredFrames specR R) : AnchoredFrames specR (f :: R) := by
  cases R with
  | nil => exact absurd rfl hne
  | cons _ _ => exact ha

private theorem anchoredR_encRDataR : ∀ z : List Bool, AnchoredFrames specR (encRDataR z)
  | [] => trivial
  | false :: rest => by
      have ih := anchoredR_encRDataR rest
      dsimp only [encRDataR]
      cases h : encRDataR rest with
      | nil => trivial
      | cons f r => rw [h] at ih; exact ih
  | true :: rest =>
      anchoredR_pushRun_nz .R1 ⟨1, by decide, by decide⟩ 0 (encRDataR rest)
        (anchoredR_encRDataR rest)

private theorem mrgL_L5_encZDataL (d : ℕ) (w : List Bool) :
    MergedRunFrames specL ((.L5, d) :: encZDataL w) := by
  cases w with
  | nil => exact ⟨(fun hs => nomatch hs), fun _ => by decide, mrgL_encZDataL []⟩
  | cons b wt =>
      cases b
      · exact ⟨(fun hs => nomatch hs), fun _ => by decide, mrgL_encZDataL (false :: wt)⟩
      · exact ⟨(fun hs => nomatch hs), fun _ => by decide, mrgL_encZDataL (true :: wt)⟩

private theorem mrgR_R2_encRDataR (a : ℕ) (z : List Bool) :
    MergedRunFrames specR ((.R2, a) :: encRDataR z) := by
  have hm := mrgR_encRDataR z
  cases hr : encRDataR z with
  | nil => exact fun hs => nomatch hs
  | cons f r =>
      have hf := encRDataR_only_R01 z f (by rw [hr]; exact List.mem_cons_self)
      rw [hr] at hm
      exact ⟨(fun hs => nomatch hs), fun _ => by rcases hf with h | h <;> rw [h] <;> decide, hm⟩

/-! ### ValidState Definition (Existential on `encDataL`/`encZDataL`/`encRDataR`) -/

private def ValidC1Tail (w_len rem_w : ℕ) (z : List Bool) : Prop :=
  1 ≤ w_len ∧
  match z with
  | [] => True
  | true :: zt => zt.length ≤ w_len ∧ 2 ^ zt.length ≤ 2 * rem_w + 1
  | false :: _ =>
      let p := splitLeadingFalse z
      let d := p.1
      let z3 := p.2
      (d + z3.length ≤ w_len ∧ 2 ^ (d + 1) - 2 ≤ rem_w ∧
        2 ^ z3.length ≤ 2 * (rem_w - (2 ^ (d + 1) - 2))) ∨
      (z3 = [] ∧ d = w_len ∧ rem_w = 2 ^ w_len - 1)

private def ValidMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .A0 =>
      ∃ w : List Bool, L = encZDataL w ∧
        ((R = [] ∧ 2 ≤ w.length) ∨
         R = [(.R1, 0)] ∨
         R = [(.R2, 0)] ∨
         (∃ z : List Bool, trimB z = z ∧ z ≠ [] ∧ R = (.R2, 0) :: (.Rz4, 0) :: encRDataR z))
  | .C =>
      (∃ (d : ℕ) (w z_hi : List Bool),
        L = (.L5, d) :: encZDataL w ∧ trimB z_hi = z_hi ∧
        (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧ R = encRDataR z_hi ∧
        1 ≤ w.length ∧
        (2 ^ (d + 1) - 1) + 2 ^ (d + 1) * valB z_hi + remB w + 1 < 2 ^ (w.length + 1)) ∨
      (∃ (w z : List Bool),
        L = encZDataL w ∧ trimB z = z ∧ z ≠ [] ∧ R = (.Rz4, 0) :: encRDataR z ∧
        z.length + 1 ≤ w.length ∧ 2 ^ z.length ≤ remB w) ∨
      (∃ (a : ℕ) (u z : List Bool),
        L = encZDataL u ∧ trimB z = z ∧ z ≠ [] ∧ R = (.R2, a) :: encRDataR z ∧
        valB z + 2 ^ (a + 1) * (remB u + 1) < 2 ^ (a + 1 + u.length + 1)) ∨
      (∃ (w z : List Bool),
        L = encZDataL w ∧ trimB z = z ∧ R = encRDataR z ∧
        1 ≤ w.length ∧ valB z + remB w + 1 < 2 ^ (w.length + 1))
  | .DL =>
      ∃ (w z : List Bool),
        L = encZDataL w ∧ trimB z = z ∧ z ≠ [] ∧ R = encRDataR z ∧
        1 ≤ w.length ∧ valB z + remB w < 2 ^ (w.length + 1)
  | .BL =>
      (∃ (a : ℕ) (wt z : List Bool),
        L = encDataL wt ∧ trimB z = z ∧ z ≠ [] ∧ R = (.R2, a) :: encRDataR z ∧
        valB z + 2 ^ (a + 1) * remB wt < 2 ^ (a + 1 + wt.length + 1)) ∨
      (∃ (wt z : List Bool),
        L = encDataL wt ∧ trimB z = z ∧ z ≠ [] ∧ R = encRDataR z ∧
        1 ≤ wt.length ∧ valB z + remB wt < 2 ^ (wt.length + 1))
  | .C1 =>
      (∃ (a : ℕ) (u z : List Bool),
        L = encZDataL u ∧ trimB z = z ∧ R = (.R2, a) :: encRDataR z ∧
        ValidC1Tail (a + 1 + u.length) (2 ^ (a + 1) * remB u + (2 ^ (a + 1) - 1)) z) ∨
      (∃ (u z : List Bool),
        L = encZDataL u ∧ trimB z = z ∧ R = encRDataR z ∧
        ValidC1Tail u.length (remB u) z)

private def ValidState (s : Sys) : Prop := ValidMode s.mode s.L s.R

/-! ### Computable Macro-Transition `stepMacro` (Pure Structural Recursion for Instant `rfl`) -/

private def resolveA1 : ℕ → List Bool → List Bool → Sys
  | 0, w, _ => mkSys .A0 (encZDataL w) [(.R1, 0)]
  | fuel + 1, w, z =>
      match trimB z with
      | [] => mkSys .A0 (encZDataL w) [(.R1, 0)]
      | true :: tail =>
          match encRDataR tail with
          | [] => mkSys .A0 (encZDataL w) [(.R2, 0)]
          | rt => mkSys .A0 (encZDataL w) ((.R2, 0) :: (.Rz4, 0) :: rt)
      | false :: true :: tail =>
          resolveA1 fuel ([false, false, true, true, true] ++ w) tail
      | false :: false :: true :: tail =>
          mkSys .C (encZDataL ([true, true, false, true, true, true, true] ++ w))
            (encRDataR (true :: tail))
      | false :: false :: false :: true :: tail =>
          let p := splitLeadingTrue tail
          let r0 := p.1 + 1
          let z_rest := p.2.tail
          let w_mid := [false, true, true, true, true, true, true, true] ++ w
          let w_fin := iterInc (2 ^ (r0 + 1) - 1) w_mid
          if r0 % 2 = 0 then
            let q := r0 / 2
            resolveA1 fuel (true :: List.replicate (5 * q) false ++ true :: w_fin) z_rest
          else
            let q := r0 / 2
            mkSys .C1 (encZDataL (false :: true :: List.replicate (5 * q + 3) false ++ true
              :: w_fin))
              (encRDataR z_rest)
      | false :: false :: false :: false :: z' =>
          resolveA1 fuel (List.replicate 10 true ++ w) z'
      | _ => mkSys .A0 (encZDataL w) [(.R1, 0)]

private def resolvePad3 (w : List Bool) (r0 : ℕ) (z_rest : List Bool) : Sys :=
  let w_fin := iterInc (2 ^ (r0 + 1) - 1) w
  if r0 % 2 = 0 then
    let q := r0 / 2
    resolveA1 (z_rest.length + 1) (true :: List.replicate (5 * q) false ++ true :: w_fin) z_rest
  else
    let q := r0 / 2
    mkSys .C1 (encZDataL (false :: true :: List.replicate (5 * q + 3) false ++ true :: w_fin))
      (encRDataR z_rest)

private def resolveC1R0 (w : List Bool) (k0 : ℕ) (z3 : List Bool) : Sys :=
  let z3t := trimB z3
  let d := k0 + 1
  if z3t.isEmpty && allFalse w && decide (d = w.length) then
    let w_inc := iterInc (2 ^ d - 1) (List.replicate (d + 1) false)
    if (d - 1) % 2 = 0 then
      let q := (d - 1) / 2
      mkSys .C (encZDataL (List.replicate (5 * q + 2) false ++ true :: w_inc)) []
    else
      let q := (d - 1) / 2
      mkSys .C1 (encZDataL (List.replicate (5 * q + 4) false ++ true :: w_inc)) []
  else
    let w_inc := iterInc (2 ^ (k0 + 2) - 2) w
    if d % 2 = 0 then
      let q := d / 2
      let w_new := List.replicate (5 * q) true ++ false :: w_inc
      match encRDataR z3t with
      | [] => mkSys .C (encZDataL w_new) []
      | r3 => mkSys .C (encZDataL w_new) ((.Rz4, 0) :: r3)
    else
      let p := (d - 1) / 2
      let w_new := List.replicate (5 * p + 3) false ++ true :: w_inc
      match z3t with
      | [] => mkSys .C (encZDataL w_new) []
      | _ =>
          let pr := splitLeadingFalse z3t
          resolvePad3 w_new pr.1 pr.2

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .A0 =>
      match s.R with
      | [] => some (mkSys .BL (encDataL (decZDataL s.L)) [(.R0, 0), (.R1, 0)])
      | [(.R1, 0)] => some (mkSys .A0 (encZDataL (true :: true :: decZDataL s.L)) [(.R1, 0)])
      | (.R2, _) :: _ => none
      | _ => none
  | .C =>
      match s.L with
      | (.L5, d) :: lr =>
          match s.R with
          | [] => some (mkSys .DL lr (List.replicate (d + 1) (.R0, 0) ++ [(.R1, 0)]))
          | (.R0, _) :: rr =>
              some (mkSys .DL lr (List.replicate (d + 1) (.R0, 0) ++ pushRun .R1 0 rr))
          | _ => none
      | _ =>
          match s.R with
          | (.Rz4, _) :: rr =>
              let w := decZDataL s.L
              let z := decRDataR rr
              let p := splitLeadingFalse z
              let k := p.1
              let s_tail := p.2
              let w_inc := iterInc (2 ^ (k + 1) - 1) w
              if k % 2 = 0 then
                let m := k / 2
                let w_new := List.replicate (5 * m + 1) false ++ true :: w_inc
                some (mkSys .C (encZDataL w_new) (encRDataR (true :: s_tail)))
              else
                let m := (k - 1) / 2
                let w_new := List.replicate (5 * m + 4) false ++ true :: w_inc
                match encRDataR s_tail with
                | [] =>
                    let a := 5 * m + 4
                    let L' := w_new.length
                    let z3 := iterInc (remB w_inc) (List.replicate w.length false)
                    some (resolveC1R0 (List.replicate L' false) (a - 1) z3)
                | rs => some (mkSys .C (encZDataL w_new) ((.Rz4, 0) :: rs))
          | (.R2, d) :: rr =>
              let w := decZDataL s.L
              some (mkSys .C (encZDataL (List.replicate (d + 1) false ++ w)) rr)
          | (.R1, d) :: rr =>
              some (mkSys .C ((.L5, d) :: s.L) rr)
          | [] => some (mkSys .DL s.L [(.R1, 0)])
          | (.R0, _) :: rr => some (mkSys .DL s.L (pushRun .R1 0 rr))
  | .DL =>
      match s.L with
      | (.Lz0, _) :: lr => some (mkSys .C ((.Lz1, 0) :: lr) s.R)
      | (.Lz1, _) :: [] => some (mkSys .C1 [(.Lz1, 0)] s.R)
      | (.Lz1, _) :: lr => some (mkSys .BL lr (pushRun .R2 0 s.R))
      | _ => none
  | .BL =>
      match s.L with
      | [(.L1, 0)] => some (mkSys .C1 [(.Lz1, 0)] s.R)
      | (.L0, 0) :: lr => some (mkSys .C ((.Lz1, 0) :: lr) s.R)
      | (.L0, d + 1) :: lr => some (mkSys .C ((.Lz1, 0) :: (.L0, d) :: lr) s.R)
      | [(.L1, d + 1)] => some (mkSys .C1 [(.Lz1, 0)] (pushRun .R2 d s.R))
      | (.L1, d) :: lr => some (mkSys .BL lr (pushRun .R2 d s.R))
      | _ => none
  | .C1 =>
      match s.R with
      | (.R2, d) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C1 (encZDataL (List.replicate (d + 1) false ++ w)) rr)
      | [(.R1, 0)] =>
          let w := decZDataL s.L
          some (mkSys .DL (encZDataL (false :: w)) [(.R1, 0)])
      | (.R1, 0) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C (encZDataL (false :: w)) ((.Rz4, 0) :: rr))
      | (.R1, d + 1) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C (encZDataL (false :: w)) ((.Rz4, 0) :: (.R1, d) :: rr))
      | [] => some (mkSys .C ((.L5, 0) :: s.L) [])
      | (.R0, _) :: rr =>
          let w := decZDataL s.L
          let z := decRDataR ((.R0, 0) :: rr)
          let p := splitLeadingFalse z
          some (resolveC1R0 w (p.1 - 1) p.2)
      | _ => none

/-! ### MergedRunFrames & AnchoredFrames from ValidState -/

private theorem validState_merged_anchored (s : Sys) (hv : ValidState s) :
    MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
    AnchoredFrames specL s.L ∧ AnchoredFrames specR s.R := by
  refine ⟨?_, ?_, anchoredL_all s.L, ?_⟩
  · cases hm : s.mode <;> simp only [ValidState, ValidMode, hm] at hv
    · rcases hv with ⟨w, hL, _⟩; rw [hL]; exact mrgL_encZDataL w
    · rcases hv with ⟨d, w, _, hL, _⟩ | ⟨w, _, hL, _⟩ | ⟨_, u, _, hL, _⟩ | ⟨w, _, hL, _⟩
      · rw [hL]; exact mrgL_L5_encZDataL d w
      · rw [hL]; exact mrgL_encZDataL w
      · rw [hL]; exact mrgL_encZDataL u
      · rw [hL]; exact mrgL_encZDataL w
    · rcases hv with ⟨w, _, hL, _⟩; rw [hL]; exact mrgL_encZDataL w
    · rcases hv with ⟨_, wt, _, hL, _⟩ | ⟨wt, _, hL, _⟩
      · rw [hL]; exact mrgL_encDataL wt
      · rw [hL]; exact mrgL_encDataL wt
    · rcases hv with ⟨_, u, _, hL, _⟩ | ⟨u, _, hL, _⟩
      · rw [hL]; exact mrgL_encZDataL u
      · rw [hL]; exact mrgL_encZDataL u
  · cases hm : s.mode <;> simp only [ValidState, ValidMode, hm] at hv
    · rcases hv with ⟨_, _, hR⟩
      rcases hR with ⟨hR, _⟩ | hR | hR | ⟨z, _, _, hR⟩
      · rw [hR]; trivial
      · rw [hR]; exact fun hs => nomatch hs
      · rw [hR]; exact fun hs => nomatch hs
      · rw [hR]
        exact ⟨(fun hs => nomatch hs), fun _ => by decide,
          mergedRunFrames_cons_fixed rfl (mrgR_encRDataR z)⟩
    · rcases hv with ⟨_, _, z_hi, _, _, _, hR, _⟩ | ⟨_, z, _, _, _, hR, _⟩ |
        ⟨a, _, z, _, _, _, hR, _⟩ | ⟨_, z, _, _, hR, _⟩
      · rw [hR]; exact mrgR_encRDataR z_hi
      · rw [hR]; exact mergedRunFrames_cons_fixed rfl (mrgR_encRDataR z)
      · rw [hR]; exact mrgR_R2_encRDataR a z
      · rw [hR]; exact mrgR_encRDataR z
    · rcases hv with ⟨_, z, _, _, _, hR, _⟩; rw [hR]; exact mrgR_encRDataR z
    · rcases hv with ⟨a, _, z, _, _, _, hR, _⟩ | ⟨_, z, _, _, _, hR, _⟩
      · rw [hR]; exact mrgR_R2_encRDataR a z
      · rw [hR]; exact mrgR_encRDataR z
    · rcases hv with ⟨a, _, z, _, _, hR, _⟩ | ⟨_, z, _, _, hR, _⟩
      · rw [hR]; exact mrgR_R2_encRDataR a z
      · rw [hR]; exact mrgR_encRDataR z
  · cases hm : s.mode <;> simp only [ValidState, ValidMode, hm] at hv
    · rcases hv with ⟨_, _, hR⟩
      rcases hR with ⟨hR, _⟩ | hR | hR | ⟨z, hzt, hzne, hR⟩
      · rw [hR]; trivial
      · rw [hR]; exact Or.inl ⟨1, by decide, by decide⟩
      · rw [hR]; exact Or.inl ⟨1, by decide, by decide⟩
      · rw [hR]
        have hne : encRDataR z ≠ [] := fun h0 => hzne (hzt ▸ (encRDataR_eq_nil_iff z).mp h0)
        exact anchoredR_cons_ne_nil (.R2, 0) (by simp)
          (anchoredR_cons_ne_nil (.Rz4, 0) hne (anchoredR_encRDataR z))
    · rcases hv with ⟨_, _, z_hi, _, _, _, hR, _⟩ | ⟨_, z, _, hzt, hzne, hR, _⟩ |
        ⟨a, _, z, _, hzt, hzne, hR, _⟩ | ⟨_, z, _, _, hR, _⟩
      · rw [hR]; exact anchoredR_encRDataR z_hi
      · rw [hR]
        have hne : encRDataR z ≠ [] := fun h0 => hzne (hzt ▸ (encRDataR_eq_nil_iff z).mp h0)
        exact anchoredR_cons_ne_nil (.Rz4, 0) hne (anchoredR_encRDataR z)
      · rw [hR]
        have hne : encRDataR z ≠ [] := fun h0 => hzne (hzt ▸ (encRDataR_eq_nil_iff z).mp h0)
        exact anchoredR_cons_ne_nil (.R2, a) hne (anchoredR_encRDataR z)
      · rw [hR]; exact anchoredR_encRDataR z
    · rcases hv with ⟨_, z, _, _, _, hR, _⟩; rw [hR]; exact anchoredR_encRDataR z
    · rcases hv with ⟨a, _, z, _, hzt, hzne, hR, _⟩ | ⟨_, z, _, _, _, hR, _⟩
      · rw [hR]
        have hne : encRDataR z ≠ [] := fun h0 => hzne (hzt ▸ (encRDataR_eq_nil_iff z).mp h0)
        exact anchoredR_cons_ne_nil (.R2, a) hne (anchoredR_encRDataR z)
      · rw [hR]; exact anchoredR_encRDataR z
    · rcases hv with ⟨a, _, z, _, _, hR, _⟩ | ⟨_, z, _, _, hR, _⟩
      · rw [hR]
        have ha := anchoredR_encRDataR z
        cases hr : encRDataR z with
        | nil => exact Or.inl ⟨1, by decide, by decide⟩
        | cons _ _ => rw [hr] at ha; exact ha
      · rw [hR]; exact anchoredR_encRDataR z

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

private theorem d_scan_true : ∀ (k : ℕ) (L R : zB),
    (L {{2}}> (rdataOn (List.replicate k true) R)) [target_tm]⊢^{5 * k}
      ((ones5 ^ k +> L) {{2}}> R)
  | 0, L, R => by simp [rdataOn]
  | k + 1, L, R => by
      simp only [List.replicate_succ, rdataOn, rblock, rd1]
      have h1 : (L {{2}}> ([1, 0, 0, 0, 0] +> rdataOn (List.replicate k true) R)) [target_tm]⊢^{5}
          ((ones5 +> L) {{2}}> rdataOn (List.replicate k true) R) :=
        chk 5 2 2 [] [1, 0, 0, 0, 0] ones5 [] L (rdataOn (List.replicate k true) R) rfl rfl (by
          decide)
      have h2 := d_scan_true k (ones5 +> L) R
      rw [← append_assoc_blank (ones5 ^ k) ones5 L, ← Counter.pow_succ_right] at h2
      rw [show 5 * (k + 1) = 5 + 5 * k by ring]
      exact ms_trans h1 h2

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

private theorem e_sweep5_step (L R : zB) :
    ((ones5 +> L) <{{3}} R) [target_tm]⊢^{5} (L <{{3}} (rd0 +> R)) :=
  chk_to_HL false false 4 3 3 3 1 0 [1, 1, 1, 1] [1] [] [0, 0, 0, 0] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 3 1 [1, 1, 1, 1] [] L R) rfl (by decide) rfl

private theorem e_sweep5 : ∀ (k : ℕ) (L R : zB),
    ((ones5 ^ k +> L) <{{3}} R) [target_tm]⊢^{5 * k} (L <{{3}} (rdataOn (List.replicate k false) R))
  | 0, L, R => by simp [rdataOn]
  | k + 1, L, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := e_sweep5_step (ones5 ^ k +> L) R
      have h2 := e_sweep5 k L (rd0 +> R)
      have h_rd : rdataOn (List.replicate k false) (rd0 +> R) = rdataOn
        (List.replicate (k + 1) false) R := by
        clear h1 h2
        induction k with
        | zero => rfl
        | succ k ih =>
            simp only [List.replicate_succ, rdataOn, rblock] at ih ⊢
            rw [← ih]
      rw [h_rd] at h2
      rw [show 5 * (k + 1) = 5 + 5 * k by ring]
      exact ms_trans h1 h2

private theorem b_sweep5_HL_step (L R : zB) :
    ((ones5 +> L) <{{1}} R) [target_tm]⊢^{5} (L <{{1}} (ones5 +> R)) :=
  chk_to_HL false false 4 1 1 1 1 1 [1, 1, 1, 1] [1] [] [1, 1, 1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 1 1 [1, 1, 1, 1] [] L R) rfl (by decide) rfl

private theorem b_sweep5_HL : ∀ (k : ℕ) (L R : zB),
    ((ones5 ^ k +> L) <{{1}} R) [target_tm]⊢^{5 * k} (L <{{1}} (ones5 ^ k +> R))
  | 0, L, R => by simp
  | k + 1, L, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := b_sweep5_HL_step (ones5 ^ k +> L) R
      have h2 := b_sweep5_HL k L (ones5 +> R)
      rw [← append_assoc_blank (ones5 ^ k) ones5 R, ← Counter.pow_succ_right] at h2
      rw [show 5 * (k + 1) = 5 + 5 * k by ring]
      exact ms_trans h1 h2

private theorem b_sweep5_HR_step (L R : zB) :
    ((ones5 +> L) {{1}}> ([1] +> R)) [target_tm]⊢^{5} (L {{1}}> ([1] +> (ones5 +> R))) :=
  chk 5 1 1 ones5 [1] [] [1, 1, 1, 1, 1, 1] L R rfl rfl (by decide)

private theorem b_sweep5_HR : ∀ (k : ℕ) (L R : zB),
    ((ones5 ^ k +> L) {{1}}> ([1] +> R)) [target_tm]⊢^{5 * k} (L {{1}}> ([1] +> (ones5 ^ k +> R)))
  | 0, L, R => by simp
  | k + 1, L, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := b_sweep5_HR_step (ones5 ^ k +> L) R
      have h2 := b_sweep5_HR k L (ones5 +> R)
      rw [← append_assoc_blank (ones5 ^ k) ones5 R, ← Counter.pow_succ_right] at h2
      rw [show 5 * (k + 1) = 5 + 5 * k by ring]
      exact ms_trans h1 h2

private theorem push_false_step (w : List Bool) (R : zB) :
    (Conf w ([1, 1] +> R)) [target_tm]⊢^{2} (Conf (false :: w) R) :=
  chk 2 2 2 [0] [1, 1] [0, 1, 0] [] (data w) R rfl rfl (by decide)

private theorem push_false_rep : ∀ (k : ℕ) (w : List Bool) (R : zB),
    (Conf w ((([1, 1] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{2 * k}
      (Conf (List.replicate k false ++ w) R)
  | 0, w, R => by simp
  | k + 1, w, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := push_false_step w ((([1, 1] : List (Fin 2)) ^ k) +> R)
      have h2 := push_false_rep k (false :: w) R
      have hrep : List.replicate k false ++ (false :: w) = List.replicate (k + 1) false ++ w := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at h2
      rw [show 2 * (k + 1) = 2 + 2 * k by ring]
      exact ms_trans h1 h2

private theorem push_ones5_pair : ∀ (q : ℕ) (w : List Bool) (R : zB),
    (Conf w (ones5 ^ (2 * q) +> R)) [target_tm]⊢^{10 * q}
      (Conf (List.replicate (5 * q) false ++ w) R)
  | 0, w, R => by simp
  | q + 1, w, R => by
      have h2q : 2 * (q + 1) = 2 + 2 * q := by omega
      rw [h2q, list_pow_split, append_assoc_blank]
      have h1 : (Conf w ((ones5 ^ 2) +> (ones5 ^ (2 * q) +> R))) [target_tm]⊢^{10}
          (Conf (List.replicate 5 false ++ w) (ones5 ^ (2 * q) +> R)) :=
        chk 10 2 2 [0] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
          [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] [] (data w) (ones5 ^ (2 * q) +> R) rfl rfl (by decide)
      have h2 := push_ones5_pair q (List.replicate 5 false ++ w) R
      have hrep : List.replicate (5 * q) false ++ (List.replicate 5 false ++ w) =
          List.replicate (5 * (q + 1)) false ++ w := by
        rw [← List.append_assoc, ← List.replicate_add, show 5 * q + 5 = 5 * (q + 1) by omega]
      rw [hrep] at h2
      rw [show 10 * (q + 1) = 10 + 10 * q by ring]
      exact ms_trans h1 h2

private theorem de_scan_true (k : ℕ) (L R : zB) :
    (L {{2}}> (rdataOn (List.replicate k true) ([0] +> R))) [target_tm]⊢^{10 * k + 1}
      (L <{{3}} (rdataOn (List.replicate k false) ([1] +> R))) := by
  have h1 := d_scan_true k L ([0] +> R)
  have h2 := step_to_HL 2 3 0 1 [] (ones5 ^ k +> L) R rfl
  have h3 := e_sweep5 k L ([1] +> R)
  have h12 := ms_trans h1 h2
  have h123 := ms_trans h12 h3
  rw [show 5 * k + 1 + 5 * k = 10 * k + 1 by ring] at h123
  exact h123

private theorem de_scan_on : ∀ (z : List Bool) (L R : zB), 0 < remB z →
    ∃ n, 1 ≤ n ∧ (L {{2}}> (rdataOn z R)) [target_tm]⊢^{n} (L <{{3}} (rdataOn (incB z) R))
  | [], _, _, h => by simp [remB] at h
  | false :: t, L, R, _ =>
      ⟨1, le_rfl, step_to_HL 2 3 0 1 [0, 0, 0, 0] L (rdataOn t R) rfl⟩
  | true :: t, L, R, h => by
      simp only [remB] at h
      have ht : 0 < remB t := by omega
      have h1 : (L {{2}}> ([1, 0, 0, 0, 0] +> rdataOn t R)) [target_tm]⊢^{5}
          ((ones5 +> L) {{2}}> rdataOn t R) :=
        chk 5 2 2 [] [1, 0, 0, 0, 0] ones5 [] L (rdataOn t R) rfl rfl (by decide)
      rcases de_scan_on t (ones5 +> L) R ht with ⟨n, hn, h2⟩
      have h3 := e_sweep5_step L (rdataOn (incB t) R)
      exact ⟨5 + n + 5, by omega, ms_trans (ms_trans h1 h2) h3⟩

private theorem bl_l1_step (L R : zB) :
    (([1, 1] +> L) <{{1}} ([1] +> R)) [target_tm]⊢^{2} (L <{{1}} ([1, 1, 1] +> R)) :=
  chk_to_HL false false 1 1 1 1 1 1 [1] [1, 1] [] [1, 1] L R
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 1 1 [1] [1] L R) rfl (by decide) rfl

private theorem bl_l1_rep : ∀ (k : ℕ) (L R : zB),
    (((([1, 1] : List (Fin 2)) ^ k) +> L) <{{1}} ([1] +> R)) [target_tm]⊢^{2 * k}
      (L <{{1}} ([1] +> ((([1, 1] : List (Fin 2)) ^ k) +> R)))
  | 0, L, R => by simp
  | k + 1, L, R => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := bl_l1_step (((([1, 1] : List (Fin 2)) ^ k) +> L)) R
      have h2 := bl_l1_rep k L ([1, 1] +> R)
      have h_sh : ([1] +> ((([1, 1] : List (Fin 2)) ^ k) +> ([1, 1] +> R))) =
          ([1] +> ((([1, 1] : List (Fin 2)) ^ (k + 1)) +> R)) := by
        rw [← append_assoc_blank (([1, 1] : List (Fin 2)) ^ k) [1, 1] R, ← Counter.pow_succ_right]
      rw [h_sh] at h2
      rw [show 2 * (k + 1) = 2 + 2 * k by ring]
      exact ms_trans h1 h2

private theorem cInc_aux : ∀ (w : List Bool) (R : zB), 0 < remB w →
    ∃ n, 4 ≤ n ∧ ((data w) <{{1}} ([1] +> R)) [target_tm]⊢^{n} (Conf (incB w) R)
  | [], _, h => by simp [remB] at h
  | false :: wt, R, _ =>
      ⟨4, le_rfl,
        chk 4 1 2 [0] [1, 1] [0, 1, 1] [] (data wt) R
          (cfg_headLeft_eq_headRight 1 1 [0] [1] (data wt) R) rfl (by decide)⟩
  | true :: wt, R, h => by
      simp only [remB] at h
      have hwt : 0 < remB wt := by omega
      have h1 := bl_l1_step (data wt) R
      rcases cInc_aux wt ([1, 1] +> R) hwt with ⟨n, hn, h2⟩
      have h3 := push_false_step (incB wt) R
      exact ⟨2 + n + 2, by omega, ms_trans (ms_trans h1 h2) h3⟩

private theorem cInc (w : List Bool) (R : zB) (hw : 0 < remB w) :
    ∃ n, 5 ≤ n ∧ (([0] +> data w) <{{3}} R) [target_tm]⊢^{n} (Conf (incB w) R) := by
  cases w with
  | nil => simp [remB] at hw
  | cons b wt =>
      cases b
      · exact ⟨5, le_rfl,
          chk 5 3 2 [1, 0] [0] [0, 1, 1] [] (data wt) R
            (cfg_headLeft_eq_headRight 3 0 [1, 0] [] (data wt) R) rfl (by decide)⟩
      · simp only [remB] at hw
        have h1 : (([0] +> data (true :: wt)) <{{3}} R) [target_tm]⊢^{3}
            ((data wt) <{{1}} ([1] +> ([1, 1] +> R))) :=
          chk_to_HL false false 2 3 1 1 1 1 [1, 1] [0] [] [1, 1] (data wt) R
            (fun h => nomatch h) (fun h => nomatch h)
            (cfg_headLeft_eq_headRight 3 0 [1, 1] [] (data wt) R) rfl (by decide) rfl
        rcases cInc_aux wt ([1, 1] +> R) (by omega) with ⟨n, hn, h2⟩
        have h3 := push_false_step (incB wt) R
        exact ⟨3 + n + 2, by omega, ms_trans (ms_trans h1 h2) h3⟩

private theorem cReset_0 (R : zB) :
    ((data []) <{{1}} ([1] +> R)) [target_tm]⊢^{5} (Conf [] ([1] +> R)) :=
  chkL 5 1 2 [1] [1, 1] [0, 1, 1] [1] R
    (cfg_headLeft_eq_headRight 1 1 [1] [1] default R) rfl (by decide)

private theorem data_replicate_true : ∀ (k : ℕ),
    data (List.replicate k true) = (([1, 1] : List (Fin 2)) ^ k) +> data []
  | 0 => rfl
  | k + 1 => by
      change [1, 1] +> data (List.replicate k true) = (([1, 1] : List (Fin 2)) ^ (k + 1)) +> data []
      rw [Counter.pow_succ_list, append_assoc_blank, data_replicate_true k]

private theorem cReset (k : ℕ) (R : zB) :
    ((data (List.replicate k true)) <{{1}} ([1] +> R)) [target_tm]⊢^{2 * k + 5}
      (Conf [] ([1] +> ((([1, 1] : List (Fin 2)) ^ k) +> R))) := by
  rw [data_replicate_true]
  exact ms_trans (bl_l1_rep k (data []) R) (cReset_0 ((([1, 1] : List (Fin 2)) ^ k) +> R))

private theorem step_inc_on (w z : List Bool) (R : zB) (hw : 0 < remB w) (hz : 0 < remB z) :
    ∃ n, 6 ≤ n ∧ (Conf w (rdataOn z R)) [target_tm]⊢^{n} (Conf (incB w) (rdataOn (incB z) R)) := by
  rcases de_scan_on z ([0] +> data w) R hz with ⟨n1, hn1, h1⟩
  rcases cInc w (rdataOn (incB z) R) hw with ⟨n2, hn2, h2⟩
  exact ⟨n1 + n2, by omega, ms_trans h1 h2⟩

private theorem steps_inc_on : ∀ (m : ℕ) (w z : List Bool) (R : zB),
    m ≤ remB w → m ≤ remB z →
    ∃ n, 6 * m ≤ n ∧ (Conf w (rdataOn z R)) [target_tm]⊢^{n} (Conf (iterInc m w)
      (rdataOn (iterInc m z) R))
  | 0, w, z, R, _, _ => ⟨0, le_rfl, rfl⟩
  | m + 1, w, z, R, hw, hz => by
      rcases steps_inc_on m w z R (by omega) (by omega) with ⟨n1, hn1, h1⟩
      have hw' : 0 < remB (iterInc m w) := by rw [remB_iterInc m w (by omega)]; omega
      have hz' : 0 < remB (iterInc m z) := by rw [remB_iterInc m z (by omega)]; omega
      rcases step_inc_on (iterInc m w) (iterInc m z) R hw' hz' with ⟨n2, hn2, h2⟩
      exact ⟨n1 + n2, by omega, ms_trans h1 h2⟩

private theorem step_inc_true (w : List Bool) (k : ℕ) (R : zB) (hw : 0 < remB w) :
    ∃ n, 6 ≤ n ∧
      (Conf w (rdataOn (List.replicate k true) ([0] +> R))) [target_tm]⊢^{n}
      (Conf (incB w) (rdataOn (List.replicate k false) ([1] +> R))) := by
  have h1 := de_scan_true k ([0] +> data w) R
  rcases cInc w (rdataOn (List.replicate k false) ([1] +> R)) hw with ⟨n2, hn2, h2⟩
  exact ⟨10 * k + 1 + n2, by omega, ms_trans h1 h2⟩

private theorem ones_shift1 (k : ℕ) (r : zB) :
    ([1] +> ((([1, 1] : List (Fin 2)) ^ k) +> r)) =
    ((([1, 1] : List (Fin 2)) ^ k) +> ([1] +> r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Counter.pow_succ_list, append_assoc_blank, append_assoc_blank, ← ih]
      rfl

private theorem LOverflow_from_DL (L : ℕ) (R : zB) :
    ∃ n, 5 ≤ n ∧
      (([0] +> data (List.replicate L true)) <{{3}} R) [target_tm]⊢^{n}
      (Conf (List.replicate L false) ([1] +> R)) := by
  cases L with
  | zero =>
      have h0 : (([0] +> data []) <{{3}} R) [target_tm]⊢^{1} ((data []) <{{1}} ([1] +> R)) :=
        (congrArg (fun c => c [target_tm]⊢^{1} ((data []) <{{1}} ([1] +> R)))
          (cfg_headLeft_eq_headRight 3 0 [] [] (data []) R)).mpr
          (step_to_HL 3 1 0 1 [] (data []) R rfl)
      exact ⟨6, by omega, ms_trans h0 (cReset_0 R)⟩
  | succ L =>
      have h1 : (([0] +> data (List.replicate (L + 1) true)) <{{3}} R) [target_tm]⊢^{3}
          ((data (List.replicate L true)) <{{1}} ([1] +> ([1, 1] +> R))) :=
        chk_to_HL false false 2 3 1 1 1 1 [1, 1] [0] [] [1, 1] (data (List.replicate L true)) R
          (fun h => nomatch h) (fun h => nomatch h)
          (cfg_headLeft_eq_headRight 3 0 [1, 1] [] (data (List.replicate L true)) R) rfl (by
            decide) rfl
      have h2 := cReset L ([1, 1] +> R)
      have h_sh : ([1] +> ((([1, 1] : List (Fin 2)) ^ L) +> ([1, 1] +> R))) =
          ((([1, 1] : List (Fin 2)) ^ (L + 1)) +> ([1] +> R)) := by
        rw [← append_assoc_blank (([1, 1] : List (Fin 2)) ^ L) [1, 1] R, ← Counter.pow_succ_right,
          ones_shift1 (L + 1) R]
      rw [h_sh] at h2
      have h3 := push_false_rep (L + 1) [] ([1] +> R)
      rw [List.append_nil] at h3
      exact ⟨3 + (2 * L + 5) + 2 * (L + 1), by omega, ms_trans (ms_trans h1 h2) h3⟩

private theorem LOverflow_default (L : ℕ) (z : List Bool) (hz : 0 < remB z) :
    ∃ n, 6 ≤ n ∧
      (Conf (List.replicate L true) (rdata z)) [target_tm]⊢^{n}
      (Conf (List.replicate L false) ([1] +> rdata (incB z))) := by
  rcases de_scan_on z ([0] +> data (List.replicate L true)) default hz with ⟨n1, hn1, h1⟩
  rcases LOverflow_from_DL L (rdata (incB z)) with ⟨n2, hn2, h2⟩
  exact ⟨n1 + n2, by omega, ms_trans h1 h2⟩

private theorem R10001_core (k : ℕ) (w : List Bool) (r : zB) :
    (Conf w (rdataOn (List.replicate k true) ([1] +> ([0, 0, 0, 1] +> r))))
      [target_tm]⊢^{10 * k + 12}
      (Conf (true :: w) (ones5 ^ k +> ([1, 1, 1] +> r))) := by
  have h1 := d_scan_true k ([0] +> data w) ([1] +> ([0, 0, 0, 1] +> r))
  have h2 : ((ones5 ^ k +> ([0] +> data w)) {{2}}> ([1, 0, 0, 0, 1] +> r)) [target_tm]⊢^{9}
      ((ones5 ^ k +> ([0] +> data w)) <{{1}} ([1, 1, 1, 1, 1] +> r)) :=
    chk_to_HL false false 8 2 1 1 1 1 [] [1, 0, 0, 0, 1] [] [1, 1, 1, 1]
      (ones5 ^ k +> ([0] +> data w)) r
      (fun h => nomatch h) (fun h => nomatch h) rfl rfl (by decide) rfl
  have h3 := b_sweep5_HL k ([0] +> data w) ([1, 1, 1, 1, 1] +> r)
  have h_sh : ones5 ^ k +> ([1, 1, 1, 1, 1] +> r) = [1, 1] +> (ones5 ^ k +> ([1, 1, 1] +> r)) := by
    clear h1 h2 h3
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Counter.pow_succ_list, append_assoc_blank, ih]
        rfl
  rw [h_sh] at h3
  have h4 : (([0] +> data w) <{{1}} ([1, 1] +> (ones5 ^ k +> ([1, 1, 1] +> r)))) [target_tm]⊢^{3}
      (Conf (true :: w) (ones5 ^ k +> ([1, 1, 1] +> r))) :=
    chk 3 1 2 [] [0, 1, 1] [0, 1, 1] [] (data w) (ones5 ^ k +> ([1, 1, 1] +> r))
      (cfg_headLeft_eq_headRight 1 0 [] [1, 1] (data w) (ones5 ^ k +> ([1, 1, 1] +> r))) rfl (by
        decide)
  have hall := ms_trans (ms_trans (ms_trans h1 h2) h3) h4
  rw [show 5 * k + 9 + 5 * k + 3 = 10 * k + 12 by ring] at hall
  exact hall

private theorem mode2_count : ∀ (k : ℕ) (w : List Bool) (r : zB), 2 ^ (k + 1) - 1 ≤ remB w →
    ∃ n, 6 ≤ n ∧
      (Conf w (rdataOn (List.replicate k false) ([0] +> r))) [target_tm]⊢^{n}
      (Conf (iterInc (2 ^ (k + 1) - 1) w) (rdataOn (List.replicate k true) ([1] +> r)))
  | 0, w, r, hw => by
      have hp : 0 < remB w := by omega
      rcases step_inc_true w 0 r hp with ⟨n, hn, h⟩
      exact ⟨n, hn, h⟩
  | k + 1, w, r, hw => by
      have hp := pow2_pos k
      have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have h_rem_f := remB_replicate_false (k + 1)
      have h_iter_f : iterInc (2 ^ (k + 1) - 1) (List.replicate (k + 1) false) =
          List.replicate (k + 1) true := by
        have := iterInc_remB_eq (List.replicate (k + 1) false)
        rw [h_rem_f, List.length_replicate] at this
        exact this
      rcases steps_inc_on (2 ^ (k + 1) - 1) w (List.replicate (k + 1) false) ([0] +> r)
        (by omega) (by omega) with ⟨n1, hn1, h1⟩
      rw [h_iter_f] at h1
      have hw1 : 0 < remB (iterInc (2 ^ (k + 1) - 1) w) := by
        rw [remB_iterInc _ _ (by omega)]; omega
      rcases step_inc_true (iterInc (2 ^ (k + 1) - 1) w) (k + 1) r hw1 with ⟨n2, hn2, h2⟩
      have hw2_eq : incB (iterInc (2 ^ (k + 1) - 1) w) = iterInc (2 ^ (k + 1)) w := by
        have : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
        conv_rhs => rw [this, iterInc]
      rw [hw2_eq] at h2
      have hw2 : 2 ^ (k + 1) - 1 ≤ remB (iterInc (2 ^ (k + 1)) w) := by
        rw [remB_iterInc _ _ (by omega)]; omega
      rcases steps_inc_on (2 ^ (k + 1) - 1) (iterInc (2 ^ (k + 1)) w)
        (List.replicate (k + 1) false) ([1] +> r) hw2 (by omega) with ⟨n3, hn3, h3⟩
      rw [h_iter_f, ← iterInc_add] at h3
      have hsum : 2 ^ (k + 1) + (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by omega
      rw [hsum] at h3
      exact ⟨n1 + n2 + n3, by omega, ms_trans (ms_trans h1 h2) h3⟩

private theorem default_count (k0 : ℕ) (w : List Bool) (r : zB) (hw : 2 ^ (k0 + 2) - 2 ≤ remB w) :
    ∃ n, 6 ≤ n ∧
      (Conf w (rdataOn (true :: List.replicate k0 false) ([0] +> r))) [target_tm]⊢^{n}
      (Conf (iterInc (2 ^ (k0 + 2) - 2) w) (rdataOn (List.replicate (k0 + 1) true)
        ([1] +> r))) := by
  have hp := pow2_pos k0
  have hp1 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (k0 + 2) = 4 * 2 ^ k0 := by rw [Nat.pow_succ, hp1]; omega
  have h_rem_z0 : remB (true :: List.replicate k0 false) = 2 ^ (k0 + 1) - 2 := by
    simp only [remB, remB_replicate_false]; omega
  have h_iter_z0 : iterInc (2 ^ (k0 + 1) - 2) (true :: List.replicate k0 false) =
      List.replicate (k0 + 1) true := by
    have := iterInc_remB_eq (true :: List.replicate k0 false)
    rw [h_rem_z0] at this; simpa using this
  rcases steps_inc_on (2 ^ (k0 + 1) - 2) w (true :: List.replicate k0 false) ([0] +> r)
    (by omega) (by omega) with ⟨n1, hn1, h1⟩
  rw [h_iter_z0] at h1
  have hw1 : 0 < remB (iterInc (2 ^ (k0 + 1) - 2) w) := by
    rw [remB_iterInc _ _ (by omega)]; omega
  rcases step_inc_true (iterInc (2 ^ (k0 + 1) - 2) w) (k0 + 1) r hw1 with ⟨n2, hn2, h2⟩
  have hw2_eq : incB (iterInc (2 ^ (k0 + 1) - 2) w) = iterInc (2 ^ (k0 + 1) - 1) w := by
    have : 2 ^ (k0 + 1) - 1 = (2 ^ (k0 + 1) - 2) + 1 := by omega
    conv_rhs => rw [this, iterInc]
  rw [hw2_eq] at h2
  have h_rem_f := remB_replicate_false (k0 + 1)
  have h_iter_f : iterInc (2 ^ (k0 + 1) - 1) (List.replicate (k0 + 1) false) =
      List.replicate (k0 + 1) true := by
    have := iterInc_remB_eq (List.replicate (k0 + 1) false)
    rw [h_rem_f, List.length_replicate] at this; exact this
  have hw2 : 2 ^ (k0 + 1) - 1 ≤ remB (iterInc (2 ^ (k0 + 1) - 1) w) := by
    rw [remB_iterInc _ _ (by omega)]; omega
  rcases steps_inc_on (2 ^ (k0 + 1) - 1) (iterInc (2 ^ (k0 + 1) - 1) w)
    (List.replicate (k0 + 1) false) ([1] +> r) hw2 (by omega) with ⟨n3, hn3, h3⟩
  rw [h_iter_f, ← iterInc_add] at h3
  have hsum : 2 ^ (k0 + 1) - 1 + (2 ^ (k0 + 1) - 1) = 2 ^ (k0 + 2) - 2 := by omega
  rw [hsum] at h3
  exact ⟨n1 + n2 + n3, by omega, ms_trans (ms_trans h1 h2) h3⟩

private theorem ones5_even_data (q : ℕ) (w : List Bool) :
    [1] +> (ones5 ^ (2 * q) +> ([0] +> data w)) =
    data (List.replicate (5 * q) true ++ (false :: w)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      have h2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      have h5q : 5 * (q + 1) = 5 + 5 * q := by omega
      rw [h2q, Counter.pow_succ_list, Counter.pow_succ_list, append_assoc_blank, append_assoc_blank]
      have h_step : [1] +> (ones5 +> (ones5 +> (ones5 ^ (2 * q) +> ([0] +> data w)))) =
          [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] +> ([1] +> (ones5 ^ (2 * q) +> ([0] +> data w))) := rfl
      rw [h_step, ih, h5q, List.replicate_add, List.append_assoc]
      rfl

private theorem rdata_shift1_false (k0 : ℕ) (r : zB) :
    [0] +> rdataOn (List.replicate k0 false) ([1] +> r) =
    rdataOn (List.replicate k0 false) ([0] +> ([1] +> r)) := by
  induction k0 with
  | zero => rfl
  | succ k0 ih =>
      simp only [List.replicate_succ, rdataOn, rblock, rd0]
      change [0] +> ([0, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([1] +> r)) =
        [0, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([0] +> ([1] +> r))
      rw [← ih]; rfl

private theorem rdata_one_replicate_false_succ (k0 : ℕ) (z3 : List Bool) :
    [1] +> rdata (List.replicate (k0 + 1) false ++ (true :: z3)) =
    rdataOn (true :: List.replicate k0 false) ([0] +> ([1] +> ([0, 0, 0, 0] +> rdata z3))) := by
  simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_append, rdataOn, rblock, rd0,
    rd1]
  change [1, 0, 0, 0, 0] +> ([0] +> rdataOn (List.replicate k0 false)
    ([1] +> ([0, 0, 0, 0] +> rdata z3))) =
    [1, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([0] +> ([1] +>
      ([0, 0, 0, 0] +> rdata z3)))
  rw [rdata_shift1_false]

private theorem zero4_rdataOn_replicate_false (k : ℕ) (r : zB) :
    [0, 0, 0, 0] +> rdataOn (List.replicate k false) r =
    rdataOn (List.replicate k false) ([0, 0, 0, 0] +> r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, rdataOn, rblock, rd0]
      change [0, 0, 0, 0] +> ([0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) r) =
        [0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) ([0, 0, 0, 0] +> r)
      rw [← ih]; rfl

private theorem zero3_rdataOn_replicate_false (k : ℕ) (r : zB) :
    [0, 0, 0] +> rdataOn (List.replicate k false) r =
    rdataOn (List.replicate k false) ([0, 0, 0] +> r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, rdataOn, rblock, rd0]
      change [0, 0, 0] +> ([0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) r) =
        [0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) ([0, 0, 0] +> r)
      rw [← ih]; rfl

private theorem step_C_11 (L R : zB) :
    (L {{2}}> ([1, 1] +> R)) [target_tm]⊢^{2} (([0, 1] +> L) {{2}}> R) :=
  chk 2 2 2 [] [1, 1] [0, 1] [] L R rfl rfl (by decide)

private theorem odd_ones5_C_to_pad3 (p : ℕ) (u : List Bool) (r : zB) :
    ∃ n, 14 ≤ n ∧
      ((ones5 ^ (2 * p + 1) +> ([0] +> data u)) {{2}}> ([1, 1, 0, 0, 0, 0] +> r)) [target_tm]⊢^{n}
      (Conf (List.replicate (5 * p + 3) false ++ (true :: u)) ([0, 0, 0] +> r)) := by
  set k := 2 * p + 1
  set r0 := [0, 0, 0] +> r
  have h1 : ((ones5 ^ k +> ([0] +> data u)) {{2}}> ([1, 1, 0, 0, 0, 0] +> r)) [target_tm]⊢^{5}
      ((ones5 ^ k +> ([0] +> data u)) <{{1}} ([1, 1, 1] +> r0)) :=
    chk_to_HL false false 4 2 1 1 1 1 [] [1, 1, 0, 0, 0, 0] [] [1, 1, 0, 0, 0]
      (ones5 ^ k +> ([0] +> data u)) r (fun h => nomatch h) (fun h => nomatch h) rfl rfl (by
        decide) rfl
  have h2 := b_sweep5_HL k ([0] +> data u) ([1, 1, 1] +> r0)
  have h_sh : ones5 ^ k +> ([1, 1, 1] +> r0) = [1, 1] +> (ones5 ^ k +> ([1] +> r0)) := by
    clear h1 h2
    induction k with
    | zero => rfl
    | succ k ih => rw [Counter.pow_succ_list, append_assoc_blank, ih]; rfl
  rw [h_sh] at h2
  have h3 : (([0] +> data u) <{{1}} ([1, 1] +> (ones5 ^ k +> ([1] +> r0)))) [target_tm]⊢^{3}
      (Conf (true :: u) (ones5 ^ k +> ([1] +> r0))) :=
    chk 3 1 2 [] [0, 1, 1] [0, 1, 1] [] (data u) (ones5 ^ k +> ([1] +> r0))
      (cfg_headLeft_eq_headRight 1 0 [] [1, 1] (data u) (ones5 ^ k +> ([1] +> r0))) rfl (by decide)
  have h_pow_split : ones5 ^ (2 * p + 1) +> ([1] +> r0) =
      ones5 ^ (2 * p) +> (ones5 +> ([1] +> r0)) := by
    rw [Counter.pow_succ_right, append_assoc_blank]
  rw [h_pow_split] at h2 h3
  have h4 := push_ones5_pair p (true :: u) (ones5 +> ([1] +> r0))
  have h5 : (Conf (List.replicate (5 * p) false ++ (true :: u)) (ones5 +> ([1] +> r0)))
    [target_tm]⊢^{6}
      (Conf (List.replicate 3 false ++ (List.replicate (5 * p) false ++ (true :: u))) r0) :=
    chk 6 2 2 [0] [1, 1, 1, 1, 1, 1] [0, 1, 0, 1, 0, 1, 0] []
      (data (List.replicate (5 * p) false ++ (true :: u))) r0 rfl rfl (by decide)
  have h_rep : List.replicate 3 false ++ (List.replicate (5 * p) false ++ (true :: u)) =
      List.replicate (5 * p + 3) false ++ (true :: u) := by
    rw [← List.append_assoc, ← List.replicate_add, show 3 + 5 * p = 5 * p + 3 by omega]
  rw [h_rep] at h5
  exact ⟨5 + 5 * k + 3 + 10 * p + 6, by omega, ms_trans (ms_trans
    (ms_trans (ms_trans h1 h2) h3) h4) h5⟩

private theorem c1_pow2_overflow (k0 : ℕ) :
    let d := k0 + 1
    let w_inc := iterInc (2 ^ d - 1) (List.replicate (d + 1) false)
    if k0 % 2 = 0 then
      ∃ n, 18 ≤ n ∧
        (Conf (List.replicate d false) ([1] +> rdata (List.replicate d false ++ [true])))
          [target_tm]⊢^{n}
        (Conf (List.replicate (5 * (k0 / 2) + 2) false ++ true :: w_inc) default)
    else
      ∃ n, 18 ≤ n ∧
        (Conf (List.replicate d false) ([1] +> rdata (List.replicate d false ++ [true])))
          [target_tm]⊢^{n}
        (Conf (List.replicate (5 * (k0 / 2) + 4) false ++ true :: w_inc) ([1] +> default)) := by
  dsimp only
  set d := k0 + 1
  have hp := pow2_pos k0
  have hpd : 2 ^ d = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; omega
  have h_rem_f := remB_replicate_false d
  have h_rem_z0 : remB (true :: List.replicate k0 false) = 2 ^ d - 2 := by
    simp only [remB, remB_replicate_false]; omega
  have h_iter_z0 : iterInc (2 ^ d - 2) (true :: List.replicate k0 false)
    = List.replicate d true := by
    have := iterInc_remB_eq (true :: List.replicate k0 false)
    rw [h_rem_z0] at this; simpa [d] using this
  have h_rdata : [1] +> rdata (List.replicate d false ++ [true]) =
      rblock true +> rdataOn (List.replicate k0 false) ([0] +> ([1] +> default)) := by
    simpa only [d, rdata, rdataOn, zero4_default] using rdata_one_replicate_false_succ k0 []
  rw [h_rdata]
  rcases steps_inc_on (2 ^ d - 2) (List.replicate d false) (true :: List.replicate k0 false)
    ([0] +> ([1] +> default)) (by omega) (by omega) with ⟨n1, hn1, h1⟩
  rw [h_iter_z0] at h1
  have hw1 : 0 < remB (iterInc (2 ^ d - 2) (List.replicate d false)) := by
    rw [remB_iterInc _ _ (by omega)]; omega
  rcases step_inc_true (iterInc (2 ^ d - 2) (List.replicate d false)) d ([1] +> default) hw1 with
    ⟨n2, hn2, h2⟩
  have hw2_eq : incB (iterInc (2 ^ d - 2) (List.replicate d false)) = List.replicate d true := by
    have hstep : 2 ^ d - 1 = (2 ^ d - 2) + 1 := by omega
    have := iterInc_remB_eq (List.replicate d false)
    rw [h_rem_f, List.length_replicate, hstep, iterInc] at this
    exact this
  rw [hw2_eq] at h2
  have h_c0 : (Conf (List.replicate d true) (rdataOn (List.replicate d false) ([1, 1] +> default)))
      [target_tm]⊢^{1}
      (([0] +> data (List.replicate d true)) <{{3}}
        ([1, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([1, 1] +> default))) :=
    step_to_HL 2 3 0 1 [0, 0, 0, 0] ([0] +> data (List.replicate d true))
      (rdataOn (List.replicate k0 false) ([1, 1] +> default)) rfl
  rcases LOverflow_from_DL d ([1, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false)
    ([1, 1] +> default)) with
    ⟨n3, hn3, h3⟩
  have h4 := push_false_step (List.replicate d false)
    ([0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([1, 1] +> default))
  have h14 := ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h_c0) h3) h4
  have h_rep_d1 : false :: List.replicate d false = List.replicate (d + 1) false := rfl
  have h_sh4 : ([0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([1, 1] +> default)) =
      rdataOn (List.replicate k0 false) ([0] +> ([0, 0, 0, 1] +> ([1] +> default))) := by
    rw [zero4_rdataOn_replicate_false]; rfl
  rw [h_rep_d1, h_sh4] at h14
  have hrem_d1 : 2 ^ (k0 + 1) - 1 ≤ remB (List.replicate (d + 1) false) := by
    rw [remB_replicate_false, Nat.pow_succ]; omega
  rcases mode2_count k0 (List.replicate (d + 1) false) ([0, 0, 0,
    1] +> ([1] +> default)) hrem_d1 with
    ⟨n5, hn5, h5⟩
  set w_inc := iterInc (2 ^ d - 1) (List.replicate (d + 1) false)
  have h6 := R10001_core k0 w_inc ([1] +> default)
  have h16 := ms_trans (ms_trans h14 h5) h6
  split_ifs with heven
  · set q := k0 / 2
    have hkq : k0 = 2 * q := by omega
    have h7 : (Conf (true :: w_inc) (ones5 ^ k0 +> ([1, 1, 1, 1] +> default))) [target_tm]⊢^{10 * q}
        (Conf (List.replicate (5 * q) false ++ (true :: w_inc)) ([1, 1, 1, 1] +> default)) := by
      rw [hkq]; exact push_ones5_pair q (true :: w_inc) ([1, 1, 1, 1] +> default)
    have h8 : (Conf (List.replicate (5 * q) false ++ (true :: w_inc)) ([1, 1, 1, 1] +> default))
        [target_tm]⊢^{4}
        (Conf (List.replicate (5 * q + 2) false ++ (true :: w_inc)) default) := by
      have h8a : (Conf (List.replicate (5 * q) false ++ (true :: w_inc)) ([1, 1, 1, 1] +> default))
          [target_tm]⊢^{4}
          (Conf (List.replicate 2 false ++ (List.replicate (5 * q) false ++ (true :: w_inc)))
            default) :=
        chk 4 2 2 [0] [1, 1, 1, 1] [0, 1, 0, 1, 0] []
          (data (List.replicate (5 * q) false ++ (true :: w_inc))) default rfl rfl (by decide)
      have hrep : List.replicate 2 false ++ (List.replicate (5 * q) false ++ (true :: w_inc)) =
          List.replicate (5 * q + 2) false ++ (true :: w_inc) := by
        rw [← List.append_assoc, ← List.replicate_add, show 2 + 5 * q = 5 * q + 2 by omega]
      rw [hrep] at h8a; exact h8a
    exact ⟨n1 + n2 + 1 + n3 + 2 + n5 + (10 * k0 + 12) + 10 * q + 4, by omega,
      ms_trans (ms_trans h16 h7) h8⟩
  · set q := k0 / 2
    have hkq : k0 = 2 * q + 1 := by omega
    have h7 : (Conf (true :: w_inc) (ones5 ^ k0 +> ([1, 1, 1, 1] +> default))) [target_tm]⊢^{10 * q}
        (Conf (List.replicate (5 * q) false ++ (true :: w_inc)) (ones5 +>
          ([1, 1, 1, 1] +> default))) := by
      rw [hkq, Counter.pow_succ_right, append_assoc_blank]
      exact push_ones5_pair q (true :: w_inc) (ones5 +> ([1, 1, 1, 1] +> default))
    have h8 : (Conf (List.replicate (5 * q) false ++ (true :: w_inc))
        (ones5 +> ([1, 1, 1, 1] +> default))) [target_tm]⊢^{8}
        (Conf (List.replicate (5 * q + 4) false ++ (true :: w_inc)) ([1] +> default)) := by
      have h8a : (Conf (List.replicate (5 * q) false ++ (true :: w_inc))
          ([1, 1, 1, 1, 1, 1, 1, 1, 1] +> default)) [target_tm]⊢^{8}
          (Conf (List.replicate 4 false ++ (List.replicate (5 * q) false ++ (true :: w_inc)))
            ([1] +> default)) :=
        chk 8 2 2 [0] [1, 1, 1, 1, 1, 1, 1, 1, 1] [0, 1, 0, 1, 0, 1, 0, 1, 0] [1]
          (data (List.replicate (5 * q) false ++ (true :: w_inc))) default rfl rfl (by decide)
      have hrep : List.replicate 4 false ++ (List.replicate (5 * q) false ++ (true :: w_inc)) =
          List.replicate (5 * q + 4) false ++ (true :: w_inc) := by
        rw [← List.append_assoc, ← List.replicate_add, show 4 + 5 * q = 5 * q + 4 by omega]
      rw [hrep] at h8a; exact h8a
    exact ⟨n1 + n2 + 1 + n3 + 2 + n5 + (10 * k0 + 12) + 10 * q + 8, by omega,
      ms_trans (ms_trans h16 h7) h8⟩

/-! ## Section 4: Closure of `qa_1001`, `pad3`, `A1`, and `C1_R0` -/

private theorem ones5_comm_11 (k : ℕ) (L : zB) :
    [1, 1] +> (ones5 ^ k +> L) = ones5 ^ k +> ([1, 1] +> L) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Counter.pow_succ_list, append_assoc_blank, append_assoc_blank, ← ih]; rfl

private theorem ones5_comm_1 (k : ℕ) (r : zB) :
    [1] +> (ones5 ^ k +> r) = ones5 ^ k +> ([1] +> r) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Counter.pow_succ_list, append_assoc_blank, append_assoc_blank, ← ih]; rfl

private theorem qa_1001_even (q : ℕ) (w : List Bool) (r : zB) :
    (([1, 1, 1] +> (ones5 ^ (2 * q) +> ([0] +> data w))) {{0}}> ([1, 0, 0, 0, 0] +> r))
      [target_tm]⊢^{20 * q + 26}
      (([1, 1, 1, 0] +> data (true :: List.replicate (5 * q) false ++ (true :: w))) {{0}}>
        ([1] +> r)) := by
  have h1 : (([1, 1, 1] +> (ones5 ^ (2 * q) +> ([0] +> data w))) {{0}}> ([1, 0, 0, 0, 0] +> r))
      [target_tm]⊢^{9}
      (([1, 1] +> (ones5 ^ (2 * q) +> ([0] +> data w))) {{1}}> ([1, 1, 0, 0, 0, 1] +> r)) :=
    chk 9 0 1 [1, 1, 1] [1, 0, 0, 0, 0] [1, 1] [1, 1, 0, 0, 0, 1]
      (ones5 ^ (2 * q) +> ([0] +> data w)) r rfl rfl (by decide)
  rw [ones5_comm_11] at h1
  have h2 := b_sweep5_HR (2 * q) ([1, 1, 0] +> data w) ([1, 0, 0, 0, 1] +> r)
  have h3 : (([1, 1, 0] +> data w) {{1}}> ([1] +> (ones5 ^ (2 * q) +> ([1, 0, 0, 0, 1] +> r))))
      [target_tm]⊢^{6}
      (Conf (true :: w) ([1] +> (ones5 ^ (2 * q) +> ([1, 0, 0, 0, 1] +> r)))) :=
    chk 6 1 2 [1, 1, 0] [1] [0, 1, 1] [1] (data w) (ones5 ^ (2 * q) +> ([1, 0, 0, 0, 1] +> r))
      rfl rfl (by decide)
  have h_sh : ([1] +> (ones5 ^ (2 * q) +> ([1, 0, 0, 0, 1] +> r))) =
      ones5 ^ (2 * q) +> ([1, 1, 0, 0, 0, 1] +> r) := ones5_comm_1 (2 * q) ([1, 0, 0, 0, 1] +> r)
  rw [h_sh] at h2 h3
  have h4 := push_ones5_pair q (true :: w) ([1, 1, 0, 0, 0, 1] +> r)
  have h5 : (Conf (List.replicate (5 * q) false ++ (true :: w)) ([1, 1, 0, 0, 0, 1] +> r))
      [target_tm]⊢^{11}
      (([1, 1, 1, 0] +> data (true :: List.replicate (5 * q) false ++ (true :: w))) {{0}}>
        ([1] +> r)) :=
    chk 11 2 0 [0] [1, 1, 0, 0, 0, 1] [1, 1, 1, 0, 1, 1] [1]
      (data (List.replicate (5 * q) false ++ (true :: w))) r rfl rfl (by decide)
  have hall := ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5
  rw [show 9 + 5 * (2 * q) + 6 + 10 * q + 11 = 20 * q + 26 by ring] at hall
  exact hall

private theorem qa_1001_odd (q : ℕ) (w : List Bool) (r : zB) :
    (([1, 1, 1] +> (ones5 ^ (2 * q + 1) +> ([0] +> data w))) {{0}}> ([1, 0, 0, 0, 0] +> r))
      [target_tm]⊢^{20 * q + 40}
      (Conf (false :: true :: List.replicate (5 * q + 3) false ++ (true :: w)) ([1] +> r)) := by
  have h1 : (([1, 1, 1] +> (ones5 ^ (2 * q + 1) +> ([0] +> data w))) {{0}}> ([1, 0, 0, 0, 0] +> r))
      [target_tm]⊢^{9}
      (([1, 1] +> (ones5 ^ (2 * q + 1) +> ([0] +> data w))) {{1}}> ([1, 1, 0, 0, 0, 1] +> r)) :=
    chk 9 0 1 [1, 1, 1] [1, 0, 0, 0, 0] [1, 1] [1, 1, 0, 0, 0, 1]
      (ones5 ^ (2 * q + 1) +> ([0] +> data w)) r rfl rfl (by decide)
  rw [ones5_comm_11] at h1
  have h2 := b_sweep5_HR (2 * q + 1) ([1, 1, 0] +> data w) ([1, 0, 0, 0, 1] +> r)
  have h3 : (([1, 1, 0] +> data w) {{1}}> ([1] +> (ones5 ^ (2 * q + 1) +> ([1, 0, 0, 0, 1] +> r))))
      [target_tm]⊢^{6}
      (Conf (true :: w) ([1] +> (ones5 ^ (2 * q + 1) +> ([1, 0, 0, 0, 1] +> r)))) :=
    chk 6 1 2 [1, 1, 0] [1] [0, 1, 1] [1] (data w) (ones5 ^ (2 * q + 1) +> ([1, 0, 0, 0, 1] +> r))
      rfl rfl (by decide)
  have h_sh : ([1] +> (ones5 ^ (2 * q + 1) +> ([1, 0, 0, 0, 1] +> r))) =
      ones5 ^ (2 * q) +> (ones5 +> ([1, 1, 0, 0, 0, 1] +> r)) := by
    rw [ones5_comm_1, Counter.pow_succ_right, append_assoc_blank]; rfl
  rw [h_sh] at h2 h3
  have h4 := push_ones5_pair q (true :: w) (ones5 +> ([1, 1, 0, 0, 0, 1] +> r))
  have h5 : (Conf (List.replicate (5 * q) false ++ (true :: w))
      (ones5 +> ([1, 1, 0, 0, 0, 1] +> r))) [target_tm]⊢^{20}
      (Conf (false :: true :: (List.replicate 3 false ++ (List.replicate (5 * q) false
        ++ (true :: w))))
        ([1] +> r)) :=
    chk 20 2 2 [0] [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1] [0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0] [1]
      (data (List.replicate (5 * q) false ++ (true :: w))) r rfl rfl (by decide)
  have h_rep : List.replicate 3 false ++ (List.replicate (5 * q) false ++ (true :: w)) =
      List.replicate (5 * q + 3) false ++ (true :: w) := by
    rw [← List.append_assoc, ← List.replicate_add, show 3 + 5 * q = 5 * q + 3 by omega]
  rw [h_rep] at h5
  have hall := ms_trans (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) h5
  rw [show 9 + 5 * (2 * q + 1) + 6 + 10 * q + 20 = 20 * q + 40 by ring] at hall
  exact hall

private theorem pad3_to_qa1001 (r0 : ℕ) (w z_rest : List Bool)
    (hrem : 2 ^ (r0 + 1) - 1 ≤ remB w) :
    ∃ n, 9 ≤ n ∧
      (Conf w ([0, 0, 0] +> rdata (List.replicate r0 false ++ (true :: z_rest)))) [target_tm]⊢^{n}
      (([1, 1, 1] +> (ones5 ^ r0 +> ([0] +> data (iterInc (2 ^ (r0 + 1) - 1) w)))) {{0}}>
        ([1, 0, 0, 0, 0] +> rdata z_rest)) := by
  have h_eq : ([0, 0, 0] +> rdata (List.replicate r0 false ++ (true :: z_rest))) =
      rdataOn (List.replicate r0 false) ([0] +> ([0, 0, 1] +> ([0, 0, 0, 0] +> rdata z_rest))) := by
    rw [rdata, rdataOn_append, zero3_rdataOn_replicate_false]; rfl
  rw [h_eq]
  rcases mode2_count r0 w ([0, 0, 1] +> ([0, 0, 0, 0] +> rdata z_rest)) hrem with ⟨n1, hn1, h1⟩
  set w_fin := iterInc (2 ^ (r0 + 1) - 1) w
  have h2 := d_scan_true r0 ([0] +> data w_fin) ([1] +> ([0, 0, 1] +>
    ([0, 0, 0, 0] +> rdata z_rest)))
  have h3 : ((ones5 ^ r0 +> ([0] +> data w_fin)) {{2}}> ([1, 0, 0,
    1] +> ([0, 0, 0, 0] +> rdata z_rest)))
      [target_tm]⊢^{3}
      (([1, 1, 1] +> (ones5 ^ r0 +> ([0] +> data w_fin))) {{0}}> ([1, 0, 0, 0,
        0] +> rdata z_rest)) :=
    chk 3 2 0 [] [1, 0, 0, 1] [1, 1, 1] [1]
      (ones5 ^ r0 +> ([0] +> data w_fin)) ([0, 0, 0, 0] +> rdata z_rest) rfl rfl (by decide)
  exact ⟨n1 + 5 * r0 + 3, by omega, ms_trans (ms_trans h1 h2) h3⟩

private theorem validC1Tail_of_strong (w z : List Bool) (hz_trim : trimB z = z)
    (hlen : z.length + 1 ≤ w.length) (hrem : 2 ^ (z.length + 1) ≤ remB w) :
    ValidC1Tail w.length (remB w) z := by
  refine ⟨by omega, ?_⟩
  cases z with
  | nil => trivial
  | cons b zt =>
      cases b
      · have hne : trimB (false :: zt) ≠ [] := by rw [hz_trim]; simp
        rcases trimB_ne_nil_exists_true (false :: zt) hne with ⟨d, z3, hdz, hz3_trim⟩
        rw [hz_trim] at hdz
        have hd_pos : 1 ≤ d := by
          cases d with
          | zero => simp at hdz
          | succ _ => omega
        have hsp : splitLeadingFalse (false :: zt) = (d, z3) := by
          rw [hdz, splitLeadingFalse_spec]
        have hzlen : (false :: zt).length = d + 1 + z3.length := by
          rw [hdz, List.length_append, List.length_replicate, List.length_cons]; omega
        simp only [hsp]
        left
        have hpow : 2 ^ (d + 1 + z3.length + 1) = 2 ^ (d + 2) * 2 ^ z3.length := by
          rw [show d + 1 + z3.length + 1 = (d + 2) + z3.length by omega, Nat.pow_add]
        have hpz := pow2_pos z3.length
        have hpd := pow2_pos d
        have hpd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        have hpd2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        rw [hzlen, hpow] at hrem
        have hrem_ge : 2 ^ (d + 2) * 1 ≤ 2 ^ (d + 2) * 2 ^ z3.length := Nat.mul_le_mul_left _ hpz
        have hrem_d : 2 ^ (d + 1) ≤ remB w := by omega
        have h_sub : 2 ^ (d + 1) * 2 ^ z3.length ≤ remB w - (2 ^ (d + 1) - 2) := by
          have : 2 ^ (d + 2) * 2 ^ z3.length = 2 ^ (d + 1) * 2 ^ z3.length
            + 2 ^ (d + 1) * 2 ^ z3.length := by
            rw [hpd2]; ring
          have : 2 ^ (d + 1) * 1 ≤ 2 ^ (d + 1) * 2 ^ z3.length := Nat.mul_le_mul_left _ hpz
          omega
        have h1z : 1 * 2 ^ z3.length ≤ 2 ^ (d + 1) * 2 ^ z3.length :=
          Nat.mul_le_mul_right _ (by omega)
        refine ⟨by omega, by omega, by omega⟩
      · simp only [List.length_cons] at hlen hrem
        have hpz := pow2_pos zt.length
        have : 2 ^ (zt.length + 1 + 1) = 4 * 2 ^ zt.length := by
          rw [Nat.pow_succ, Nat.pow_succ]; ring
        rw [this] at hrem
        exact ⟨by omega, by omega⟩

private theorem resolveA1_sound : ∀ (fuel : ℕ) (w z : List Bool),
    (trimB z).length < fuel →
    (trimB z).length + 1 ≤ w.length →
    2 ^ (trimB z).length ≤ remB w →
    ValidState (resolveA1 fuel w z) ∧
      ∃ n, (([1, 1, 1, 0] +> data w) {{0}}> ([1] +> rdata z)) [target_tm]⊢^{n}
        evalCfg (resolveA1 fuel w z)
  | 0, _, _, hfuel, _, _ => by omega
  | fuel + 1, w, z, hfuel, hlen, hrem => by
      rw [← rdata_trimB z]
      have htz_idem : trimB (trimB z) = trimB z := trimB_idem z
      generalize hz_eq : trimB z = zt at hfuel hlen hrem htz_idem ⊢
      dsimp only [resolveA1]
      rw [hz_eq]
      cases zt with
      | nil =>
          refine ⟨⟨w, rfl, Or.inr (Or.inl rfl)⟩, 0, ?_⟩
          rw [evalCfg_A0, eL_encZDataL]
          change (([1, 1, 1, 0] +> data w) {{0}}> ([1] +> default)) [target_tm]⊢^{0}
            (([1, 1, 1, 0] +> data w) {{0}}> ([1, 0, 0, 0, 0] +> default))
          have h10 : ([1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = [1] +> default := by
            change (1 : Fin 2) >> ([0, 0, 0, 0] +> default) = (1 : Fin 2) >> default
            rw [zero4_default]
          rw [h10]; rfl
      | cons b1 rest1 =>
          cases b1 with
          | true =>
              dsimp only
              have htail_trim : trimB rest1 = rest1 := by
                rw [trimB_cons_true] at htz_idem; injection htz_idem
              cases hrt : encRDataR rest1 with
              | nil =>
                  have hnil : rest1 = [] := by
                    have := (encRDataR_eq_nil_iff rest1).mp hrt
                    rw [htail_trim] at this; exact this
                  subst hnil
                  dsimp only [encRDataR]
                  refine ⟨⟨w, rfl, Or.inr (Or.inr (Or.inl rfl))⟩, 0, ?_⟩
                  rw [evalCfg_A0, eL_encZDataL]
                  change (([1, 1, 1, 0] +> data w) {{0}}> ([1, 1, 0, 0, 0, 0] +> default))
                    [target_tm]⊢^{0}
                    (([1, 1, 1, 0] +> data w) {{0}}> ([1, 1] +> default))
                  have h11 : ([1, 1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = [1,
                    1] +> default := by
                    change (1 : Fin 2) >> ((1 : Fin 2) >> ([0, 0, 0, 0] +> default)) = _
                    rw [zero4_default]; rfl
                  rw [h11]; rfl
              | cons f r =>
                  have hne : rest1 ≠ [] := fun h0 => by subst h0; simp [encRDataR] at hrt
                  refine ⟨⟨w, rfl, Or.inr (Or.inr (Or.inr ⟨rest1, htail_trim, hne,
                    congrArg ((.R2, 0) :: (.Rz4, 0) :: ·) hrt.symm⟩))⟩, 0, ?_⟩
                  rw [evalCfg_A0, eL_encZDataL]
                  change (([1, 1, 1, 0] +> data w) {{0}}> ([1, 1, 0, 0, 0, 0] +> rdata rest1))
                    [target_tm]⊢^{0}
                    (([1, 1, 1, 0] +> data w) {{0}}> ([1, 1, 0, 0, 0, 0] +> eR (f :: r)))
                  rw [← hrt, eR_encRDataR]; rfl
          | false =>
              cases rest1 with
              | nil => simp [trimB] at htz_idem
              | cons b2 rest2 =>
                  cases b2 with
                  | true =>
                      -- k = 1!
                      have htail_trim : trimB rest2 = rest2 := by
                        rw [trimB_cons_false_ne_nil (by rw [trimB_cons_true]; simp),
                          trimB_cons_true] at htz_idem
                        injection htz_idem with _ h2; injection h2
                      have hstep : (([1, 1, 1, 0] +> data w) {{0}}>
                        ([1] +> rdata (false :: true :: rest2)))
                          [target_tm]⊢^{58}
                          (([1, 1, 1, 0] +> data ([false, false, true, true, true] ++ w)) {{0}}>
                            ([1] +> rdata rest2)) :=
                        chk 58 0 0 [1, 1, 1, 0] [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
                          [1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] [1]
                          (data w) (rdata rest2) rfl rfl (by decide)
                      simp only [List.length_cons] at hfuel hlen hrem
                      have hpow : 2 ^ (rest2.length + 1 + 1) = 4 * 2 ^ rest2.length := by
                        rw [Nat.pow_succ, Nat.pow_succ]; ring
                      rw [hpow] at hrem
                      have hrem' : 2 ^ (trimB rest2).length ≤ remB
                        ([false, false, true, true, true] ++ w) := by
                        rw [htail_trim, remB_append];
                        simp only [remB, List.length_cons, List.length_nil]
                        omega
                      have ih := resolveA1_sound fuel ([false, false, true, true, true] ++ w) rest2
                        (by rw [htail_trim]; omega)
                        (by
                          rw [htail_trim];
                          simp only [List.length_append, List.length_cons, List.length_nil]; omega)
                        hrem'
                      exact ⟨ih.1, let ⟨n, hn⟩ := ih.2; ⟨58 + n, ms_trans hstep hn⟩⟩
                  | false =>
                      cases rest2 with
                      | nil => simp [trimB] at htz_idem
                      | cons b3 rest3 =>
                          cases b3 with
                          | true =>
                              -- k = 2!
                              have htail_trim : trimB rest3 = rest3 := by
                                rw [trimB_cons_false_ne_nil (by
                                  rw [trimB_cons_false_ne_nil (by
                                    rw [trimB_cons_true]; simp)]; simp),
                                  trimB_cons_false_ne_nil (by rw [trimB_cons_true]; simp),
                                  trimB_cons_true] at htz_idem
                                injection htz_idem with _ h2; injection h2 with _ h3; injection h3
                              set w' := [true, true, false, true, true, true, true] ++ w
                              have hstep : (([1, 1, 1, 0] +> data w) {{0}}>
                                  ([1] +> rdata (false :: false :: true :: rest3)))
                                    [target_tm]⊢^{61}
                                  (Conf w' (rdata (true :: rest3))) :=
                                chk 61 0 2 [1, 1, 1, 0]
                                  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
                                  [0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] [1, 0, 0, 0, 0]
                                  (data w) (rdata rest3) rfl rfl (by decide)
                              refine ⟨Or.inr (Or.inr (Or.inr ⟨w', true :: rest3, rfl,
                                by rw [trimB_cons_true, htail_trim], rfl, ?_, ?_⟩)), 61, ?_⟩
                              · simp only [w', List.length_append, List.length_cons,
                                  List.length_nil];
                                omega
                              · simp only [List.length_cons] at hlen
                                have hv := valB_lt (true :: rest3)
                                have hr := remB_le w'
                                have hlw' : w'.length = 7 + w.length := by
                                  simp [w']; omega
                                have hpow_le : 2 ^ (true :: rest3).length ≤ 2 ^ w'.length := by
                                  apply Nat.pow_le_pow_right (by decide)
                                  simp only [List.length_cons, hlw']; omega
                                rw [Nat.pow_succ]
                                omega
                              · rw [evalCfg_C, eL_encZDataL, eR_encRDataR]; exact hstep
                          | false =>
                              cases rest3 with
                              | nil => simp [trimB] at htz_idem
                              | cons b4 rest4 =>
                                  cases b4 with
                                  | true =>
                                      -- k = 3!
                                      have htail_trim : trimB rest4 = rest4 := by
                                        have hne3 : trimB (true :: rest4) ≠ [] := by
                                          rw [trimB_cons_true]; simp
                                        have hne2 : trimB (false :: true :: rest4) ≠ [] := by
                                          rw [trimB_cons_false_ne_nil hne3]; simp
                                        have hne1 : trimB (false :: false :: true :: rest4)
                                          ≠ [] := by
                                          rw [trimB_cons_false_ne_nil hne2]; simp
                                        rw [trimB_cons_false_ne_nil hne1,
                                          trimB_cons_false_ne_nil hne2,
                                          trimB_cons_false_ne_nil hne3, trimB_cons_true] at htz_idem
                                        injection htz_idem with _ h2; injection h2 with _ h3
                                        injection h3 with _ h4; injection h4
                                      have hsp := splitLeadingTrue_spec rest4
                                      set d := (splitLeadingTrue rest4).1
                                      set tail' := (splitLeadingTrue rest4).2
                                      change rest4 = List.replicate d true ++ tail' ∧
                                        (tail' = [] ∨ ∃ t, tail' = false :: t) at hsp
                                      set r0 := d + 1
                                      set z_rest := tail'.tail
                                      set w_mid := [false, true, true, true, true, true, true, true]
                                        ++ w
                                      have h82 : (([1, 1, 1, 0] +> data w) {{0}}>
                                          ([1] +> rdata (false :: false :: false :: true :: rest4)))
                                            [target_tm]⊢^{82}
                                          (([1, 1, 1, 0] +> data ([true, false, true, true, true,
                                            true, true, true] ++ w))
                                            {{2}}> rdata (true :: rest4)) :=
                                        chk 82 0 2 [1, 1, 1, 0]
                                          [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
                                            0, 0]
                                          [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
                                            1]
                                          [1, 0, 0, 0, 0]
                                          (data w) (rdata rest4) rfl rfl (by decide)
                                      have hr4_rdata : rdata (true :: rest4) =
                                          rdataOn (List.replicate r0 true)
                                            (rdataOn tail' default) := by
                                        have hr4_eq : true :: rest4 = List.replicate r0 true
                                          ++ tail' := by
                                          change true :: rest4 = true :: List.replicate d true
                                            ++ tail'
                                          exact congrArg (List.cons true) hsp.1
                                        rw [hr4_eq, rdata, rdataOn_append]
                                      rw [hr4_rdata] at h82
                                      have h_tail'_0 : rdataOn tail' default
                                        = [0] +> ([0, 0, 0, 0] +> rdata z_rest) := by
                                        rcases hsp.2 with ht_nil | ⟨t'', ht_cons⟩
                                        · simp only [z_rest, ht_nil, List.tail_nil, rdata, rdataOn]
                                          exact zero5_default.symm
                                        · simp only [z_rest, ht_cons, List.tail_cons, rdata,
                                            rdataOn, rblock, rd0]
                                          rfl
                                      rw [h_tail'_0] at h82
                                      have h_de := de_scan_true r0
                                        ([1, 1, 1, 0] +> data ([true, false, true, true, true, true,
                                          true, true] ++ w))
                                        ([0, 0, 0, 0] +> rdata z_rest)
                                      have h_turn : (([1, 1, 1, 0] +>
                                          data ([true, false, true, true, true, true, true, true]
                                            ++ w)) <{{3}}
                                          (rdataOn (List.replicate r0 false)
                                            ([1] +> ([0, 0, 0, 0] +> rdata z_rest))))
                                          [target_tm]⊢^{12}
                                          (Conf w_mid ([0, 0, 0] +> rdata
                                            (List.replicate r0 false ++ (true :: z_rest)))) := by
                                        have h_r_eq : rdataOn (List.replicate r0 false)
                                          ([1] +> ([0, 0, 0, 0] +> rdata z_rest)) =
                                            rdata (List.replicate r0 false ++ (true :: z_rest)) :=
                                          (rdataOn_append (List.replicate r0 false)
                                            (true :: z_rest) default).symm
                                        rw [h_r_eq]
                                        exact chk 12 3 2 [1, 1, 0, 1, 1, 1, 0] [1] [0, 1, 0, 1,
                                          1] [0, 0, 0]
                                          (data ([true, true, true, true, true, true] ++ w))
                                          (rdata (List.replicate r0 false ++ (true :: z_rest)))
                                          (cfg_headLeft_eq_headRight 3 1 [1, 1, 0, 1, 1, 1,
                                            0] [] _ _) rfl (by decide)
                                      -- Arithmetic for pad3!
                                      have hz_rest_trim : trimB z_rest = z_rest := by
                                        rw [hsp.1, trimB_replicate_true] at htail_trim
                                        have ht'_trim : trimB tail' = tail' := by
                                          exact List.append_cancel_left htail_trim
                                        rcases hsp.2 with ht_nil | ⟨t'', ht_cons⟩
                                        · simp only [z_rest, ht_nil, List.tail_nil]; rfl
                                        · rw [ht_cons] at ht'_trim
                                          have hne : trimB t'' ≠ [] := by
                                            intro h0; simp [trimB, h0] at ht'_trim
                                          rw [trimB_cons_false_ne_nil hne] at ht'_trim
                                          have h2 : trimB t'' = t'' := (List.cons.inj ht'_trim).2
                                          have hzr : z_rest = t'' := by
                                            simp only [z_rest, ht_cons, List.tail_cons]
                                          rw [hzr]; exact h2
                                      have hr4_len : rest4.length = d + tail'.length := by
                                        rw [hsp.1, List.length_append, List.length_replicate]
                                      have hzrest_le : z_rest.length ≤ tail'.length := by
                                        simp only [z_rest, List.length_tail]; omega
                                      have hrem_mid : remB w_mid = 256 * remB w + 1 := by
                                        simp only [w_mid, List.cons_append, List.nil_append, remB];
                                        ring
                                      have hlen_mid : w_mid.length = 8 + w.length := by
                                        simp only [w_mid, List.length_append, List.length_cons,
                                          List.length_nil]
                                      have h_r0_z_le : r0 + 1 + z_rest.length ≤
                                          (false :: false :: false :: true :: rest4).length := by
                                        simp only [List.length_cons, hr4_len, r0]; omega
                                      have hpow_z_ge : 2 ^ (r0 + 1 + z_rest.length) ≤
                                          2 ^ (false :: false :: false :: true :: rest4).length :=
                                        Nat.pow_le_pow_right (by decide) h_r0_z_le
                                      have hpow_split : 2 ^ (r0 + 1 + z_rest.length) =
                                          2 ^ (r0 + 1) * 2 ^ z_rest.length :=
                                            Nat.pow_add 2 (r0 + 1) z_rest.length
                                      have hp_zrest := pow2_pos z_rest.length
                                      have h_r0_le : 2 ^ (r0 + 1) - 1 ≤ remB w_mid := by
                                        have : 2 ^ (r0 + 1) * 1 ≤ 2 ^
                                          (r0 + 1) * 2 ^ z_rest.length :=
                                          Nat.mul_le_mul_left _ hp_zrest
                                        omega
                                      rcases pad3_to_qa1001 r0 w_mid z_rest h_r0_le with ⟨np, _,
                                        hpad⟩
                                      set w_fin := iterInc (2 ^ (r0 + 1) - 1) w_mid
                                      have hw_fin_len : w_fin.length = w_mid.length :=
                                        length_iterInc _ _
                                      have hw_fin_rem : remB w_fin
                                        = remB w_mid - (2 ^ (r0 + 1) - 1) :=
                                        remB_iterInc _ _ h_r0_le
                                      have h_wfin_ge : 2 ^ z_rest.length ≤ remB w_fin := by
                                        have h2r : 2 ≤ 2 ^ (r0 + 1) := by
                                          rw [Nat.pow_succ]; have := pow2_pos r0; omega
                                        have : 2 ^ (r0 + 1) * 1 ≤ 2 ^
                                          (r0 + 1) * 2 ^ z_rest.length :=
                                          Nat.mul_le_mul_left _ hp_zrest
                                        have : 1 * 2 ^ z_rest.length
                                          ≤ 2 ^ (r0 + 1) * 2 ^ z_rest.length :=
                                          Nat.mul_le_mul_right _ (by omega)
                                        omega
                                      have h_to_qa := ms_trans (ms_trans
                                        (ms_trans h82 h_de) h_turn) hpad
                                      dsimp only
                                      split_ifs with heven
                                      · change r0 % 2 = 0 at heven
                                        set q := r0 / 2
                                        have hr0q : r0 = 2 * q := by omega
                                        rw [hr0q] at h_to_qa
                                        have hqa := qa_1001_even q w_fin (rdata z_rest)
                                        set w_a1 := true :: List.replicate (5 * q) false
                                          ++ (true :: w_fin)
                                        have hrem_a1 : 2 ^ (trimB z_rest).length ≤ remB w_a1 := by
                                          rw [hz_rest_trim]
                                          simp only [w_a1, List.cons_append, remB, remB_append,
                                            List.length_replicate, remB_replicate_false]
                                          have hpq := pow2_pos (5 * q)
                                          have : 1 * (2 * remB w_fin)
                                            ≤ 2 ^ (5 * q) * (2 * remB w_fin) :=
                                            Nat.mul_le_mul_right _ hpq
                                          omega
                                        have ih := resolveA1_sound fuel w_a1 z_rest
                                          (by
                                            rw [hz_rest_trim];
                                            simp only [List.length_cons, hr4_len] at hfuel; omega)
                                          (by
                                            rw [hz_rest_trim];
                                            simp only [w_a1, List.cons_append, List.length_cons,
                                              List.length_append, List.length_replicate,
                                              hw_fin_len, hlen_mid]
                                            simp only [List.length_cons, hr4_len] at hlen; omega)
                                          hrem_a1
                                        exact ⟨ih.1, let ⟨n, hn⟩ :=
                                          ih.2; ⟨_, ms_trans (ms_trans h_to_qa hqa) hn⟩⟩
                                      · change ¬ r0 % 2 = 0 at heven
                                        set q := r0 / 2
                                        have hr0q : r0 = 2 * q + 1 := by omega
                                        rw [hr0q] at h_to_qa
                                        have hqa := qa_1001_odd q w_fin (rdata z_rest)
                                        set w_c1 := false :: true
                                          :: List.replicate (5 * q + 3) false ++ (true :: w_fin)
                                        have hrem_c1 : 2 ^ (z_rest.length + 1) ≤ remB w_c1 := by
                                          simp only [w_c1, List.cons_append, remB, remB_append,
                                            List.length_replicate, remB_replicate_false]
                                          have hpq := pow2_pos (5 * q + 3)
                                          have : 1 * (2 * remB w_fin)
                                            ≤ 2 ^ (5 * q + 3) * (2 * remB w_fin) :=
                                            Nat.mul_le_mul_right _ hpq
                                          rw [Nat.pow_succ]; omega
                                        have hlen_c1 : z_rest.length + 1 ≤ w_c1.length := by
                                          simp only [w_c1, List.cons_append, List.length_cons,
                                            List.length_append,
                                            List.length_replicate, hw_fin_len, hlen_mid]
                                          simp only [List.length_cons, hr4_len] at hlen; omega
                                        refine ⟨Or.inr ⟨w_c1, z_rest, rfl, hz_rest_trim, rfl,
                                          validC1Tail_of_strong w_c1 z_rest hz_rest_trim hlen_c1
                                            hrem_c1⟩,
                                          82 + (10 * (2 * q + 1) + 1) + 12 + np + (20 * q + 40), ?_⟩
                                        rw [evalCfg_C1, eL_encZDataL, eR_encRDataR]
                                        exact ms_trans h_to_qa hqa
                                  | false =>
                                      -- k >= 4!
                                      have htail_trim : trimB rest4 = rest4 := by
                                        have hne4 : trimB rest4 ≠ [] := by
                                          intro h0
                                          have : trimB (false :: false :: false :: false :: rest4)
                                            = [] := by
                                            simp [trimB, h0]
                                          rw [this] at htz_idem; nomatch htz_idem
                                        have hne3 : trimB (false :: rest4) ≠ [] := by
                                          rw [trimB_cons_false_ne_nil hne4]; simp
                                        have hne2 : trimB (false :: false :: rest4) ≠ [] := by
                                          rw [trimB_cons_false_ne_nil hne3]; simp
                                        have hne1 : trimB (false :: false :: false :: rest4)
                                          ≠ [] := by
                                          rw [trimB_cons_false_ne_nil hne2]; simp
                                        rw [trimB_cons_false_ne_nil hne1,
                                          trimB_cons_false_ne_nil hne2,
                                          trimB_cons_false_ne_nil hne3,
                                            trimB_cons_false_ne_nil hne4] at htz_idem
                                        injection htz_idem with _ h2; injection h2 with _ h3
                                        injection h3 with _ h4; injection h4
                                      have hstep : (([1, 1, 1, 0] +> data w) {{0}}>
                                          ([1] +> rdata (false :: false :: false :: false
                                            :: rest4))) [target_tm]⊢^{130}
                                          (([1, 1, 1, 0] +> data (List.replicate 10 true ++ w))
                                            {{0}}>
                                            ([1] +> rdata rest4)) :=
                                        chk 130 0 0 [1, 1, 1, 0]
                                          [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                            0, 0]
                                          [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
                                            1, 1, 1, 1, 1] [1]
                                          (data w) (rdata rest4) rfl rfl (by decide)
                                      simp only [List.length_cons] at hfuel hlen hrem
                                      have hpow : 2 ^ (rest4.length + 1 + 1 + 1 + 1)
                                        = 16 * 2 ^ rest4.length := by
                                        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ];
                                        ring
                                      rw [hpow] at hrem
                                      have hrem' : 2 ^ (trimB rest4).length
                                        ≤ remB (List.replicate 10 true ++ w) := by
                                        rw [htail_trim, remB_append, List.length_replicate,
                                          remB_replicate_true]
                                        omega
                                      have ih := resolveA1_sound fuel
                                        (List.replicate 10 true ++ w) rest4
                                        (by rw [htail_trim]; omega)
                                        (by
                                          rw [htail_trim];
                                          simp only [List.length_append, List.length_replicate];
                                          omega)
                                        hrem'
                                      exact ⟨ih.1, let ⟨n, hn⟩ :=
                                        ih.2; ⟨130 + n, ms_trans hstep hn⟩⟩

private theorem resolvePad3_sound (w : List Bool) (r0 : ℕ) (z_rest : List Bool)
    (hz_trim : trimB z_rest = z_rest)
    (hlen : r0 + 1 + z_rest.length + 1 ≤ w.length)
    (hrem : 2 ^ (r0 + 1 + z_rest.length) ≤ remB w) :
    ValidState (resolvePad3 w r0 z_rest) ∧
      ∃ n, 9 ≤ n ∧
        (Conf w ([0, 0, 0] +> rdata (List.replicate r0 false ++ (true :: z_rest)))) [target_tm]⊢^{n}
        evalCfg (resolvePad3 w r0 z_rest) := by
  have hpow : 2 ^ (r0 + 1 + z_rest.length) = 2 ^ (r0 + 1) * 2 ^ z_rest.length :=
    Nat.pow_add 2 (r0 + 1) z_rest.length
  have hpz := pow2_pos z_rest.length
  have hpr0 := pow2_pos r0
  have h2r0 : 2 ≤ 2 ^ (r0 + 1) := by rw [Nat.pow_succ]; omega
  rw [hpow] at hrem
  have hle_r0 : 2 ^ (r0 + 1) - 1 ≤ remB w := by
    have : 2 ^ (r0 + 1) * 1 ≤ 2 ^ (r0 + 1) * 2 ^ z_rest.length := Nat.mul_le_mul_left _ hpz
    omega
  rcases pad3_to_qa1001 r0 w z_rest hle_r0 with ⟨np, hnp, hpad⟩
  set w_fin := iterInc (2 ^ (r0 + 1) - 1) w
  have hw_fin_len : w_fin.length = w.length := length_iterInc _ _
  have hw_fin_rem : remB w_fin = remB w - (2 ^ (r0 + 1) - 1) := remB_iterInc _ _ hle_r0
  have h_wfin_ge : 2 ^ z_rest.length ≤ remB w_fin := by
    have h1 : 2 * 2 ^ z_rest.length ≤ 2 ^ (r0 + 1) * 2 ^ z_rest.length :=
      Nat.mul_le_mul_right _ h2r0
    have h2 : 2 ^ (r0 + 1) * 1 ≤ 2 ^ (r0 + 1) * 2 ^ z_rest.length := Nat.mul_le_mul_left _ hpz
    have h3 : 2 ^ (r0 + 1) * (2 ^ z_rest.length - 1) =
        2 ^ (r0 + 1) * 2 ^ z_rest.length - 2 ^ (r0 + 1) * 1 := Nat.mul_sub_left_distrib _ _ _
    have h4 : 2 * (2 ^ z_rest.length - 1) ≤ 2 ^ (r0 + 1) * (2 ^ z_rest.length - 1) :=
      Nat.mul_le_mul_right _ h2r0
    omega
  dsimp only [resolvePad3]
  split_ifs with heven
  · set q := r0 / 2
    have hr0q : r0 = 2 * q := by omega
    rw [hr0q] at hpad
    have hqa := qa_1001_even q w_fin (rdata z_rest)
    set w_a1 := true :: List.replicate (5 * q) false ++ (true :: w_fin)
    have hrem_a1 : 2 ^ (trimB z_rest).length ≤ remB w_a1 := by
      rw [hz_trim]
      simp only [w_a1, List.cons_append, remB, remB_append, List.length_replicate,
        remB_replicate_false]
      have hpq := pow2_pos (5 * q)
      have : 1 * (2 * remB w_fin) ≤ 2 ^ (5 * q) * (2 * remB w_fin) := Nat.mul_le_mul_right _ hpq
      omega
    have ha1 := resolveA1_sound (z_rest.length + 1) w_a1 z_rest
      (by rw [hz_trim]; omega)
      (by rw [hz_trim]; simp only [w_a1, List.cons_append, List.length_cons, List.length_append,
            List.length_replicate, hw_fin_len]; omega)
      hrem_a1
    refine ⟨ha1.1, let ⟨n, hn⟩ := ha1.2; ⟨np + (20 * q + 26) + n, by omega, ?_⟩⟩
    rw [hr0q]; exact ms_trans (ms_trans hpad hqa) hn
  · set q := r0 / 2
    have hr0q : r0 = 2 * q + 1 := by omega
    rw [hr0q] at hpad
    have hqa := qa_1001_odd q w_fin (rdata z_rest)
    set w_c1 := false :: true :: List.replicate (5 * q + 3) false ++ (true :: w_fin)
    have hrem_c1 : 2 ^ (z_rest.length + 1) ≤ remB w_c1 := by
      simp only [w_c1, List.cons_append, remB, remB_append, List.length_replicate,
        remB_replicate_false]
      have hpq := pow2_pos (5 * q + 3)
      have : 1 * (2 * remB w_fin) ≤ 2 ^ (5 * q + 3) * (2 * remB w_fin) := Nat.mul_le_mul_right _ hpq
      rw [Nat.pow_succ]; omega
    have hlen_c1 : z_rest.length + 1 ≤ w_c1.length := by
      simp only [w_c1, List.cons_append, List.length_cons, List.length_append,
        List.length_replicate, hw_fin_len]; omega
    refine ⟨Or.inr ⟨w_c1, z_rest, rfl, hz_trim, rfl,
      validC1Tail_of_strong w_c1 z_rest hz_trim hlen_c1 hrem_c1⟩,
      np + (20 * q + 40), by omega, ?_⟩
    rw [evalCfg_C1, eL_encZDataL, eR_encRDataR, hr0q]
    exact ms_trans hpad hqa

private theorem resolveC1R0_sound (w : List Bool) (k0 : ℕ) (z3 : List Bool)
    (hcond :
      ((k0 + 1 + (trimB z3).length ≤ w.length ∧ 2 ^ (k0 + 2) - 2 ≤ remB w ∧
        2 ^ (trimB z3).length ≤ 2 * (remB w - (2 ^ (k0 + 2) - 2))) ∨
      (trimB z3 = [] ∧ k0 + 1 = w.length ∧ remB w = 2 ^ w.length - 1))) :
    ValidState (resolveC1R0 w k0 z3) ∧
      ∃ n, 12 ≤ n ∧
        (Conf w ([1] +> rdata (List.replicate (k0 + 1) false ++ (true :: z3)))) [target_tm]⊢^{n}
        evalCfg (resolveC1R0 w k0 z3) := by
  have hr_eq : rdata (List.replicate (k0 + 1) false ++ (true :: z3)) =
      rdata (List.replicate (k0 + 1) false ++ (true :: trimB z3)) := by
    rw [← rdata_trimB (List.replicate (k0 + 1) false ++ (true :: z3)),
      trimB_replicate_false_cons_true, ← rdata_trimB]
  rw [hr_eq]
  have hz3_idem : trimB (trimB z3) = trimB z3 := trimB_idem z3
  dsimp only [resolveC1R0]
  generalize hz3t_eq : trimB z3 = z3t at hcond hz3_idem ⊢
  by_cases hpow2 : (z3t.isEmpty && allFalse w && decide (k0 + 1 = w.length)) = true
  · simp only [hpow2, ↓reduceIte]
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hpow2
    rcases hpow2 with ⟨⟨hz3_nil, hallF⟩, hdw⟩
    subst hz3_nil
    have hw_rep : w = List.replicate (k0 + 1) false := by
      have h := (allFalse_iff w).mp hallF
      rw [← hdw] at h; exact h
    rw [hw_rep]
    have hov := c1_pow2_overflow k0
    dsimp only at hov
    rw [show k0 + 1 - 1 = k0 by omega]
    split_ifs at hov ⊢ with heven
    · rcases hov with ⟨n, hn, hrun⟩
      set w' := List.replicate (5 * (k0 / 2) + 2) false ++
        true :: iterInc (2 ^ (k0 + 1) - 1) (List.replicate (k0 + 1 + 1) false)
      refine ⟨Or.inr (Or.inr (Or.inr ⟨w', [], rfl, rfl, rfl, ?_, ?_⟩)), n, by omega, ?_⟩
      · simp [w']; omega
      · have hr := remB_le w'
        have hp := pow2_pos w'.length
        simp only [valB, Nat.pow_succ]; omega
      · rw [evalCfg_C, eL_encZDataL]; exact hrun
    · rcases hov with ⟨n, hn, hrun⟩
      set w' := List.replicate (5 * (k0 / 2) + 4) false ++
        true :: iterInc (2 ^ (k0 + 1) - 1) (List.replicate (k0 + 1 + 1) false)
      refine ⟨Or.inr ⟨w', [], rfl, rfl, rfl, ⟨by simp [w']; omega, trivial⟩⟩, n, by omega, ?_⟩
      rw [evalCfg_C1, eL_encZDataL]; exact hrun
  · simp only [hpow2, Bool.false_eq_true, ↓reduceIte]
    have hsub1 : k0 + 1 + z3t.length ≤ w.length ∧ 2 ^ (k0 + 2) - 2 ≤ remB w ∧
        2 ^ z3t.length ≤ 2 * (remB w - (2 ^ (k0 + 2) - 2)) := by
      rcases hcond with h1 | ⟨hz_nil, hdw, hrem_full⟩
      · exact h1
      · exfalso; apply hpow2
        have hw_allF : allFalse w = true := by
          rw [allFalse_iff]
          apply eq_of_remB_eq_of_length_eq
          · simp
          · rw [hrem_full, remB_replicate_false]
        simp [hz_nil, hw_allF, hdw]
    rcases hsub1 with ⟨hlen_w, hrem_d, hrem_z3⟩
    rw [rdata_one_replicate_false_succ]
    rcases default_count k0 w ([1] +> ([0, 0, 0, 0] +> rdata z3t)) hrem_d with ⟨n1, hn1, h1⟩
    set w_inc := iterInc (2 ^ (k0 + 2) - 2) w
    have hw_inc_len : w_inc.length = w.length := length_iterInc _ _
    have hw_inc_rem : remB w_inc = remB w - (2 ^ (k0 + 2) - 2) := remB_iterInc _ _ hrem_d
    have h2 := d_scan_true (k0 + 1) ([0] +> data w_inc) ([1] +> ([1] +>
      ([0, 0, 0, 0] +> rdata z3t)))
    split_ifs with heven
    · set q := (k0 + 1) / 2
      have hdq : k0 + 1 = 2 * q := by omega
      have hq_pos : 1 ≤ q := by omega
      rw [hdq] at h1 h2
      have h3 := step_C_11 (ones5 ^ (2 * q) +> ([0] +> data w_inc)) ([0, 0, 0, 0] +> rdata z3t)
      have h_data_eq : ([0, 1] +> (ones5 ^ (2 * q) +> ([0] +> data w_inc))) =
          [0] +> data (List.replicate (5 * q) true ++ (false :: w_inc)) := by
        change (0 : Fin 2) >> ([1] +> (ones5 ^ (2 * q) +> ([0] +> data w_inc))) = _
        rw [ones5_even_data]; rfl
      rw [h_data_eq] at h3
      set w_new := List.replicate (5 * q) true ++ (false :: w_inc)
      have hw_new_len : z3t.length + 1 ≤ w_new.length := by
        simp only [w_new, List.length_append, List.length_replicate, List.length_cons, hw_inc_len];
        omega
      have hw_new_rem : 2 ^ z3t.length ≤ remB w_new := by
        simp only [w_new, remB_append, List.length_replicate, remB_replicate_true, remB]
        have hpq := pow2_pos (5 * q)
        have : 1 * (2 * remB w_inc + 1) ≤ 2 ^ (5 * q) * (2 * remB w_inc + 1) :=
          Nat.mul_le_mul_right _ hpq
        omega
      cases hrz : encRDataR z3t with
      | nil =>
          have hnil : z3t = [] := by
            have := (encRDataR_eq_nil_iff z3t).mp hrz
            rw [hz3_idem] at this; exact this
          subst hnil
          refine ⟨Or.inr (Or.inr (Or.inr ⟨w_new, [], rfl, rfl, rfl, ?_, ?_⟩)),
            n1 + 5 * (2 * q) + 2, by omega, ?_⟩
          · omega
          · have hr := remB_le w_new
            have hp := pow2_pos w_new.length
            simp only [valB, Nat.pow_succ]; omega
          · have h123 := ms_trans (ms_trans h1 h2) h3
            have hrz_def : ([0, 0, 0, 0] +> rdata []) = eR [] := zero4_default
            rw [evalCfg_C, eL_encZDataL, ← hrz_def]
            exact h123
      | cons f r =>
          have hne : z3t ≠ [] := fun h0 => by subst h0; simp [encRDataR] at hrz
          refine ⟨Or.inr (Or.inl ⟨w_new, z3t, rfl, hz3_idem, hne,
            congrArg ((.Rz4, 0) :: ·) hrz.symm, hw_new_len, hw_new_rem⟩),
            n1 + 5 * (2 * q) + 2, by omega, ?_⟩
          rw [evalCfg_C, eL_encZDataL]
          change _ [target_tm]⊢^{_} (Conf w_new ([0, 0, 0, 0] +> eR (f :: r)))
          rw [← hrz, eR_encRDataR]
          exact ms_trans (ms_trans h1 h2) h3
    · set p := (k0 + 1 - 1) / 2
      have hdp : k0 + 1 = 2 * p + 1 := by omega
      rw [hdp] at h1 h2
      rcases odd_ones5_C_to_pad3 p w_inc (rdata z3t) with ⟨n3, hn3, h3⟩
      set w_new := List.replicate (5 * p + 3) false ++ (true :: w_inc)
      have hw_new_len : z3t.length + 1 ≤ w_new.length := by
        simp only [w_new, List.length_append, List.length_replicate, List.length_cons, hw_inc_len];
        omega
      have hw_new_rem : 2 ^ z3t.length ≤ remB w_new := by
        simp only [w_new, remB_append, List.length_replicate, remB_replicate_false, remB]
        have hpp := pow2_pos (5 * p + 3)
        have : 1 * (2 * remB w_inc) ≤ 2 ^ (5 * p + 3) * (2 * remB w_inc) :=
          Nat.mul_le_mul_right _ hpp
        omega
      cases hz3_cases : z3t with
      | nil =>
          rw [hz3_cases] at h1 h2 h3
          simp only [rdata, rdataOn, zero3_default] at h3
          refine ⟨Or.inr (Or.inr (Or.inr ⟨w_new, [], rfl, rfl, rfl, ?_, ?_⟩)),
            n1 + 5 * (2 * p + 1) + n3, by omega, ?_⟩
          · omega
          · have hr := remB_le w_new
            have hp := pow2_pos w_new.length
            simp only [valB, Nat.pow_succ]; omega
          · rw [evalCfg_C, eL_encZDataL]; exact ms_trans (ms_trans h1 h2) h3
      | cons b3 rest3 =>
          rw [hz3_cases] at h1 h2 h3
          have hne : trimB (b3 :: rest3) ≠ [] := by rw [← hz3_cases, hz3_idem, hz3_cases]; simp
          rcases trimB_ne_nil_exists_true (b3 :: rest3) hne with ⟨r0, z_rest, hr0_eq, hzrest_trim⟩
          rw [← hz3_cases, hz3_idem] at hr0_eq
          have hsp : splitLeadingFalse (b3 :: rest3) = (r0, z_rest) := by
            rw [← hz3_cases, hr0_eq, splitLeadingFalse_spec]
          simp only [hsp]
          have hlen_z3 : z3t.length = r0 + 1 + z_rest.length := by
            rw [hr0_eq, List.length_append, List.length_replicate, List.length_cons]; omega
          have hr0_eq' : b3 :: rest3 = List.replicate r0 false ++ true :: z_rest := by
            rw [← hz3_cases]; exact hr0_eq
          have hpad := resolvePad3_sound w_new r0 z_rest hzrest_trim (by omega) (by
            rw [← hlen_z3]; exact hw_new_rem)
          rcases hpad.2 with ⟨n4, hn4, h4⟩
          rw [← hr0_eq'] at h4
          exact ⟨hpad.1, ⟨n1 + 5 * (2 * p + 1) + n3 + n4, by omega,
            ms_trans (ms_trans (ms_trans h1 h2) h3) h4⟩⟩

/-! ## Section 5: StrictFrameProgress Helpers, `word_run_step_sound`, and 1-Step Halt -/

private theorem not_popsTop_of_len_le {Tok : Type*} {xs xs' : List (Tok × ℕ)}
    (h : xs.length ≤ xs'.length) : ¬ PopsTop xs xs' := by
  rintro ⟨_, rfl⟩; simp at h

private theorem progGe2 {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n)
    (hR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  ⟨by omega, fun _ _ => hn, fun _ _ => hn, hL, hR⟩

private theorem encZDataL_head_Lz (w : List Bool) :
    encZDataL w ≠ [] ∧ ∀ f, (encZDataL w).head? = some f → f.1 = .Lz0 ∨ f.1 = .Lz1 := by
  cases w with
  | nil =>
      exact ⟨by simp [encZDataL], fun f hf => by simp [encZDataL] at hf; subst hf; exact Or.inr rfl⟩
  | cons b wt =>
      cases b
      · exact ⟨by simp [encZDataL], fun f hf => by
          simp [encZDataL] at hf; subst hf; exact Or.inl rfl⟩
      · exact ⟨by simp [encZDataL], fun f hf => by
          simp [encZDataL] at hf; subst hf; exact Or.inr rfl⟩

private theorem not_popsTop_encZDataL_ne (w : List Bool) (L' : List (TokL × ℕ))
    (hne : L' ≠ []) (hhead : ∀ f, L'.head? = some f → f.1 = .Lz0 ∨ f.1 = .Lz1) :
    ¬ PopsTop (encZDataL w) L' := by
  rintro ⟨f, heq⟩
  cases w with
  | nil =>
      simp only [encZDataL] at heq
      injection heq with _ hnil
      exact hne hnil.symm
  | cons b wt =>
      cases b <;> simp only [encZDataL] at heq <;>
        (injection heq with _ htl;
         cases hL' : L' with
         | nil => exact hne hL'
         | cons g r =>
             have hg1 := hhead g (by rw [hL']; rfl)
             have hg2 := encDataL_only_L01 wt g (by rw [htl, hL']; exact List.mem_cons_self)
             rcases hg1 with h1 | h1 <;> rcases hg2 with h2 | h2 <;> rw [h1] at h2 <;> nomatch h2)

private theorem not_popsTop_encZDataL_encZDataL (w w' : List Bool) :
    ¬ PopsTop (encZDataL w) (encZDataL w') :=
  not_popsTop_encZDataL_ne w (encZDataL w') (encZDataL_head_Lz w').1 (encZDataL_head_Lz w').2

private theorem topFrameBitLen_encZDataL (w : List Bool) :
    topFrameBitLen specL (encZDataL w) = 3 := by
  cases w with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem stackBitLen_pushRun_R1 (R : List (TokR × ℕ)) :
    stackBitLen specR (pushRun .R1 0 R) = 5 + stackBitLen specR R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      dsimp only [pushRun]
      split
      · rename_i heq; subst heq
        simp only [stackBitLen, frameBitLen, specR, List.length_cons, List.length_nil]
        ring
      · simp only [stackBitLen, frameBitLen, specR, List.length_cons, List.length_nil]

private theorem len_pushRun_ge {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    ∀ xs : List (Tok × ℕ), xs.length ≤ (pushRun t k xs).length
  | [] => Nat.zero_le _
  | (t', d) :: rest => by
      change ((t', d) :: rest).length ≤
        (if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest).length
      split <;> simp

private theorem validC1Tail_of_LOverflow (L : ℕ) (z : List Bool)
    (hL : 1 ≤ L) (hz_trim : trimB z = z) (hz_ne : z ≠ []) (hval : valB z < 2 ^ (L + 1)) :
    ValidC1Tail L (2 ^ L - 1) z := by
  refine ⟨hL, ?_⟩
  cases z with
  | nil => exact absurd rfl hz_ne
  | cons b zt =>
      cases b
      · have hne : trimB (false :: zt) ≠ [] := by rw [hz_trim]; simp
        rcases trimB_ne_nil_exists_true (false :: zt) hne with ⟨d, z3, hdz, hz3_trim⟩
        rw [hz_trim] at hdz
        have hd_pos : 1 ≤ d := by
          cases d with
          | zero => simp at hdz
          | succ _ => omega
        have hsp : splitLeadingFalse (false :: zt) = (d, z3) := by
          rw [hdz, splitLeadingFalse_spec]
        simp only [hsp]
        have hval_eq : valB (false :: zt) = 2 ^ d * (2 * valB z3 + 1) := by
          rw [hdz, valB_append, List.length_replicate, valB_replicate_false, valB]
          omega
        rw [hval_eq] at hval
        by_cases hdL : d = L
        · right
          have hz3_v0 : valB z3 = 0 := by
            rw [hdL, Nat.pow_succ] at hval
            have hpL := pow2_pos L
            have hlt : 2 * valB z3 + 1 < 2 := by
              by_contra hge
              have : 2 ^ L * 2 ≤ 2 ^ L * (2 * valB z3 + 1) := Nat.mul_le_mul_left _ (by omega)
              omega
            omega
          have hz3_nil : z3 = [] := by
            rw [← hz3_trim]; exact trimB_eq_nil_of_valB_zero hz3_v0
          exact ⟨hz3_nil, hdL, trivial⟩
        · left
          have hd_lt : d < L := by
            by_contra hge
            have hL1 : L + 1 ≤ d := by omega
            have hpow_le : 2 ^ (L + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hL1
            have : 2 ^ d * 1 ≤ 2 ^ d * (2 * valB z3 + 1) := Nat.mul_le_mul_left _ (by omega)
            omega
          have hv_z3 : valB z3 < 2 ^ (L - d) := by
            have hpow_split : 2 ^ (L + 1) = 2 ^ d * (2 * 2 ^ (L - d)) := by
              rw [show L + 1 = d + (L - d + 1) by omega, Nat.pow_add, Nat.pow_succ]; ring
            rw [hpow_split] at hval
            have hpd := pow2_pos d
            have hlt : 2 * valB z3 + 1 < 2 * 2 ^ (L - d) := by
              by_contra hge
              have : 2 ^ d * (2 * 2 ^ (L - d)) ≤ 2 ^ d * (2 * valB z3 + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            omega
          have hz3_len : z3.length ≤ L - d := by
            rw [← hz3_trim]; exact trimB_length_lt_of_valB_lt (L - d) z3 hv_z3
          have hpow_d1 : 2 ^ (d + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
          have hpd1 := pow2_pos (d + 1)
          have hpL := pow2_pos L
          refine ⟨by omega, by omega, ?_⟩
          by_cases hd_eq : d + 1 = L
          · have hz3_le1 : z3.length ≤ 1 := by omega
            have hpow_z3 : 2 ^ z3.length ≤ 2 := by
              have : 2 ^ z3.length ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hz3_le1
              omega
            rw [hd_eq]
            omega
          · have h_half : 2 ^ (d + 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
              conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ]
              ring
            have hpow_z3 : 2 ^ z3.length ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
            omega
      · simp only [valB, Nat.pow_succ] at hval
        have hzt_trim : trimB zt = zt := by
          rw [trimB_cons_true] at hz_trim; injection hz_trim
        have hzt_len : zt.length ≤ L := by
          rw [← hzt_trim]; exact trimB_length_lt_of_valB_lt L zt (by omega)
        have hpow_zt : 2 ^ zt.length ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hzt_len
        have hpL := pow2_pos L
        exact ⟨hzt_len, by omega⟩

private theorem eR_R2_push (a : ℕ) (R : List (TokR × ℕ)) :
    eR ((.R2, a) :: R) = (([1, 1] : List (Fin 2)) ^ (a + 1)) +> eR R := by
  dsimp only [eR]; rw [encHalf_cons]; simp only [specR, Nat.one_mul]

private theorem eR_R1_push (a : ℕ) (R : List (TokR × ℕ)) :
    eR ((.R1, a) :: R) = (([1, 0, 0, 0, 0] : List (Fin 2)) ^ (a + 1)) +> eR R := by
  dsimp only [eR]; rw [encHalf_cons]; simp only [specR, Nat.one_mul]

private theorem eR_R0_cons (R : List (TokR × ℕ)) :
    eR ((.R0, 0) :: R) = [0, 0, 0, 0, 0] +> eR R := by
  dsimp only [eR]; rw [encHalf_cons]; rfl

private theorem eL_L5_cons (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.L5, d) :: L) = (ones5 ^ (d + 1)) +> eL L := by
  dsimp only [eL]; rw [encHalf_cons]; simp only [specL, Nat.one_mul, ones5]

private theorem eR_pushRun_R2 (k : ℕ) (R : List (TokR × ℕ)) :
    eR (pushRun .R2 k R) = (([1, 1] : List (Fin 2)) ^ (k + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 k R

private theorem eR_pushRun_R1 (k : ℕ) (R : List (TokR × ℕ)) :
    eR (pushRun .R1 k R) = (([1, 0, 0, 0, 0] : List (Fin 2)) ^ (k + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 k R

private theorem pushRun_R2_encRDataR (k : ℕ) (z : List Bool) :
    pushRun .R2 k (encRDataR z) = (.R2, k) :: encRDataR z := by
  cases h : encRDataR z with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      have hf := encRDataR_only_R01 z (t, d) (by rw [h]; exact List.mem_cons_self)
      simp only at hf
      rcases hf with rfl | rfl <;> rfl

private theorem encDataL_cons_false_eq (wt : List Bool) :
    ∃ (d : ℕ) (lr : List (TokL × ℕ)),
      encDataL (false :: wt) = (.L0, d) :: lr ∧
      (match d with
       | 0 => (.Lz1, 0) :: lr
       | d' + 1 => (.Lz1, 0) :: (.L0, d') :: lr) = encZDataL (true :: wt) := by
  dsimp only [encDataL, pushRun]
  cases h : encDataL wt with
  | nil => exact absurd h (encDataL_ne_nil wt)
  | cons f r =>
      rcases f with ⟨t, d⟩
      by_cases ht : t = .L0
      · subst ht; exact ⟨d + 1, r, rfl, by simp [encZDataL, h]⟩
      · exact ⟨0, (t, d) :: r, by simp [ht], by simp [encZDataL, h]⟩

private theorem encDataL_cons_true_split : ∀ (wt : List Bool),
    (∃ d : ℕ, encDataL wt = [(.L1, d)] ∧ wt = List.replicate d true) ∨
    (∃ (d : ℕ) (wt' : List Bool),
      encDataL wt = (.L1, d) :: encDataL (false :: wt') ∧
      wt = List.replicate (d + 1) true ++ (false :: wt')) ∨
    (∃ wt' : List Bool, wt = false :: wt')
  | [] => Or.inl ⟨0, rfl, rfl⟩
  | false :: wt' => Or.inr (Or.inr ⟨wt', rfl⟩)
  | true :: wt => by
      rcases encDataL_cons_true_split wt with ⟨d, heq, hrep⟩ | ⟨d, wt', heq, hrep⟩ | ⟨wt', rfl⟩
      · left
        refine ⟨d + 1, ?_, by rw [hrep, List.replicate_succ]⟩
        simp only [encDataL, heq, pushRun]; rfl
      · right; left
        refine ⟨d + 1, wt', ?_, by rw [hrep]; rfl⟩
        simp only [encDataL, heq, pushRun]; rfl
      · right; left
        refine ⟨0, wt', ?_, rfl⟩
        rcases encDataL_cons_false_eq wt' with ⟨d0, lr, h0, _⟩
        change pushRun .L1 0 (encDataL (false :: wt')) = (.L1, 0) :: encDataL (false :: wt')
        rw [h0]; rfl

private theorem eR_replicate_R0 (k : ℕ) (R : List (TokR × ℕ)) :
    eR (List.replicate k (.R0, 0) ++ R) = rdataOn (List.replicate k false) (eR R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, eR_R0_cons, ih]; rfl

private theorem encRDataR_head_case (z : List Bool) (hz_trim : trimB z = z) :
    (z = [] ∧ encRDataR z = []) ∨
    (∃ (d : ℕ) (z_hi : List Bool),
      trimB z_hi = z_hi ∧ (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧
      z = List.replicate (d + 1) true ++ z_hi ∧
      encRDataR z = (.R1, d) :: encRDataR z_hi) ∨
    (∃ (zt : List Bool), trimB zt = zt ∧ zt ≠ [] ∧ z = false :: zt ∧
      encRDataR z = (.R0, 0) :: encRDataR zt) := by
  cases z with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons b rest =>
      cases b
      · have hne : trimB rest ≠ [] := by
          intro h0; simp [trimB, h0] at hz_trim
        have hrt : trimB rest = rest := by
          rw [trimB_cons_false_ne_nil hne] at hz_trim; injection hz_trim
        have hr_ne : encRDataR rest ≠ [] := fun h0 => hne ((encRDataR_eq_nil_iff rest).mp h0)
        right; right
        refine ⟨rest, hrt, by rwa [← hrt], rfl, ?_⟩
        dsimp only [encRDataR]
        cases h : encRDataR rest with
        | nil => exact absurd h hr_ne
        | cons _ _ => rfl
      · have hsp := splitLeadingTrue_spec rest
        set d := (splitLeadingTrue rest).1
        set z_hi := (splitLeadingTrue rest).2
        have hz_eq : true :: rest = List.replicate (d + 1) true ++ z_hi := by
          change true :: rest = true :: List.replicate d true ++ z_hi
          exact congrArg (List.cons true) hsp.1
        have hzhi_trim : trimB z_hi = z_hi := by
          rw [hz_eq, trimB_replicate_true] at hz_trim
          exact List.append_cancel_left hz_trim
        right; left
        refine ⟨d, z_hi, hzhi_trim, hsp.2, hz_eq, ?_⟩
        rw [hz_eq, encRDataR_replicate_true d z_hi hsp.2]

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hsm ⊢
  cases m with
  | A0 =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨w, rfl, hR⟩
      rcases hR with ⟨rfl, hw2⟩ | rfl | rfl | ⟨z, _, _, rfl⟩
      · -- A0 empty -> BL in 9 raw steps!
        dsimp only [stepMacro] at hsm
        rw [decZDataL_encZDataL] at hsm
        injection hsm with hs'; subst hs'
        have h_val : valB [false, true] + remB w < 2 ^ (w.length + 1) := by
          have hr := remB_le w
          have hp2 : 4 ≤ 2 ^ w.length := Nat.pow_le_pow_right (n := 2) (by decide) hw2
          simp only [valB, Nat.pow_succ]; omega
        refine ⟨Or.inr ⟨w, [false, true], rfl, rfl, by simp, rfl, by omega, h_val⟩, 9, ?_, ?_⟩
        · refine progGe2 (by omega) ?_ (fun hp => by rcases hp with ⟨_, h⟩; nomatch h)
          intro hp; rw [topFrameBitLen_encZDataL]; omega
        · rw [evalCfg_A0, evalCfg_BL, eL_encZDataL, eL_encDataL]
          change (([1, 1, 1, 0] +> data w) {{0}}> default) [target_tm]⊢^{9}
            ((data w) <{{1}} ([1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] +> default))
          have h10 : ([1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) =
              [1, 0, 0, 0, 0, 0, 1] +> default := by
            change (1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >>
              ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ([0, 0, 0, 0] +> default))))))) = _
            rw [zero4_default]; rfl
          rw [h10]
          exact chk_to_HL false true 8 0 3 1 0 1 [1, 1, 1, 0] [] [] [0, 0, 0, 0, 0, 1]
            (data w) default (fun h => nomatch h) (fun _ => rfl) rfl rfl (by decide) rfl
      · -- A0 TC26 loop -> A0 in 26 raw steps!
        dsimp only [stepMacro] at hsm
        rw [decZDataL_encZDataL] at hsm
        injection hsm with hs'; subst hs'
        refine ⟨⟨true :: true :: w, rfl, Or.inr (Or.inl rfl)⟩, 26, ?_, ?_⟩
        · exact progGe2 (by omega)
            (fun hp => False.elim (not_popsTop_encZDataL_encZDataL w (true :: true :: w) hp))
            (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp))
        · rw [evalCfg_A0, evalCfg_A0, eL_encZDataL, eL_encZDataL]
          change (([1, 1, 1, 0] +> data w) {{0}}> ([1, 0, 0, 0, 0] +> default)) [target_tm]⊢^{26}
            (([1, 1, 1, 0, 1, 1, 1, 1] +> data w) {{0}}> ([1, 0, 0, 0, 0] +> default))
          have h10 : ([1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = [1] +> default := by
            change (1 : Fin 2) >> ([0, 0, 0, 0] +> default) = _; rw [zero4_default]; rfl
          rw [h10]
          exact chkR 26 0 0 [1, 1, 1, 0] [1] [1, 1, 1, 0, 1, 1, 1, 1] [1] (data w) rfl rfl (by
            decide)
      · dsimp only [stepMacro] at hsm; nomatch hsm
      · dsimp only [stepMacro] at hsm; nomatch hsm
  | C =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨d, w, z_hi, rfl, hzhi_trim, hzhi_0, rfl, hw1, hval⟩ |
        ⟨w, z, rfl, hz_trim, hz_ne, rfl, hlen, hrem⟩ |
        ⟨a, u, z, rfl, hz_trim, hz_ne, rfl, hval⟩ |
        ⟨w, z, rfl, hz_trim, rfl, hw1, hval⟩
      · -- C with L5: e_sweep5 (d + 1) -> DL!
        rcases hzhi_0 with rfl | ⟨zt, rfl⟩
        · dsimp only [encRDataR, stepMacro] at hsm
          injection hsm with hs'; subst hs'
          have hrz : List.replicate (d + 1) (.R0, 0) ++ [(.R1, 0)] =
              encRDataR (List.replicate (d + 1) false ++ [true]) := by
            rw [encRDataR_replicate_false_cons_true]; rfl
          have hzt : trimB (List.replicate (d + 1) false ++ [true]) =
              List.replicate (d + 1) false ++ [true] := by
            rw [trimB_replicate_false_cons_true]; rfl
          have hvz : valB (List.replicate (d + 1) false ++ [true]) = 2 ^ (d + 1) := by
            simp only [valB_append, List.length_replicate, valB_replicate_false, valB]; ring
          simp only [valB, Nat.mul_zero, Nat.add_zero] at hval
          have hpd := pow2_pos (d + 1)
          refine ⟨⟨w, List.replicate (d + 1) false ++ [true], rfl, hzt, by simp, hrz, hw1, by
            omega⟩,
            5 * (d + 1) + 1, ?_, ?_⟩
          · refine progGe2 (by omega) (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
              (fun hp => by rcases hp with ⟨_, h⟩; nomatch h)
          · rw [evalCfg_C, evalCfg_DL, eL_L5_cons, hrz, eR_encRDataR, eR_encRDataR]
            change ((ones5 ^ (d + 1) +> eL (encZDataL w)) {{2}}> default)
              [target_tm]⊢^{5 * (d + 1) + 1}
              ((eL (encZDataL w)) <{{3}} (rdata (List.replicate (d + 1) false ++ [true])))
            have h0 : (default : zB) = [0] +> default := Counter.zero_cons_default.symm
            rw [h0]
            have h1 := step_to_HL 2 3 0 1 [] (ones5 ^ (d + 1) +> eL (encZDataL w)) default rfl
            have h2 := e_sweep5 (d + 1) (eL (encZDataL w)) ([1] +> default)
            have hr_eq : rdataOn (List.replicate (d + 1) false) ([1] +> default) =
                rdata (List.replicate (d + 1) false ++ [true]) := by
              rw [rdata, rdataOn_append]
              change rdataOn (List.replicate (d + 1) false) ([1] +> default) =
                rdataOn (List.replicate (d + 1) false) ([1, 0, 0, 0, 0] +> default)
              congr 1;
              change (1 : Fin 2) >> (default : zB) = (1 : Fin 2) >> ([0, 0, 0, 0] +> (default : zB))
              rw [zero4_default]
            rw [hr_eq] at h2
            rw [Nat.add_comm (5 * (d + 1)) 1]
            exact ms_trans h1 h2
        · have hne : trimB zt ≠ [] := by intro h0; simp [trimB, h0] at hzhi_trim
          have hzt_trim : trimB zt = zt := by
            rw [trimB_cons_false_ne_nil hne] at hzhi_trim; injection hzhi_trim
          have hne_r : encRDataR zt ≠ [] := fun h0 => hne ((encRDataR_eq_nil_iff zt).mp h0)
          have hr_eq : encRDataR (false :: zt) = (.R0, 0) :: encRDataR zt := by
            dsimp only [encRDataR]
            cases h : encRDataR zt with
            | nil => exact absurd h hne_r
            | cons _ _ => rfl
          rw [hr_eq] at hsm ⊢
          dsimp only [stepMacro] at hsm
          injection hsm with hs'; subst hs'
          have hrz : List.replicate (d + 1) (.R0, 0) ++ pushRun .R1 0 (encRDataR zt) =
              encRDataR (List.replicate (d + 1) false ++ (true :: zt)) :=
            (encRDataR_replicate_false_cons_true (d + 1) zt).symm
          have htrim_new : trimB (List.replicate (d + 1) false ++ (true :: zt)) =
              List.replicate (d + 1) false ++ (true :: zt) := by
            rw [trimB_replicate_false_cons_true, hzt_trim]
          have hvz : valB (List.replicate (d + 1) false ++ (true :: zt)) =
              2 ^ (d + 1) * (2 * valB zt + 1) := by
            rw [valB_append, List.length_replicate, valB_replicate_false, valB]; ring
          simp only [valB] at hval
          have hpd := pow2_pos (d + 1)
          have hval_new : valB (List.replicate (d + 1) false ++ (true :: zt)) + remB w
            < 2 ^ (w.length + 1) := by
            rw [hvz, Nat.mul_add, Nat.mul_one]; omega
          refine ⟨⟨w, List.replicate (d + 1) false ++ (true :: zt), rfl, htrim_new, by
            simp, hrz, hw1, hval_new⟩,
            5 * (d + 1) + 1, ?_, ?_⟩
          · refine progGe2 (by omega) (fun _ => by simp [topFrameBitLen, frameBitLen, specL]) ?_
            intro hp
            have hle := len_pushRun_ge .R1 0 (encRDataR zt)
            exact absurd hp (not_popsTop_of_len_le (by simp; omega))
          · rw [evalCfg_C, evalCfg_DL, eL_L5_cons, hrz, eR_encRDataR, ← hr_eq, eR_encRDataR]
            have h1 := step_to_HL 2 3 0 1 [0, 0, 0, 0] (ones5 ^ (d + 1) +> eL (encZDataL w))
              (rdata zt) rfl
            have h2 := e_sweep5 (d + 1) (eL (encZDataL w)) ([1, 0, 0, 0, 0] +> rdata zt)
            have hr_eq2 : rdataOn (List.replicate (d + 1) false) ([1, 0, 0, 0, 0] +> rdata zt) =
                rdata (List.replicate (d + 1) false ++ (true :: zt)) :=
              (rdataOn_append (List.replicate (d + 1) false) (true :: zt) default).symm
            rw [hr_eq2] at h2
            rw [Nat.add_comm (5 * (d + 1)) 1]
            exact ms_trans h1 h2
      · -- C with Rz4: mode2 step!
        have hnotL5 : ∀ d lr, encZDataL w ≠ (.L5, d) :: lr := by
          intro d lr heq
          have := (encZDataL_head_Lz w).2 (.L5, d) (by rw [heq]; rfl)
          rcases this with h | h <;> nomatch h
        have hstep_eq : stepMacro ⟨.C, Fin.elim0, Fin.elim0, encZDataL w, (.Rz4, 0) :: encRDataR z⟩
          =
            (let p := splitLeadingFalse z
             let k := p.1
             let s_tail := p.2
             let w_inc := iterInc (2 ^ (k + 1) - 1) w
             if k % 2 = 0 then
               let mm := k / 2
               let w_new := List.replicate (5 * mm + 1) false ++ true :: w_inc
               some (mkSys .C (encZDataL w_new) (encRDataR (true :: s_tail)))
             else
               let mm := (k - 1) / 2
               let w_new := List.replicate (5 * mm + 4) false ++ true :: w_inc
               match encRDataR s_tail with
               | [] =>
                   let a := 5 * mm + 4
                   let L' := w_new.length
                   let z3 := iterInc (remB w_inc) (List.replicate w.length false)
                   some (resolveC1R0 (List.replicate L' false) (a - 1) z3)
               | rs => some (mkSys .C (encZDataL w_new) ((.Rz4, 0) :: rs))) := by
          cases hw_c : w with
          | nil =>
              simp only [encZDataL, stepMacro, decZDataL, decRDataR_encRDataR, hz_trim]
          | cons b wt =>
              cases b with
              | false =>
                  have hd : decZDataL ((.Lz0, 0) :: encDataL wt) = false :: wt :=
                    decZDataL_encZDataL (false :: wt)
                  simp only [encZDataL, stepMacro, decRDataR_encRDataR, hz_trim, hd]
              | true =>
                  have hd : decZDataL ((.Lz1, 0) :: encDataL wt) = true :: wt :=
                    decZDataL_encZDataL (true :: wt)
                  simp only [encZDataL, stepMacro, decRDataR_encRDataR, hz_trim, hd]
        rw [hstep_eq] at hsm
        have hne_tz : trimB z ≠ [] := by rwa [hz_trim]
        rcases trimB_ne_nil_exists_true z hne_tz with ⟨k, s_tail, hk_eq, hst_trim⟩
        rw [hz_trim] at hk_eq
        have hsp : splitLeadingFalse z = (k, s_tail) := by rw [hk_eq, splitLeadingFalse_spec]
        simp only [hsp] at hsm
        have hz_len : z.length = k + 1 + s_tail.length := by
          rw [hk_eq, List.length_append, List.length_replicate, List.length_cons]; omega
        have hpow_z : 2 ^ z.length = 2 ^ (k + 1) * 2 ^ s_tail.length := by rw [hz_len, Nat.pow_add]
        have hp_st := pow2_pos s_tail.length
        have hpk := pow2_pos k
        have h2k1 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrem_k : 2 ^ (k + 1) - 1 ≤ remB w := by
          have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s_tail.length := Nat.mul_le_mul_left _ hp_st
          omega
        have hrem_k_full : 2 ^ (k + 1) ≤ remB w := by
          have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s_tail.length := Nat.mul_le_mul_left _ hp_st
          omega
        have h_rdata_z : ([0, 0, 0, 0] +> rdata z) =
            rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +>
              ([0, 0, 0, 0] +> rdata s_tail))) := by
          rw [hk_eq, rdata, rdataOn_append, zero4_rdataOn_replicate_false]; rfl
        rcases mode2_count k w ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s_tail)) hrem_k with ⟨n1,
          hn1, h1⟩
        rw [← h_rdata_z] at h1
        set w_inc := iterInc (2 ^ (k + 1) - 1) w
        have hw_inc_len : w_inc.length = w.length := length_iterInc _ _
        have hw_inc_rem : remB w_inc = remB w - (2 ^ (k + 1) - 1) := remB_iterInc _ _ hrem_k
        have h_winc_ge : 2 ^ (s_tail.length + 1) - 1 ≤ remB w_inc := by
          have h_mul : 2 * (2 ^ s_tail.length - 1) ≤ 2 ^ (k + 1) * (2 ^ s_tail.length - 1) :=
            Nat.mul_le_mul_right _ h2k1
          have h_dist : 2 ^ (k + 1) * (2 ^ s_tail.length - 1) =
              2 ^ (k + 1) * 2 ^ s_tail.length - 2 ^ (k + 1) * 1 := Nat.mul_sub_left_distrib _ _ _
          have h_le_pow : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s_tail.length :=
            Nat.mul_le_mul_left _ hp_st
          rw [Nat.pow_succ]; omega
        have h2 := R10001_core k w_inc ([0, 0, 0, 0] +> rdata s_tail)
        have h12 := ms_trans h1 h2
        split_ifs at hsm with heven
        · -- k = 2 * mm even -> C (mode1)!
          injection hsm with hs'; subst hs'
          set mm := k / 2
          have hkm : k = 2 * mm := by omega
          rw [hkm] at h12
          have h3a := push_ones5_pair mm (true :: w_inc) ([1, 1, 1] +>
            ([0, 0, 0, 0] +> rdata s_tail))
          have h3b := push_false_step (List.replicate (5 * mm) false ++ (true :: w_inc))
            (rdata (true :: s_tail))
          set w_new := List.replicate (5 * mm + 1) false ++ (true :: w_inc)
          have hw_new_eq : false :: (List.replicate (5 * mm) false ++ (true :: w_inc)) = w_new := by
            simp only [w_new, ← List.cons_append, ← List.replicate_succ]
          rw [hw_new_eq] at h3b
          have hval_new : valB (true :: s_tail) + remB w_new + 1 < 2 ^ (w_new.length + 1) := by
            have hv := valB_lt (true :: s_tail)
            have hr := remB_le w_new
            have hle_len : (true :: s_tail).length ≤ w_new.length := by
              simp only [w_new, List.length_append, List.length_replicate, List.length_cons,
                hw_inc_len];
              omega
            have hpow_le : 2 ^ (true :: s_tail).length ≤ 2 ^ w_new.length :=
              Nat.pow_le_pow_right (by decide) hle_len
            rw [Nat.pow_succ]; omega
          refine ⟨Or.inr (Or.inr (Or.inr ⟨w_new, true :: s_tail, rfl,
            by rw [trimB_cons_true, hst_trim], rfl,
            by simp [w_new]; omega, hval_new⟩)),
            n1 + (10 * (2 * mm) + 12) + 10 * mm + 2, ?_, ?_⟩
          · refine progGe2 (by omega)
              (fun hp => False.elim (not_popsTop_encZDataL_encZDataL w w_new hp))
              (fun _ => by simp [topFrameBitLen, frameBitLen, specR]; omega)
          · rw [evalCfg_C, evalCfg_C, eL_encZDataL, eL_encZDataL, eR_encRDataR]
            change (Conf w ([0, 0, 0, 0] +> eR (encRDataR z))) [target_tm]⊢^{_} _
            rw [eR_encRDataR]
            exact ms_trans (ms_trans h12 h3a) h3b
        · -- k = 2 * mm + 1 odd!
          set mm := (k - 1) / 2
          have hkm : k = 2 * mm + 1 := by omega
          rw [hkm, Counter.pow_succ_right, append_assoc_blank] at h12
          have h3a := push_ones5_pair mm (true :: w_inc) (ones5 +>
            ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s_tail)))
          have h3b : (Conf (List.replicate (5 * mm) false ++ (true :: w_inc))
              (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s_tail)))) [target_tm]⊢^{8}
              (Conf (List.replicate (5 * mm + 4) false ++ (true :: w_inc))
                ([0, 0, 0, 0] +> rdata s_tail)) := by
            have h3b0 : (Conf (List.replicate (5 * mm) false ++ (true :: w_inc))
                ([1, 1, 1, 1, 1, 1, 1, 1] +> ([0, 0, 0, 0] +> rdata s_tail))) [target_tm]⊢^{8}
                (Conf (List.replicate 4 false ++ (List.replicate (5 * mm) false ++ (true :: w_inc)))
                  ([0, 0, 0, 0] +> rdata s_tail)) :=
              chk 8 2 2 [0] [1, 1, 1, 1, 1, 1, 1, 1] [0, 1, 0, 1, 0, 1, 0, 1, 0] []
                (data (List.replicate (5 * mm) false ++ (true :: w_inc)))
                  ([0, 0, 0, 0] +> rdata s_tail)
                rfl rfl (by decide)
            have hrep : List.replicate 4 false ++ (List.replicate (5 * mm) false ++ (true :: w_inc))
              =
                List.replicate (5 * mm + 4) false ++ (true :: w_inc) := by
              rw [← List.append_assoc, ← List.replicate_add, show 4 + 5 * mm = 5 * mm + 4 by omega]
            rw [hrep] at h3b0; exact h3b0
          have h13 := ms_trans (ms_trans h12 h3a) h3b
          set w_new := List.replicate (5 * mm + 4) false ++ (true :: w_inc)
          cases hrs : encRDataR s_tail with
          | nil =>
              -- odd_nil!
              rw [hrs] at hsm
              injection hsm with hs'; subst hs'
              have hst_nil : s_tail = [] := by
                have := (encRDataR_eq_nil_iff s_tail).mp hrs
                rw [hst_trim] at this; exact this
              subst hst_nil
              simp only [rdata, rdataOn, zero4_default] at h13
              set a := 5 * mm + 4
              set L' := w_new.length
              have hL'_eq : L' = a + 1 + w.length := by
                simp only [L', w_new, List.length_append, List.length_replicate, List.length_cons,
                  hw_inc_len];
                omega
              set u1 := List.replicate w.length false
              have hu1_rem : remB u1 = 2 ^ w.length - 1 := remB_replicate_false w.length
              have hw_inc_le : remB w_inc ≤ remB u1 := by
                have := remB_le w_inc; rw [hw_inc_len] at this; omega
              have hw_inc_pos : 1 ≤ remB w_inc := by omega
              set z1 := List.replicate a false ++ (false :: u1)
              have hz1_rep : z1 = List.replicate (a + (1 + w.length)) false := by
                simp only [z1, u1]
                have : false :: List.replicate w.length false = List.replicate
                  (1 + w.length) false := by
                  rw [Nat.add_comm 1 w.length, List.replicate_succ]
                rw [this, ← List.replicate_add]
              have hz1_rdata : rdataOn z1 default = default := by
                change rdata z1 = default; rw [hz1_rep, rdata_replicate_false]
              have h_rem_w' : remB w_new = 2 ^ a * (2 * remB w_inc) + (2 ^ a - 1) := by
                simp only [w_new, remB_append, List.length_replicate, remB, remB_replicate_false];
                rfl
              have h_rem_z1 : remB z1 = 2 ^ a * (2 * remB u1 + 1) + (2 ^ a - 1) := by
                simp only [z1, remB_append, List.length_replicate, remB, remB_replicate_false]
              have hp_a := pow2_pos a
              have h_w'_lt_z1 : remB w_new < remB z1 := by
                have : 2 * remB w_inc < 2 * remB u1 + 1 := by omega
                have : 2 ^ a * (2 * remB w_inc) < 2 ^ a * (2 * remB u1 + 1) :=
                  (Nat.mul_lt_mul_left hp_a).mpr this
                omega
              rcases steps_inc_on (remB w_new) w_new z1 default le_rfl (by omega) with ⟨n4, hn4, h4⟩
              rw [hz1_rdata, iterInc_remB_eq w_new] at h4
              have h_rem_iter_z1 : 0 < remB (iterInc (remB w_new) z1) := by
                rw [remB_iterInc _ _ (by omega)]; omega
              rcases LOverflow_default L' (iterInc (remB w_new) z1) h_rem_iter_z1 with ⟨n5, hn5, h5⟩
              set z3 := iterInc (remB w_inc) u1
              have hz2_eq : incB (iterInc (remB w_new) z1) = List.replicate a false
                ++ (true :: z3) := by
                have h_inc : incB (iterInc (remB w_new) z1) = iterInc (remB w_new + 1) z1 := rfl
                have h_w'1 : remB w_new + 1 = 2 ^ a * (2 * remB w_inc + 1) := by
                  rw [h_rem_w', Nat.mul_add, Nat.mul_one]; omega
                have h_le_u1 : 2 * remB w_inc + 1 ≤ remB (false :: u1) := by simp only [remB]; omega
                rw [h_inc, h_w'1, iterInc_mul_pow2_replicate_false a (2 * remB w_inc + 1)
                  (false :: u1) h_le_u1,
                  iterInc_odd_cons_false (remB w_inc) u1 hw_inc_le]
              rw [hz2_eq, show a = (a - 1) + 1 by omega] at h5
              have hcond :
                  (((a - 1) + 1 + (trimB z3).length ≤ (List.replicate L' false).length ∧
                    2 ^ ((a - 1) + 2) - 2 ≤ remB (List.replicate L' false) ∧
                    2 ^ (trimB z3).length ≤ 2 * (remB (List.replicate L' false) -
                      (2 ^ ((a - 1) + 2) - 2))) ∨
                  (trimB z3 = [] ∧ (a - 1) + 1 = (List.replicate L' false).length ∧
                    remB (List.replicate L' false) = 2 ^ (List.replicate L' false).length -
                      1)) := by
                left
                have hz3_len : (trimB z3).length ≤ w.length := by
                  have := trimB_length_le z3
                  rw [length_iterInc, List.length_replicate] at this; exact this
                have ha_eq : (a - 1) + 1 = a := by omega
                have ha2_eq : (a - 1) + 2 = a + 1 := by omega
                rw [List.length_replicate, remB_replicate_false, ha_eq, ha2_eq]
                have hw_pos : 1 ≤ w.length := by omega
                have hpow_L' : 2 ^ L' = 2 ^ (a + 1) * 2 ^ w.length := by rw [hL'_eq, Nat.pow_add]
                have hpow_w : 2 ≤ 2 ^ w.length := by
                  have : 2 ^ 1 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hw_pos; omega
                have hpow_z3 : 2 ^ (trimB z3).length ≤ 2 ^ w.length := Nat.pow_le_pow_right (by
                  decide) hz3_len
                have hpa1 := pow2_pos (a + 1)
                have hmul1 : 2 ^ (a + 1) * 2 ≤ 2 ^ (a + 1) * 2 ^ w.length :=
                  Nat.mul_le_mul_left _ hpow_w
                have hmul2 : 2 * 2 ^ w.length ≤ 2 ^ (a + 1) * 2 ^ w.length := by
                  have : 2 ≤ 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
                  exact Nat.mul_le_mul_right _ this
                have hsub : 2 ^ (a + 1) * (2 ^ w.length - 1) =
                    2 ^ (a + 1) * 2 ^ w.length - 2 ^ (a + 1) * 1 := Nat.mul_sub_left_distrib _ _ _
                have hmul3 : 1 * (2 ^ w.length - 1) ≤ 2 ^ (a + 1) * (2 ^ w.length - 1) :=
                  Nat.mul_le_mul_right _ hpa1
                refine ⟨by omega, by omega, by omega⟩
              have hres := resolveC1R0_sound (List.replicate L' false) (a - 1) z3 hcond
              rcases hres.2 with ⟨n6, hn6, h6⟩
              refine ⟨hres.1, n1 + (10 * (2 * mm + 1) + 12) + 10 * mm + 8 + n4 + n5 + n6, ?_, ?_⟩
              · refine progGe2 (by omega) ?_ (fun _ => by
                  simp [topFrameBitLen, frameBitLen, specR]; omega)
                intro hp; rw [topFrameBitLen_encZDataL]; omega
              · rw [evalCfg_C, eL_encZDataL]
                change (Conf w ([0, 0, 0, 0] +> eR (encRDataR z))) [target_tm]⊢^{_} _
                rw [eR_encRDataR]
                exact ms_trans (ms_trans (ms_trans h13 h4) h5) h6
          | cons f r =>
              -- odd_mem!
              rw [hrs] at hsm
              injection hsm with hs'; subst hs'
              have hne : s_tail ≠ [] := fun h0 => by subst h0; simp [encRDataR] at hrs
              have hlen_new : s_tail.length + 1 ≤ w_new.length := by
                simp only [w_new, List.length_append, List.length_replicate, List.length_cons,
                  hw_inc_len];
                omega
              have hrem_new : 2 ^ s_tail.length ≤ remB w_new := by
                simp only [w_new, remB_append, List.length_replicate, remB_replicate_false, remB]
                have hpm := pow2_pos (5 * mm + 4)
                have : 1 * (2 * remB w_inc) ≤ 2 ^ (5 * mm + 4) * (2 * remB w_inc) :=
                  Nat.mul_le_mul_right _ hpm
                have : 2 ^ s_tail.length ≤ 2 ^ (s_tail.length + 1) := by rw [Nat.pow_succ]; omega
                omega
              refine ⟨Or.inr (Or.inl ⟨w_new, s_tail, rfl, hst_trim, hne, by
                rw [hrs], hlen_new, hrem_new⟩),
                n1 + (10 * (2 * mm + 1) + 12) + 10 * mm + 8, ?_, ?_⟩
              · refine progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_encZDataL_encZDataL w w_new hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR])
              · rw [evalCfg_C, evalCfg_C, eL_encZDataL, eL_encZDataL]
                change (Conf w ([0, 0, 0, 0] +> eR (encRDataR z))) [target_tm]⊢^{_}
                  (Conf w_new ([0, 0, 0, 0] +> eR (f :: r)))
                rw [← hrs, eR_encRDataR, eR_encRDataR]
                exact h13
      · -- C with R2: push_false_rep (a + 1)!
        have hstep_eq : stepMacro ⟨.C, Fin.elim0, Fin.elim0, encZDataL u, (.R2, a) :: encRDataR z⟩ =
            some (mkSys .C (encZDataL (List.replicate (a + 1) false ++ u)) (encRDataR z)) := by
          cases hu_c : u with
          | nil => simp only [encZDataL, stepMacro, decZDataL]
          | cons b ut =>
              cases b with
              | false =>
                  have hd : decZDataL ((.Lz0, 0) :: encDataL ut) = false :: ut :=
                    decZDataL_encZDataL (false :: ut)
                  simp only [encZDataL, stepMacro, hd]
              | true =>
                  have hd : decZDataL ((.Lz1, 0) :: encDataL ut) = true :: ut :=
                    decZDataL_encZDataL (true :: ut)
                  simp only [encZDataL, stepMacro, hd]
        rw [hstep_eq] at hsm
        injection hsm with hs'; subst hs'
        set w' := List.replicate (a + 1) false ++ u
        have hrem_w' : remB w' + 1 = 2 ^ (a + 1) * (remB u + 1) := by
          simp only [w', remB_append, List.length_replicate, remB_replicate_false]
          rw [Nat.mul_add, Nat.mul_one]
          have := pow2_pos (a + 1); omega
        have hlen_w' : w'.length = a + 1 + u.length := by
          simp [w']
        refine ⟨Or.inr (Or.inr (Or.inr ⟨w', z, rfl, hz_trim, rfl, by omega, by
          rw [hlen_w']; omega⟩)),
          2 * (a + 1), ?_, ?_⟩
        · exact progGe2 (by omega)
            (fun hp => False.elim (not_popsTop_encZDataL_encZDataL u w' hp))
            (fun _ => by simp [topFrameBitLen, frameBitLen, specR])
        · rw [evalCfg_C, evalCfg_C, eL_encZDataL, eL_encZDataL, eR_R2_push, eR_encRDataR]
          exact push_false_rep (a + 1) u (rdata z)
      · -- C normal: R is [], (R1, d) :: rr, or (R0, 0) :: rr!
        rcases encRDataR_head_case z hz_trim with ⟨rfl, hrz⟩ |
          ⟨d, z_hi, hzhi_trim, hzhi_0, rfl, hrz⟩ |
          ⟨zt, hzt_trim, hzt_ne, rfl, hrz⟩
        · -- R = [] -> DL in 1 raw step!
          rw [hrz] at hsm ⊢
          have hstep_eq : stepMacro ⟨.C, Fin.elim0, Fin.elim0, encZDataL w, []⟩ =
              some (mkSys .DL (encZDataL w) [(.R1, 0)]) := by
            cases hw_c : w with
            | nil => rfl
            | cons b wt => cases b <;> rfl
          rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
          simp only [valB, Nat.zero_add] at hval
          refine ⟨⟨w, [true], rfl, rfl, by simp, rfl, hw1, by simp [valB]; omega⟩, 1, ?_, ?_⟩
          · refine ⟨le_rfl,
              fun hd _ => absurd ⟨[], [], encZDataL w, rfl, rfl, le_rfl⟩ hd,
              fun hd _ => absurd (preservesOrGrows_of_bitLen_le (by
                simp [stackBitLen, frameBitLen, specR])) hd,
              fun hp => False.elim (not_popsTop_of_len_le le_rfl hp),
              fun hp => by rcases hp with ⟨_, h⟩; nomatch h⟩
          · rw [evalCfg_C, evalCfg_DL, eL_encZDataL]
            change ((Conf w default)) [target_tm]⊢^{1} (([0] +> data w) <{{3}}
              ([1, 0, 0, 0, 0] +> default))
            have h0 : (default : zB) = [0] +> default := Counter.zero_cons_default.symm
            have h10 : ([1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = [1] +> default := by
              change (1 : Fin 2) >> ([0, 0, 0, 0] +> default) = _; rw [zero4_default]; rfl
            rw [h10]
            have h1 := step_to_HL 2 3 0 1 [] ([0] +> data w) default rfl
            rw [← h0] at h1
            exact h1
        · -- R = (R1, d) :: encRDataR z_hi -> C ((L5, d) :: L) (encRDataR z_hi) in 5*(d+1) steps!
          rw [hrz] at hsm ⊢
          have hstep_eq : stepMacro ⟨.C, Fin.elim0, Fin.elim0, encZDataL w,
            (.R1, d) :: encRDataR z_hi⟩ =
              some (mkSys .C ((.L5, d) :: encZDataL w) (encRDataR z_hi)) := by
            cases hw_c : w with
            | nil => rfl
            | cons b wt => cases b <;> rfl
          rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
          rw [valB_append, List.length_replicate, valB_replicate_true] at hval
          refine ⟨Or.inl ⟨d, w, z_hi, rfl, hzhi_trim, hzhi_0, rfl, hw1, by omega⟩,
            5 * (d + 1), ?_, ?_⟩
          · exact progGe2 (by omega)
              (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
              (fun _ => by simp [topFrameBitLen, frameBitLen, specR])
          · rw [evalCfg_C, evalCfg_C, ← hrz, eR_encRDataR, eR_encRDataR, eL_L5_cons]
            have hr_app : rdata (List.replicate (d + 1) true ++ z_hi) =
                rdataOn (List.replicate (d + 1) true) (rdata z_hi) := rdataOn_append _ _ default
            rw [hr_app]
            exact d_scan_true (d + 1) (eL (encZDataL w)) (rdata z_hi)
        · -- R = (R0, 0) :: encRDataR zt -> DL L (pushRun R1 0 (encRDataR zt)) in 1 raw step!
          rw [hrz] at hsm ⊢
          have hstep_eq : stepMacro ⟨.C, Fin.elim0, Fin.elim0, encZDataL w,
            (.R0, 0) :: encRDataR zt⟩ =
              some (mkSys .DL (encZDataL w) (pushRun .R1 0 (encRDataR zt))) := by
            cases hw_c : w with
            | nil => rfl
            | cons b wt => cases b <;> rfl
          rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
          simp only [valB] at hval
          have hbit_le : stackBitLen specR ((.R0, 0) :: encRDataR zt) ≤
              stackBitLen specR (pushRun .R1 0 (encRDataR zt)) := by
            rw [stackBitLen_pushRun_R1]; simp [stackBitLen, frameBitLen, specR]
          have hnp_R : ¬ PopsTop ((.R0, 0) :: encRDataR zt) (pushRun .R1 0 (encRDataR zt)) := by
            rintro ⟨f, hf⟩
            cases h : encRDataR zt with
            | nil => rw [h] at hf; simp [pushRun] at hf
            | cons g r =>
                rcases g with ⟨t, d⟩
                rw [h] at hf; dsimp only [pushRun] at hf
                split at hf
                · injection hf with _ htail; injection htail with hhd _; injection hhd with _ hd;
                  omega
                · have := congrArg List.length hf; simp at this
          refine ⟨⟨w, true :: zt, rfl, by rw [trimB_cons_true, hzt_trim], by simp, rfl, hw1,
            by simp only [valB]; omega⟩, 1, ?_, ?_⟩
          · refine ⟨le_rfl,
              fun hd _ => absurd ⟨[], [], encZDataL w, rfl, rfl, le_rfl⟩ hd,
              fun hd _ => absurd (preservesOrGrows_of_bitLen_le hbit_le) hd,
              fun hp => False.elim (not_popsTop_of_len_le le_rfl hp),
              fun hp => False.elim (hnp_R hp)⟩
          · rw [evalCfg_C, evalCfg_DL, ← hrz, eR_encRDataR, eR_pushRun_R1, eR_encRDataR]
            exact step_to_HL 2 3 0 1 [0, 0, 0, 0] (eL (encZDataL w)) (rdata zt) rfl
  | DL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨w, z, rfl, hz_trim, hz_ne, rfl, hw1, hval⟩
      cases w with
      | nil => simp at hw1
      | cons b wt =>
          cases b with
          | false =>
              -- DL Lz0 -> C (true :: wt) in 5 raw steps!
              dsimp only [encZDataL, stepMacro] at hsm
              injection hsm with hs'; subst hs'
              simp only [remB] at hval
              refine ⟨Or.inr (Or.inr (Or.inr ⟨true :: wt, z, rfl, hz_trim, rfl, by simp,
                by simp only [remB, List.length_cons] at hval ⊢; omega⟩)), 5, ?_, ?_⟩
              · exact progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp [encZDataL]) hp))
                  (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp))
              · rw [evalCfg_DL, evalCfg_C, eL_encZDataL]
                change (([0] +> data (false :: wt)) <{{3}} eR (encRDataR z)) [target_tm]⊢^{5}
                  (eL (encZDataL (true :: wt)) {{2}}> eR (encRDataR z))
                rw [eL_encZDataL]
                exact chk 5 3 2 [1, 0] [0] [0, 1, 1] [] (data wt) (eR (encRDataR z))
                  (cfg_headLeft_eq_headRight 3 0 [1, 0] [] (data wt) (eR (encRDataR z))) rfl (by
                    decide)
          | true =>
              -- DL Lz1 -> BL (encDataL wt) (pushRun R2 0 (encRDataR z)) in 3 raw steps!
              have hne_wt : encDataL wt ≠ [] := encDataL_ne_nil wt
              have hstep_eq : stepMacro ⟨.DL, Fin.elim0, Fin.elim0, encZDataL (true :: wt),
                encRDataR z⟩ =
                  some (mkSys .BL (encDataL wt) (pushRun .R2 0 (encRDataR z))) := by
                dsimp only [encZDataL]
                cases h : encDataL wt with
                | nil => exact absurd h hne_wt
                | cons f r => rfl
              rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
              rw [pushRun_R2_encRDataR]
              simp only [remB, List.length_cons] at hval
              refine ⟨Or.inl ⟨0, wt, z, rfl, hz_trim, hz_ne, rfl, by
                rw [show 0 + 1 + wt.length + 1 = wt.length + 1 + 1 by omega]; simpa using hval⟩,
                3, ?_, ?_⟩
              · exact progGe2 (by omega)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL, encZDataL])
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
              · rw [evalCfg_DL, evalCfg_BL, eL_encZDataL, eL_encDataL, eR_R2_push]
                exact chk_to_HL false false 2 3 1 1 1 1 [1, 1] [0] [] [1, 1]
                  (data wt) (eR (encRDataR z)) (fun h => nomatch h) (fun h => nomatch h)
                  (cfg_headLeft_eq_headRight 3 0 [1, 1] [] (data wt) (eR (encRDataR z))) rfl (by
                    decide) rfl
  | BL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨a, wt, z, rfl, hz_trim, hz_ne, rfl, hval⟩ |
        ⟨wt, z, rfl, hz_trim, hz_ne, rfl, hwt1, hval⟩
      · -- BL with R = (R2, a) :: encRDataR z!
        rcases encDataL_cons_true_split wt with ⟨d, heq, rfl⟩ | ⟨d, wt', heq, rfl⟩ | ⟨wt', rfl⟩
        · -- wt = true^d, L = [(L1, d)] -> C1!
          rw [heq] at hsm ⊢
          rw [remB_replicate_true, List.length_replicate, Nat.mul_zero, Nat.add_zero] at hval
          cases d with
          | zero =>
              dsimp only [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hvc : ValidC1Tail (a + 1 + 0) (2 ^ (a + 1) * remB [] + (2 ^ (a + 1) - 1)) z := by
                simpa [remB] using validC1Tail_of_LOverflow (a + 1) z (by omega) hz_trim hz_ne (by
                  simpa using hval)
              refine ⟨Or.inl ⟨a, [], z, rfl, hz_trim, rfl, hvc⟩, 5, ?_, ?_⟩
              · exact progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                  (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp))
              · rw [evalCfg_BL, evalCfg_C1, ← heq, eL_encDataL]
                exact cReset_0 (eR ((.R2, a) :: encRDataR z))
          | succ d' =>
              dsimp only [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hpush : pushRun .R2 d' ((.R2, a) :: encRDataR z) = (.R2, a + d' + 1)
                :: encRDataR z := by
                rfl
              rw [hpush]
              have hvc : ValidC1Tail (a + d' + 1 + 1 + 0)
                  (2 ^ (a + d' + 1 + 1) * remB [] + (2 ^ (a + d' + 1 + 1) - 1)) z := by
                have hlen_eq : a + d' + 1 + 1 = a + 1 + (d' + 1) := by omega
                rw [hlen_eq]
                simpa [remB] using validC1Tail_of_LOverflow (a + 1 + (d' + 1)) z (by
                  omega) hz_trim hz_ne hval
              refine ⟨Or.inl ⟨a + d' + 1, [], z, rfl, hz_trim, rfl, hvc⟩, 2 * (d' + 1) + 5, ?_, ?_⟩
              · exact progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
              · rw [evalCfg_BL, evalCfg_C1, ← heq, eL_encDataL, ← hpush, eR_pushRun_R2]
                exact cReset (d' + 1) (eR ((.R2, a) :: encRDataR z))
        · -- wt = true^(d+1) ++ false :: wt', L = (L1, d) :: encDataL (false :: wt') -> BL!
          have hne_f : encDataL (false :: wt') ≠ [] := encDataL_ne_nil _
          rw [heq] at hsm ⊢
          have hstep_eq : stepMacro ⟨.BL, Fin.elim0, Fin.elim0,
              (.L1, d) :: encDataL (false :: wt'), (.R2, a) :: encRDataR z⟩ =
              some (mkSys .BL (encDataL (false :: wt')) (pushRun .R2 d
                ((.R2, a) :: encRDataR z))) := by
            cases h : encDataL (false :: wt') with
            | nil => exact absurd h hne_f
            | cons f r => cases d <;> rfl
          rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
          have hpush : pushRun .R2 d ((.R2, a) :: encRDataR z) = (.R2, a + d + 1) :: encRDataR z :=
            rfl
          rw [hpush]
          rw [remB_append, List.length_replicate, remB_replicate_true, Nat.add_zero,
            List.length_append, List.length_replicate] at hval
          have hval' : valB z + 2 ^ (a + d + 1 + 1) * remB (false :: wt') <
              2 ^ (a + d + 1 + 1 + (false :: wt').length + 1) := by
            have h1 : a + d + 1 + 1 = (a + 1) + (d + 1) := by omega
            have h2 : a + d + 1 + 1 + (false :: wt').length + 1 =
                a + 1 + (d + 1 + (false :: wt').length) + 1 := by omega
            rw [h2, h1, Nat.pow_add, Nat.mul_assoc]; simpa only [Nat.add_zero] using hval
          refine ⟨Or.inl ⟨a + d + 1, false :: wt', z, rfl, hz_trim, hz_ne, rfl, hval'⟩,
            2 * (d + 1), ?_, ?_⟩
          · exact progGe2 (by omega)
              (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
              (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
          · rw [evalCfg_BL, evalCfg_BL, eL, encHalf_cons, ← hpush, eR_pushRun_R2]
            simp only [specL, Nat.one_mul]
            exact bl_l1_rep (d + 1) (eL (encDataL (false :: wt'))) (eR ((.R2, a) :: encRDataR z))
        · -- wt = false :: wt' -> C (true :: wt') in 4 raw steps!
          rcases encDataL_cons_false_eq wt' with ⟨d, lr, h0, h1⟩
          rw [h0] at hsm ⊢
          have hstep_eq : stepMacro ⟨.BL, Fin.elim0, Fin.elim0, (.L0, d) :: lr,
            (.R2, a) :: encRDataR z⟩ =
              some (mkSys .C (encZDataL (true :: wt')) ((.R2, a) :: encRDataR z)) := by
            cases d <;> simp only [stepMacro] <;> rw [← h1]
          rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
          simp only [remB, List.length_cons] at hval
          refine ⟨Or.inr (Or.inr (Or.inl ⟨a, true :: wt', z, rfl, hz_trim, hz_ne, rfl, by
            simp only [remB, List.length_cons]; exact hval⟩)), 4, ?_, ?_⟩
          · refine progGe2 (by omega) ?_ (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp))
            intro hp
            have hle : ((.L0, d) :: lr).length ≤ (encZDataL (true :: wt')).length := by
              rw [← h1]; cases d <;> simp
            exact absurd hp (not_popsTop_of_len_le hle)
          · rw [evalCfg_BL, evalCfg_C, ← h0, eL_encDataL, eL_encZDataL]
            exact chk 4 1 2 [0] [1, 1] [0, 1, 1] [] (data wt') (eR ((.R2, a) :: encRDataR z))
              (cfg_headLeft_eq_headRight 1 1 [0] [1] (data wt') (eR ((.R2, a) :: encRDataR z))) rfl
                (by decide)
      · -- BL with R = encRDataR z (k = 0, entered from A0 empty!)
        rcases encDataL_cons_true_split wt with ⟨d, heq, rfl⟩ | ⟨d, wt', heq, rfl⟩ | ⟨wt', rfl⟩
        · -- wt = true^d, d >= 1 since hwt1!
          rw [heq] at hsm ⊢
          rw [List.length_replicate] at hwt1
          cases d with
          | zero => omega
          | succ d' =>
              dsimp only [stepMacro] at hsm; injection hsm with hs'; subst hs'
              rw [pushRun_R2_encRDataR]
              rw [remB_replicate_true, List.length_replicate, Nat.add_zero] at hval
              have hvc : ValidC1Tail (d' + 1 + 0) (2 ^ (d' + 1) * remB []
                + (2 ^ (d' + 1) - 1)) z := by
                simpa [remB] using validC1Tail_of_LOverflow (d' + 1) z (by omega) hz_trim hz_ne hval
              refine ⟨Or.inl ⟨d', [], z, rfl, hz_trim, rfl, hvc⟩, 2 * (d' + 1) + 5, ?_, ?_⟩
              · exact progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
              · rw [evalCfg_BL, evalCfg_C1, ← heq, eL_encDataL, eR_R2_push]
                exact cReset (d' + 1) (eR (encRDataR z))
        · -- wt = true^(d+1) ++ false :: wt' -> BL (false :: wt') ((R2, d) :: encRDataR z)!
          have hne_f : encDataL (false :: wt') ≠ [] := encDataL_ne_nil _
          rw [heq] at hsm ⊢
          have hstep_eq : stepMacro ⟨.BL, Fin.elim0, Fin.elim0,
              (.L1, d) :: encDataL (false :: wt'), encRDataR z⟩ =
              some (mkSys .BL (encDataL (false :: wt')) (pushRun .R2 d (encRDataR z))) := by
            cases h : encDataL (false :: wt') with
            | nil => exact absurd h hne_f
            | cons f r => cases d <;> rfl
          rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
          rw [pushRun_R2_encRDataR]
          rw [remB_append, List.length_replicate, remB_replicate_true, Nat.add_zero,
            List.length_append, List.length_replicate] at hval
          refine ⟨Or.inl ⟨d, false :: wt', z, rfl, hz_trim, hz_ne, rfl, hval⟩, 2 * (d + 1), ?_, ?_⟩
          · exact progGe2 (by omega)
              (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
              (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
          · rw [evalCfg_BL, evalCfg_BL, eL, encHalf_cons, eR_R2_push]
            simp only [specL, Nat.one_mul]
            exact bl_l1_rep (d + 1) (eL (encDataL (false :: wt'))) (eR (encRDataR z))
        · -- wt = false :: wt' -> C (true :: wt') (encRDataR z) in 4 raw steps!
          rcases encDataL_cons_false_eq wt' with ⟨d, lr, h0, h1⟩
          rw [h0] at hsm ⊢
          have hstep_eq : stepMacro ⟨.BL, Fin.elim0, Fin.elim0, (.L0, d) :: lr, encRDataR z⟩ =
              some (mkSys .C (encZDataL (true :: wt')) (encRDataR z)) := by
            cases d <;> simp only [stepMacro] <;> rw [← h1]
          rw [hstep_eq] at hsm; injection hsm with hs'; subst hs'
          simp only [remB, List.length_cons] at hval
          refine ⟨Or.inr (Or.inr (Or.inr ⟨true :: wt', z, rfl, hz_trim, rfl, by simp,
            by simp only [remB, List.length_cons]; exact hval⟩)), 4, ?_, ?_⟩
          · refine progGe2 (by omega) ?_ (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp))
            intro hp
            have hle : ((.L0, d) :: lr).length ≤ (encZDataL (true :: wt')).length := by
              rw [← h1]; cases d <;> simp
            exact absurd hp (not_popsTop_of_len_le hle)
          · rw [evalCfg_BL, evalCfg_C, ← h0, eL_encDataL, eL_encZDataL]
            exact chk 4 1 2 [0] [1, 1] [0, 1, 1] [] (data wt') (eR (encRDataR z))
              (cfg_headLeft_eq_headRight 1 1 [0] [1] (data wt') (eR (encRDataR z))) rfl (by decide)
  | C1 =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨a, u, z, rfl, hz_trim, rfl, hvc⟩ | ⟨u, z, rfl, hz_trim, rfl, hvc⟩
      · -- C1 with R = (R2, a) :: encRDataR z -> C1 (false^(a+1) ++ u) (encRDataR z)!
        dsimp only [stepMacro] at hsm
        rw [decZDataL_encZDataL] at hsm
        injection hsm with hs'; subst hs'
        set w' := List.replicate (a + 1) false ++ u
        have hlen_w' : w'.length = a + 1 + u.length := by simp [w']
        have hrem_w' : remB w' = 2 ^ (a + 1) * remB u + (2 ^ (a + 1) - 1) := by
          simp [w', remB_append, remB_replicate_false]
        rw [← hlen_w', ← hrem_w'] at hvc
        refine ⟨Or.inr ⟨w', z, rfl, hz_trim, rfl, hvc⟩, 2 * (a + 1), ?_, ?_⟩
        · exact progGe2 (by omega)
            (fun hp => False.elim (not_popsTop_encZDataL_encZDataL u w' hp))
            (fun _ => by simp [topFrameBitLen, frameBitLen, specR])
        · rw [evalCfg_C1, evalCfg_C1, eL_encZDataL, eL_encZDataL, eR_R2_push, ones_shift1 (a + 1)]
          exact push_false_rep (a + 1) u ([1] +> eR (encRDataR z))
      · -- C1 with R = encRDataR z!
        rcases encRDataR_head_case z hz_trim with ⟨rfl, hrz⟩ |
          ⟨d, z_hi, hzhi_trim, hzhi_0, rfl, hrz⟩ |
          ⟨zt, hzt_trim, hzt_ne, rfl, hrz⟩
        · -- R = [] -> C ((L5, 0) :: L) [] in 5 raw steps!
          rw [hrz] at hsm ⊢
          dsimp only [stepMacro] at hsm; injection hsm with hs'; subst hs'
          have hu1 : 1 ≤ u.length := hvc.1
          have hrem_le := remB_le u
          have hpu2 : 2 ≤ 2 ^ u.length := by
            have : 2 ^ 1 ≤ 2 ^ u.length := Nat.pow_le_pow_right (by decide) hu1
            omega
          have hval_ok : (2 ^ (0 + 1) - 1) + 2 ^ (0 + 1) * valB [] + remB u + 1
            < 2 ^ (u.length + 1) := by
            simp only [valB, Nat.pow_succ]; omega
          refine ⟨Or.inl ⟨0, u, [], rfl, rfl, Or.inl rfl, rfl, hu1, hval_ok⟩, 5, ?_, ?_⟩
          · exact progGe2 (by omega)
              (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
              (fun hp => by rcases hp with ⟨_, h⟩; nomatch h)
          · have hL5 : eL ((.L5, 0) :: encZDataL u) = ones5 +> eL (encZDataL u) := rfl
            rw [evalCfg_C1, evalCfg_C, hL5]
            change ((eL (encZDataL u)) {{2}}> ([1] +> default)) [target_tm]⊢^{5}
              ((ones5 +> eL (encZDataL u)) {{2}}> default)
            have h10 : ([1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = [1] +> default := by
              change (1 : Fin 2) >> ([0, 0, 0, 0] +> default) = _; rw [zero4_default]; rfl
            rw [← h10]
            exact chk 5 2 2 [] [1, 0, 0, 0, 0] ones5 [] (eL (encZDataL u)) default rfl rfl (by
              decide)
        · -- R = (R1, d) :: encRDataR z_hi!
          rw [hrz] at hsm ⊢
          rcases hvc with ⟨hu1, hlen_zt, hrem_zt⟩
          cases d with
          | zero =>
              cases hrzhi : encRDataR z_hi with
              | nil =>
                  -- R = [(R1, 0)] -> DL (false :: u) [(R1, 0)] in 3 raw steps!
                  rw [hrzhi] at hsm
                  dsimp only [stepMacro] at hsm
                  rw [decZDataL_encZDataL] at hsm; injection hsm with hs'; subst hs'
                  have hzhi_nil : z_hi = [] := by
                    have := (encRDataR_eq_nil_iff z_hi).mp hrzhi
                    rw [hzhi_trim] at this; exact this
                  subst hzhi_nil
                  have hrem_le := remB_le u
                  have hpu := pow2_pos u.length
                  refine ⟨⟨false :: u, [true], rfl, rfl, by simp, rfl, by simp, by
                    simp only [valB, remB, List.length_cons, Nat.pow_succ]; omega⟩, 3, ?_, ?_⟩
                  · exact progGe2 (by omega)
                      (fun hp => False.elim (not_popsTop_encZDataL_encZDataL u (false :: u) hp))
                      (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp))
                  · rw [evalCfg_C1, evalCfg_DL, eL_encZDataL, eL_encZDataL]
                    change (Conf u ([1, 1, 0, 0, 0, 0] +> default)) [target_tm]⊢^{3}
                      (([0] +> data (false :: u)) <{{3}} ([1, 0, 0, 0, 0] +> default))
                    have h1 : (Conf u ([1, 1] +> default)) [target_tm]⊢^{2}
                      (Conf (false :: u) default) :=
                      push_false_step u default
                    have h2 : (Conf (false :: u) ([0] +> default)) [target_tm]⊢^{1}
                        (([0] +> data (false :: u)) <{{3}} ([1] +> default)) :=
                      step_to_HL 2 3 0 1 [] ([0] +> data (false :: u)) default rfl
                    have h11 : ([1, 1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB) = [1,
                      1] +> default := by
                      change (1 : Fin 2) >> ((1 : Fin 2) >> ([0, 0, 0, 0] +> default)) = _
                      rw [zero4_default]; rfl
                    have h10 : ([1, 0, 0, 0, 0] : List (Fin 2)) +> (default : zB)
                      = [1] +> default := by
                      change (1 : Fin 2) >> ([0, 0, 0, 0] +> default) = _; rw [zero4_default]; rfl
                    rw [h11, h10]
                    rw [show (default : zB) = [0] +> default from
                      Counter.zero_cons_default.symm] at h1
                    exact ms_trans h1 h2
              | cons f r =>
                  -- R = (R1, 0) :: f :: r -> C (false :: u) ((Rz4, 0) :: f :: r) in 2 raw steps!
                  rw [hrzhi] at hsm
                  dsimp only [stepMacro] at hsm
                  rw [decZDataL_encZDataL] at hsm; injection hsm with hs'; subst hs'
                  have hne_zhi : z_hi ≠ [] := fun h0 => by subst h0; simp [encRDataR] at hrzhi
                  refine ⟨Or.inr (Or.inl ⟨false :: u, z_hi, rfl, hzhi_trim, hne_zhi,
                    congrArg ((.Rz4, 0) :: ·) hrzhi.symm,
                    by
                      change z_hi.length ≤ u.length at hlen_zt; simp only [List.length_cons]; omega,
                    by simp only [remB]; exact hrem_zt⟩),
                    2, ?_, ?_⟩
                  · exact progGe2 (by omega)
                      (fun hp => False.elim (not_popsTop_encZDataL_encZDataL u (false :: u) hp))
                      (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                  · rw [evalCfg_C1, evalCfg_C, eL_encZDataL, eL_encZDataL]
                    exact push_false_step u ([0, 0, 0, 0] +> eR (f :: r))
          | succ d' =>
              -- R = (R1, d'+1) :: encRDataR z_hi -> C (false :: u) ((Rz4, 0) :: (R1, d') ::
              -- encRDataR z_hi)!
              dsimp only [stepMacro] at hsm
              rw [decZDataL_encZDataL] at hsm; injection hsm with hs'; subst hs'
              set z_tail := List.replicate (d' + 1) true ++ z_hi
              have hzt_trim : trimB z_tail = z_tail := by
                rw [trimB_replicate_true, hzhi_trim]
              have hzt_enc : encRDataR z_tail = (.R1, d') :: encRDataR z_hi :=
                encRDataR_replicate_true d' z_hi hzhi_0
              refine ⟨Or.inr (Or.inl ⟨false :: u, z_tail, rfl, hzt_trim, by simp [z_tail],
                congrArg ((.Rz4, 0) :: ·) hzt_enc.symm,
                by change z_tail.length ≤ u.length at hlen_zt; simp only [List.length_cons]; omega,
                by simp only [remB]; exact hrem_zt⟩),
                2, ?_, ?_⟩
              · exact progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_encZDataL_encZDataL u (false :: u) hp))
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
              · rw [evalCfg_C1, evalCfg_C, eL_encZDataL, eL_encZDataL, eR_R1_push (d' + 1)]
                have hRz4 : eR ((.Rz4, 0) :: (.R1, d') :: encRDataR z_hi) =
                    [0, 0, 0, 0] +> eR ((.R1, d') :: encRDataR z_hi) := rfl
                rw [hRz4, eR_R1_push d', Counter.pow_succ_list, append_assoc_blank]
                exact push_false_step u ([0, 0, 0, 0] +> (([1, 0, 0, 0, 0] ^ (d' + 1)) +> eR
                  (encRDataR z_hi)))
        · -- R = (R0, 0) :: encRDataR zt -> resolveC1R0!
          rw [hrz] at hsm ⊢
          dsimp only [stepMacro] at hsm
          rw [decZDataL_encZDataL, ← hrz, decRDataR_encRDataR, hz_trim] at hsm
          injection hsm with hs'; subst hs'
          have hne_tz : trimB (false :: zt) ≠ [] := by rw [hz_trim]; simp
          rcases trimB_ne_nil_exists_true (false :: zt) hne_tz with ⟨d, z3, hdz, hz3_trim⟩
          rw [hz_trim] at hdz
          have hd_pos : 1 ≤ d := by cases d <;> simp at hdz ⊢
          have hsp : splitLeadingFalse (false :: zt) = (d, z3) := by
            rw [hdz, splitLeadingFalse_spec]
          simp only [ValidC1Tail, hsp] at hvc
          simp only [hsp]
          have hcond :
              (((d - 1) + 1 + (trimB z3).length ≤ u.length ∧ 2 ^ ((d - 1) + 2) - 2 ≤ remB u ∧
                2 ^ (trimB z3).length ≤ 2 * (remB u - (2 ^ ((d - 1) + 2) - 2))) ∨
              (trimB z3 = [] ∧ (d - 1) + 1 = u.length ∧ remB u = 2 ^ u.length - 1)) := by
            rw [hz3_trim, show (d - 1) + 1 = d by omega, show (d - 1) + 2 = d + 1 by omega]
            exact hvc.2
          have hres := resolveC1R0_sound u (d - 1) z3 hcond
          rcases hres.2 with ⟨n, hn, hrun⟩
          refine ⟨hres.1, n, ?_, ?_⟩
          · refine progGe2 (by omega)
              (fun hp => by rw [topFrameBitLen_encZDataL]; omega)
              (fun _ => by simp [topFrameBitLen, frameBitLen, specR]; omega)
          · rw [evalCfg_C1, eL_encZDataL, ← hrz, eR_encRDataR, hdz, show d = (d - 1) + 1 by omega]
            exact hrun

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hsm ⊢
  cases m with
  | A0 =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨w, rfl, hR⟩
      rcases hR with ⟨rfl, _⟩ | rfl | rfl | ⟨z, _, _, rfl⟩
      · simp [stepMacro] at hsm
      · simp [stepMacro] at hsm
      · -- A0 with R = [(R2, 0)] -> halts in 1 raw step at F1!
        refine ⟨1, (([0, 1, 1, 1] +> eL (encZDataL w)) {{5}}> ([1] +> default)), by decide, by
          decide,
          ?_, ?_⟩
        · rw [evalCfg_A0]
          exact chk 1 0 5 [1, 1, 1] [1, 1] [0, 1, 1, 1] [1] (eL (encZDataL w)) default rfl rfl (by
            decide)
        · simp [step, target_tm, ListBlank.append]
      · -- A0 with R = (R2, 0) :: (Rz4, 0) :: encRDataR z -> halts in 1 raw step at F1!
        refine ⟨1, (([0, 1, 1, 1] +> eL (encZDataL w)) {{5}}> ([1, 0, 0, 0,
          0] +> eR (encRDataR z))),
          by decide, by decide, ?_, ?_⟩
        · rw [evalCfg_A0]
          exact chk 1 0 5 [1, 1, 1] [1, 1] [0, 1, 1, 1] [1]
            (eL (encZDataL w)) ([0, 0, 0, 0] +> eR (encRDataR z)) rfl rfl (by decide)
        · simp [step, target_tm, ListBlank.append]
  | C =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨d, w, z_hi, rfl, hzhi_trim, hzhi_0, rfl, _⟩ |
        ⟨w, z, rfl, _, _, rfl, _⟩ | ⟨a, u, z, rfl, _, _, rfl, _⟩ | ⟨w, z, rfl, hz_trim, rfl, _⟩
      · rcases hzhi_0 with rfl | ⟨zt, rfl⟩
        · simp [encRDataR, stepMacro] at hsm
        · have hne : trimB zt ≠ [] := by intro h0; simp [trimB, h0] at hzhi_trim
          have hne_r : encRDataR zt ≠ [] := fun h0 => hne ((encRDataR_eq_nil_iff zt).mp h0)
          cases h : encRDataR zt with
          | nil => exact absurd h hne_r
          | cons f r =>
              have hr : encRDataR (false :: zt) = (.R0, 0) :: f :: r := by simp [encRDataR, h]
              rw [hr] at hsm; simp [stepMacro] at hsm
      · cases w with
        | nil =>
            dsimp only [encZDataL, stepMacro] at hsm
            split at hsm <;> (try split at hsm) <;> nomatch hsm
        | cons b _ =>
            cases b with
            | false =>
                dsimp only [encZDataL, stepMacro] at hsm
                split at hsm <;> (try split at hsm) <;> nomatch hsm
            | true =>
                dsimp only [encZDataL, stepMacro] at hsm
                split at hsm <;> (try split at hsm) <;> nomatch hsm
      · cases u with
        | nil => simp [encZDataL, stepMacro] at hsm
        | cons b _ => cases b <;> simp [encZDataL, stepMacro] at hsm
      · rcases encRDataR_head_case z hz_trim with ⟨rfl, hrz⟩ | ⟨d, z_hi, _, _, rfl, hrz⟩ | ⟨zt, _,
          _, rfl, hrz⟩
        · rw [hrz] at hsm
          cases w with
            | nil => simp [encZDataL, stepMacro] at hsm
            | cons b _ => cases b <;> simp [encZDataL, stepMacro] at hsm
        · rw [hrz] at hsm
          cases w with
            | nil => simp [encZDataL, stepMacro] at hsm
            | cons b _ => cases b <;> simp [encZDataL, stepMacro] at hsm
        · rw [hrz] at hsm
          cases w with
            | nil => simp [encZDataL, stepMacro] at hsm
            | cons b _ => cases b <;> simp [encZDataL, stepMacro] at hsm
  | DL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨w, z, rfl, _, _, rfl, hw1, _⟩
      cases w with
      | nil => simp at hw1
      | cons b wt =>
          cases b
          · simp [encZDataL, stepMacro] at hsm
          · cases h : encDataL wt with
            | nil => exact absurd h (encDataL_ne_nil wt)
            | cons f r => simp [encZDataL, h, stepMacro] at hsm
  | BL =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨_, wt, _, rfl, _⟩ | ⟨wt, _, rfl, _⟩
      · rcases encDataL_cons_true_split wt with ⟨d, heq, _⟩ | ⟨d, wt', heq, _⟩ | ⟨wt', rfl⟩
        · rw [heq] at hsm; cases d <;> simp [stepMacro] at hsm
        · rw [heq] at hsm
          cases h : encDataL (false :: wt') with
          | nil => exact absurd h (encDataL_ne_nil _)
          | cons f r => cases d <;> simp [h, stepMacro] at hsm
        · rcases encDataL_cons_false_eq wt' with ⟨d, lr, h0, _⟩
          rw [h0] at hsm; cases d <;> simp [stepMacro] at hsm
      · rcases encDataL_cons_true_split wt with ⟨d, heq, _⟩ | ⟨d, wt', heq, _⟩ | ⟨wt', rfl⟩
        · rw [heq] at hsm; cases d <;> simp [stepMacro] at hsm
        · rw [heq] at hsm
          cases h : encDataL (false :: wt') with
          | nil => exact absurd h (encDataL_ne_nil _)
          | cons f r => cases d <;> simp [h, stepMacro] at hsm
        · rcases encDataL_cons_false_eq wt' with ⟨d, lr, h0, _⟩
          rw [h0] at hsm; cases d <;> simp [stepMacro] at hsm
  | C1 =>
      simp only [ValidState, ValidMode] at hv
      rcases hv with ⟨_, _, _, rfl, _, rfl, _⟩ | ⟨_, z, rfl, hz_trim, rfl, _⟩
      · simp [stepMacro] at hsm
      · rcases encRDataR_head_case z hz_trim with ⟨rfl, hrz⟩ | ⟨d, z_hi, _, _, rfl, hrz⟩ | ⟨zt, _,
          _, rfl, hrz⟩
        · rw [hrz] at hsm; simp [stepMacro] at hsm
        · rw [hrz] at hsm
          cases d with
          | zero => cases hr : encRDataR z_hi <;> rw [hr] at hsm <;> simp [stepMacro] at hsm
          | succ d' => simp [stepMacro] at hsm
        · rw [hrz] at hsm; simp [stepMacro] at hsm

/-! ## Section 6: Orbit Checkpoints (`s₀` .. `s695`), Depth Family, and Unbounded Run-Drain
Family -/

private def altWord : ℕ → List Bool
  | 0 => [false, true]
  | n + 1 => false :: true :: altWord n

private theorem head_pushRun {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ)
    (L : List (Tok × ℕ)) :
    ∃ d r, pushRun t k L = (t, d) :: r := by
  cases L with
  | nil => exact ⟨k, [], rfl⟩
  | cons g r =>
      rcases g with ⟨t', d'⟩
      dsimp only [pushRun]
      split
      · exact ⟨d' + k + 1, r, rfl⟩
      · exact ⟨k, (t', d') :: r, rfl⟩

private theorem encDataL_altWord_len : ∀ n : ℕ, 2 * n + 2 ≤ (encDataL (altWord n)).length
  | 0 => by decide
  | n + 1 => by
      have ih := encDataL_altWord_len n
      have h0 : ∃ r, encDataL (altWord n) = (.L0, 0) :: r := by
        cases n with
        | zero => exact ⟨[(.L1, 1)], rfl⟩
        | succ m =>
            change ∃ r, pushRun .L0 0 (pushRun .L1 0 (encDataL (altWord m))) = (.L0, 0) :: r
            rcases head_pushRun .L1 0 (encDataL (altWord m)) with ⟨d, r, hr⟩
            rw [hr]; exact ⟨(.L1, d) :: r, rfl⟩
      rcases h0 with ⟨r, hr⟩
      have heq : encDataL (altWord (n + 1)) = (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: r := by
        simp only [altWord, encDataL, hr, pushRun]; rfl
      rw [heq]; rw [hr] at ih; simp at ih ⊢; omega

private def sDepth (D : ℕ) : Sys := mkSys .C (encZDataL (altWord D)) []

private theorem valid_sDepth (D : ℕ) : ValidState (sDepth D) := by
  refine Or.inr (Or.inr (Or.inr ⟨altWord D, [], rfl, rfl, rfl, ?_, ?_⟩))
  · cases D <;> simp [altWord]
  · have hr := remB_le (altWord D)
    have hp := pow2_pos (altWord D).length
    simp only [valB, Nat.pow_succ]; omega

private theorem depth_sDepth (D : ℕ) : D ≤ (sDepth D).L.length + (sDepth D).R.length := by
  cases D with
  | zero => decide
  | succ k =>
      have h2 := encDataL_altWord_len k
      change k + 1 ≤ ((.Lz0, 0) :: pushRun .L1 0 (encDataL (altWord k))).length + 0
      have hge := len_pushRun_ge .L1 0 (encDataL (altWord k))
      simp only [List.length_cons, Nat.add_zero]; omega

private def s₀ : Sys := mkSys .A0 [(.Lz0, 0), (.L1, 0), (.L0, 0), (.L1, 0)] []
private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s64 : Sys := mkSys .C [(.Lz1, 0), (.L0, 2), (.L1, 0), (.L0, 0), (.L1, 0)] [(.R0, 0),
    (.R1, 2)]
private def s68 : Sys := mkSys .C [(.Lz0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L0, 0),
    (.L1, 0)] [(.R1, 3)]
private def s69 : Sys := mkSys .C [(.L5, 3), (.Lz0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L0, 0),
    (.L1, 0)] []
private def s140 : Sys := mkSys .DL [(.Lz1, 0), (.L0, 0), (.L1, 0), (.L0, 1), (.L1, 1)] [(.R1, 1),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0)]
private def s210 : Sys := mkSys .C [(.Lz1, 0), (.L1, 2)] [(.R2, 2), (.R1, 0), (.R0, 0), (.R1, 0),
    (.R0, 0), (.R1, 1)]
private def s280 : Sys := mkSys .C [(.Lz1, 0), (.L0, 0), (.L1, 2), (.L0, 4), (.L1, 0)] [(.R2, 3),
    (.R1, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0)]
private def s350 : Sys := mkSys .DL [(.Lz0, 0), (.L1, 0), (.L0, 2), (.L1, 3), (.L0, 4),
    (.L1, 0)] [(.R0, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R0, 0), (.R1, 0)]
private def s420 : Sys := mkSys .DL [(.Lz1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 4), (.L0, 4),
    (.L1, 0)] [(.R1, 2), (.R0, 0), (.R1, 1)]
private def s453 : Sys := mkSys .C [(.Lz0, 0), (.L1, 7), (.L0, 4), (.L1, 0)] [(.R1, 5)]
private def s520 : Sys := mkSys .C [(.Lz1, 0), (.L0, 3), (.L1, 0), (.L0, 3), (.L1, 0)] [(.R2, 3),
    (.R1, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)]
private def s590 : Sys := mkSys .DL [(.Lz0, 0), (.L1, 0), (.L0, 2), (.L1, 0), (.L0, 2), (.L1, 0),
    (.L0, 3), (.L1, 0)] [(.R0, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R0, 0), (.R1, 1)]
private def s660 : Sys := mkSys .DL [(.Lz1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1), (.L0, 2),
    (.L1, 0), (.L0, 3), (.L1, 0)] [(.R1, 2), (.R0, 0), (.R1, 2)]
private def s693 : Sys := mkSys .C [(.Lz0, 0), (.L1, 4), (.L0, 2), (.L1, 0), (.L0, 3),
    (.L1, 0)] [(.R1, 6)]
private def s695 : Sys := mkSys .DL [(.Lz0, 0), (.L1, 4), (.L0, 2), (.L1, 0), (.L0, 3),
    (.L1, 0)] [(.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0)]

private theorem r64 : iterWordMacro stepMacro 64 s₀ = some s64 := rfl
private theorem r68 : iterWordMacro stepMacro 68 s₀ = some s68 := iterChunk (n := 4) r64 rfl
private theorem r69 : iterWordMacro stepMacro 69 s₀ = some s69 := iterChunk (n := 1) r68 rfl
private theorem r140 : iterWordMacro stepMacro 140 s₀ = some s140 := iterChunk (n := 71) r69 rfl
private theorem r210 : iterWordMacro stepMacro 210 s₀ = some s210 := iterChunk (n := 70) r140 rfl
private theorem r280 : iterWordMacro stepMacro 280 s₀ = some s280 := iterChunk (n := 70) r210 rfl
private theorem r350 : iterWordMacro stepMacro 350 s₀ = some s350 := iterChunk (n := 70) r280 rfl
private theorem r420 : iterWordMacro stepMacro 420 s₀ = some s420 := iterChunk (n := 70) r350 rfl
private theorem r453 : iterWordMacro stepMacro 453 s₀ = some s453 := iterChunk (n := 33) r420 rfl
private theorem r520 : iterWordMacro stepMacro 520 s₀ = some s520 := iterChunk (n := 67) r453 rfl
private theorem r590 : iterWordMacro stepMacro 590 s₀ = some s590 := iterChunk (n := 70) r520 rfl
private theorem r660 : iterWordMacro stepMacro 660 s₀ = some s660 := iterChunk (n := 70) r590 rfl
private theorem r693 : iterWordMacro stepMacro 693 s₀ = some s693 := iterChunk (n := 33) r660 rfl
private theorem r695 : iterWordMacro stepMacro 695 s₀ = some s695 := iterChunk (n := 2) r693 rfl

private theorem encZDataL_rep_true : ∀ k : ℕ,
    encZDataL (List.replicate (k + 1) true) = [(.Lz1, 0), (.L1, k)] := by
  intro k
  change (.Lz1, 0) :: encDataL (List.replicate k true) = [(.Lz1, 0), (.L1, k)]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, encDataL, ih, pushRun]; rfl

private def sFam (d : ℕ) : Sys := mkSys .C [(.Lz1, 0), (.L1, d + 1)] [(.R1, d)]

private theorem valid_sFam (d : ℕ) : ValidState (sFam d) := by
  refine Or.inr (Or.inr (Or.inr ⟨List.replicate (d + 2) true, List.replicate (d + 1) true, ?_, ?_,
    ?_, ?_, ?_⟩))
  · exact (encZDataL_rep_true (d + 1)).symm
  · rw [show List.replicate (d + 1) true = List.replicate (d + 1) true ++ [] by simp,
      trimB_replicate_true]; rfl
  · rw [show List.replicate (d + 1) true = List.replicate (d + 1) true ++ [] by simp,
      encRDataR_replicate_true d [] (Or.inl rfl)]; rfl
  · simp
  · rw [valB_replicate_true, remB_replicate_true, List.length_replicate]
    have hp := pow2_pos (d + 1)
    have h1 : 2 ^ (d + 2 + 1) = 4 * 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.A0, .C, .DL, .BL, .C1], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.L0, .L1, .L5, .Lz0, .Lz1], [.R0, .R1, .R2, .Rz4],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .L0 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .L1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .L5 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .Lz0 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .Lz1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩),
      (fun t => match t with
        | .R0 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .R1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .R2 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .Rz4 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      match m with
      | .A0 => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .C => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .DL => Or.inr (Or.inl fun _ _ _ _ => rfl)
      | .BL => Or.inr (Or.inl fun _ _ _ _ => rfl)
      | .C1 => Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    validState_merged_anchored,
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.L0, .L1, .L5, .Lz0, .Lz1] 5
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.R0, .R1, .R2, .Rz4] 5
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨sDepth, fun D => ⟨valid_sDepth D, depth_sDepth D⟩⟩,
    ⟨s₀, ⟨[false, true, false], rfl, Or.inl ⟨rfl, by decide⟩⟩,
    by decide,
    ⟨45, by decide,
      chkLR 45 0 0 [] [] [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] [] rfl rfl (by decide)⟩,
    ⟨64, 695, s64, s695, by decide, by decide, by decide, r64, r695,
      by decide, by decide, by decide, by decide⟩,
    ⟨453, 693, 30, 35, s453, iterVal 1 s453, s693, iterVal 1 s693,
      by decide, by decide, by decide, by decide, by decide, r453, rfl, r693, rfl,
      Or.inr ⟨fin0_eq _, ⟨(.R1, 5), rfl⟩, by decide⟩,
      Or.inr ⟨fin0_eq _, ⟨(.R1, 6), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨69, s69, iterVal 1 s69, by decide, by decide, r69, rfl,
      fin0_eq _, ⟨(.L5, 3), rfl⟩, by decide⟩),
    (fun _ => ⟨68, s68, iterVal 1 s68, by decide, by decide, r68, rfl,
      fin0_eq _, ⟨(.R1, 3), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .A0 => ⟨0, s₀, by decide, rfl, rfl⟩
      | .BL => ⟨1, iterVal 1 s₀, by decide, rfl, rfl⟩
      | .C => ⟨2, iterVal 2 s₀, by decide, rfl, rfl⟩
      | .DL => ⟨3, iterVal 3 s₀, by decide, rfl, rfl⟩
      | .C1 => ⟨20, iterVal 20 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .Lz0 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .L1 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .L0 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .Lz1 => ⟨2, iterVal 2 s₀, 0, by decide, rfl, by decide⟩
      | .L5 => ⟨8, iterVal 8 s₀, 1, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .R0 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩
      | .R1 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩
      | .R2 => ⟨4, iterVal 4 s₀, 0, by decide, rfl, by decide⟩
      | .Rz4 => ⟨22, iterVal 22 s₀, 0, by decide, rfl, by decide⟩),
    Or.inr ⟨.R1, sFam, by decide,
      ⟨3, iterVal 3 s₀, 1, by decide, rfl, by decide, by decide⟩,
      fun d => ⟨valid_sFam d,
        ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .C [(.L5, d), (.Lz1, 0), (.L1, d + 1)] [], rfl, ⟨(.R1, d), rfl⟩, by
          simp [sFam, topFrameBitLen, totalSystemBitLen, stackBitLen,
            frameBitLen, regsBitLenAux, specL, specR]
          omega⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH
