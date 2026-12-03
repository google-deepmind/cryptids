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
# Shared Proof Module `Part0` for `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH

def tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => none

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction


/-- Canonical macro modes for `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` (via mirrored
E1-isomorphic twin `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`):
- `.sEL1`  : `cfgHL 4 L (1 :: R)` (head facing `L` in state `E = 4`)
- `.sARA`  : `cfgHL 0 L (0 :: 1 :: R)` (head facing `L` in state `A = 0`)
- `.sARB`  : `mkCfg 0 0 (0 :: L) R` (head facing `R` in state `A = 0`)
- `.sDL k` : `cfgHL 3 L (0^(k+1) ++ [1] ++ R)` (head facing `L` in state `D = 3`)
- `.sHalt` : `mkCfg 5 1 L (1 :: 0 :: 1 :: R)` (exact 0-step halted configuration:
  `tm 5 1 = none`) -/
inductive Mode where
  | sEL1
  | sARA
  | sARB
  | sDL (k : ℕ)
  | sHalt
deriving DecidableEq, Repr

/-! ### Base Segment Stacks & Configuration Encoding -/

inductive SegR where
  | r2
  | r3
  | r1 (z : ℕ)
deriving DecidableEq, Repr

abbrev BaseL := List (ℕ × ℕ)
abbrev BaseR := List SegR
abbrev BaseState := Mode × BaseL × BaseR

def repCons {α : Type} (x : α) : ℕ → List α → List α
  | 0, rest => rest
  | n + 1, rest => x :: repCons x n rest

def repQ : ℕ → BaseL → BaseL
  | 0, rest => rest
  | n + 1, rest => (0, 0) :: (1, 0) :: repQ n rest

def repP : ℕ → BaseR → BaseR
  | 0, rest => rest
  | n + 1, rest => .r2 :: .r1 0 :: repP n rest


def z1Word : ℕ → List (Fin 2)
  | 0 => [0, 1]
  | z + 1 => 0 :: z1Word z

def rWord : SegR → List (Fin 2)
  | .r2 => [0, 1, 1]
  | .r3 => [0, 1, 1, 1]
  | .r1 z => z1Word z

def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oWord o

def lWord : ℕ × ℕ → List (Fin 2)
  | (0, o) => oWord o
  | (z + 1, o) => 0 :: lWord (z, o)

def expandBaseL : BaseL → List (Fin 2)
  | [] => []
  | p :: xs => lWord p ++ expandBaseL xs

def expandBaseR : BaseR → List (Fin 2)
  | [] => []
  | s :: xs => rWord s ++ expandBaseR xs

def pop : List (Fin 2) → Fin 2 × List (Fin 2)
  | [] => (0, [])
  | b :: xs => (b, xs)

theorem pop_nil : pop [] = (0, []) := rfl
theorem pop_cons (b : Fin 2) (xs : List (Fin 2)) : pop (b :: xs) = (b, xs) := rfl

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

def cfgHL (q : Fin 6) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  mkCfg q (pop l).1 (pop l).2 r

def baseEncode : BaseState → Cfg (Fin 2) (Fin 6)
  | (.sEL1, bL, bR) => cfgHL 4 (expandBaseL bL) (1 :: expandBaseR bR)
  | (.sARA, bL, bR) => cfgHL 0 (expandBaseL bL) (0 :: 1 :: expandBaseR bR)
  | (.sARB, bL, bR) => mkCfg 0 0 (0 :: expandBaseL bL) (expandBaseR bR)
  | (.sDL k, bL, bR) => cfgHL 3 (expandBaseL bL) (z1Word k ++ expandBaseR bR)
  | (.sHalt, bL, bR) => mkCfg 5 1 (expandBaseL bL) (1 :: 0 :: 1 :: expandBaseR bR)

def addLast (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | [m] => [m + k]
  | m :: m2 :: rest => m :: addLast k (m2 :: rest)

def bounceOut (k a : ℕ) (ms : List ℕ) : ℕ × List ℕ :=
  match ms with
  | [] => (a + 2 * k, [])
  | _ :: _ => (a + k, addLast k ms)

/-! ### Part A: `mkCfg` Primitives & Base 1-Block Transitions -/

theorem reachesIn_trans_eq {n m k : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : ReachesIn tm n c₁ c₂) (h₂ : ReachesIn tm m c₂ c₃)
    (hk : n + m = k) : ReachesIn tm k c₁ c₃ :=
  hk ▸ ReachesIn.trans h₁ h₂

theorem append_eq_cons_pop (xs : List (Fin 2)) :
    ListBlank.append xs default =
      ListBlank.cons (pop xs).1 (ListBlank.append (pop xs).2 default) := by
  cases xs with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons a rest => rfl


theorem step_mkCfg_right {q q' : Fin 6} {h b : Fin 2}
    (hM : tm q h = some (some q', Stmt.write b Dir.right)) (l r : List (Fin 2)) :
    step tm (mkCfg q h l r) = some (mkCfg q' (pop r).1 (b :: l) (pop r).2) := by
  unfold mkCfg
  rw [append_eq_cons_pop r]
  simp [step, hM, Tape.write, Tape.move]

theorem step_mkCfg_left {q q' : Fin 6} {h b : Fin 2}
    (hM : tm q h = some (some q', Stmt.write b Dir.left)) (l r : List (Fin 2)) :
    step tm (mkCfg q h l r) = some (mkCfg q' (pop l).1 (pop l).2 (b :: r)) := by
  unfold mkCfg
  rw [append_eq_cons_pop l]
  simp [step, hM, Tape.write, Tape.move]

def push0L : BaseL → BaseL
  | [] => []
  | (z, o) :: bL => (z + 1, o) :: bL

def push1L : BaseL → BaseL
  | [] => [(0, 0)]
  | (0, o) :: bL => (0, o + 1) :: bL
  | (z + 1, o) :: bL => (0, 0) :: (z, o) :: bL

theorem push_r2_eq (bL : BaseL) :
    push0L (push1L (push0L bL)) = (1, 0) :: bL := by
  rcases bL with _ | ⟨⟨z, o⟩, bL'⟩ <;> rfl

theorem push_r3_eq (bL : BaseL) :
    push0L (push0L (push1L (push0L bL))) = (2, 0) :: bL := by
  rcases bL with _ | ⟨⟨z, o⟩, bL'⟩ <;> rfl

theorem mkCfg_l_push0L (q : Fin 6) (h : Fin 2) (bL : BaseL) (r : List (Fin 2)) :
    mkCfg q h (0 :: expandBaseL bL) r = mkCfg q h (expandBaseL (push0L bL)) r := by
  rcases bL with _ | ⟨⟨z, o⟩, bL'⟩
  · simp [mkCfg, push0L, expandBaseL, ListBlank.append, ListBlank.cons_zero_default]
  · simp [mkCfg, push0L, expandBaseL, lWord]

theorem mkCfg_l_cons0_push0L (q : Fin 6) (h : Fin 2) (bL : BaseL) (r : List (Fin 2)) :
    mkCfg q h (0 :: 0 :: expandBaseL bL) r = mkCfg q h (0 :: expandBaseL (push0L bL)) r := by
  rcases bL with _ | ⟨⟨z, o⟩, bL'⟩
  · simp [mkCfg, push0L, expandBaseL, ListBlank.append, ListBlank.cons_zero_default]
  · simp [mkCfg, push0L, expandBaseL, lWord]

theorem cfgHL_push0L (q : Fin 6) (bL : BaseL) (r : List (Fin 2)) :
    cfgHL q (0 :: expandBaseL bL) r = cfgHL q (expandBaseL (push0L bL)) r := by
  rcases bL with _ | ⟨⟨z, o⟩, bL'⟩
  · rfl
  · simp [cfgHL, push0L, expandBaseL, lWord, pop_cons]

theorem expandBaseR_zero_tail (bR : BaseR) :
    ∃ tR : List (Fin 2),
      ListBlank.append (expandBaseR bR) default = ListBlank.append (0 :: tR) default := by
  rcases bR with _ | ⟨_ | _ | ⟨_ | z⟩, bR'⟩
  · refine ⟨[], ?_⟩; simp [expandBaseR, ListBlank.append, ListBlank.cons_zero_default]
  · exact ⟨1 :: 1 :: expandBaseR bR', rfl⟩
  · exact ⟨1 :: 1 :: 1 :: expandBaseR bR', rfl⟩
  · exact ⟨1 :: expandBaseR bR', rfl⟩
  · exact ⟨z1Word z ++ expandBaseR bR', rfl⟩

theorem mkCfg_r_congr {q : Fin 6} {h : Fin 2} (l : List (Fin 2)) {r₁ r₂ : List (Fin 2)}
    (hr : ListBlank.append r₁ default = ListBlank.append r₂ default) :
    mkCfg q h l r₁ = mkCfg q h l r₂ := by
  unfold mkCfg
  rw [hr]

theorem mkCfg_r_cons1 {q : Fin 6} {h : Fin 2} (a : Fin 2)
    (l : List (Fin 2)) {r₁ r₂ : List (Fin 2)}
    (hr : ListBlank.append r₁ default = ListBlank.append r₂ default) :
    mkCfg q h l (a :: r₁) = mkCfg q h l (a :: r₂) := by
  unfold mkCfg; simp only [ListBlank.append, hr]

theorem mkCfg_r_cons2 {q : Fin 6} {h : Fin 2} (a b : Fin 2)
    (l : List (Fin 2)) {r₁ r₂ : List (Fin 2)}
    (hr : ListBlank.append r₁ default = ListBlank.append r₂ default) :
    mkCfg q h l (a :: b :: r₁) = mkCfg q h l (a :: b :: r₂) := by
  unfold mkCfg; simp only [ListBlank.append, hr]

theorem mkCfg_r_cons3 {q : Fin 6} {h : Fin 2} (a b c : Fin 2)
    (l : List (Fin 2)) {r₁ r₂ : List (Fin 2)}
    (hr : ListBlank.append r₁ default = ListBlank.append r₂ default) :
    mkCfg q h l (a :: b :: c :: r₁) = mkCfg q h l (a :: b :: c :: r₂) := by
  unfold mkCfg; simp only [ListBlank.append, hr]

theorem mkCfg_r_cons4 {q : Fin 6} {h : Fin 2} (a b c d : Fin 2)
    (l : List (Fin 2)) {r₁ r₂ : List (Fin 2)}
    (hr : ListBlank.append r₁ default = ListBlank.append r₂ default) :
    mkCfg q h l (a :: b :: c :: d :: r₁) = mkCfg q h l (a :: b :: c :: d :: r₂) := by
  unfold mkCfg; simp only [ListBlank.append, hr]

theorem base_sEL1_nil (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sEL1, [], bR)) (baseEncode (.sARA, [], bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, pop_nil]
  refine ReachesIn.step_left (step_mkCfg_left rfl [] (1 :: expandBaseR bR)) ?_
  simp only [pop_nil]
  exact ReachesIn.zero tm _

theorem base_sEL1_0_0 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 3 (baseEncode (.sEL1, (0, 0) :: bL, bR)) (baseEncode (.sARB, push0L bL, bR)) := by
  obtain ⟨tR, htR⟩ := expandBaseR_zero_tail bR
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, List.cons_append, List.nil_append,
    pop_cons]
  rw [mkCfg_r_cons1 1 _ htR]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: expandBaseL bL) (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 0 :: expandBaseL bL) (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: 0 :: 0 :: expandBaseL bL) tR) ?_
  simp only [pop_cons]
  rw [← mkCfg_r_congr _ htR, ← mkCfg_l_cons0_push0L]
  exact ReachesIn.zero tm _

theorem base_sEL1_0_succ (o : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 3 (baseEncode (.sEL1, (0, o + 1) :: bL, bR)) (baseEncode (.sARB, (0, o) :: bL,
      bR)) := by
  obtain ⟨tR, htR⟩ := expandBaseR_zero_tail bR
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, List.cons_append, pop_cons]
  rw [mkCfg_r_cons1 1 _ htR]
  refine ReachesIn.step_left (step_mkCfg_right rfl (oWord o ++ expandBaseL bL) (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: (oWord o ++ expandBaseL bL)) (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: 0 :: (oWord o ++ expandBaseL bL)) tR) ?_
  simp only [pop_cons]
  rw [← mkCfg_r_congr _ htR]
  exact ReachesIn.zero tm _

theorem base_sEL1_succ (z o : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sEL1, (z + 1, o) :: bL, bR)) (baseEncode (.sARA, (z, o) :: bL,
      bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, lWord, List.cons_append, pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (lWord (z, o) ++ expandBaseL bL)
    (1 :: expandBaseR bR)) ?_
  exact ReachesIn.zero tm _

theorem base_sARA_nil (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARA, [], bR)) (baseEncode (.sARB, [(0, 0)], bR)) := by
  obtain ⟨tR, htR⟩ := expandBaseR_zero_tail bR
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, List.append_nil, pop_nil]
  rw [mkCfg_r_cons2 0 1 _ htR]
  refine ReachesIn.step_left (step_mkCfg_right rfl [] (0 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl [1] (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl [1, 1] (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl [1] (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl [0, 1] (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl [0, 0, 1] tR) ?_
  simp only [pop_cons]
  rw [← mkCfg_r_congr [0, 1] htR]
  have hpad : mkCfg 0 0 [0, 1] (expandBaseR bR) = mkCfg 0 0 [0, 1, 0] (expandBaseR bR) := by
    simp [mkCfg, ListBlank.append, ListBlank.cons_zero_default]
  rw [hpad]
  exact ReachesIn.zero tm _

theorem base_sARA_0_0 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 4 (baseEncode (.sARA, (0, 0) :: bL, bR)) (baseEncode (.sDL 2, bL, bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, z1Word, List.cons_append,
    List.nil_append, pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: (expandBaseL bL))
    (0 :: 1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (expandBaseL bL)
    (1 :: 0 :: 1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: (expandBaseL bL))
    (0 :: 1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (expandBaseL bL)
    (0 :: 0 :: 1 :: (expandBaseR bR))) ?_
  exact ReachesIn.zero tm _

theorem base_sARA_0_1 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sARA, (0, 1) :: bL, bR)) (baseEncode (.sHalt, push0L bL, bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, List.cons_append, List.nil_append,
    pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 0 :: expandBaseL bL)
    (0 :: 1 :: expandBaseR bR)) ?_
  simp only [pop_cons]
  rw [mkCfg_l_push0L]
  exact ReachesIn.zero tm _

theorem base_sARA_0_succ2 (o : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sARA, (0, o + 2) :: bL, bR)) (baseEncode (.sHalt, (0, o) :: bL,
      bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, List.cons_append, pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: (oWord o ++ expandBaseL bL))
    (0 :: 1 :: expandBaseR bR)) ?_
  simp only [pop_cons]
  exact ReachesIn.zero tm _

theorem base_sARA_succ (z o : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARA, (z + 1, o) :: bL, bR))
      (baseEncode (.sARB, push1L ((z, o) :: bL), bR)) := by
  obtain ⟨tR, htR⟩ := expandBaseR_zero_tail bR
  simp only [baseEncode, cfgHL, expandBaseL, lWord, List.cons_append, pop_cons]
  rw [mkCfg_r_cons2 0 1 _ htR]
  refine ReachesIn.step_left (step_mkCfg_right rfl (lWord (z, o) ++ expandBaseL bL)
    (0 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: (lWord (z, o) ++ expandBaseL bL))
    (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 1 :: (lWord (z, o) ++ expandBaseL bL))
    (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: (lWord (z, o) ++ expandBaseL bL))
    (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 1 :: (lWord (z, o) ++ expandBaseL bL))
    (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: 0 :: 1 :: (lWord (z, o) ++ expandBaseL bL))
    tR) ?_
  simp only [pop_cons]
  rw [← mkCfg_r_congr _ htR]
  have hl : mkCfg 0 0 (0 :: 1 :: (lWord (z, o) ++ expandBaseL bL)) (expandBaseR bR) =
      mkCfg 0 0 (0 :: expandBaseL (push1L ((z, o) :: bL))) (expandBaseR bR) := by
    cases z <;> simp [mkCfg, push1L, expandBaseL, lWord, oWord]
  rw [hl]
  exact ReachesIn.zero tm _

theorem base_sARB_nil (bL : BaseL) :
    ReachesIn tm 6 (baseEncode (.sARB, bL, [])) (baseEncode (.sEL1, bL, [.r2])) := by
  simp only [baseEncode, cfgHL, expandBaseR, rWord, List.append_nil]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: (expandBaseL bL)) []) ?_
  simp only [pop_nil]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL)) []) ?_
  simp only [pop_nil]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 1 :: 0 :: (expandBaseL bL)) []) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 0 :: (expandBaseL bL)) [1]) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: (expandBaseL bL)) [1, 1]) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (expandBaseL bL) [0, 1, 1]) ?_
  exact ReachesIn.zero tm _

theorem base_sARB_r2_clean (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 7 (baseEncode (.sARB, bL, .r2 :: bR)) (baseEncode (.sARB, (1, 0) :: bL, bR)) := by
  obtain ⟨tR, htR⟩ := expandBaseR_zero_tail bR
  simp only [baseEncode, expandBaseR, rWord, expandBaseL, lWord, oWord, List.cons_append,
    List.nil_append]
  rw [mkCfg_r_cons3 0 1 1 _ htR]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: (expandBaseL bL))
    (0 :: 1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL))
    (1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 1 :: 0 :: (expandBaseL bL))
    (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL))
    (1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 1 :: 0 :: (expandBaseL bL))
    (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 0 :: 1 :: 0 :: (expandBaseL bL))
    (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: 0 :: 0 :: 1 :: 0 :: (expandBaseL bL)) tR) ?_
  simp only [pop_cons]
  rw [← mkCfg_r_congr _ htR]
  exact ReachesIn.zero tm _

theorem base_sARB_r3_clean (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 8 (baseEncode (.sARB, bL, .r3 :: bR)) (baseEncode (.sARB, (2, 0) :: bL, bR)) := by
  obtain ⟨tR, htR⟩ := expandBaseR_zero_tail bR
  simp only [baseEncode, expandBaseR, rWord, expandBaseL, lWord, oWord, List.cons_append,
    List.nil_append]
  rw [mkCfg_r_cons4 0 1 1 1 _ htR]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: (expandBaseL bL))
    (0 :: 1 :: 1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL))
    (1 :: 1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 1 :: 0 :: (expandBaseL bL))
    (1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL))
    (1 :: 1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 1 :: 0 :: (expandBaseL bL))
    (1 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 0 :: 1 :: 0 :: (expandBaseL bL))
    (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 0 :: 0 :: 1 :: 0 :: (expandBaseL bL))
    (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: 0 :: 0 :: 0 :: 1 :: 0
    :: (expandBaseL bL)) tR) ?_
  simp only [pop_cons]
  rw [← mkCfg_r_congr _ htR]
  exact ReachesIn.zero tm _

theorem base_sARB_r1_0 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARB, bL, .r1 0 :: bR))
      (baseEncode (.sARB, push1L (push0L bL), bR)) := by
  obtain ⟨tR, htR⟩ := expandBaseR_zero_tail bR
  simp only [baseEncode, expandBaseR, rWord, z1Word, List.cons_append, List.nil_append]
  rw [mkCfg_r_cons2 0 1 _ htR]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: (expandBaseL bL)) (0 :: 1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL)) (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 1 :: 0 :: (expandBaseL bL)) (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL)) (1 :: 0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: 1 :: 0 :: (expandBaseL bL)) (0 :: tR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: 0 :: 1 :: 0 :: (expandBaseL bL)) tR) ?_
  simp only [pop_cons]
  rw [← mkCfg_r_congr _ htR]
  have hl : mkCfg 0 0 (0 :: 1 :: 0 :: expandBaseL bL) (expandBaseR bR) =
      mkCfg 0 0 (0 :: expandBaseL (push1L (push0L bL))) (expandBaseR bR) := by
    rcases bL with _ | ⟨⟨z, o⟩, bL'⟩
    · simp [mkCfg, push0L, push1L, expandBaseL, lWord, oWord, ListBlank.append,
        ListBlank.cons_zero_default]
    · simp [mkCfg, push0L, push1L, expandBaseL, lWord, oWord]
  rw [hl]
  exact ReachesIn.zero tm _

theorem base_sARB_r1_1 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARB, bL, .r1 1 :: bR)) (baseEncode (.sEL1, bL, .r3 :: bR)) := by
  simp only [baseEncode, cfgHL, expandBaseR, rWord, z1Word, List.cons_append, List.nil_append]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: (expandBaseL bL))
    (0 :: 0 :: 1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL))
    (0 :: 1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 1 :: 0 :: (expandBaseL bL))
    (1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 0 :: (expandBaseL bL))
    (1 :: 1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: (expandBaseL bL))
    (1 :: 1 :: 1 :: (expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (expandBaseL bL)
    (0 :: 1 :: 1 :: 1 :: (expandBaseR bR))) ?_
  exact ReachesIn.zero tm _

theorem base_sARB_r1_s2 (z : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6 (baseEncode (.sARB, bL, .r1 (z + 2) :: bR))
      (baseEncode (.sEL1, bL, .r2 :: .r1 z :: bR)) := by
  simp only [baseEncode, cfgHL, expandBaseR, rWord, z1Word, List.cons_append, List.nil_append]
  refine ReachesIn.step_left (step_mkCfg_right rfl (0 :: (expandBaseL bL))
    (0 :: 0 :: (z1Word z ++ expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_right rfl (1 :: 0 :: (expandBaseL bL))
    (0 :: (z1Word z ++ expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 1 :: 0 :: (expandBaseL bL))
    (z1Word z ++ expandBaseR bR)) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (1 :: 0 :: (expandBaseL bL))
    (1 :: (z1Word z ++ expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: (expandBaseL bL))
    (1 :: 1 :: (z1Word z ++ expandBaseR bR))) ?_
  simp only [pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (expandBaseL bL)
    (0 :: 1 :: 1 :: (z1Word z ++ expandBaseR bR))) ?_
  exact ReachesIn.zero tm _

theorem z1Word_head_zero (k : ℕ) (bR : BaseR) :
    ∃ tZ : List (Fin 2), z1Word k ++ expandBaseR bR = 0 :: tZ ∧
      1 :: z1Word k ++ expandBaseR bR = 1 :: 0 :: tZ := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem base_sDL_nil (k : ℕ) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sDL k, [], bR)) (baseEncode (.sEL1, [], .r1 k :: bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, expandBaseR, rWord, pop_nil]
  obtain ⟨tZ, htZ, _⟩ := z1Word_head_zero k bR
  rw [htZ]
  refine ReachesIn.step_left (step_mkCfg_left rfl [] (0 :: tZ)) ?_
  simp only [pop_nil]
  exact ReachesIn.zero tm _

theorem base_sDL_0_0 (k : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sDL k, (0, 0) :: bL, bR))
      (baseEncode (.sDL (k + 1), push0L bL, bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, z1Word, List.cons_append, pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (0 :: expandBaseL bL)
    (z1Word k ++ expandBaseR bR)) ?_
  simp only [pop_cons]
  have hfin : mkCfg 3 0 (expandBaseL bL) (0 :: (z1Word k ++ expandBaseR bR)) =
      cfgHL 3 (expandBaseL (push0L bL)) (0 :: (z1Word k ++ expandBaseR bR)) := by
    rw [← cfgHL_push0L]
    rfl
  rw [hfin]
  exact ReachesIn.zero tm _

theorem base_sDL_0_succ (k o : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sDL k, (0, o + 1) :: bL, bR))
      (baseEncode (.sDL (k + 1), (0, o) :: bL, bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, lWord, oWord, z1Word, List.cons_append, pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (oWord o ++ expandBaseL bL)
    (z1Word k ++ expandBaseR bR)) ?_
  exact ReachesIn.zero tm _

theorem base_sDL_succ (k z o : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sDL k, (z + 1, o) :: bL, bR))
      (baseEncode (.sEL1, (z, o) :: bL, .r1 k :: bR)) := by
  simp only [baseEncode, cfgHL, expandBaseL, expandBaseR, rWord, lWord, List.cons_append, pop_cons]
  refine ReachesIn.step_left (step_mkCfg_left rfl (lWord (z, o) ++ expandBaseL bL)
    (z1Word k ++ expandBaseR bR)) ?_
  exact ReachesIn.zero tm _

theorem sDL_push0L_step (k : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sDL k, push0L bL, bR)) (baseEncode (.sEL1, bL, .r1 k :: bR)) := by
  rcases bL with _ | ⟨⟨z, o⟩, bL'⟩
  · exact base_sDL_nil k bR
  · exact base_sDL_succ k z o bL' bR

theorem sDL_sweep_0_o : ∀ (o k : ℕ) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (o + 1)
      (baseEncode (.sDL k, (0, o) :: bL, bR))
      (baseEncode (.sDL (k + o + 1), push0L bL, bR))
  | 0, k, bL, bR => by
    simpa using base_sDL_0_0 k bL bR
  | o + 1, k, bL, bR => by
    have h1 := base_sDL_0_succ k o bL bR
    have h2 := sDL_sweep_0_o o (k + 1) bL bR
    have hsum : k + 1 + o + 1 = k + (o + 1) + 1 := by omega
    rw [hsum] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

/-! ### Part B: Base Motif Sweep Lemmas -/

theorem sARB_one_P (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13
      (baseEncode (.sARB, bL, .r2 :: .r1 0 :: bR))
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, bR)) := by
  have h := base_sARB_r2_clean bL ((.r1 0) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: bL) bR) (by omega : 7 + 6 = 13)
  exact h

theorem sARB_sweep_P : ∀ (n : ℕ) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (13 * n)
      (baseEncode (.sARB, bL, repP n bR))
      (baseEncode (.sARB, repQ n bL, bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    -- Wait: repQ (n + 1) bL = repQ n ((0, 0) :: (1, 0) :: bL)! Let's prove repQ_snoc!
    have h1 := sARB_one_P bL (repP n bR)
    have h2 := sARB_sweep_P n ((0, 0) :: (1, 0) :: bL) bR
    have hsnoc : ∀ (m : ℕ) (xs : BaseL), repQ m ((0, 0) :: (1, 0) :: xs) = repQ (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repQ, ih]
    rw [hsnoc n bL] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sARB_sweep_r3 : ∀ (n : ℕ) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (8 * n)
      (baseEncode (.sARB, bL, repCons .r3 n bR))
      (baseEncode (.sARB, repCons (2, 0) n bL, bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := base_sARB_r3_clean bL (repCons .r3 n bR)
    have h2 := sARB_sweep_r3 n ((2, 0) :: bL) bR
    have hsnoc : ∀ (m : ℕ) (xs : BaseL), repCons (2, 0) m ((2, 0) :: xs) = repCons (2,
      0) (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repCons, ih]
    rw [hsnoc n bL] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sEL1_r1_4_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 37
      (baseEncode (.sEL1, (0, 0) :: (1, 0) :: bL, .r1 4 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: .r2 :: .r1 0 :: bR)) := by
  have h := base_sEL1_0_0 ((1, 0) :: bL) ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: bL) bR) (by omega : 3 + 6 = 9)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 bL (.r2 :: ((.r1 2) :: bR)))
    (by omega : 9 + 1 = 10)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 bL (.r2 :: ((.r1 2) :: bR)))
    (by omega : 10 + 6 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: bL) ((.r1 2) :: bR))
    (by omega : 16 + 7 = 23)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: ((0, 1) :: bL)) bR)
    (by omega : 23 + 6 = 29)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: bL) (.r2 :: ((.r1 0) :: bR)))
    (by omega : 29 + 1 = 30)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) (.r2 :: ((.r1 0) :: bR)))
    (by omega : 30 + 4 = 34)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 bL (.r2 :: ((.r1 0) :: bR)))
    (by omega : 34 + 1 = 35)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL (.r2 :: ((.r1 0) :: bR)))
    (by omega : 35 + 1 = 36)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL (.r2 :: ((.r1 0) :: bR)))
    (by omega : 36 + 1 = 37)
  exact h

theorem sEL1_r1_4_sweep_Q : ∀ (n : ℕ) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (37 * n)
      (baseEncode (.sEL1, repQ n bL, .r1 4 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: repP n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_r1_4_one_Q (repQ n bL) bR
    have h2 := sEL1_r1_4_sweep_Q n bL (.r2 :: .r1 0 :: bR)
    have hsnoc : ∀ (m : ℕ) (xs : BaseR), repP m (.r2 :: .r1 0 :: xs) = repP (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repP, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem era_top_turn_34 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 34
      (baseEncode (.sARB, (2, 0) :: bL, .r1 3 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: .r3 :: bR)) := by
  have h := base_sARB_r1_s2 1 ((2, 0) :: bL) bR
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 bL (.r2 :: ((.r1 1) :: bR)))
    (by omega : 6 + 1 = 7)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 bL (.r2 :: ((.r1 1) :: bR)))
    (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: bL) ((.r1 1) :: bR))
    (by omega : 13 + 7 = 20)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: ((0, 1) :: bL)) bR)
    (by omega : 20 + 6 = 26)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: bL) (.r3 :: bR))
    (by omega : 26 + 1 = 27)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) (.r3 :: bR)) (by omega : 27 + 4 = 31)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 bL (.r3 :: bR)) (by omega : 31 + 1 = 32)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL (.r3 :: bR)) (by omega : 32 + 1 = 33)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL (.r3 :: bR)) (by omega : 33 + 1 = 34)
  exact h

theorem sEL1_r1_4_20_Q_prefix39 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 39
      (baseEncode (.sEL1, (2, 0) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR))
      (baseEncode (.sARB, (2, 0) :: bL, .r1 3 :: .r2 :: .r1 0 :: bR)) := by
  have h := base_sEL1_succ 1 0 ((0, 0) :: ((1, 0) :: bL)) ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: ((1, 0) :: bL)) ((.r1 4) :: bR))
    (by omega : 1 + 6 = 7)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 1) :: ((0, 0) :: ((1, 0) :: bL))) bR)
    (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ((0, 0) :: ((1, 0) :: bL))
    (.r2 :: ((.r1 2) :: bR))) (by omega : 13 + 3 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: ((0, 0) :: ((1, 0) :: bL)))
    ((.r1 2) :: bR)) (by omega : 16 + 7 = 23)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: ((0, 0)
    :: ((0, 0) :: ((1, 0) :: bL)))) bR) (by omega : 23 + 6 = 29)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 0) :: ((0, 0) :: ((1, 0) :: bL)))
    (.r2 :: ((.r1 0) :: bR))) (by omega : 29 + 1 = 30)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: ((0, 0) :: ((1, 0) :: bL)))
    (.r2 :: ((.r1 0) :: bR))) (by omega : 30 + 4 = 34)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((0, 0) :: ((1, 0) :: bL))
    (.r2 :: ((.r1 0) :: bR))) (by omega : 34 + 1 = 35)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 0 0 ((1, 0) :: bL) (.r2 :: ((.r1 0) :: bR)))
    (by omega : 35 + 1 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) ((.r1 3)
    :: (.r2 :: ((.r1 0) :: bR)))) (by omega : 36 + 3 = 39)
  exact h

theorem sEL1_r1_4_20_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 73
      (baseEncode (.sEL1, (2, 0) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR))
      (baseEncode (.sEL1, bL, .r1 4 :: .r3 :: .r2 :: .r1 0 :: bR)) :=
  reachesIn_trans_eq (sEL1_r1_4_20_Q_prefix39 bL bR)
    (era_top_turn_34 bL (.r2 :: .r1 0 :: bR)) rfl

theorem sEL1_10_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 7
      (baseEncode (.sEL1, (1, 0) :: (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r1 3 :: bR)) := by
  have h := base_sEL1_succ 0 0 ((0, 0) :: ((1, 0) :: bL)) bR
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: ((1, 0) :: bL)) bR)
    (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((1, 0) :: bL) bR) (by omega : 5 + 1 = 6)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 1 0 bL bR) (by omega : 6 + 1 = 7)
  exact h

theorem sEL1_10_sweep_Q : ∀ (n : ℕ) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (7 * n)
      (baseEncode (.sEL1, (1, 0) :: repQ n bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, repCons (.r1 3) n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_10_one_Q (repQ n bL) bR
    have h2 := sEL1_10_sweep_Q n bL (.r1 3 :: bR)
    have hsnoc : ∀ (m : ℕ) (xs : BaseR), repCons (.r1 3) m (.r1 3 :: xs)
      = repCons (.r1 3) (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repCons, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sEL1_10_one_20 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 6
      (baseEncode (.sEL1, (1, 0) :: (2, 0) :: bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r1 2 :: bR)) := by
  have h := base_sEL1_succ 0 0 ((2, 0) :: bL) bR
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((2, 0) :: bL) bR) (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 1 0 bL bR) (by omega : 5 + 1 = 6)
  exact h

theorem sEL1_10_sweep_20 : ∀ (n : ℕ) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (6 * n)
      (baseEncode (.sEL1, (1, 0) :: repCons (2, 0) n bL, bR))
      (baseEncode (.sEL1, (1, 0) :: bL, repCons (.r1 2) n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_10_one_20 (repCons (2, 0) n bL) bR
    have h2 := sEL1_10_sweep_20 n bL (.r1 2 :: bR)
    have hsnoc : ∀ (m : ℕ) (xs : BaseR), repCons (.r1 2) m (.r1 2 :: xs)
      = repCons (.r1 2) (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repCons, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

theorem sEL1_10_10_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 15
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: bL, .r2 :: .r1 0 :: bR)) := by
  have h := base_sEL1_succ 0 0 ((1, 0) :: ((0, 0) :: ((1, 0) :: bL))) bR
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((1, 0) :: ((0, 0) :: ((1, 0) :: bL))) bR)
    (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 0 0 ((0, 0) :: ((1, 0) :: bL)) bR)
    (by omega : 5 + 1 = 6)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((0, 0) :: ((1, 0) :: bL)) ((.r1 2) :: bR))
    (by omega : 6 + 3 = 9)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: ((1, 0) :: bL)) bR)
    (by omega : 9 + 6 = 15)
  exact h

theorem sEL1_10_10_sweep_Q : ∀ (n : ℕ) (bL : BaseL) (bR : BaseR),
    ReachesIn tm (15 * n)
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: repQ n bL, bR))
      (baseEncode (.sEL1, (1, 0) :: (1, 0) :: bL, repP n bR))
  | 0, _, _ => ReachesIn.zero tm _
  | n + 1, bL, bR => by
    have h1 := sEL1_10_10_one_Q (repQ n bL) bR
    have h2 := sEL1_10_10_sweep_Q n bL (.r2 :: .r1 0 :: bR)
    have hsnoc : ∀ (m : ℕ) (xs : BaseR), repP m (.r2 :: .r1 0 :: xs) = repP (m + 1) xs := by
      intro m xs; induction m with
      | zero => rfl
      | succ m ih => simp only [repP, ih]
    rw [hsnoc n bR] at h2
    exact reachesIn_trans_eq h1 h2 (by omega)

/-! ### Part C: Arbitrary-Depth Universal Quadratic Eras (`tryHubEra` & `trySubhubEra`) -/

def encBlocks : List ℕ → BaseR → BaseR
  | [], tail => tail
  | m :: ms, tail => repP m (.r3 :: encBlocks ms tail)

def ValidMids : List ℕ → Prop
  | [] => True
  | [_] => True
  | m :: m2 :: rest => 1 ≤ m ∧ ValidMids (m2 :: rest)

theorem validMids_cons_succ (c : ℕ) : ∀ (ms : List ℕ),
    ValidMids ms → ValidMids ((c + 1) :: ms)
  | [], _ => trivial
  | _ :: _, h => ⟨by omega, h⟩

theorem addLast_ne_nil (k : ℕ) : ∀ (ms : List ℕ), ms ≠ [] → addLast k ms ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [addLast]
  | _ :: _ :: _, _ => by simp [addLast]

theorem validMids_addLast (k : ℕ) : ∀ (ms : List ℕ), ValidMids ms → ValidMids (addLast k ms)
  | [], _ => trivial
  | [_], _ => trivial
  | m :: m2 :: rest, ⟨hm, hrest⟩ => by
    have ih := validMids_addLast k (m2 :: rest) hrest
    rcases h_eq : addLast k (m2 :: rest) with _ | ⟨y, ys⟩
    · exact absurd h_eq (addLast_ne_nil k (m2 :: rest) (by simp))
    · simp only [addLast, h_eq, ValidMids]
      rw [h_eq] at ih
      exact ⟨hm, ih⟩

theorem addLast_length (k : ℕ) : ∀ (ms : List ℕ), (addLast k ms).length = ms.length
  | [] => rfl
  | [_] => rfl
  | _ :: m2 :: rest => by simp [addLast, addLast_length k (m2 :: rest)]

theorem addLast_sum (k : ℕ) : ∀ (ms : List ℕ), ms ≠ [] → (addLast k ms).sum = ms.sum + k
  | [], h => absurd rfl h
  | [m], _ => by simp [addLast]
  | m :: m2 :: rest, _ => by
    simp only [addLast, List.sum_cons, addLast_sum k (m2 :: rest) (by simp)]
    omega

theorem addLast_add : ∀ (a b : ℕ) (ms : List ℕ),
    addLast b (addLast a ms) = addLast (a + b) ms
  | _, _, [] => rfl
  | a, b, [m] => by simp [addLast, Nat.add_assoc]
  | a, b, m :: m2 :: rest => by
    have ih := addLast_add a b (m2 :: rest)
    rcases h_eq : addLast a (m2 :: rest) with _ | ⟨y, ys⟩
    · exact absurd h_eq (addLast_ne_nil a (m2 :: rest) (by simp))
    · simp only [addLast, h_eq] at ih ⊢
      rw [ih]

theorem addLast_zero_id : ∀ (ms : List ℕ), addLast 0 ms = ms
  | [] => rfl
  | [m] => by simp [addLast]
  | m :: m2 :: rest => by simp [addLast, addLast_zero_id (m2 :: rest)]

def coreOut (A : ℕ) (ms : List ℕ) : ℕ × List ℕ :=
  match ms with
  | [] => (A, [])
  | _ :: _ => (A - 1, addLast 1 ms)

theorem universal_bounce_core :
    ∀ (ms : List ℕ), ValidMids ms → ∀ (A : ℕ), 1 ≤ A → ∀ (L : BaseL) (tailR : BaseR),
      ReachesIn tm (50 * (A + ms.sum) + 44 * ms.length + 42)
        (baseEncode (.sARB, L, repP A (.r3 :: encBlocks ms (.r1 3 :: tailR))))
        (baseEncode (.sEL1, L, .r1 4 :: repP (coreOut A ms).1 (.r3
          :: encBlocks (coreOut A ms).2 tailR)))
  | [], _, A, _, L, tailR => by
    simp only [coreOut, encBlocks, List.sum_nil, List.length_nil]
    have h1 := sARB_sweep_P A L (.r3 :: .r1 3 :: tailR)
    have h2 := base_sARB_r3_clean (repQ A L) (.r1 3 :: tailR)
    have h3 := era_top_turn_34 (repQ A L) tailR
    have h4 := sEL1_r1_4_sweep_Q A L (.r3 :: tailR)
    have h12 := reachesIn_trans_eq h1 h2 rfl
    have h123 := reachesIn_trans_eq h12 h3 rfl
    exact reachesIn_trans_eq h123 h4 (by omega)
  | [m], _, A, hA, L, tailR => by
    rcases A with _ | A'
    · omega
    · simp only [coreOut, encBlocks, addLast, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, Nat.add_sub_cancel]
      have h1 := sARB_sweep_P (A' + 1) L (.r3 :: repP m (.r3 :: .r1 3 :: tailR))
      have h2 := base_sARB_r3_clean (repQ (A' + 1) L) (repP m (.r3 :: .r1 3 :: tailR))
      have h3 := sARB_sweep_P m ((2, 0) :: repQ (A' + 1) L) (.r3 :: .r1 3 :: tailR)
      have h4 := base_sARB_r3_clean (repQ m ((2, 0) :: repQ (A' + 1) L)) (.r1 3 :: tailR)
      have h5 := era_top_turn_34 (repQ m ((2, 0) :: repQ (A' + 1) L)) tailR
      have h6 := sEL1_r1_4_sweep_Q m ((2, 0) :: repQ (A' + 1) L) (.r3 :: tailR)
      have h7 : ReachesIn tm 73
          (baseEncode (.sEL1, (2, 0) :: repQ (A' + 1) L, .r1 4 :: repP m (.r3 :: tailR)))
          (baseEncode (.sEL1, repQ A' L, .r1 4 :: .r3 :: repP (m + 1) (.r3 :: tailR))) :=
        sEL1_r1_4_20_Q (repQ A' L) (repP m (.r3 :: tailR))
      have h8 := sEL1_r1_4_sweep_Q A' L (.r3 :: repP (m + 1) (.r3 :: tailR))
      have hc := reachesIn_trans_eq h1 h2 rfl
      have hc := reachesIn_trans_eq hc h3 rfl
      have hc := reachesIn_trans_eq hc h4 rfl
      have hc := reachesIn_trans_eq hc h5 rfl
      have hc := reachesIn_trans_eq hc h6 rfl
      have hc := reachesIn_trans_eq hc h7 rfl
      exact reachesIn_trans_eq hc h8 (by omega)
  | m :: m2 :: rest, ⟨hm, hrest⟩, A, hA, L, tailR => by
    rcases A with _ | A'
    · omega
    · rcases m with _ | m'
      · omega
      · simp only [coreOut, encBlocks, addLast, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
        have h1 := sARB_sweep_P (A' + 1) L (.r3 :: repP (m' + 1) (.r3
          :: encBlocks (m2 :: rest) (.r1 3 :: tailR)))
        have h2 := base_sARB_r3_clean (repQ (A' + 1) L) (repP (m' + 1)
          (.r3 :: encBlocks (m2 :: rest) (.r1 3 :: tailR)))
        have ih := universal_bounce_core (m2 :: rest) hrest (m' + 1) (by omega)
          ((2, 0) :: repQ (A' + 1) L) tailR
        simp only [coreOut, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at ih
        have h3 : ReachesIn tm 73
            (baseEncode (.sEL1, (2, 0) :: repQ (A' + 1) L,
              .r1 4 :: repP m' (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR)))
            (baseEncode (.sEL1, repQ A' L,
              .r1 4 :: .r3 :: repP (m' + 1) (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR))) :=
          sEL1_r1_4_20_Q (repQ A' L) (repP m' (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR))
        have h4 := sEL1_r1_4_sweep_Q A' L
          (.r3 :: repP (m' + 1) (.r3 :: encBlocks (addLast 1 (m2 :: rest)) tailR))
        have hc := reachesIn_trans_eq h1 h2 rfl
        have hc := reachesIn_trans_eq hc ih rfl
        have hc := reachesIn_trans_eq hc h3 rfl
        exact reachesIn_trans_eq hc h4 (by omega)

theorem era_hub_entry_16 (bR : BaseR) :
    ReachesIn tm 16
      (baseEncode (.sEL1, [], .r1 2 :: bR))
      (baseEncode (.sARB, [], .r2 :: .r1 0 :: bR)) := by
  have h := base_sEL1_nil ((.r1 2) :: bR)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 2) :: bR)) (by omega : 1 + 6 = 7)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((0, 0) :: []) bR) (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: ((.r1 0) :: bR)))
    (by omega : 13 + 3 = 16)
  exact h

theorem era_hub_exit_35 (bR : BaseR) :
    ReachesIn tm 35
      (baseEncode (.sEL1, [], .r1 4 :: bR))
      (baseEncode (.sEL1, [], .r1 2 :: .r2 :: .r1 0 :: bR)) := by
  have h := base_sEL1_nil ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 4) :: bR)) (by omega : 1 + 6 = 7)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 0) :: []) bR) (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: ((.r1 2) :: bR)))
    (by omega : 13 + 3 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean [] ((.r1 2) :: bR)) (by omega : 16 + 7 = 23)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: []) bR) (by omega : 23 + 6 = 29)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 [] (.r2 :: ((.r1 0) :: bR)))
    (by omega : 29 + 1 = 30)
  have h := reachesIn_trans_eq h (base_sARA_0_0 [] (.r2 :: ((.r1 0) :: bR)))
    (by omega : 30 + 4 = 34)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 (.r2 :: ((.r1 0) :: bR))) (by omega : 34 + 1 = 35)
  exact h

theorem era_subhub_reflect_47 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 47
      (baseEncode (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: .r1 0 :: .r2 :: .r1 0 :: bR)) := by
  have h := base_sEL1_0_succ 0 ((0, 0) :: ((1, 0) :: bL)) ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 0) :: ((0, 0) :: ((1, 0) :: bL))) bR)
    (by omega : 3 + 6 = 9)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((0, 0) :: ((1, 0) :: bL)) (.r2 :: ((.r1 2) :: bR)))
    (by omega : 9 + 3 = 12)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((1, 0) :: ((1, 0) :: bL)) ((.r1 2) :: bR))
    (by omega : 12 + 7 = 19)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: ((1, 0) :: ((1, 0) :: bL))) bR)
    (by omega : 19 + 6 = 25)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((1, 0) :: ((1, 0) :: bL))
    (.r2 :: ((.r1 0) :: bR))) (by omega : 25 + 1 = 26)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((1, 0) :: ((1, 0) :: bL)) (.r2 :: ((.r1 0) :: bR)))
    (by omega : 26 + 4 = 30)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 0 0 ((1, 0) :: bL) (.r2 :: ((.r1 0) :: bR)))
    (by omega : 30 + 1 = 31)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) ((.r1 2)
    :: (.r2 :: ((.r1 0) :: bR)))) (by omega : 31 + 3 = 34)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: bL) (.r2 :: ((.r1 0) :: bR)))
    (by omega : 34 + 6 = 40)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 bL (.r2 :: ((.r1 0)
    :: (.r2 :: ((.r1 0) :: bR))))) (by omega : 40 + 1 = 41)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 bL (.r2 :: ((.r1 0)
    :: (.r2 :: ((.r1 0) :: bR))))) (by omega : 41 + 6 = 47)
  exact h

theorem hub_one_bounce (a : ℕ) (ms : List ℕ) (hValid : ValidMids ms) (tailR : BaseR) :
    ReachesIn tm (50 * (a + ms.sum) + 44 * ms.length + 143)
      (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (.r1 3 :: tailR))))
      (baseEncode (.sEL1, [], .r1 2 :: repP (bounceOut 1 a ms).1 (.r3
        :: encBlocks (bounceOut 1 a ms).2 tailR))) := by
  have hentry : ReachesIn tm 16
      (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (.r1 3 :: tailR))))
      (baseEncode (.sARB, [], repP (a + 1) (.r3 :: encBlocks ms (.r1 3 :: tailR)))) :=
    era_hub_entry_16 (repP a (.r3 :: encBlocks ms (.r1 3 :: tailR)))
  have hcore := universal_bounce_core ms hValid (a + 1) (by omega) [] tailR
  rcases ms with _ | ⟨m0, msRest⟩
  · simp only [coreOut, bounceOut, Nat.mul_one] at hcore ⊢
    have hexit : ReachesIn tm 35
        (baseEncode (.sEL1, [], .r1 4 :: repP (a + 1) (.r3 :: encBlocks [] tailR)))
        (baseEncode (.sEL1, [], .r1 2 :: repP (a + 2) (.r3 :: encBlocks [] tailR))) :=
      era_hub_exit_35 (repP (a + 1) (.r3 :: encBlocks [] tailR))
    have h12 := reachesIn_trans_eq hentry hcore rfl
    exact reachesIn_trans_eq h12 hexit (by omega)
  · simp only [coreOut, bounceOut, Nat.add_sub_cancel] at hcore ⊢
    have hexit : ReachesIn tm 35
        (baseEncode (.sEL1, [], .r1 4 :: repP a (.r3 :: encBlocks
          (addLast 1 (m0 :: msRest)) tailR)))
        (baseEncode (.sEL1, [], .r1 2 :: repP (a + 1) (.r3 :: encBlocks
          (addLast 1 (m0 :: msRest)) tailR))) :=
      era_hub_exit_35 (repP a (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR))
    have h12 := reachesIn_trans_eq hentry hcore rfl
    exact reachesIn_trans_eq h12 hexit (by omega)

theorem hub_multi_bounce :
    ∀ (c : ℕ) (a : ℕ) (ms : List ℕ), ValidMids ms → ∀ (tailR : BaseR),
      ReachesIn tm (c * (50 * (a + ms.sum) + 44 * ms.length + 93) + 50 * c * c)
        (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (repCons (.r1 3) c tailR))))
        (baseEncode (.sEL1, [], .r1 2 :: repP (bounceOut c a ms).1
          (.r3 :: encBlocks (bounceOut c a ms).2 tailR)))
  | 0, a, ms, _, tailR => by
    rcases ms with _ | ⟨m0, msRest⟩ <;> simp [bounceOut, repCons, addLast_zero_id]
  | c + 1, a, ms, hValid, tailR => by
    have h1 := hub_one_bounce a ms hValid (repCons (.r1 3) c tailR)
    rcases ms with _ | ⟨m0, msRest⟩
    · simp only [bounceOut, repCons, Nat.mul_one] at h1 ⊢
      have ih := hub_multi_bounce c (a + 2) [] trivial tailR
      simp only [bounceOut, List.sum_nil, List.length_nil] at h1 ih ⊢
      have h_eq : a + 2 + 2 * c = a + 2 * (c + 1) := by omega
      rw [h_eq] at ih
      refine reachesIn_trans_eq h1 ih ?_
      ring
    · simp only [bounceOut, repCons] at h1 ⊢
      have hne : addLast 1 (m0 :: msRest) ≠ [] := addLast_ne_nil 1 _ (by simp)
      have hv' : ValidMids (addLast 1 (m0 :: msRest)) := validMids_addLast 1 _ hValid
      have ih := hub_multi_bounce c (a + 1) (addLast 1 (m0 :: msRest)) hv' tailR
      rcases h_al : addLast 1 (m0 :: msRest) with _ | ⟨y, ys⟩
      · exact absurd h_al hne
      · simp only [h_al, bounceOut] at h1 ih
        have h_comb : addLast c (y :: ys) = addLast (c + 1) (m0 :: msRest) := by
          rw [← h_al, addLast_add, Nat.add_comm 1 c]
        have h_sum : (y :: ys).sum = (m0 :: msRest).sum + 1 := by
          rw [← h_al, addLast_sum 1 _ (by simp)]
        have h_len : (y :: ys).length = (m0 :: msRest).length := by
          rw [← h_al, addLast_length]
        have h_a : a + 1 + c = a + (c + 1) := by omega
        rw [h_comb, h_sum, h_len, h_a] at ih
        refine reachesIn_trans_eq h1 ih ?_
        ring

theorem subhub_one_bounce (a : ℕ) (ha : 1 ≤ a) (ms : List ℕ) (hValid : ValidMids ms)
    (tailL : BaseL) (tailR : BaseR) :
    ReachesIn tm (50 * (a + ms.sum) + 44 * ms.length + 89)
      (baseEncode (.sARB, (0, 1) :: (0, 0) :: (1, 0) :: tailL,
        repP a (.r3 :: encBlocks ms (.r1 3 :: tailR))))
      (baseEncode (.sARB, (0, 1) :: tailL,
        repP (bounceOut 1 a ms).1 (.r3 :: encBlocks (bounceOut 1 a ms).2 tailR))) := by
  have hcore := universal_bounce_core ms hValid a ha ((0, 1) :: (0, 0) :: (1, 0) :: tailL) tailR
  rcases ms with _ | ⟨m0, msRest⟩
  · simp only [coreOut, bounceOut, Nat.mul_one] at hcore ⊢
    have href := era_subhub_reflect_47 tailL (repP a (.r3 :: encBlocks [] tailR))
    exact reachesIn_trans_eq hcore href (by omega)
  · rcases a with _ | a'
    · omega
    · simp only [coreOut, bounceOut, Nat.add_sub_cancel] at hcore ⊢
      have href : ReachesIn tm 47
          (baseEncode (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: tailL,
            .r1 4 :: repP a' (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR)))
          (baseEncode (.sARB, (0, 1) :: tailL,
            repP (a' + 2) (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR))) :=
        era_subhub_reflect_47 tailL (repP a' (.r3 :: encBlocks (addLast 1 (m0 :: msRest)) tailR))
      exact reachesIn_trans_eq hcore href (by omega)

theorem repQ_add : ∀ (a b : ℕ) (xs : BaseL), repQ (a + b) xs = repQ a (repQ b xs)
  | 0, _, _ => by simp [repQ]
  | a + 1, b, xs => by simp [repQ, Nat.succ_add, repQ_add a b xs]

theorem repP_add : ∀ (a b : ℕ) (xs : BaseR), repP (a + b) xs = repP a (repP b xs)
  | 0, _, _ => by simp [repP]
  | a + 1, b, xs => by simp [repP, Nat.succ_add, repP_add a b xs]

theorem repCons_add {α : Type} (x : α) : ∀ (a b : ℕ) (xs : List α),
    repCons x (a + b) xs = repCons x a (repCons x b xs)
  | 0, _, _ => by simp [repCons]
  | a + 1, b, xs => by simp [repCons, Nat.succ_add, repCons_add x a b xs]

theorem subhub_multi_bounce :
    ∀ (k : ℕ) (a : ℕ), 1 ≤ a → ∀ (ms : List ℕ), ValidMids ms →
      ∀ (uRem cRem : ℕ) (tailL : BaseL) (tailR : BaseR),
      ReachesIn tm (k * (50 * (a + ms.sum) + 44 * ms.length + 39) + 50 * k * k)
        (baseEncode (.sARB, (0, 1) :: repQ (k + uRem) tailL,
          repP a (.r3 :: encBlocks ms (repCons (.r1 3) (k + cRem) tailR))))
        (baseEncode (.sARB, (0, 1) :: repQ uRem tailL,
          repP (bounceOut k a ms).1 (.r3 :: encBlocks (bounceOut k a ms).2
            (repCons (.r1 3) cRem tailR))))
  | 0, a, _, ms, _, uRem, cRem, tailL, tailR => by
    rcases ms with _ | ⟨m0, msRest⟩ <;> simp [bounceOut, addLast_zero_id]
  | k + 1, a, ha, ms, hValid, uRem, cRem, tailL, tailR => by
    have hq : repQ (k + 1 + uRem) tailL = (0, 0) :: (1, 0) :: repQ (k + uRem) tailL := by
      rw [Nat.succ_add]; rfl
    have hr : repCons (.r1 3) (k + 1 + cRem) tailR = .r1 3 :: repCons (.r1 3) (k + cRem) tailR := by
      rw [Nat.succ_add]; rfl
    rw [hq, hr]
    have h1 := subhub_one_bounce a ha ms hValid (repQ (k + uRem) tailL)
      (repCons (.r1 3) (k + cRem) tailR)
    rcases ms with _ | ⟨m0, msRest⟩
    · simp only [bounceOut, Nat.mul_one] at h1 ⊢
      have ih := subhub_multi_bounce k (a + 2) (by omega) [] trivial uRem cRem tailL tailR
      simp only [bounceOut, List.sum_nil, List.length_nil] at h1 ih ⊢
      have h_eq : a + 2 + 2 * k = a + 2 * (k + 1) := by omega
      rw [h_eq] at ih
      refine reachesIn_trans_eq h1 ih ?_
      ring
    · simp only [bounceOut] at h1 ⊢
      have hne : addLast 1 (m0 :: msRest) ≠ [] := addLast_ne_nil 1 _ (by simp)
      have hv' : ValidMids (addLast 1 (m0 :: msRest)) := validMids_addLast 1 _ hValid
      have ih := subhub_multi_bounce k (a + 1) (by omega) (addLast 1
        (m0 :: msRest)) hv' uRem cRem tailL tailR
      rcases h_al : addLast 1 (m0 :: msRest) with _ | ⟨y, ys⟩
      · exact absurd h_al hne
      · simp only [h_al, bounceOut] at h1 ih
        have h_comb : addLast k (y :: ys) = addLast (k + 1) (m0 :: msRest) := by
          rw [← h_al, addLast_add, Nat.add_comm 1 k]
        have h_sum : (y :: ys).sum = (m0 :: msRest).sum + 1 := by
          rw [← h_al, addLast_sum 1 _ (by simp)]
        have h_len : (y :: ys).length = (m0 :: msRest).length := by
          rw [← h_al, addLast_length]
        have h_a : a + 1 + k = a + (k + 1) := by omega
        rw [h_comb, h_sum, h_len, h_a] at ih
        refine reachesIn_trans_eq h1 ih ?_
        ring


/-! ### Part D: `BR` Reachability Combinator & `WordRunStack` Specification Bridge -/

/-- Bounded-minimum-step reachability on `BaseState`. Avoids tracking quadratic step polynomials
    while preserving strict lower bounds needed for `StrictFrameProgress`. -/
def BR (minSteps : ℕ) (c₁ c₂ : BaseState) : Prop :=
  ∃ n, minSteps ≤ n ∧ ReachesIn tm n (baseEncode c₁) (baseEncode c₂)

theorem BR.refl (c : BaseState) : BR 0 c c :=
  ⟨0, le_rfl, ReachesIn.zero tm _⟩

theorem BR.of_reachesIn {n : ℕ} {c₁ c₂ : BaseState}
    (h : ReachesIn tm n (baseEncode c₁) (baseEncode c₂)) : BR n c₁ c₂ :=
  ⟨n, le_rfl, h⟩

theorem BR.mono {a b : ℕ} {c₁ c₂ : BaseState} (hab : a ≤ b) (h : BR b c₁ c₂) : BR a c₁ c₂ :=
  let ⟨n, hn, hr⟩ := h
  ⟨n, Nat.le_trans hab hn, hr⟩

theorem BR.trans {a b : ℕ} {c₁ c₂ c₃ : BaseState}
    (h₁ : BR a c₁ c₂) (h₂ : BR b c₂ c₃) : BR (a + b) c₁ c₃ :=
  let ⟨n₁, hn₁, hr₁⟩ := h₁
  let ⟨n₂, hn₂, hr₂⟩ := h₂
  ⟨n₁ + n₂, Nat.add_le_add hn₁ hn₂, ReachesIn.trans hr₁ hr₂⟩

inductive WordMode where
  | sARB
  | sEL1
  | sEL1_10
  | sARA
deriving DecidableEq

inductive TokL where
  | q
  | l20
  | l01
deriving DecidableEq

inductive TokR where
  | p
  | r3
  | r2
  | r11
  | r12
  | r13
deriving DecidableEq

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .q   => [1, 0, 0, 1, 0]
    | .l20 => [0, 0, 1, 0]
    | .l01 => [1, 1, 0]
  stride
    | .q   => 1
    | .l20 => 1
    | .l01 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .p   => [0, 1, 1, 0, 1]
    | .r3  => [0, 1, 1, 1]
    | .r2  => [0, 1, 1]
    | .r11 => [0, 0, 1]
    | .r12 => [0, 0, 0, 1]
    | .r13 => [0, 0, 0, 0, 1]
  stride
    | .p   => 1
    | .r3  => 1
    | .r2  => 0
    | .r11 => 0
    | .r12 => 1
    | .r13 => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .sARB =>
      ⟨some 0, ⟨(0 : Fin 2),
        applyView (.id [0]) (encHalf specL s.regsL s.L),
        applyView (.id []) (encHalf specR s.regsR s.R)⟩⟩
  | .sEL1 =>
      (applyView (.id []) (encHalf specL s.regsL s.L)) <{{4}}
        (applyView (.id [1]) (encHalf specR s.regsR s.R))
  | .sEL1_10 =>
      ⟨some 4, ⟨(0 : Fin 2),
        applyView (.id [1, 0]) (encHalf specL s.regsL s.L),
        applyView (.id [1]) (encHalf specR s.regsR s.R)⟩⟩
  | .sARA =>
      (applyView (.id []) (encHalf specL s.regsL s.L)) <{{0}}
        (applyView (.id [0, 1]) (encHalf specR s.regsR s.R))

def tokLToBase : List (TokL × ℕ) → BaseL
  | [] => []
  | (.q, d) :: rest => repQ (d + 1) (tokLToBase rest)
  | (.l20, d) :: rest => repCons (2, 0) (d + 1) (tokLToBase rest)
  | (.l01, _) :: rest => (0, 1) :: tokLToBase rest

def tokRToBase : List (TokR × ℕ) → BaseR
  | [] => []
  | (.p, d) :: rest => repP (d + 1) (tokRToBase rest)
  | (.r3, d) :: rest => repCons .r3 (d + 1) (tokRToBase rest)
  | (.r2, _) :: rest => .r2 :: tokRToBase rest
  | (.r11, _) :: rest => .r1 1 :: tokRToBase rest
  | (.r12, d) :: rest => repCons (.r1 2) (d + 1) (tokRToBase rest)
  | (.r13, d) :: rest => repCons (.r1 3) (d + 1) (tokRToBase rest)

private theorem expandBaseL_repQ : ∀ (n : ℕ) (bL : BaseL),
    expandBaseL (repQ n bL) = ([1, 0, 0, 1, 0] : List (Fin 2)) ^ n ++ expandBaseL bL
  | 0, _ => rfl
  | n + 1, bL => by
      simp only [repQ, expandBaseL, lWord, oWord, Counter.pow_succ_list,
        List.cons_append, List.nil_append, expandBaseL_repQ n bL]

private theorem expandBaseL_repCons_20 : ∀ (n : ℕ) (bL : BaseL),
    expandBaseL (repCons (2, 0) n bL) = ([0, 0, 1, 0] : List (Fin 2)) ^ n ++ expandBaseL bL
  | 0, _ => rfl
  | n + 1, bL => by
      simp only [repCons, expandBaseL, lWord, oWord, Counter.pow_succ_list,
        List.cons_append, List.nil_append, expandBaseL_repCons_20 n bL]

private theorem expandBaseR_repP : ∀ (n : ℕ) (bR : BaseR),
    expandBaseR (repP n bR) = ([0, 1, 1, 0, 1] : List (Fin 2)) ^ n ++ expandBaseR bR
  | 0, _ => rfl
  | n + 1, bR => by
      simp only [repP, expandBaseR, rWord, z1Word, Counter.pow_succ_list,
        List.cons_append, List.nil_append, expandBaseR_repP n bR]

private theorem expandBaseR_repCons (s : SegR) : ∀ (n : ℕ) (bR : BaseR),
    expandBaseR (repCons s n bR) = (rWord s) ^ n ++ expandBaseR bR
  | 0, _ => rfl
  | n + 1, bR => by
      simp only [repCons, expandBaseR, Counter.pow_succ_list, List.append_assoc,
        expandBaseR_repCons s n bR]

theorem encHalf_specL_eq (rL : Fin 0 → ℕ) : ∀ (L : List (TokL × ℕ)),
    encHalf specL rL L = ListBlank.append (expandBaseL (tokLToBase L)) default
  | [] => rfl
  | (.q, d) :: rest => by
      rw [encHalf_cons, encHalf_specL_eq rL rest]
      simp only [specL, tokLToBase, one_mul, expandBaseL_repQ, append_assoc_blank]
  | (.l20, d) :: rest => by
      rw [encHalf_cons, encHalf_specL_eq rL rest]
      simp only [specL, tokLToBase, one_mul, expandBaseL_repCons_20, append_assoc_blank]
  | (.l01, d) :: rest => by
      rw [encHalf_cons, encHalf_specL_eq rL rest]
      simp only [specL, tokLToBase, zero_mul, Nat.zero_add, pow_one_list, expandBaseL,
        lWord, oWord, append_assoc_blank]

theorem encHalf_specR_eq (rR : Fin 0 → ℕ) : ∀ (R : List (TokR × ℕ)),
    encHalf specR rR R = ListBlank.append (expandBaseR (tokRToBase R)) default
  | [] => rfl
  | (.p, d) :: rest => by
      rw [encHalf_cons, encHalf_specR_eq rR rest]
      simp only [specR, tokRToBase, one_mul, expandBaseR_repP, append_assoc_blank]
  | (.r3, d) :: rest => by
      rw [encHalf_cons, encHalf_specR_eq rR rest]
      simp only [specR, tokRToBase, one_mul, expandBaseR_repCons, rWord, append_assoc_blank]
  | (.r2, d) :: rest => by
      rw [encHalf_cons, encHalf_specR_eq rR rest]
      simp only [specR, tokRToBase, zero_mul, Nat.zero_add, pow_one_list, expandBaseR,
        rWord, append_assoc_blank]
  | (.r11, d) :: rest => by
      rw [encHalf_cons, encHalf_specR_eq rR rest]
      simp only [specR, tokRToBase, zero_mul, Nat.zero_add, pow_one_list, expandBaseR,
        rWord, z1Word, append_assoc_blank]
  | (.r12, d) :: rest => by
      rw [encHalf_cons, encHalf_specR_eq rR rest]
      simp only [specR, tokRToBase, one_mul, expandBaseR_repCons, rWord, z1Word, append_assoc_blank]
  | (.r13, d) :: rest => by
      rw [encHalf_cons, encHalf_specR_eq rR rest]
      simp only [specR, tokRToBase, one_mul, expandBaseR_repCons, rWord, z1Word, append_assoc_blank]

private theorem headLeft_append_eq (q : Fin 6) (l r : List (Fin 2)) :
    ((ListBlank.append l default) <{{q}} (ListBlank.append r default)) = cfgHL q l r := by
  cases l with
  | nil =>
      simp only [cfgHL, mkCfg, pop_nil, ListBlank.append, ListBlank.head_default,
        ListBlank.tail_default]
      rfl
  | cons b rest =>
      simp only [cfgHL, mkCfg, pop_cons, ListBlank.append, ListBlank.head_cons,
        ListBlank.tail_cons]

theorem evalCfg_sARB (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.sARB, rL, rR, L, R⟩ = baseEncode (.sARB, tokLToBase L, tokRToBase R) := by
  simp only [evalCfg, applyView, encHalf_specL_eq, encHalf_specR_eq, baseEncode, mkCfg,
    ListBlank.append]

theorem evalCfg_sEL1 (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.sEL1, rL, rR, L, R⟩ = baseEncode (.sEL1, tokLToBase L, tokRToBase R) := by
  simp only [evalCfg, applyView, encHalf_specL_eq, encHalf_specR_eq, baseEncode, ListBlank.append]
  exact headLeft_append_eq 4 (expandBaseL (tokLToBase L)) (1 :: expandBaseR (tokRToBase R))

theorem evalCfg_sEL1_10 (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.sEL1_10, rL, rR, L, R⟩ =
      baseEncode (.sEL1, (1, 0) :: tokLToBase L, tokRToBase R) := by
  simp only [evalCfg, applyView, encHalf_specL_eq, encHalf_specR_eq, baseEncode, cfgHL, mkCfg,
    expandBaseL, lWord, oWord, List.cons_append, List.nil_append, pop_cons, ListBlank.append]

theorem evalCfg_sARA (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.sARA, rL, rR, L, R⟩ = baseEncode (.sARA, tokLToBase L, tokRToBase R) := by
  simp only [evalCfg, applyView, encHalf_specL_eq, encHalf_specR_eq, baseEncode, ListBlank.append]
  exact headLeft_append_eq 0 (expandBaseL (tokLToBase L)) (0 :: 1 :: expandBaseR (tokRToBase R))


/-! ### Part E: Structural Sequences & Compositional `BR` Building Blocks -/

def fibB : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => fibB (k + 1) + fibB k + 2

theorem fibB_ge_three : ∀ k, 2 ≤ k → 3 ≤ fibB k
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
      have h1 := fibB_ge_three (k + 3) (by omega)
      have h2 := fibB_ge_three (k + 2) (by omega)
      simp only [fibB]
      omega

theorem fibB_succ_gt : ∀ k, fibB k < fibB (k + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih := fibB_succ_gt (k + 1)
      simp only [fibB]
      omega

theorem fibB_pos : ∀ k, 1 ≤ k → 1 ≤ fibB k
  | 1, _ => by decide
  | k + 2, _ => by
      have h := fibB_ge_three (k + 2) (by omega)
      omega

def baseT : ℕ → BaseR
  | 0 => [.r1 2, .r2]
  | 1 => [.r1 3, .r1 2, .r3, .r2]
  | k + 2 => repCons (.r1 3) (fibB (k + 2)) (.r1 2 :: .r3 :: baseT k)

/-- `baseTm1 k` represents `baseT (k - 1)` with `baseTm1 0 = [.r2]`. -/
def baseTm1 : ℕ → BaseR
  | 0 => [.r2]
  | k + 1 => baseT k

theorem baseT_succ_cons (k : ℕ) :
    repCons (.r1 3) (fibB (k + 1) + 1) (.r1 2 :: .r3 :: baseTm1 k) = .r1 3 :: baseT (k + 1) := by
  rcases k with _ | k'
  · rfl
  · simp only [baseTm1, baseT, repCons]

def revL : List ℕ → BaseL → BaseL
  | [], L => L
  | a :: as, L => revL as ((2, 0) :: repQ a L)

def encStream : List ℕ → BaseR → BaseR
  | [], R => R
  | a :: as, R => repCons (.r1 3) a (.r1 2 :: encStream as R)

def encStreamNoEnd : List ℕ → BaseR → BaseR
  | [], R => R
  | [a], R => repCons (.r1 3) a R
  | a :: b :: rest, R => repCons (.r1 3) a (.r1 2 :: encStreamNoEnd (b :: rest) R)

def encStreamRest : List ℕ → BaseR → BaseR
  | [], R => R
  | a :: as, R => .r1 2 :: repCons (.r1 3) a (encStreamRest as R)

theorem encStreamNoEnd_cons (H : ℕ) : ∀ (A : List ℕ) (R : BaseR),
    encStreamNoEnd (H :: A) R = repCons (.r1 3) H (encStreamRest A R)
  | [], _ => rfl
  | a :: as, R => by
      simp only [encStreamNoEnd, encStreamRest]
      rw [encStreamNoEnd_cons a as R]

theorem encStream_eq_noEnd : ∀ (A : List ℕ) (c : ℕ) (R : BaseR),
    encStream A (repCons (.r1 3) c R) = encStreamNoEnd (A ++ [c]) R
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, c, R => by
      have ih := encStream_eq_noEnd (b :: rest) c R
      change repCons (.r1 3) a (.r1 2 :: encStream (b :: rest) (repCons (.r1 3) c R)) =
        repCons (.r1 3) a (.r1 2 :: encStreamNoEnd ((b :: rest) ++ [c]) R)
      rw [ih]

def encDrainTail : List ℕ → BaseR → BaseR
  | [], R => R
  | a :: as, R => .r3 :: repCons (.r1 3) a (encDrainTail as R)

def encDrainHead : List ℕ → ℕ → BaseR → BaseR
  | [], c, R => repCons (.r1 3) c R
  | b :: rest, c, R => repCons (.r1 3) b (.r3 :: encDrainHead rest c R)

theorem encDrainHead_to_tail : ∀ (xs : List ℕ) (c : ℕ) (R : BaseR),
    .r3 :: encDrainHead xs c R = encDrainTail (xs ++ [c]) R
  | [], _, _ => rfl
  | b :: rest, c, R => by
      simp only [List.cons_append, encDrainHead, encDrainTail]
      rw [encDrainHead_to_tail rest c R]

def AllPos : List ℕ → Prop
  | [] => True
  | a :: as => 1 ≤ a ∧ AllPos as

theorem allPos_append : ∀ {A B : List ℕ}, AllPos A → AllPos B → AllPos (A ++ B)
  | [], _, _, hB => hB
  | _ :: _, _, ⟨ha, hA⟩, hB => ⟨ha, allPos_append hA hB⟩

theorem allPos_to_validMids : ∀ {ms : List ℕ}, AllPos ms → ValidMids ms
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _m2 :: _rest, ⟨hm, hrest⟩ => ⟨hm, allPos_to_validMids hrest⟩

theorem validMids_append_one : ∀ {ms : List ℕ} (x : ℕ), AllPos ms → ValidMids (ms ++ [x])
  | [], _, _ => trivial
  | [_], _, ⟨hm, _⟩ => ⟨hm, trivial⟩
  | _ :: _m2 :: _rest, x, ⟨hm, hrest⟩ => ⟨hm, validMids_append_one x hrest⟩

theorem encBlocks_append : ∀ (A B : List ℕ) (R : BaseR),
    encBlocks (A ++ B) R = encBlocks A (encBlocks B R)
  | [], _, _ => rfl
  | _ :: as, B, R => by simp only [List.cons_append, encBlocks, encBlocks_append as B R]

theorem revL_append : ∀ (A B : List ℕ) (L : BaseL),
    revL (A ++ B) L = revL B (revL A L)
  | [], _, _ => rfl
  | _ :: as, B, L => by simp only [List.cons_append, revL, revL_append as B _]

theorem encStream_append : ∀ (A B : List ℕ) (R : BaseR),
    encStream (A ++ B) R = encStream A (encStream B R)
  | [], _, _ => rfl
  | _ :: as, B, R => by simp only [List.cons_append, encStream, encStream_append as B R]

theorem addLast_append_single (k : ℕ) : ∀ (ms : List ℕ) (x : ℕ),
    addLast k (ms ++ [x]) = ms ++ [x + k]
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: m2 :: rest, x => by
      simp only [List.cons_append, addLast]
      have ih := addLast_append_single k (m2 :: rest) x
      simp only [List.cons_append] at ih
      rw [ih]

theorem bounceOut_append_single (d p : ℕ) (ms : List ℕ) (x : ℕ) :
    bounceOut d p (ms ++ [x]) = (p + d, ms ++ [x + d]) := by
  cases ms with
  | nil => rfl
  | cons m ms' =>
      simp only [List.cons_append, bounceOut]
      have h := addLast_append_single d (m :: ms') x
      simp only [List.cons_append] at h
      rw [h]

theorem match_cons_append_single (As : List ℕ) (v c : ℕ) (ms : List ℕ) :
    (match As ++ [v] with
      | [] => ms | _ :: _ => ms ++ c :: (As ++ [v]).dropLast) = ms ++ c :: As := by
  cases As with
  | nil => simp
  | cons a as =>
      simp only [List.cons_append]
      rw [← List.cons_append, List.dropLast_concat]

theorem BR.cast_dst {c : ℕ} {a b b' : BaseState} (h : BR c a b) (heq : b = b') : BR c a b' :=
  heq ▸ h

theorem list_eq_nil_or_snoc : ∀ (xs : List ℕ), xs = [] ∨ ∃ ys y, xs = ys ++ [y]
  | [] => Or.inl rfl
  | x :: xs => by
      rcases list_eq_nil_or_snoc xs with rfl | ⟨ys, y, rfl⟩
      · exact Or.inr ⟨[], x, rfl⟩
      · exact Or.inr ⟨x :: ys, y, rfl⟩

theorem repP_cons_end (m : ℕ) (R : BaseR) :
    repP m (.r2 :: .r1 0 :: R) = repP (m + 1) R := by
  rw [repP_add]; rfl

theorem repQ_cons_end (m : ℕ) (L : BaseL) :
    repQ m ((0, 0) :: (1, 0) :: L) = repQ (m + 1) L := by
  rw [repQ_add]; rfl

theorem repCons_cons_end {α : Type} (x : α) (m : ℕ) (xs : List α) :
    repCons x m (x :: xs) = repCons x (m + 1) xs := by
  rw [repCons_add]; rfl

theorem sEL1_push0L_step (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 1 (baseEncode (.sEL1, push0L bL, bR)) (baseEncode (.sARA, bL, bR)) := by
  rcases bL with _ | ⟨⟨z, o⟩, bL'⟩
  · exact base_sEL1_nil bR
  · exact base_sEL1_succ z o bL' bR

theorem sARB_01_r13_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 28
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 3) :: bR))
      (baseEncode (.sEL1, (1, 0) :: bL, (.r1 2) :: .r3 :: bR)) := by
  have h := base_sARB_r1_s2 1 ((0, 0) :: (1, 0) :: bL) (bR)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) (.r2 :: (.r1 1) :: bR))
    (by omega : 6 + 3 = 9)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: bL) ((.r1 1) :: bR))
    (by omega : 9 + 7 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (2, 0) :: bL) (bR))
    (by omega : 16 + 6 = 22)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((2, 0) :: bL) (.r3 :: bR))
    (by omega : 22 + 1 = 23)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((2, 0) :: bL) (.r3 :: bR)) (by omega : 23 + 4 = 27)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 1 0 (bL) (.r3 :: bR)) (by omega : 27 + 1 = 28)
  exact h

theorem sARB_01_r13_exit (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 8
      (baseEncode (.sEL1, (1, 0) :: (0, 1) :: bL, bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: bR)) := by
  have h := base_sEL1_succ 0 0 ((0, 1) :: bL) (bR)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) (bR)) (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 (bL) (bR)) (by omega : 5 + 1 = 6)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL (bR)) (by omega : 6 + 1 = 7)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL (bR)) (by omega : 7 + 1 = 8)
  exact h

theorem sEL1_01_20_r1_4 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 47
      (baseEncode (.sEL1, (0, 1) :: (2, 0) :: bL, (.r1 4) :: bR))
      (baseEncode (.sARB, (0, 0) :: bL, .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: bR)) := by
  have h := base_sEL1_0_succ 0 ((2, 0) :: bL) ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 0) :: (2, 0) :: bL) (bR))
    (by omega : 3 + 6 = 9)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((2, 0) :: bL) (.r2 :: (.r1 2) :: bR))
    (by omega : 9 + 3 = 12)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((3, 0) :: bL) ((.r1 2) :: bR))
    (by omega : 12 + 7 = 19)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (3, 0) :: bL) (bR))
    (by omega : 19 + 6 = 25)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((3, 0) :: bL) (.r2 :: (.r1 0) :: bR))
    (by omega : 25 + 1 = 26)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((3, 0) :: bL) (.r2 :: (.r1 0) :: bR))
    (by omega : 26 + 4 = 30)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 2 0 (bL) (.r2 :: (.r1 0) :: bR))
    (by omega : 30 + 1 = 31)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) ((.r1 2) :: .r2 :: (.r1 0) :: bR))
    (by omega : 31 + 1 = 32)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) ((.r1 2) :: .r2 :: (.r1 0) :: bR))
    (by omega : 32 + 6 = 38)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((0, 1) :: bL) (.r2 :: (.r1 0) :: bR))
    (by omega : 38 + 6 = 44)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 (bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: bR))
    (by omega : 44 + 3 = 47)
  exact h

theorem sEL1_20_nil_r1_4 (bR : BaseR) :
    ReachesIn tm 71
      (baseEncode (.sEL1, [(2, 0)], (.r1 4) :: bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r3 :: .r2 :: (.r1 0) :: bR)) := by
  have h := base_sEL1_succ 1 0 ([]) ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([]) ((.r1 4) :: bR)) (by omega : 1 + 6 = 7)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ([(0, 1)]) (bR)) (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ([]) (.r2 :: (.r1 2) :: bR))
    (by omega : 13 + 3 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(0, 0)]) ((.r1 2) :: bR))
    (by omega : 16 + 7 = 23)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(1, 0), (0, 0)]) (bR))
    (by omega : 23 + 6 = 29)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(0, 0)]) (.r2 :: (.r1 0) :: bR))
    (by omega : 29 + 1 = 30)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 0)]) (.r2 :: (.r1 0) :: bR))
    (by omega : 30 + 4 = 34)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 [] (.r2 :: (.r1 0) :: bR)) (by omega : 34 + 1 = 35)
  have h := reachesIn_trans_eq h (base_sDL_nil 3 (.r2 :: (.r1 0) :: bR)) (by omega : 35 + 1 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_nil ((.r1 3) :: .r2 :: (.r1 0) :: bR))
    (by omega : 36 + 1 = 37)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 3) :: .r2 :: (.r1 0) :: bR))
    (by omega : 37 + 6 = 43)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(0, 0)]) (.r2 :: (.r1 0) :: bR))
    (by omega : 43 + 6 = 49)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: bR))
    (by omega : 49 + 3 = 52)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 1) :: .r2 :: (.r1 0) :: bR))
    (by omega : 52 + 7 = 59)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0)]) (.r2 :: (.r1 0) :: bR))
    (by omega : 59 + 6 = 65)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([]) (.r3 :: .r2 :: (.r1 0) :: bR))
    (by omega : 65 + 1 = 66)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) (.r3 :: .r2 :: (.r1 0) :: bR))
    (by omega : 66 + 4 = 70)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 (.r3 :: .r2 :: (.r1 0) :: bR))
    (by omega : 70 + 1 = 71)
  exact h

theorem sARB_r3_r12_wrap_core (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 21
      (baseEncode (.sARB, bL, .r3 :: (.r1 2) :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: (.r1 0) :: bR)) := by
  have h := base_sARB_r3_clean (bL) ((.r1 2) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: bL) (bR)) (by omega : 8 + 6 = 14)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) (.r2 :: (.r1 0) :: bR))
    (by omega : 14 + 1 = 15)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) (.r2 :: (.r1 0) :: bR))
    (by omega : 15 + 6 = 21)
  exact h

theorem eatStream_base_1 (bR : BaseR) :
    ReachesIn tm 134
      (baseEncode (.sARA, [], (.r1 2) :: (.r1 3) :: (.r1 2) :: bR))
      (baseEncode (.sARB, [(0, 1), (0, 0), (1, 0), (2, 0)], .r2 :: (.r1 0) :: bR)) := by
  have h := base_sARA_nil ((.r1 2) :: (.r1 3) :: (.r1 2) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0)]) ((.r1 3) :: (.r1 2) :: bR))
    (by omega : 6 + 6 = 12)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 0) :: (.r1 3) :: (.r1 2) :: bR))
    (by omega : 12 + 3 = 15)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 0) :: (.r1 3) :: (.r1 2) :: bR))
    (by omega : 15 + 7 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0)]) ((.r1 3) :: (.r1 2) :: bR))
    (by omega : 22 + 6 = 28)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(0, 0), (1, 0)]) ((.r1 2) :: bR))
    (by omega : 28 + 6 = 34)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ([(1, 0)]) (.r2 :: (.r1 1) :: (.r1 2) :: bR))
    (by omega : 34 + 3 = 37)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(2, 0)]) ((.r1 1) :: (.r1 2) :: bR))
    (by omega : 37 + 7 = 44)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0), (2, 0)]) ((.r1 2) :: bR))
    (by omega : 44 + 6 = 50)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(2, 0)]) (.r3 :: (.r1 2) :: bR))
    (by omega : 50 + 1 = 51)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(2, 0)]) (.r3 :: (.r1 2) :: bR))
    (by omega : 51 + 4 = 55)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 1 0 ([]) (.r3 :: (.r1 2) :: bR))
    (by omega : 55 + 1 = 56)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([]) ((.r1 2) :: .r3 :: (.r1 2) :: bR))
    (by omega : 56 + 1 = 57)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) ((.r1 2) :: .r3 :: (.r1 2) :: bR))
    (by omega : 57 + 4 = 61)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 ((.r1 2) :: .r3 :: (.r1 2) :: bR))
    (by omega : 61 + 1 = 62)
  have h := reachesIn_trans_eq h (base_sEL1_nil ((.r1 2) :: (.r1 2) :: .r3 :: (.r1 2) :: bR))
    (by omega : 62 + 1 = 63)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 2) :: (.r1 2) :: .r3 :: (.r1 2) :: bR))
    (by omega : 63 + 6 = 69)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0)]) ((.r1 2) :: .r3 :: (.r1 2) :: bR))
    (by omega : 69 + 6 = 75)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: (.r1 2)
    :: bR)) (by omega : 75 + 3 = 78)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 0) :: (.r1 2) :: .r3 :: (.r1 2)
    :: bR)) (by omega : 78 + 7 = 85)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0)]) ((.r1 2) :: .r3 :: (.r1 2) :: bR))
    (by omega : 85 + 6 = 91)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0), (1, 0)]) (.r3 :: (.r1 2) :: bR))
    (by omega : 91 + 6 = 97)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ([(1, 0)]) (.r2 :: (.r1 0) :: .r3 :: (.r1 2) :: bR))
    (by omega : 97 + 3 = 100)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(2, 0)]) ((.r1 0) :: .r3 :: (.r1 2) :: bR))
    (by omega : 100 + 7 = 107)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0), (2, 0)]) (.r3 :: (.r1 2) :: bR))
    (by omega : 107 + 6 = 113)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ([(0, 0), (1, 0), (2, 0)]) ((.r1 2) :: bR))
    (by omega : 113 + 8 = 121)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(2, 0), (0, 0), (1, 0), (2, 0)]) (bR))
    (by omega : 121 + 6 = 127)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ([(0, 0), (1, 0), (2, 0)])
    (.r2 :: (.r1 0) :: bR)) (by omega : 127 + 1 = 128)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([(0, 0), (1, 0), (2, 0)])
    (.r2 :: (.r1 0) :: bR)) (by omega : 128 + 6 = 134)
  exact h

theorem eatStream_base_2_entry (bR : BaseR) :
    ReachesIn tm 263
      (baseEncode (.sARA, [], (.r1 2) :: (.r1 3) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
        :: bR)) := by
  have h := base_sARA_nil ((.r1 2) :: (.r1 3) :: (.r1 3) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0)]) ((.r1 3) :: (.r1 3) :: bR))
    (by omega : 6 + 6 = 12)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 0) :: (.r1 3) :: (.r1 3) :: bR))
    (by omega : 12 + 3 = 15)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 0) :: (.r1 3) :: (.r1 3) :: bR))
    (by omega : 15 + 7 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0)]) ((.r1 3) :: (.r1 3) :: bR))
    (by omega : 22 + 6 = 28)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(0, 0), (1, 0)]) ((.r1 3) :: bR))
    (by omega : 28 + 6 = 34)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ([(1, 0)]) (.r2 :: (.r1 1) :: (.r1 3) :: bR))
    (by omega : 34 + 3 = 37)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(2, 0)]) ((.r1 1) :: (.r1 3) :: bR))
    (by omega : 37 + 7 = 44)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0), (2, 0)]) ((.r1 3) :: bR))
    (by omega : 44 + 6 = 50)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(2, 0)]) (.r3 :: (.r1 3) :: bR))
    (by omega : 50 + 1 = 51)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(2, 0)]) (.r3 :: (.r1 3) :: bR))
    (by omega : 51 + 4 = 55)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 1 0 ([]) (.r3 :: (.r1 3) :: bR))
    (by omega : 55 + 1 = 56)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([]) ((.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 56 + 1 = 57)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) ((.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 57 + 4 = 61)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 ((.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 61 + 1 = 62)
  have h := reachesIn_trans_eq h (base_sEL1_nil ((.r1 2) :: (.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 62 + 1 = 63)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 2) :: (.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 63 + 6 = 69)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0)]) ((.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 69 + 6 = 75)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: (.r1 3)
    :: bR)) (by omega : 75 + 3 = 78)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 0) :: (.r1 2) :: .r3 :: (.r1 3)
    :: bR)) (by omega : 78 + 7 = 85)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0)]) ((.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 85 + 6 = 91)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0), (1, 0)]) (.r3 :: (.r1 3) :: bR))
    (by omega : 91 + 6 = 97)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ([(1, 0)]) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
    (by omega : 97 + 3 = 100)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(2, 0)]) ((.r1 0) :: .r3 :: (.r1 3) :: bR))
    (by omega : 100 + 7 = 107)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0), (2, 0)]) (.r3 :: (.r1 3) :: bR))
    (by omega : 107 + 6 = 113)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ([(0, 0), (1, 0), (2, 0)]) ((.r1 3) :: bR))
    (by omega : 113 + 8 = 121)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(2, 0), (0, 0), (1, 0), (2, 0)]) (bR))
    (by omega : 121 + 6 = 127)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ([(0, 0), (1, 0), (2, 0)])
    (.r2 :: (.r1 1) :: bR)) (by omega : 127 + 1 = 128)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([(0, 0), (1, 0), (2, 0)])
    (.r2 :: (.r1 1) :: bR)) (by omega : 128 + 6 = 134)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(0, 1), (0, 0), (1, 0), (2, 0)])
    ((.r1 1) :: bR)) (by omega : 134 + 7 = 141)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0), (0, 1), (0, 0), (1, 0), (2, 0)]) (bR))
    (by omega : 141 + 6 = 147)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(0, 1), (0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 147 + 1 = 148)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 1), (0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 148 + 4 = 152)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ([(0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 152 + 1 = 153)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ([(0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 153 + 1 = 154)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ([(1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 154 + 1 = 155)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ([(1, 0), (2, 0)]) ((.r1 4) :: .r3 :: bR))
    (by omega : 155 + 3 = 158)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ([(2, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 158 + 6 = 164)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ([(2, 0)]) (.r2 :: (.r1 2) :: .r3 :: bR))
    (by omega : 164 + 1 = 165)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([(2, 0)]) (.r2 :: (.r1 2) :: .r3 :: bR))
    (by omega : 165 + 6 = 171)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(0, 1), (2, 0)]) ((.r1 2) :: .r3 :: bR))
    (by omega : 171 + 7 = 178)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(1, 0), (0, 1), (2, 0)]) (.r3 :: bR))
    (by omega : 178 + 6 = 184)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(0, 1), (2, 0)])
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 184 + 1 = 185)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 1), (2, 0)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 185 + 4 = 189)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ([(2, 0)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 189 + 1 = 190)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ([(2, 0)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 190 + 1 = 191)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 2 0 ([]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 191 + 1 = 192)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ([]) ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 192 + 1 = 193)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([]) ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 193 + 6 = 199)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ([(0, 1)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 199 + 6 = 205)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ([]) (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 205 + 3 = 208)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(0, 0)]) ((.r1 2) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 208 + 7 = 215)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(1, 0), (0, 0)])
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 215 + 6 = 221)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(0, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 221 + 1 = 222)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 222 + 4 = 226)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 [] (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 226 + 1 = 227)
  have h := reachesIn_trans_eq h (base_sDL_nil 3 (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 227 + 1 = 228)
  have h := reachesIn_trans_eq h (base_sEL1_nil ((.r1 3) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 228 + 1 = 229)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 3) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 229 + 6 = 235)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(0, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 235 + 6 = 241)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 241 + 3 = 244)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 244 + 7 = 251)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 251 + 6 = 257)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([]) (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 257 + 1 = 258)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 258 + 4 = 262)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 262 + 1 = 263)
  exact h

theorem sARB_r12_r3_r12_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 43
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 2) :: .r3 :: (.r1 2) :: bR))
      (baseEncode (.sARB, (0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: bL, .r2 :: (.r1 0) :: bR)) := by
  have h := base_sARB_r1_s2 0 ((0, 0) :: (1, 0) :: bL) (.r3 :: (.r1 2) :: bR)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 2)
    :: bR)) (by omega : 6 + 3 = 9)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: bL)
    ((.r1 0) :: .r3 :: (.r1 2) :: bR)) (by omega : 9 + 7 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (2, 0) :: bL) (.r3 :: (.r1 2) :: bR))
    (by omega : 16 + 6 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    ((.r1 2) :: bR)) (by omega : 22 + 8 = 30)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    (bR)) (by omega : 30 + 6 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: bR)) (by omega : 36 + 1 = 37)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: bR)) (by omega : 37 + 6 = 43)
  exact h

theorem sARB_r12_r3_r13_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 174
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL,
        (.r1 2) :: .r3 :: (.r1 3) :: bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
        :: bR)) := by
  have h := base_sARB_r1_s2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL) (.r3 :: (.r1 3) :: bR)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 6 + 3 = 9)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 9 + 7 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: (.r1 3) :: bR)) (by omega : 16 + 6 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) ((.r1 3) :: bR)) (by omega : 22 + 8 = 30)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) (bR)) (by omega : 30 + 6 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) (.r2 :: (.r1 1) :: bR)) (by omega : 36 + 1 = 37)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) (.r2 :: (.r1 1) :: bR)) (by omega : 37 + 6 = 43)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) ((.r1 1) :: bR)) (by omega : 43 + 7 = 50)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: (0, 0) :: (1, 0) :: bL) (bR)) (by omega : 50 + 6 = 56)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 56 + 1 = 57)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 57 + 4 = 61)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1,
    0) :: bL) (.r3 :: bR)) (by omega : 61 + 1 = 62)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) (.r3 :: bR)) (by omega : 62 + 1 = 63)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: bR)) (by omega : 63 + 1 = 64)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: .r3 :: bR)) (by omega : 64 + 3 = 67)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: bR)) (by omega : 67 + 6 = 73)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: .r3 :: bR)) (by omega : 73 + 1 = 74)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: .r3 :: bR)) (by omega : 74 + 6 = 80)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r3 :: bR)) (by omega : 80 + 7 = 87)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) (.r3 :: bR)) (by omega : 87 + 6 = 93)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 93 + 1 = 94)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 94 + 4 = 98)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 98 + 1 = 99)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 99 + 1 = 100)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 2 0 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 100 + 1 = 101)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 101 + 1 = 102)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 102 + 6 = 108)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 108 + 6 = 114)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 114 + 3 = 117)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 117 + 7 = 124)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 124 + 6 = 130)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 130 + 1 = 131)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 131 + 4 = 135)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 135 + 1 = 136)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 0 0 ((1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 136 + 1 = 137)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) ((.r1 3) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 137 + 3 = 140)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 140 + 6 = 146)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 146 + 1 = 147)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 147 + 6 = 153)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: bL)
    ((.r1 1) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 153 + 7 = 160)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 160 + 6 = 166)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: bL)
    (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 166 + 1 = 167)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) (.r3 :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 167 + 4 = 171)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 (bL) (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 171 + 1 = 172)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 172 + 1 = 173)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 173 + 1 = 174)
  exact h

theorem x1_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 197
      (baseEncode (.sARB, (0, 1) :: (0, 0) :: (1, 0) :: bL, .r2 :: (.r1 0) :: (.r1 2) :: .r3
        :: (.r1 3) :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: (.r1 0) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
        :: .r3 :: bR)) := by
  have h := base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 0) :: (.r1 2) :: .r3 :: (.r1 3) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r3 :: (.r1 3) :: bR)) (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (.r3 :: (.r1 3) :: bR)) (by omega : 13 + 6 = 19)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 19 + 3 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 22 + 7 = 29)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (.r3 :: (.r1 3) :: bR)) (by omega : 29 + 6 = 35)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (2, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: bL) ((.r1 3) :: bR)) (by omega : 35 + 8 = 43)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 1)
    :: (0, 0) :: (1, 0) :: bL) (bR)) (by omega : 43 + 6 = 49)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: bL) (.r2 :: (.r1 1) :: bR)) (by omega : 49 + 1 = 50)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: bL) (.r2 :: (.r1 1) :: bR)) (by omega : 50 + 6 = 56)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 1)
    :: (0, 0) :: (1, 0) :: bL) ((.r1 1) :: bR)) (by omega : 56 + 7 = 63)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: (0, 1) :: (0, 0) :: (1, 0) :: bL) (bR)) (by omega : 63 + 6 = 69)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 1)
    :: (0, 0) :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 69 + 1 = 70)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 1)
    :: (0, 0) :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 70 + 4 = 74)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 1) :: (0,
    0) :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 74 + 1 = 75)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 75 + 1 = 76)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (2, 0) :: (0, 1) :: (0, 0) :: (1,
    0) :: bL) (.r3 :: bR)) (by omega : 76 + 1 = 77)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) ((.r1 4) :: .r3 :: bR)) (by omega : 77 + 3 = 80)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (.r3 :: bR)) (by omega : 80 + 6 = 86)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: .r3 :: bR)) (by omega : 86 + 1 = 87)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: .r3 :: bR)) (by omega : 87 + 6 = 93)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) ((.r1 2) :: .r3 :: bR)) (by omega : 93 + 7 = 100)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (2, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 100 + 6 = 106)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 106 + 1 = 107)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 107 + 4 = 111)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 111 + 1 = 112)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 112 + 1 = 113)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 2 0 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 113 + 1 = 114)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 114 + 1 = 115)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 115 + 6 = 121)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 1) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 121 + 6 = 127)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 127 + 3 = 130)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 130 + 7 = 137)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 137 + 6 = 143)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 143 + 1 = 144)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 144 + 4 = 148)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 148 + 1 = 149)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 0 1 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 149 + 1 = 150)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ((0, 0) :: (1, 0) :: bL)
    ((.r1 3) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 150 + 3 = 153)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((0, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 153 + 6 = 159)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 159 + 3 = 162)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((1, 0) :: (1, 0) :: bL)
    ((.r1 1) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 162 + 7 = 169)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (1, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 169 + 6 = 175)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((1, 0) :: (1, 0) :: bL)
    (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 175 + 1 = 176)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((1, 0) :: (1, 0) :: bL)
    (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 176 + 4 = 180)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 0 0 ((1, 0) :: bL)
    (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 180 + 1 = 181)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) ((.r1 2) :: .r3 :: .r2 :: (.r1 0)
    :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 181 + 3 = 184)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: bL)
    (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 184 + 6 = 190)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) (.r2 :: (.r1 0) :: .r3 :: .r2 :: (.r1 0)
    :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 190 + 1 = 191)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) (.r2 :: (.r1 0) :: .r3 :: .r2 :: (.r1 0)
    :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 191 + 6 = 197)
  exact h

theorem x1_nil_entry (bR : BaseR) :
    ReachesIn tm 200
      (baseEncode (.sARA, [], (.r1 2) :: (.r1 2) :: .r3 :: (.r1 3) :: bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
        :: bR)) := by
  have h := base_sARA_nil ((.r1 2) :: (.r1 2) :: .r3 :: (.r1 3) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0)]) ((.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 6 + 6 = 12)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: (.r1 3)
    :: bR)) (by omega : 12 + 3 = 15)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 0) :: (.r1 2) :: .r3 :: (.r1 3)
    :: bR)) (by omega : 15 + 7 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0)]) ((.r1 2) :: .r3 :: (.r1 3) :: bR))
    (by omega : 22 + 6 = 28)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(0, 0), (1, 0)]) (.r3 :: (.r1 3) :: bR))
    (by omega : 28 + 6 = 34)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ([(1, 0)]) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
    (by omega : 34 + 3 = 37)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(2, 0)]) ((.r1 0) :: .r3 :: (.r1 3) :: bR))
    (by omega : 37 + 7 = 44)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ([(1, 0), (2, 0)]) (.r3 :: (.r1 3) :: bR))
    (by omega : 44 + 6 = 50)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ([(0, 0), (1, 0), (2, 0)]) ((.r1 3) :: bR))
    (by omega : 50 + 8 = 58)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(2, 0), (0, 0), (1, 0), (2, 0)]) (bR))
    (by omega : 58 + 6 = 64)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ([(0, 0), (1, 0), (2, 0)])
    (.r2 :: (.r1 1) :: bR)) (by omega : 64 + 1 = 65)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([(0, 0), (1, 0), (2, 0)])
    (.r2 :: (.r1 1) :: bR)) (by omega : 65 + 6 = 71)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(0, 1), (0, 0), (1, 0), (2, 0)])
    ((.r1 1) :: bR)) (by omega : 71 + 7 = 78)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0), (0, 1), (0, 0), (1, 0), (2, 0)]) (bR))
    (by omega : 78 + 6 = 84)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(0, 1), (0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 84 + 1 = 85)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 1), (0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 85 + 4 = 89)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ([(0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 89 + 1 = 90)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ([(0, 0), (1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 90 + 1 = 91)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ([(1, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 91 + 1 = 92)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ([(1, 0), (2, 0)]) ((.r1 4) :: .r3 :: bR))
    (by omega : 92 + 3 = 95)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ([(2, 0), (2, 0)]) (.r3 :: bR))
    (by omega : 95 + 6 = 101)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ([(2, 0)]) (.r2 :: (.r1 2) :: .r3 :: bR))
    (by omega : 101 + 1 = 102)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([(2, 0)]) (.r2 :: (.r1 2) :: .r3 :: bR))
    (by omega : 102 + 6 = 108)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(0, 1), (2, 0)]) ((.r1 2) :: .r3 :: bR))
    (by omega : 108 + 7 = 115)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(1, 0), (0, 1), (2, 0)]) (.r3 :: bR))
    (by omega : 115 + 6 = 121)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(0, 1), (2, 0)])
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 121 + 1 = 122)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 1), (2, 0)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 122 + 4 = 126)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ([(2, 0)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 126 + 1 = 127)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ([(2, 0)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 127 + 1 = 128)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 2 0 ([]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 128 + 1 = 129)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ([]) ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 129 + 1 = 130)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ([]) ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 130 + 6 = 136)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ([(0, 1)]) (.r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 136 + 6 = 142)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ([]) (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 142 + 3 = 145)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([(0, 0)]) ((.r1 2) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 145 + 7 = 152)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(1, 0), (0, 0)])
    (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 152 + 6 = 158)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([(0, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 158 + 1 = 159)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 159 + 4 = 163)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 [] (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 163 + 1 = 164)
  have h := reachesIn_trans_eq h (base_sDL_nil 3 (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
    (by omega : 164 + 1 = 165)
  have h := reachesIn_trans_eq h (base_sEL1_nil ((.r1 3) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 165 + 1 = 166)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 3) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 166 + 6 = 172)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(0, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 172 + 6 = 178)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 178 + 3 = 181)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r3 :: bR)) (by omega : 181 + 7 = 188)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0)]) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 188 + 6 = 194)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([]) (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r3 :: bR)) (by omega : 194 + 1 = 195)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 195 + 4 = 199)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
    :: bR)) (by omega : 199 + 1 = 200)
  exact h

theorem sEL1_00_r1_4 (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 10
      (baseEncode (.sEL1, (0, 0) :: bL, (.r1 4) :: bR))
      (baseEncode (.sARA, bL, .r2 :: (.r1 2) :: bR)) := by
  have h := base_sEL1_0_0 bL ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((push0L bL)) (bR)) (by omega : 3 + 6 = 9)
  have h := reachesIn_trans_eq h (sEL1_push0L_step bL (.r2 :: (.r1 2) :: bR))
    (by omega : 9 + 1 = 10)
  exact h

theorem sARA_one_Q (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 15
      (baseEncode (.sARA, (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sARA, bL, .r2 :: (.r1 0) :: bR)) := by
  have h := base_sARA_0_0 ((1, 0) :: bL) (bR)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 0 0 (bL) (bR)) (by omega : 4 + 1 = 5)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 bL ((.r1 2) :: bR)) (by omega : 5 + 3 = 8)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((push0L bL)) (bR)) (by omega : 8 + 6 = 14)
  have h := reachesIn_trans_eq h (sEL1_push0L_step bL (.r2 :: (.r1 0) :: bR))
    (by omega : 14 + 1 = 15)
  exact h

theorem sARA_20_exit (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 17
      (baseEncode (.sEL1, (1, 0) :: (0, 0) :: (0, 0) :: bL, bR))
      (baseEncode (.sARA, bL, .r2 :: (.r1 1) :: bR)) := by
  have h := base_sEL1_succ 0 0 ((0, 0) :: (0, 0) :: bL) (bR)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: (0, 0) :: bL) (bR))
    (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((0, 0) :: bL) (bR)) (by omega : 5 + 1 = 6)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 0 0 (bL) (bR)) (by omega : 6 + 1 = 7)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 bL ((.r1 3) :: bR)) (by omega : 7 + 3 = 10)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((push0L bL)) (bR)) (by omega : 10 + 6 = 16)
  have h := reachesIn_trans_eq h (sEL1_push0L_step bL (.r2 :: (.r1 1) :: bR))
    (by omega : 16 + 1 = 17)
  exact h

theorem sARA_nil_exit (bR : BaseR) :
    ReachesIn tm 42
      (baseEncode (.sEL1, [(1, 0), (0, 0)], bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r3 :: bR)) := by
  have h := base_sEL1_succ 0 0 ([(0, 0)]) (bR)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([(0, 0)]) (bR)) (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 [] (bR)) (by omega : 5 + 1 = 6)
  have h := reachesIn_trans_eq h (base_sDL_nil 3 (bR)) (by omega : 6 + 1 = 7)
  have h := reachesIn_trans_eq h (base_sEL1_nil ((.r1 3) :: bR)) (by omega : 7 + 1 = 8)
  have h := reachesIn_trans_eq h (base_sARA_nil ((.r1 3) :: bR)) (by omega : 8 + 6 = 14)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ([(0, 0)]) (bR)) (by omega : 14 + 6 = 20)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 1) :: bR)) (by omega : 20 + 3 = 23)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 1) :: bR)) (by omega : 23 + 7 = 30)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ([(1, 0)]) (bR)) (by omega : 30 + 6 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([]) (.r3 :: bR)) (by omega : 36 + 1 = 37)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) (.r3 :: bR)) (by omega : 37 + 4 = 41)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 (.r3 :: bR)) (by omega : 41 + 1 = 42)
  exact h

theorem sARB_r3_r12_r13_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 107
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, .r3 :: (.r1 2) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) := by
  have h := base_sARB_r3_clean ((0, 0) :: (1, 0) :: bL) ((.r1 2) :: (.r1 3) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 3) :: bR)) (by omega : 8 + 6 = 14)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 3) :: bR)) (by omega : 14 + 1 = 15)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 3) :: bR)) (by omega : 15 + 6 = 21)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 0) :: (.r1 3) :: bR)) (by omega : 21 + 7 = 28)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 3) :: bR)) (by omega : 28 + 6 = 34)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (bR)) (by omega : 34 + 6 = 40)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 1) :: bR)) (by omega : 40 + 3 = 43)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 1) :: bR)) (by omega : 43 + 7 = 50)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: bL) (bR)) (by omega : 50 + 6 = 56)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: bR)) (by omega : 56 + 1 = 57)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: bR)) (by omega : 57 + 4 = 61)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 1 0 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: bR)) (by omega : 61 + 1 = 62)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r3 :: bR)) (by omega : 62 + 1 = 63)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r3 :: bR)) (by omega : 63 + 4 = 67)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r3 :: bR)) (by omega : 67 + 1 = 68)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: bL) ((.r1 2) :: .r3 :: bR))
    (by omega : 68 + 1 = 69)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: bL) ((.r1 2) :: .r3 :: bR))
    (by omega : 69 + 1 = 70)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) ((.r1 4) :: (.r1 2) :: .r3 :: bR))
    (by omega : 70 + 3 = 73)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: bL) ((.r1 2) :: .r3 :: bR))
    (by omega : 73 + 6 = 79)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) (.r2 :: (.r1 2) :: (.r1 2) :: .r3 :: bR))
    (by omega : 79 + 1 = 80)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) (.r2 :: (.r1 2) :: (.r1 2) :: .r3 :: bR))
    (by omega : 80 + 6 = 86)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: bL)
    ((.r1 2) :: (.r1 2) :: .r3 :: bR)) (by omega : 86 + 7 = 93)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: bL) ((.r1 2) :: .r3 :: bR))
    (by omega : 93 + 6 = 99)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 99 + 1 = 100)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) (.r2 :: (.r1 0) :: (.r1 2) :: .r3
    :: bR)) (by omega : 100 + 4 = 104)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 (bL) (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR))
    (by omega : 104 + 1 = 105)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR))
    (by omega : 105 + 1 = 106)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR))
    (by omega : 106 + 1 = 107)
  exact h

theorem sARB_r12_r3_r12_r13_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 202
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL,
        (.r1 2) :: .r3 :: (.r1 2) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3
        :: bR)) := by
  have h := base_sARB_r1_s2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: (.r1 2) :: (.r1 3) :: bR)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 2) :: (.r1 3) :: bR)) (by omega : 6 + 3 = 9)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 0) :: .r3 :: (.r1 2) :: (.r1 3) :: bR)) (by omega : 9 + 7 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r3 :: (.r1 2) :: (.r1 3) :: bR)) (by omega : 16 + 6 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) ((.r1 2) :: (.r1 3) :: bR)) (by omega : 22 + 8 = 30)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) ((.r1 3) :: bR)) (by omega : 30 + 6 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) (.r2 :: (.r1 0) :: (.r1 3) :: bR)) (by omega : 36 + 1 = 37)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) (.r2 :: (.r1 0) :: (.r1 3) :: bR)) (by omega : 37 + 6 = 43)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) ((.r1 0) :: (.r1 3) :: bR)) (by omega : 43 + 7 = 50)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: (0, 0) :: (1, 0) :: bL) ((.r1 3) :: bR)) (by omega : 50 + 6 = 56)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: (2, 0) :: (0, 0) :: (1, 0) :: bL) (bR)) (by omega : 56 + 6 = 62)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: (0, 0) :: (1, 0) :: bL) (.r2 :: (.r1 1) :: bR)) (by omega : 62 + 3 = 65)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: (0, 0) :: (1, 0) :: bL) ((.r1 1) :: bR)) (by omega : 65 + 7 = 72)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (2, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: (2, 0) :: (0, 0) :: (1, 0) :: bL) (bR)) (by omega : 72 + 6 = 78)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: (0, 0) :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 78 + 1 = 79)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: (0, 0) :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 79 + 4 = 83)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 1 0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0,
    0) :: (1, 0) :: bL) (.r3 :: bR)) (by omega : 83 + 1 = 84)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) ((.r1 2) :: .r3 :: bR)) (by omega : 84 + 1 = 85)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: (0, 0)
    :: (1, 0) :: bL) ((.r1 2) :: .r3 :: bR)) (by omega : 85 + 4 = 89)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1,
    0) :: bL) ((.r1 2) :: .r3 :: bR)) (by omega : 89 + 1 = 90)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) ((.r1 2) :: .r3 :: bR)) (by omega : 90 + 1 = 91)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r3 :: bR)) (by omega : 91 + 1 = 92)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: (.r1 2) :: .r3 :: bR)) (by omega : 92 + 3 = 95)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r3 :: bR)) (by omega : 95 + 6 = 101)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: (.r1 2) :: .r3 :: bR)) (by omega : 101 + 1 = 102)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: (.r1 2) :: .r3 :: bR)) (by omega : 102 + 6 = 108)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: (.r1 2) :: .r3 :: bR)) (by omega : 108 + 7 = 115)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (2, 0) :: (0, 0) :: (1, 0)
    :: bL) ((.r1 2) :: .r3 :: bR)) (by omega : 115 + 6 = 121)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 121 + 1 = 122)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 122 + 4 = 126)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 126 + 1 = 127)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((2, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 127 + 1 = 128)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 2 0 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 128 + 1 = 129)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 129 + 1 = 130)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 130 + 6 = 136)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 1) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 136 + 6 = 142)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 142 + 3 = 145)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (0, 0) :: (1, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 145 + 7 = 152)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 152 + 6 = 158)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 158 + 1 = 159)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: (0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 159 + 4 = 163)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((0, 0) :: (1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 163 + 1 = 164)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 0 0 ((1, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 164 + 1 = 165)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) ((.r1 3) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 165 + 3 = 168)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 168 + 6 = 174)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 174 + 1 = 175)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) (.r2 :: (.r1 1) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 175 + 6 = 181)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: bL)
    ((.r1 1) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR))
      (by omega : 181 + 7 = 188)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 188 + 6 = 194)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: bL)
    (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 194 + 1 = 195)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) (.r3 :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: (.r1 2) :: .r3 :: bR)) (by omega : 195 + 4 = 199)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 (bL) (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: (.r1 2) :: .r3 :: bR)) (by omega : 199 + 1 = 200)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: (.r1 2) :: .r3 :: bR)) (by omega : 200 + 1 = 201)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL (.r3 :: .r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: (.r1 2) :: .r3 :: bR)) (by omega : 201 + 1 = 202)
  exact h

theorem m2_m3_halt_turn_core (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 713
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 2) :: .r3 :: (.r1 2) :: .r3 :: (.r1 3)
        :: (.r1 3) :: (.r1 3) :: bR))
      (baseEncode (.sEL1, (0, 0) :: bL, (.r1 4) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2
        :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) := by
  have h := base_sARB_r1_s2 0 ((0, 0) :: (1, 0) :: bL) (.r3 :: (.r1 2) :: .r3 :: (.r1 3) :: (.r1 3)
    :: (.r1 3) :: bR)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 2)
    :: .r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 6 + 3 = 9)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: bL)
    ((.r1 0) :: .r3 :: (.r1 2) :: .r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 9 + 7 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (2, 0) :: bL)
    (.r3 :: (.r1 2) :: .r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 16 + 6 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    ((.r1 2) :: .r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 22 + 8 = 30)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 30 + 6 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 36 + 1 = 37)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 37 + 6 = 43)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    ((.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 43 + 7 = 50)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 50 + 6 = 56)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: (2, 0) :: bL) ((.r1 3) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 56 + 8 = 64)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: (2, 0) :: bL) ((.r1 3) :: (.r1 3) :: bR)) (by omega : 64 + 6 = 70)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: (2, 0) :: bL) (.r2 :: (.r1 1) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 70 + 1 = 71)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: (2, 0) :: bL) (.r2 :: (.r1 1) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 71 + 6 = 77)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: (2, 0) :: bL) ((.r1 1) :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 77 + 7 = 84)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 1)
    :: (0, 0) :: (1, 0) :: (2, 0) :: bL) ((.r1 3) :: (.r1 3) :: bR)) (by omega : 84 + 6 = 90)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 90 + 1 = 91)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 1) :: (0, 0)
    :: (1, 0) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 91 + 4 = 95)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1,
    0) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 95 + 1 = 96)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (1, 0)
    :: (2, 0) :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 96 + 1 = 97)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2,
    0) :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 97 + 1 = 98)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: bL) ((.r1 4) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 98 + 3 = 101)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 101 + 6 = 107)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 2) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 107 + 1 = 108)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 2) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 108 + 6 = 114)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: bL) ((.r1 2) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 114 + 7 = 121)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 1) :: (0, 0) :: (1, 0)
    :: (2, 0) :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 121 + 6 = 127)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 127 + 1 = 128)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 1) :: (0, 0) :: (1, 0) :: (2, 0)
    :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 128 + 4 = 132)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 132 + 1 = 133)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 1) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 133 + 1 = 134)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 1 ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 134 + 1 = 135)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 135 + 3 = 138)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 138 + 6 = 144)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 144 + 3 = 147)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((1, 0) :: (1, 0) :: (2, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 147 + 7 = 154)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (1, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 154 + 6 = 160)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((1, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 160 + 1 = 161)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((1, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 161 + 4 = 165)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 0 0 ((1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 165 + 1 = 166)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (2, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 166 + 3 = 169)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((2, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 169 + 6 = 175)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 175 + 1 = 176)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 176 + 6 = 182)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (2, 0) :: bL)
    ((.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 182 + 7 = 189)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR))
      (by omega : 189 + 6 = 195)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL)
    ((.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 195 + 7 = 202)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0)
    :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 202 + 6 = 208)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 1)
    :: (2, 0) :: bL) ((.r1 0) :: .r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 208 + 7 = 215)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: (.r1 3) :: bR)) (by omega : 215 + 6 = 221)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 1) :: (2, 0) :: bL) ((.r1 3) :: (.r1 3) :: bR)) (by omega : 221 + 8 = 229)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL) ((.r1 3) :: bR)) (by omega : 229 + 6 = 235)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 1) :: (2, 0) :: bL) (.r2 :: (.r1 1) :: (.r1 3) :: bR))
      (by omega : 235 + 1 = 236)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 1) :: (2, 0) :: bL) (.r2 :: (.r1 1) :: (.r1 3) :: bR))
      (by omega : 236 + 6 = 242)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL) ((.r1 1) :: (.r1 3) :: bR))
      (by omega : 242 + 7 = 249)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL) ((.r1 3) :: bR))
      (by omega : 249 + 6 = 255)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: bR))
      (by omega : 255 + 1 = 256)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: bR))
      (by omega : 256 + 4 = 260)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0,
    0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: bR)) (by omega : 260 + 1 = 261)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: bR)) (by omega : 261 + 1 = 262)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1,
    0) :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: bR)) (by omega : 262 + 1 = 263)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 1) :: (2, 0) :: bL) ((.r1 4) :: .r3 :: (.r1 3) :: bR)) (by omega : 263 + 3 = 266)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: bR)) (by omega : 266 + 6 = 272)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 1)
    :: (2, 0) :: bL) (.r2 :: (.r1 2) :: .r3 :: (.r1 3) :: bR)) (by omega : 272 + 1 = 273)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 1)
    :: (2, 0) :: bL) (.r2 :: (.r1 2) :: .r3 :: (.r1 3) :: bR)) (by omega : 273 + 6 = 279)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 1) :: (2, 0) :: bL) ((.r1 2) :: .r3 :: (.r1 3) :: bR)) (by omega : 279 + 7 = 286)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 1) :: (2, 0) :: bL) (.r3 :: (.r1 3) :: bR)) (by omega : 286 + 6 = 292)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 1) :: (2, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 292 + 1 = 293)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 1) :: (2, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 293 + 4 = 297)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0,
    1) :: (2, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 297 + 1 = 298)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 1)
    :: (2, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 298 + 1 = 299)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: (2,
    0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 299 + 1 = 300)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0)
    :: bL) ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 300 + 3 = 303)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0)
    :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 303 + 6 = 309)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 309 + 1 = 310)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 310 + 6 = 316)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0)
    :: bL) ((.r1 2) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 316 + 7 = 323)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 1)
    :: (2, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 323 + 6 = 329)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0)
    :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 329 + 1 = 330)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 1) :: (2, 0)
    :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 330 + 4 = 334)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 334 + 1 = 335)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 335 + 1 = 336)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 336 + 1 = 337)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 1) :: (2, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 337 + 3 = 340)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 340 + 6 = 346)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 346 + 1 = 347)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 347 + 6 = 353)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 1) :: (2, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 353 + 7 = 360)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 360 + 6 = 366)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 366 + 1 = 367)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 367 + 4 = 371)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 371 + 1 = 372)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 1) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 372 + 1 = 373)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 1 ((2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 373 + 1 = 374)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 ((2, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 374 + 3 = 377)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((0, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 377 + 6 = 383)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((2, 0) :: bL) (.r2 :: (.r1 2) :: .r2 :: (.r1 0)
    :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 383 + 3 = 386)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((3, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 386 + 7 = 393)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (3, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 393 + 6 = 399)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((3, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 399 + 1 = 400)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((3, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 400 + 4 = 404)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 2 0 (bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR)) (by omega : 404 + 1 = 405)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) ((.r1 2) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3)
      :: bR)) (by omega : 405 + 1 = 406)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) ((.r1 2) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3)
      :: bR)) (by omega : 406 + 6 = 412)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((0, 1) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 412 + 6 = 418)
  have h := reachesIn_trans_eq h (base_sEL1_0_succ 0 (bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3)
      :: bR)) (by omega : 418 + 3 = 421)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: bL)
    ((.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
      :: (.r1 3) :: bR)) (by omega : 421 + 7 = 428)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 428 + 6 = 434)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (1, 0) :: (0, 0) :: bL)
    ((.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 434 + 7 = 441)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 441 + 6 = 447)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: bL) ((.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 447 + 7 = 454)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 454 + 6 = 460)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: bL) ((.r1 0) :: .r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 460 + 7 = 467)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 467 + 6 = 473)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) ((.r1 0) :: .r3 :: (.r1 3) :: bR))
      (by omega : 473 + 7 = 480)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r3 :: (.r1 3) :: bR))
      (by omega : 480 + 6 = 486)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) ((.r1 3) :: bR))
      (by omega : 486 + 8 = 494)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
      :: bL) (bR)) (by omega : 494 + 6 = 500)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 1) :: bR))
      (by omega : 500 + 1 = 501)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 1) :: bR))
      (by omega : 501 + 6 = 507)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
      :: bL) ((.r1 1) :: bR)) (by omega : 507 + 7 = 514)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
      :: bL) (bR)) (by omega : 514 + 6 = 520)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
      :: bL) (.r3 :: bR)) (by omega : 520 + 1 = 521)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
      :: bL) (.r3 :: bR)) (by omega : 521 + 4 = 525)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0,
    0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
      :: bL) (.r3 :: bR)) (by omega : 525 + 1 = 526)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r3 :: bR))
      (by omega : 526 + 1 = 527)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1,
    0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r3 :: bR))
      (by omega : 527 + 1 = 528)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) ((.r1 4) :: .r3 :: bR))
      (by omega : 528 + 3 = 531)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r3 :: bR)) (by omega : 531 + 6 = 537)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 2) :: .r3 :: bR))
      (by omega : 537 + 1 = 538)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 2) :: .r3 :: bR))
      (by omega : 538 + 6 = 544)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) ((.r1 2) :: .r3 :: bR))
      (by omega : 544 + 7 = 551)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r3 :: bR))
      (by omega : 551 + 6 = 557)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 557 + 1 = 558)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 558 + 4 = 562)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0,
    0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 562 + 1 = 563)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 563 + 1 = 564)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1,
    0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 564 + 1 = 565)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: bL) ((.r1 4) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 565 + 3 = 568)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 568 + 6 = 574)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 574 + 1 = 575)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 575 + 6 = 581)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: bL) ((.r1 2) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 581 + 7 = 588)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 588 + 6 = 594)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 594 + 1 = 595)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 595 + 4 = 599)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0,
    0) :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 599 + 1 = 600)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 600 + 1 = 601)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1,
    0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 601 + 1 = 602)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: bL) ((.r1 4) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 602 + 3 = 605)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 605 + 6 = 611)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: bL) (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 611 + 1 = 612)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: bL) (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 612 + 6 = 618)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: bL) ((.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 618 + 7 = 625)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 0)
    :: (1, 0) :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 625 + 6 = 631)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 631 + 1 = 632)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: (1, 0)
    :: (0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 632 + 4 = 636)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0,
    0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 636 + 1 = 637)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: (0, 0)
    :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 637 + 1 = 638)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 638 + 1 = 639)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 639 + 3 = 642)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 642 + 6 = 648)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 648 + 1 = 649)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 649 + 6 = 655)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 655 + 7 = 662)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 0) :: (1, 0) :: (0, 0)
    :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 662 + 6 = 668)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 668 + 1 = 669)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 669 + 4 = 673)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 673 + 1 = 674)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: (1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 674 + 1 = 675)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 ((1, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 675 + 1 = 676)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: (0, 0) :: bL)
    ((.r1 4) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 676 + 3 = 679)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ((2, 0) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 679 + 6 = 685)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 ((0, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
      :: bR)) (by omega : 685 + 1 = 686)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 ((0, 0) :: bL)
    (.r2 :: (.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
      :: bR)) (by omega : 686 + 6 = 692)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: (0, 0) :: bL)
    ((.r1 2) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 692 + 7 = 699)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: (0, 1) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR))
      (by omega : 699 + 6 = 705)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
      :: bR)) (by omega : 705 + 1 = 706)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: (0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
      :: bR)) (by omega : 706 + 4 = 710)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 ((0, 0) :: bL)
    (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3
      :: bR)) (by omega : 710 + 1 = 711)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 ((0, 0) :: bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0)
    :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 711 + 1 = 712)
  have h := reachesIn_trans_eq h (base_sDL_succ 4 0 0 (bL) (.r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r2
    :: (.r1 0) :: .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: .r3 :: bR)) (by omega : 712 + 1 = 713)
  exact h

theorem sARB_r2_nil_entry (bL : BaseL) :
    ReachesIn tm 20
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, [.r2]))
      (baseEncode (.sEL1, (1, 0) :: bL, [(.r1 3), .r2])) := by
  have h := base_sARB_r2_clean ((0, 0) :: (1, 0) :: bL) ([])
  have h := reachesIn_trans_eq h (base_sARB_nil ((1, 0) :: (0, 0) :: (1, 0) :: bL))
    (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 0) :: (1, 0) :: bL) ([.r2]))
    (by omega : 13 + 1 = 14)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: (1, 0) :: bL) ([.r2]))
    (by omega : 14 + 4 = 18)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((1, 0) :: bL) ([.r2])) (by omega : 18 + 1 = 19)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 1 0 (bL) ([.r2])) (by omega : 19 + 1 = 20)
  exact h

theorem sARB_01_r3_r2_bounce (bL : BaseL) :
    ReachesIn tm 55
      (baseEncode (.sARB, (0, 1) :: bL, [.r2, (.r1 0), .r3, .r2]))
      (baseEncode (.sEL1, bL, [(.r1 4), (.r1 3), (.r1 2), .r2])) := by
  have h := base_sARB_r2_clean ((0, 1) :: bL) ([(.r1 0), .r3, .r2])
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (0, 1) :: bL) ([.r3, .r2]))
    (by omega : 7 + 6 = 13)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (0, 1) :: bL) ([.r2]))
    (by omega : 13 + 8 = 21)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: bL)
    ([])) (by omega : 21 + 7 = 28)
  have h := reachesIn_trans_eq h (base_sARB_nil ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (0, 1)
    :: bL)) (by omega : 28 + 6 = 34)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: bL)
    ([.r2])) (by omega : 34 + 1 = 35)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((2, 0) :: (0, 0) :: (1, 0) :: (0, 1) :: bL)
    ([.r2])) (by omega : 35 + 4 = 39)
  have h := reachesIn_trans_eq h (base_sDL_succ 2 1 0 ((0, 0) :: (1, 0) :: (0, 1) :: bL) ([.r2]))
    (by omega : 39 + 1 = 40)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 0) :: (1, 0) :: (0, 1) :: bL)
    ([(.r1 2), .r2])) (by omega : 40 + 1 = 41)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: (1, 0) :: (0, 1) :: bL) ([(.r1 2), .r2]))
    (by omega : 41 + 4 = 45)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((1, 0) :: (0, 1) :: bL) ([(.r1 2), .r2]))
    (by omega : 45 + 1 = 46)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 1 0 ((0, 1) :: bL) ([(.r1 2), .r2]))
    (by omega : 46 + 1 = 47)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: bL) ([(.r1 3), (.r1 2), .r2]))
    (by omega : 47 + 1 = 48)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) ([(.r1 3), (.r1 2), .r2]))
    (by omega : 48 + 4 = 52)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 (bL) ([(.r1 3), (.r1 2), .r2]))
    (by omega : 52 + 1 = 53)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL ([(.r1 3), (.r1 2), .r2]))
    (by omega : 53 + 1 = 54)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL ([(.r1 3), (.r1 2), .r2]))
    (by omega : 54 + 1 = 55)
  exact h

theorem sARB_r12_r3_P_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 43
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 2) :: .r3 :: .r2 :: (.r1 0) :: bR))
      (baseEncode (.sARB, (0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: bL, bR)) := by
  have h := base_sARB_r1_s2 0 ((0, 0) :: (1, 0) :: bL) (.r3 :: .r2 :: (.r1 0) :: bR)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) (.r2 :: (.r1 0) :: .r3 :: .r2
    :: (.r1 0) :: bR)) (by omega : 6 + 3 = 9)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: bL)
    ((.r1 0) :: .r3 :: .r2 :: (.r1 0) :: bR)) (by omega : 9 + 7 = 16)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (2, 0) :: bL)
    (.r3 :: .r2 :: (.r1 0) :: bR)) (by omega : 16 + 6 = 22)
  have h := reachesIn_trans_eq h (base_sARB_r3_clean ((0, 0) :: (1, 0) :: (2, 0) :: bL)
    (.r2 :: (.r1 0) :: bR)) (by omega : 22 + 8 = 30)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((2, 0) :: (0, 0) :: (1, 0) :: (2, 0) :: bL)
    ((.r1 0) :: bR)) (by omega : 30 + 7 = 37)
  have h := reachesIn_trans_eq h (base_sARB_r1_0 ((1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (2, 0)
    :: bL) (bR)) (by omega : 37 + 6 = 43)
  exact h

theorem sARB_r2_r12_flush_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13
      (baseEncode (.sARB, bL, .r2 :: (.r1 2) :: bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r2 :: (.r1 0) :: bR)) := by
  have h := base_sARB_r2_clean (bL) ((.r1 2) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ((1, 0) :: bL) (bR)) (by omega : 7 + 6 = 13)
  exact h

theorem sARB_r2_r11_flush_entry (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13
      (baseEncode (.sARB, bL, .r2 :: (.r1 1) :: bR))
      (baseEncode (.sEL1, (1, 0) :: bL, .r3 :: bR)) := by
  have h := base_sARB_r2_clean (bL) ((.r1 1) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: bL) (bR)) (by omega : 7 + 6 = 13)
  exact h

theorem sEL1_10_nil_r12_exit (bR : BaseR) :
    ReachesIn tm 6
      (baseEncode (.sEL1, [(1, 0)], bR))
      (baseEncode (.sEL1, [], (.r1 2) :: bR)) := by
  have h := base_sEL1_succ 0 0 ([]) (bR)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) (bR)) (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 (bR)) (by omega : 5 + 1 = 6)
  exact h

theorem sEL1_01_nil_r1_4 (bR : BaseR) :
    ReachesIn tm 31
      (baseEncode (.sEL1, [(0, 1)], (.r1 4) :: bR))
      (baseEncode (.sEL1, [], (.r1 2) :: .r2 :: (.r1 0) :: bR)) := by
  have h := base_sEL1_0_succ 0 ([]) ((.r1 4) :: bR)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 2 ([(0, 0)]) (bR)) (by omega : 3 + 6 = 9)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 [] (.r2 :: (.r1 2) :: bR)) (by omega : 9 + 3 = 12)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ([]) ((.r1 2) :: bR)) (by omega : 12 + 7 = 19)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 0 ([(1, 0)]) (bR)) (by omega : 19 + 6 = 25)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ([]) (.r2 :: (.r1 0) :: bR))
    (by omega : 25 + 1 = 26)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ([]) (.r2 :: (.r1 0) :: bR))
    (by omega : 26 + 4 = 30)
  have h := reachesIn_trans_eq h (base_sDL_nil 2 (.r2 :: (.r1 0) :: bR)) (by omega : 30 + 1 = 31)
  exact h

theorem sEL1_10_00_Q_turn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 44
      (baseEncode (.sEL1, (1, 0) :: (0, 0) :: (0, 0) :: (1, 0) :: bL, bR))
      (baseEncode (.sEL1, bL, (.r1 4) :: .r3 :: bR)) := by
  have h := base_sEL1_succ 0 0 ((0, 0) :: (0, 0) :: (1, 0) :: bL) (bR)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 0) :: (0, 0) :: (1, 0) :: bL) (bR))
    (by omega : 1 + 4 = 5)
  have h := reachesIn_trans_eq h (base_sDL_0_0 2 ((0, 0) :: (1, 0) :: bL) (bR))
    (by omega : 5 + 1 = 6)
  have h := reachesIn_trans_eq h (base_sDL_succ 3 0 0 ((1, 0) :: bL) (bR)) (by omega : 6 + 1 = 7)
  have h := reachesIn_trans_eq h (base_sEL1_0_0 ((1, 0) :: bL) ((.r1 3) :: bR))
    (by omega : 7 + 3 = 10)
  have h := reachesIn_trans_eq h (base_sARB_r1_s2 1 ((2, 0) :: bL) (bR)) (by omega : 10 + 6 = 16)
  have h := reachesIn_trans_eq h (base_sEL1_succ 1 0 (bL) (.r2 :: (.r1 1) :: bR))
    (by omega : 16 + 1 = 17)
  have h := reachesIn_trans_eq h (base_sARA_succ 0 0 (bL) (.r2 :: (.r1 1) :: bR))
    (by omega : 17 + 6 = 23)
  have h := reachesIn_trans_eq h (base_sARB_r2_clean ((0, 1) :: bL) ((.r1 1) :: bR))
    (by omega : 23 + 7 = 30)
  have h := reachesIn_trans_eq h (base_sARB_r1_1 ((1, 0) :: (0, 1) :: bL) (bR))
    (by omega : 30 + 6 = 36)
  have h := reachesIn_trans_eq h (base_sEL1_succ 0 0 ((0, 1) :: bL) (.r3 :: bR))
    (by omega : 36 + 1 = 37)
  have h := reachesIn_trans_eq h (base_sARA_0_0 ((0, 1) :: bL) (.r3 :: bR)) (by omega : 37 + 4 = 41)
  have h := reachesIn_trans_eq h (base_sDL_0_succ 2 0 (bL) (.r3 :: bR)) (by omega : 41 + 1 = 42)
  have h := reachesIn_trans_eq h (base_sDL_0_0 3 bL (.r3 :: bR)) (by omega : 42 + 1 = 43)
  have h := reachesIn_trans_eq h (sDL_push0L_step 4 bL (.r3 :: bR)) (by omega : 43 + 1 = 44)
  exact h

/-! #### Compositional `BR` Lemmas -/

theorem sARB_sweep_encBlocks : ∀ (ms : List ℕ) (L : BaseL) (R : BaseR),
    BR 0 (.sARB, L, encBlocks ms R) (.sARB, revL ms L, R)
  | [], _, _ => BR.refl _
  | m :: ms, L, R => by
      have h1 := BR.of_reachesIn (sARB_sweep_P m L (.r3 :: encBlocks ms R))
      have h2 := BR.of_reachesIn (base_sARB_r3_clean (repQ m L) (encBlocks ms R))
      have h3 := sARB_sweep_encBlocks ms ((2, 0) :: repQ m L) R
      exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sARB_01_bounce_r13 (c : ℕ) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, (0, 1) :: L, repP (c + 1) (.r1 3 :: R))
      (.sEL1, L, .r1 4 :: repCons (.r1 3) c (.r1 2 :: .r3 :: R)) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (c + 1) ((0, 1) :: L) (.r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_01_r13_entry (repQ c ((0, 1) :: L)) R)
  have h3 := BR.of_reachesIn (sEL1_10_sweep_Q c ((0, 1) :: L) (.r1 2 :: .r3 :: R))
  have h4 := BR.of_reachesIn (sARB_01_r13_exit L (repCons (.r1 3) c (.r1 2 :: .r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem unwind_01 (m d c : ℕ) (L : BaseL) (R : BaseR) :
    BR 80 (.sARB, (0, 1) :: repQ m ((0, 1) :: repQ (d + 1) L), repP (c + 1) (.r1 3 :: R))
      (.sARB, (0, 1) :: repQ d L, repP (m + 2) (repCons (.r1 3) c (.r1 2 :: .r3 :: R))) := by
  have h1 := sARB_01_bounce_r13 c (repQ m ((0, 1) :: repQ (d + 1) L)) R
  have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m ((0, 1) :: repQ (d + 1) L)
    (repCons (.r1 3) c (.r1 2 :: .r3 :: R)))
  have h3 := BR.of_reachesIn (era_subhub_reflect_47 (repQ d L)
    (repP m (repCons (.r1 3) c (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sEL1_r1_4_sweep_revL_step :
    ∀ (ms : List ℕ), AllPos ms → ∀ (a c : ℕ) (L : BaseL) (R : BaseR),
      BR 30 (.sEL1, repQ c (revL ms ((2, 0) :: repQ (a + 1) L)), .r1 4 :: R)
        (.sEL1, repQ a L, .r1 4 :: .r3 :: encBlocks ms (repP (c + 1) R))
  | [], _, a, c, L, R => by
      have h1 := BR.of_reachesIn (sEL1_r1_4_sweep_Q c ((2, 0) :: repQ (a + 1) L) R)
      have h2 := BR.of_reachesIn (sEL1_r1_4_20_Q (repQ a L) (repP c R))
      exact (h1.trans h2).mono (by omega)
  | m :: ms, ⟨hm, hms⟩, a, c, L, R => by
      rcases m with _ | m'
      · omega
      · have ih := sEL1_r1_4_sweep_revL_step ms hms m' c ((2, 0) :: repQ (a + 1) L) R
        have h1 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m' ((2, 0) :: repQ (a + 1) L)
          (.r3 :: encBlocks ms (repP (c + 1) R)))
        have h2 := BR.of_reachesIn (sEL1_r1_4_20_Q (repQ a L)
          (repP m' (.r3 :: encBlocks ms (repP (c + 1) R))))
        exact (ih.trans (h1.trans h2)).mono (by omega)

theorem sEL1_r1_4_sweep_chain_H (ms : List ℕ) (hms : AllPos ms) (H c : ℕ) (R : BaseR) :
    BR 30 (.sEL1, repQ c (revL ms ((2, 0) :: repQ H [])), .r1 4 :: R)
      (.sEL1, [], .r1 2 :: repP H (.r3 :: encBlocks ms (repP (c + 1) R))) := by
  rcases H with _ | h
  · rcases ms with _ | ⟨m, ms'⟩
    · have h1 := BR.of_reachesIn (sEL1_r1_4_sweep_Q c [(2, 0)] R)
      have h2 := BR.of_reachesIn (sEL1_20_nil_r1_4 (repP c R))
      exact (h1.trans h2).mono (by omega)
    · rcases hms with ⟨hm, hms'⟩
      rcases m with _ | m'
      · omega
      · have h1 := sEL1_r1_4_sweep_revL_step ms' hms' m' c [(2, 0)] R
        have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m' [(2, 0)]
          (.r3 :: encBlocks ms' (repP (c + 1) R)))
        have h3 := BR.of_reachesIn (sEL1_20_nil_r1_4
          (repP m' (.r3 :: encBlocks ms' (repP (c + 1) R))))
        exact (h1.trans (h2.trans h3)).mono (by omega)
  · have h1 := sEL1_r1_4_sweep_revL_step ms hms h c [] R
    have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q h [] (.r3 :: encBlocks ms (repP (c + 1) R)))
    have h3 := BR.of_reachesIn (era_hub_exit_35 (repP h (.r3 :: encBlocks ms (repP (c + 1) R))))
    exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sEL1_r1_4_sweep_chain_nil (ms : List ℕ) (hms : AllPos ms) (c : ℕ) (R : BaseR) :
    BR 30 (.sEL1, repQ c (revL ms []), .r1 4 :: R)
      (.sEL1, [], .r1 2 :: encBlocks ms (repP (c + 1) R)) := by
  rcases ms with _ | ⟨m, ms'⟩
  · have h1 := BR.of_reachesIn (sEL1_r1_4_sweep_Q c [] R)
    have h2 := BR.of_reachesIn (era_hub_exit_35 (repP c R))
    exact (h1.trans h2).mono (by omega)
  · rcases hms with ⟨hm, hms'⟩
    rcases m with _ | m'
    · omega
    · have h1 := sEL1_r1_4_sweep_revL_step ms' hms' m' c [] R
      have h2 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m' [] (.r3 :: encBlocks ms' (repP (c + 1) R)))
      have h3 := BR.of_reachesIn (era_hub_exit_35 (repP m' (.r3 :: encBlocks ms' (repP (c + 1) R))))
      exact (h1.trans (h2.trans h3)).mono (by omega)

theorem sEL1_r1_4_sweep_chain_to_arb_H (ms : List ℕ) (hms : AllPos ms) (H c : ℕ) (R : BaseR) :
    BR 40 (.sEL1, repQ c (revL ms ((2, 0) :: repQ H [])), .r1 4 :: R)
      (.sARB, [], repP (H + 1) (.r3 :: encBlocks ms (repP (c + 1) R))) := by
  have h1 := sEL1_r1_4_sweep_chain_H ms hms H c R
  have h2 := BR.of_reachesIn (era_hub_entry_16 (repP H (.r3 :: encBlocks ms (repP (c + 1) R))))
  exact (h1.trans h2).mono (by omega)

theorem sARB_r3_r12_wrap (c : ℕ) (L : BaseL) (R : BaseR) :
    BR 20 (.sARB, L, repP c (.r3 :: .r1 2 :: R))
      (.sARB, (0, 1) :: repQ c L, repP 1 R) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P c L (.r3 :: .r1 2 :: R))
  have h2 := BR.of_reachesIn (sARB_r3_r12_wrap_core (repQ c L) R)
  exact (h1.trans h2).mono (by omega)

theorem climbTk_pass : ∀ (k a d : ℕ) (L : BaseL),
    BR 50 (.sARB, (0, 1) :: repQ (fibB k + 1 + d) L, repP (a + 1) (.r3 :: baseT k))
      (.sARB, (0, 1) :: repQ d L, repP (a + fibB (k + 1) + 2) (.r1 3 :: baseTm1 k))
  | 0, a, d, L => by
      simp only [fibB, baseT, baseTm1, Nat.zero_add]
      have hq : 1 + d = d + 1 := by omega
      rw [hq]
      have h1 := sARB_r3_r12_wrap (a + 1) ((0, 1) :: repQ (d + 1) L) [.r2]
      have h2 := BR.of_reachesIn (sARB_sweep_P 1 ((0, 1) :: repQ (a + 1) ((0, 1) :: repQ (d + 1) L))
        [.r2])
      have h3 := BR.of_reachesIn (sARB_r2_nil_entry ((0, 1) :: repQ (a + 1)
        ((0, 1) :: repQ (d + 1) L)))
      have h4 := BR.of_reachesIn (sARB_01_r13_exit (repQ (a + 1) ((0, 1) :: repQ (d + 1) L)) [.r1 3,
        .r2])
      have h5 := BR.of_reachesIn (sEL1_r1_4_sweep_Q (a + 1) ((0, 1) :: repQ (d + 1) L) [.r1 3, .r2])
      have h6 := BR.of_reachesIn (era_subhub_reflect_47 (repQ d L) (repP (a + 1) [.r1 3, .r2]))
      exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)
  | 1, a, d, L => by
      simp only [fibB, baseT, baseTm1]
      have hsub := (BR.of_reachesIn (subhub_multi_bounce 1 (a + 1) (by omega) [] trivial (d + 1) 0 L
        [.r1 2, .r3, .r2])).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons, Nat.mul_one] at hsub
      have hq_eq : 1 + (d + 1) = 1 + 1 + d := by omega
      rw [hq_eq] at hsub
      have hwrap := sARB_r3_r12_wrap (a + 1 + 2) ((0, 1) :: repQ (d + 1) L) [.r3, .r2]
      have hb := BR.of_reachesIn (sARB_01_r3_r2_bounce (repQ (a + 1 + 2)
        ((0, 1) :: repQ (d + 1) L)))
      have hs := BR.of_reachesIn (sEL1_r1_4_sweep_Q (a + 1 + 2) ((0, 1) :: repQ (d + 1) L)
        [.r1 3, .r1 2, .r2])
      have href := BR.of_reachesIn (era_subhub_reflect_47 (repQ d L)
        (repP (a + 1 + 2) [.r1 3, .r1 2, .r2]))
      have hP : a + 1 + 2 + 2 = a + (1 + 0 + 2) + 2 := by omega
      change BR 47 _ (.sARB, (0, 1) :: repQ d L, repP (a + 1 + 2 + 2) [.r1 3, .r1 2, .r2]) at href
      rw [hP] at href
      exact (hsub.trans (hwrap.trans (hb.trans (hs.trans href)))).mono (by omega)
  | k + 2, a, d, L => by
      have hq1 : fibB (k + 2) + 1 + d = fibB (k + 2) + (d + 1) := by omega
      rw [hq1]
      have hsub := (BR.of_reachesIn (subhub_multi_bounce (fibB (k + 2)) (a + 1) (by omega)
        [] trivial
        (d + 1) 0 L (.r1 2 :: .r3 :: baseT k))).mono (Nat.zero_le _)
      simp only [bounceOut, encBlocks, repCons, Nat.add_zero] at hsub
      have hfib2 : fibB (k + 2) = fibB (k + 1) + fibB k + 2 := rfl
      have hfib3 : fibB (k + 3) = fibB (k + 2) + fibB (k + 1) + 2 := rfl
      have hq2 : a + 1 + 2 * fibB (k + 2) = fibB k + 1 + (a + 2 * fibB (k + 2) - fibB k) := by omega
      have hwrap := (sARB_r3_r12_wrap (a + 1 + 2 * fibB (k + 2)) ((0, 1) :: repQ (d + 1) L)
        (.r3 :: baseT k)).cast_dst (by rw [hq2])
      have ih := climbTk_pass k 0 (a + 2 * fibB (k + 2) - fibB k) ((0, 1) :: repQ (d + 1) L)
      simp only [Nat.zero_add] at ih
      have hunw := unwind_01 (a + 2 * fibB (k + 2) - fibB k) d (fibB (k + 1) + 1) L (baseTm1 k)
      have hfib : fibB (k + 1) + 1 + 1 = fibB (k + 1) + 2 := by omega
      rw [hfib] at hunw
      have hP_eq : a + 2 * fibB (k + 2) - fibB k + 2 = a + fibB (k + 3) + 2 := by omega
      have hR_eq : repCons (.r1 3) (fibB (k + 1) + 1) (.r1 2 :: .r3 :: baseTm1 k) =
          .r1 3 :: baseTm1 (k + 2) := baseT_succ_cons k
      rw [hP_eq, hR_eq] at hunw
      exact (hsub.trans (hwrap.trans (ih.trans hunw))).mono (by omega)

theorem eatStream_base (a : ℕ) (ha : 1 ≤ a) (R : BaseR) :
    BR 100 (.sARA, [], .r1 2 :: repCons (.r1 3) a (.r1 2 :: R))
      (.sARB, (0, 1) :: repQ a ((2, 0) :: repQ (a - 1) []), repP 1 R) := by
  rcases a with _ | a1
  · omega
  · rcases a1 with _ | a2
    · exact (BR.of_reachesIn (eatStream_base_1 R)).mono (by omega)
    · have h1 := BR.of_reachesIn (eatStream_base_2_entry (repCons (.r1 3) a2 (.r1 2 :: R)))
      have h2 := (BR.of_reachesIn (hub_multi_bounce a2 0 [2] trivial (.r1 2 :: R))).mono
        (Nat.zero_le _)
      simp only [bounceOut, encBlocks, addLast, Nat.zero_add] at h2
      have h3 := BR.of_reachesIn (era_hub_entry_16 (repP a2 (.r3 :: repP (2 + a2)
        (.r3 :: .r1 2 :: R))))
      have h4 := BR.of_reachesIn (sARB_sweep_P (a2 + 1) [] (.r3 :: repP (2 + a2)
        (.r3 :: .r1 2 :: R)))
      have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (a2 + 1) [])
        (repP (2 + a2) (.r3 :: .r1 2 :: R)))
      have h6 := (sARB_r3_r12_wrap (2 + a2) ((2, 0) :: repQ (a2 + 1) []) R).cast_dst (by
        have hq1 : 2 + a2 = a2 + 2 := by omega
        have hq2 : a2 + 1 = a2 + 2 - 1 := by omega
        rw [hq1, hq2])
      exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).mono (by omega)

theorem eatStream_step (a c H : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (ms : List ℕ) (hms : AllPos ms)
    (R : BaseR) :
    BR 100 (.sARB, (0, 1) :: repQ c (revL ms ((2, 0) :: repQ H [])),
        repP 1 (repCons (.r1 3) a (.r1 2 :: R)))
      (.sARB, (0, 1) :: repQ a ((2, 0) :: repQ c (revL ms ((2, 0) :: repQ (H + a) []))),
        repP 1 R) := by
  rcases a with _ | a1
  · omega
  · have h1 := sARB_01_bounce_r13 0 (repQ c (revL ms ((2, 0) :: repQ H [])))
      (repCons (.r1 3) a1 (.r1 2 :: R))
    simp only [repCons] at h1
    have h2 := sEL1_r1_4_sweep_chain_H ms hms H c (.r1 2 :: .r3 :: repCons (.r1 3) a1 (.r1 2 :: R))
    rcases a1 with _ | a2
    · have h3 := BR.of_reachesIn (era_hub_entry_16 (repP H (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R)))))
      have h4 := BR.of_reachesIn (sARB_sweep_P (H + 1) [] (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R))))
      have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (H + 1) [])
        (encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R))))
      have h6 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (H + 1) [])
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: R))
      have h7 := BR.of_reachesIn (sARB_sweep_P (c + 1) (revL ms ((2, 0) :: repQ (H + 1) []))
        (.r1 2 :: .r3 :: .r1 2 :: R))
      have h8 := BR.of_reachesIn (sARB_r12_r3_r12_turn (repQ c (revL ms
        ((2, 0) :: repQ (H + 1) []))) R)
      exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
        (by omega)
    · have h3 := BR.of_reachesIn (era_hub_entry_16 (repP H (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R))))))
      have h4 := BR.of_reachesIn (sARB_sweep_P (H + 1) [] (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))))
      have h5 := BR.of_reachesIn (base_sARB_r3_clean (repQ (H + 1) [])
        (encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))))
      have h6 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (H + 1) [])
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))
      have h7 := BR.of_reachesIn (sARB_sweep_P (c + 1) (revL ms ((2, 0) :: repQ (H + 1) []))
        (.r1 2 :: .r3 :: .r1 3 :: repCons (.r1 3) a2 (.r1 2 :: R)))
      rcases c with _ | c'
      · omega
      · have h8 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ c'
          (revL ms ((2, 0) :: repQ (H + 1) [])))
          (repCons (.r1 3) a2 (.r1 2 :: R)))
        have h9 := sEL1_r1_4_sweep_chain_H ms hms (H + 1) c' (.r3
          :: repP 2 (.r3 :: repCons (.r1 3) a2 (.r1 2 :: R)))
        have h10 : encBlocks ms (repP (c' + 1) (.r3 :: repP 2 (.r3
          :: repCons (.r1 3) a2 (.r1 2 :: R)))) =
            encBlocks ((ms ++ [c' + 1]) ++ [2]) (repCons (.r1 3) a2 (.r1 2 :: R)) := by
          rw [encBlocks_append, encBlocks_append]; rfl
        rw [h10] at h9
        have hv : ValidMids ((ms ++ [c' + 1]) ++ [2]) :=
          allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
            trivial⟩)
        have h11 : BR 0 _ (.sEL1, [], .r1 2 :: repP (H + 1 + a2) (.r3
          :: encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R)))) :=
          ((BR.of_reachesIn (hub_multi_bounce a2 (H + 1) ((ms ++ [c' + 1]) ++ [2]) hv
            (.r1 2 :: R))).mono (Nat.zero_le _)).cast_dst (by
            rw [bounceOut_append_single]
            dsimp only
            rw [encBlocks_append]
            rfl)
        have h12 := BR.of_reachesIn (era_hub_entry_16 (repP (H + 1 + a2)
          (.r3 :: encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R)))))
        have hP2 : H + 1 + a2 + 1 = H + (a2 + 2) := by omega
        change BR 16 _ (.sARB, [], repP (H + 1 + a2 + 1) (.r3 :: encBlocks (ms ++ [c' + 1])
          (repP (2 + a2) (.r3 :: .r1 2 :: R)))) at h12
        rw [hP2] at h12
        have h13 := BR.of_reachesIn (sARB_sweep_P (H + (a2 + 2)) []
          (.r3 :: encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R))))
        have h14 := BR.of_reachesIn (base_sARB_r3_clean (repQ (H + (a2 + 2)) [])
          (encBlocks (ms ++ [c' + 1]) (repP (2 + a2) (.r3 :: .r1 2 :: R))))
        have h15 := sARB_sweep_encBlocks (ms ++ [c' + 1]) ((2, 0) :: repQ (H + (a2 + 2)) [])
          (repP (2 + a2) (.r3 :: .r1 2 :: R))
        rw [revL_append] at h15
        simp only [revL] at h15
        have h16 : BR 20 _ (.sARB, (0, 1) :: repQ (a2 + 2) ((2, 0)
          :: repQ (c' + 1) (revL ms ((2, 0) :: repQ (H + (a2 + 2)) []))), repP 1 R) :=
          (sARB_r3_r12_wrap (2 + a2) ((2, 0) :: repQ (c' + 1) (revL ms
            ((2, 0) :: repQ (H + (a2 + 2)) []))) R).cast_dst (by
            have hq_end : 2 + a2 = a2 + 2 := by omega
            rw [hq_end])
        exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans
          (h9.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans h16)))))))))))))).mono
            (by omega)

theorem eatStream_list_aux :
    ∀ (vs : List ℕ), AllPos vs → ∀ (c H : ℕ), 1 ≤ c → ∀ (ms : List ℕ), AllPos ms → ∀ (R : BaseR),
      BR 0 (.sARB, (0, 1) :: repQ c (revL ms ((2, 0) :: repQ H [])), repP 1 (encStream vs R))
        (.sARB, (0, 1) :: repQ (match vs.getLast? with | none => c | some v => v)
          (revL (match vs with
            | [] => ms | _ :: _ => ms ++ c :: vs.dropLast) ((2, 0) :: repQ (H + vs.sum) [])),
          repP 1 R)
  | [], _, c, H, _, ms, _, R => by
      simp only [List.getLast?_nil, List.sum_nil, add_zero]; exact BR.refl _
  | [v], ⟨hv, _⟩, c, H, hc, ms, hms, R => by
      simp only [encStream, List.getLast?_singleton, List.dropLast_singleton,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      have h := eatStream_step v c H hv hc ms hms R
      rw [revL_append]
      simp only [revL]
      exact h.mono (by omega)
  | v :: w :: rest, ⟨hv, hwr⟩, c, H, hc, ms, hms, R => by
      simp only [encStream]
      have h1 := eatStream_step v c H hv hc ms hms (encStream (w :: rest) R)
      have hms' : AllPos (ms ++ [c]) := allPos_append hms ⟨hc, trivial⟩
      have ih := eatStream_list_aux (w :: rest) hwr v (H + v) hv (ms ++ [c]) hms' R
      rw [revL_append] at ih
      simp only [revL, List.getLast?_cons_cons, List.dropLast_cons_of_ne_nil
        (by simp : w :: rest ≠ []),
        List.sum_cons] at ih ⊢
      have hsum : H + v + (w + rest.sum) = H + (v + (w + rest.sum)) := by omega
      have hcat : (ms ++ [c]) ++ v :: (w :: rest).dropLast = ms ++ c :: v
        :: (w :: rest).dropLast := by simp
      rw [hsum, hcat] at ih
      exact (h1.trans ih).mono (by omega)

theorem eatStream_nonempty (A : List ℕ) (hA : AllPos A) (v : ℕ) (hv : 1 ≤ v) (R : BaseR) :
    BR 100 (.sARA, [], .r1 2 :: encStream (A ++ [v]) R)
      (.sARB, (0, 1) :: repQ v (revL A ((2, 0) :: repQ (A.sum + v - 1) [])), repP 1 R) := by
  rcases A with _ | ⟨a0, As⟩
  · simp only [List.nil_append, encStream, List.sum_nil, Nat.zero_add, revL]
    exact eatStream_base v hv R
  · rcases hA with ⟨ha0, hAs⟩
    simp only [List.cons_append, encStream]
    have h1 := eatStream_base a0 ha0 (encStream (As ++ [v]) R)
    have h2 := eatStream_list_aux (As ++ [v]) (allPos_append hAs ⟨hv, trivial⟩) a0 (a0 - 1) ha0
      [] trivial R
    have hlast : (As ++ [v]).getLast? = some v := by simp
    rw [hlast, match_cons_append_single] at h2
    simp only [List.nil_append, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at h2
    have hH : a0 - 1 + (As.sum + v) = (a0 + As.sum) + v - 1 := by omega
    rw [hH] at h2
    exact (h1.trans h2).mono (by omega)

/-! #### Unified `sARA` Drain & Hub-Drain Lemmas -/

theorem sARA_sweep_Q : ∀ (m : ℕ) (L : BaseL) (R : BaseR),
    BR 0 (.sARA, repQ m L, R) (.sARA, L, repP m R)
  | 0, _, _ => BR.refl _
  | m + 1, L, R => by
      have h1 := BR.of_reachesIn (sARA_one_Q (repQ m L) R)
      have h2 := sARA_sweep_Q m L (.r2 :: .r1 0 :: R)
      rw [repP_cons_end] at h2
      exact (h1.trans h2).mono (by omega)

theorem sARA_20_r2_r12 (m : ℕ) (L : BaseL) (R : BaseR) :
    BR 30 (.sARA, (2, 0) :: L, repP m (.r2 :: .r1 2 :: R))
      (.sARA, L, .r2 :: .r1 1 :: repCons (.r1 3) m (repP 1 R)) := by
  have h1 := BR.of_reachesIn (base_sARA_succ 1 0 L (repP m (.r2 :: .r1 2 :: R)))
  simp only [push1L] at h1
  have h2 := BR.of_reachesIn (sARB_sweep_P m ((0, 0) :: (0, 0) :: L) (.r2 :: .r1 2 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r12_flush_entry (repQ m ((0, 0) :: (0, 0) :: L)) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m ((0, 0) :: (0, 0) :: L) (repP 1 R))
  have h5 := BR.of_reachesIn (sARA_20_exit L (repCons (.r1 3) m (repP 1 R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_20_r2_r11 (m : ℕ) (L : BaseL) (R : BaseR) :
    BR 30 (.sARA, (2, 0) :: L, repP m (.r2 :: .r1 1 :: R))
      (.sARA, L, .r2 :: .r1 1 :: repCons (.r1 3) m (.r3 :: R)) := by
  have h1 := BR.of_reachesIn (base_sARA_succ 1 0 L (repP m (.r2 :: .r1 1 :: R)))
  simp only [push1L] at h1
  have h2 := BR.of_reachesIn (sARB_sweep_P m ((0, 0) :: (0, 0) :: L) (.r2 :: .r1 1 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r11_flush_entry (repQ m ((0, 0) :: (0, 0) :: L)) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m ((0, 0) :: (0, 0) :: L) (.r3 :: R))
  have h5 := BR.of_reachesIn (sARA_20_exit L (repCons (.r1 3) m (.r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_nil_r2_r11 (m : ℕ) (R : BaseR) :
    BR 40 (.sARA, [], repP m (.r2 :: .r1 1 :: R))
      (.sEL1, [], .r1 2 :: .r3 :: repCons (.r1 3) m (.r3 :: R)) := by
  have h1 := BR.of_reachesIn (base_sARA_nil (repP m (.r2 :: .r1 1 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P m [(0, 0)] (.r2 :: .r1 1 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r11_flush_entry (repQ m [(0, 0)]) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m [(0, 0)] (.r3 :: R))
  have h5 := BR.of_reachesIn (sARA_nil_exit (repCons (.r1 3) m (.r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_nil_r2_r12 (m : ℕ) (R : BaseR) :
    BR 40 (.sARA, [], repP m (.r2 :: .r1 2 :: R))
      (.sEL1, [], .r1 2 :: .r3 :: repCons (.r1 3) m (repP 1 R)) := by
  have h1 := BR.of_reachesIn (base_sARA_nil (repP m (.r2 :: .r1 2 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P m [(0, 0)] (.r2 :: .r1 2 :: R))
  have h3 := BR.of_reachesIn (sARB_r2_r12_flush_entry (repQ m [(0, 0)]) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q m [(0, 0)] (repP 1 R))
  have h5 := BR.of_reachesIn (sARA_nil_exit (repCons (.r1 3) m (repP 1 R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sARA_drain_from_r12 : ∀ (a : ℕ) (as : List ℕ) (c : ℕ) (L : BaseL) (R : BaseR),
    BR 30 (.sARA, revL (a :: as) L, repP c (.r2 :: .r1 2 :: R))
      (.sARA, L, repP a (.r2 :: .r1 1 :: encDrainHead as c (repP 1 R)))
  | a, [], c, L, R => by
      simp only [revL, encDrainHead]
      have h1 := sARA_20_r2_r12 c (repQ a L) R
      have h2 := sARA_sweep_Q a L (.r2 :: .r1 1 :: repCons (.r1 3) c (repP 1 R))
      exact (h1.trans h2).mono (by omega)
  | a, b :: rest, c, L, R => by
      simp only [revL, encDrainHead]
      have ih := sARA_drain_from_r12 b rest c ((2, 0) :: repQ a L) R
      have h1 := sARA_20_r2_r11 b (repQ a L) (encDrainHead rest c (repP 1 R))
      have h2 := sARA_sweep_Q a L (.r2 :: .r1 1 :: repCons (.r1 3) b
        (.r3 :: encDrainHead rest c (repP 1 R)))
      exact (ih.trans (h1.trans h2)).mono (by omega)

theorem sEL1_00_drain_to_hub (ms : List ℕ) (c : ℕ) (R : BaseR) :
    BR 50 (.sEL1, (0, 0) :: repQ c (revL ms []), .r1 4 :: R)
      (.sEL1, [], .r1 2 :: encDrainTail (ms ++ [c]) (repP 1 R)) := by
  have h1 := BR.of_reachesIn (sEL1_00_r1_4 (repQ c (revL ms [])) R)
  have h2 := sARA_sweep_Q c (revL ms []) (.r2 :: .r1 2 :: R)
  rcases ms with _ | ⟨a, as⟩
  · simp only [revL, List.nil_append, encDrainTail]
    have h3 := sARA_nil_r2_r12 c R
    exact (h1.trans (h2.trans h3)).mono (by omega)
  · simp only [List.cons_append, encDrainTail]
    have h3 := sARA_drain_from_r12 a as c [] R
    have h4 := sARA_nil_r2_r11 a (encDrainHead as c (repP 1 R))
    rw [encDrainHead_to_tail] at h4
    exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem hub_drain_list_aux :
    ∀ (as : List ℕ), AllPos as → ∀ (p : ℕ) (ms : List ℕ), AllPos ms → ∀ (R : BaseR),
      BR 0 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (encDrainTail as R)))
        (.sEL1, [], .r1 2 :: repP (p + as.sum) (.r3 :: encBlocks (ms ++ as) R))
  | [], _, p, ms, _, R => by
      simp only [List.sum_nil, Nat.add_zero, List.append_nil, encDrainTail]
      exact BR.refl _
  | a :: as, ⟨ha, has⟩, p, ms, hms, R => by
      simp only [encDrainTail, List.sum_cons]
      have h_eq : encBlocks ms (.r3 :: repCons (.r1 3) a (encDrainTail as R)) =
          encBlocks (ms ++ [0]) (repCons (.r1 3) a (encDrainTail as R)) := by
        rw [encBlocks_append]; rfl
      rw [h_eq]
      have h1 := (BR.of_reachesIn (hub_multi_bounce a p (ms ++ [0]) (validMids_append_one 0 hms)
        (encDrainTail as R))).mono (Nat.zero_le _)
      rw [bounceOut_append_single, Nat.zero_add] at h1
      have ih := hub_drain_list_aux as has (p + a) (ms ++ [a]) (allPos_append hms ⟨ha, trivial⟩) R
      have hsum : p + a + as.sum = p + (a + as.sum) := by omega
      have hcat : (ms ++ [a]) ++ as = ms ++ a :: as := by simp
      rw [hsum, hcat] at ih
      exact (h1.trans ih).mono (by omega)

theorem hub_drain_list (H : ℕ) (as : List ℕ) (has : AllPos as) (R : BaseR) :
    BR 0 (.sEL1, [], .r1 2 :: encDrainTail (H :: as) R)
      (.sEL1, [], .r1 2 :: repP (2 * H + as.sum) (.r3 :: encBlocks as R)) := by
  simp only [encDrainTail]
  have h1 := (BR.of_reachesIn (hub_multi_bounce H 0 [] trivial (encDrainTail as R))).mono
    (Nat.zero_le _)
  simp only [bounceOut, encBlocks, Nat.zero_add] at h1
  have h2 := hub_drain_list_aux as has (2 * H) [] trivial R
  simp only [encBlocks, List.nil_append] at h2
  exact (h1.trans h2).mono (by omega)

theorem sEL1_10_flush_revL : ∀ (ms : List ℕ) (c : ℕ) (L : BaseL) (R : BaseR),
    BR 0 (.sEL1, (1, 0) :: repQ c (revL ms L), R)
      (.sEL1, (1, 0) :: L, encStream ms (repCons (.r1 3) c R))
  | [], c, L, R => (BR.of_reachesIn (sEL1_10_sweep_Q c L R)).mono (by omega)
  | m :: ms, c, L, R => by
      simp only [revL, encStream]
      have ih := sEL1_10_flush_revL ms c ((2, 0) :: repQ m L) R
      have h1 := BR.of_reachesIn (sEL1_10_one_20 (repQ m L) (encStream ms (repCons (.r1 3) c R)))
      have h2 := BR.of_reachesIn (sEL1_10_sweep_Q m L (.r1 2 :: encStream ms (repCons (.r1 3) c R)))
      exact (ih.trans (h1.trans h2)).mono (by omega)

theorem sARA_00_flush (ms : List ℕ) (c : ℕ) (R : BaseR) :
    BR 5 (.sARA, (0, 0) :: repQ c (revL ms []), R)
      (.sEL1, [], .r1 2 :: encStream ms (repCons (.r1 3) c R)) := by
  rcases c with _ | c'
  · rcases list_eq_nil_or_snoc ms with rfl | ⟨xs, x, rfl⟩
    · have h1 := BR.of_reachesIn (base_sARA_0_0 [] R)
      have h2 := BR.of_reachesIn (base_sDL_nil 2 R)
      exact (h1.trans h2).mono (by omega)
    · rw [revL_append, encStream_append]
      simp only [revL, encStream, repCons]
      have h1 := BR.of_reachesIn (base_sARA_0_0 ((2, 0) :: repQ x (revL xs [])) R)
      have h2 := BR.of_reachesIn (base_sDL_succ 2 1 0 (repQ x (revL xs [])) R)
      have h3 := sEL1_10_flush_revL xs x [] (.r1 2 :: R)
      have h4 := BR.of_reachesIn (sEL1_10_nil_r12_exit (encStream xs
        (repCons (.r1 3) x (.r1 2 :: R))))
      exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)
  · have h1 := BR.of_reachesIn (base_sARA_0_0 ((0, 0) :: (1, 0) :: repQ c' (revL ms [])) R)
    have h2 := BR.of_reachesIn (base_sDL_0_0 2 ((1, 0) :: repQ c' (revL ms [])) R)
    simp only [push0L] at h2
    have h3 := BR.of_reachesIn (base_sDL_succ 3 1 0 (repQ c' (revL ms [])) R)
    have h4 := sEL1_10_flush_revL ms c' [] (.r1 3 :: R)
    have h5 := BR.of_reachesIn (sEL1_10_nil_r12_exit (encStream ms
      (repCons (.r1 3) c' (.r1 3 :: R))))
    have htot := h1.trans (h2.trans (h3.trans (h4.trans h5)))
    rw [repCons_cons_end] at htot
    exact htot.mono (by omega)

/-! #### Hub `r1 2` Bridge & Two-Pass Stream Eating (for `M2`/`M3` Exact Boundary & `M1Z`/`M3Z`) -/

theorem hub_r1_2_step1 (p m : ℕ) (ms : List ℕ) (hms : AllPos ms) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks (ms ++ [m + 1]) (.r1 2 :: .r1 3 :: R)))
      (.sEL1, [], .r1 2 :: repP (p + 1) (.r3 :: encBlocks ms (repP (m + 2)
        (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks (ms ++ [m + 1])
    (.r1 2 :: .r1 3 :: R))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks (ms ++ [m + 1])
    (.r1 2 :: .r1 3 :: R)))
  have h3 : BR 8 _ (.sARB, (2, 0) :: repQ (p + 1) [], encBlocks ms
    (repP (m + 1) (.r3 :: .r1 2 :: .r1 3 :: R))) :=
    (BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) []) (encBlocks (ms ++ [m + 1])
      (.r1 2 :: .r1 3 :: R)))).cast_dst (by
      rw [encBlocks_append]; rfl)
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (m + 1)
    (.r3 :: .r1 2 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 1) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r3 :: .r1 2 :: .r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_r3_r12_r13_turn (repQ m (revL ms ((2, 0) :: repQ (p + 1) []))) R)
  have h7 := sEL1_r1_4_sweep_chain_H ms hms (p + 1) m (.r2 :: .r1 0 :: .r1 2 :: .r3 :: R)
  rw [repP_cons_end] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_r1_2_step2_r13 (p m : ℕ) (ms : List ℕ) (hms : AllPos ms) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP (m + 2)
      (.r1 2 :: .r3 :: .r1 3 :: R))))
      (.sEL1, [], .r1 2 :: repP (p + 1) (.r3 :: encBlocks (ms ++ [m + 1, 2]) R)) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) [])
    (encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (m + 2)
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 2) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ m (revL ms ((2, 0) :: repQ (p + 1) []))) R)
  have h7 := sEL1_r1_4_sweep_chain_H ms hms (p + 1) m (.r3 :: repP 2 (.r3 :: R))
  have hE : encBlocks ms (repP (m + 1) (.r3 :: repP 2 (.r3 :: R)))
    = encBlocks (ms ++ [m + 1, 2]) R := by
    rw [encBlocks_append]; rfl
  rw [hE] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_r1_2_step2_r12_r13 (p m : ℕ) (ms : List ℕ) (hms : AllPos ms) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP (m + 2)
      (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))))
      (.sEL1, [], .r1 2 :: repP (p + 1) (.r3 :: encBlocks (ms ++ [m + 1])
        (repP 2 (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) [])
    (encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (m + 2)
    (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 2) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r1 2 :: .r3 :: .r1 2 :: .r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_r12_r3_r12_r13_turn (repQ m (revL ms
    ((2, 0) :: repQ (p + 1) []))) R)
  have h7 := sEL1_r1_4_sweep_chain_H ms hms (p + 1) m (.r3 :: repP 2 (.r1 2 :: .r3 :: R))
  have hE : encBlocks ms (repP (m + 1) (.r3 :: repP 2 (.r1 2 :: .r3 :: R))) =
      encBlocks (ms ++ [m + 1]) (repP 2 (.r1 2 :: .r3 :: R)) := by
    rw [encBlocks_append]; rfl
  rw [hE] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_sweep_to_arb (p m : ℕ) (ms : List ℕ) (R : BaseR) :
    BR 20 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP m R)))
      (.sARB, repQ m (revL ((p + 1) :: ms) []), R) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms (repP m R))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms (repP m R)))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) []) (encBlocks ms (repP m R)))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP m R)
  have h5 := BR.of_reachesIn (sARB_sweep_P m (revL ms ((2, 0) :: repQ (p + 1) [])) R)
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem hub_mid_to_arb_end (p last m : ℕ) (ms : List ℕ) (R : BaseR) :
    BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms (repP (last + 2)
      (.r1 2 :: .r3 :: repP (m + 1) R))))
      (.sARB, repQ (m + 1) (revL ((p + 1) :: ms ++ [last + 1, 1]) []), R) := by
  have h1 := BR.of_reachesIn (era_hub_entry_16 (repP p (.r3 :: encBlocks ms
    (repP (last + 2) (.r1 2 :: .r3 :: repP (m + 1) R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (p + 1) [] (.r3 :: encBlocks ms
    (repP (last + 2) (.r1 2 :: .r3 :: repP (m + 1) R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + 1) [])
    (encBlocks ms (repP (last + 2) (.r1 2 :: .r3 :: repP (m + 1) R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + 1) []) (repP (last + 2)
    (.r1 2 :: .r3 :: repP (m + 1) R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (last + 2) (revL ms ((2, 0) :: repQ (p + 1) []))
    (.r1 2 :: .r3 :: repP (m + 1) R))
  have h6 := BR.of_reachesIn (sARB_r12_r3_P_turn (repQ (last + 1)
    (revL ms ((2, 0) :: repQ (p + 1) []))) (repP m R))
  have h7 := BR.of_reachesIn (sARB_sweep_P m ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (2,
    0) ::
    repQ (last + 1) (revL ms ((2, 0) :: repQ (p + 1) []))) R)
  have hL : repQ m ((0, 0) :: (1, 0) :: (2, 0) :: (0, 0) :: (1, 0) :: (2, 0) ::
      repQ (last + 1) (revL ms ((2, 0) :: repQ (p + 1) []))) =
      repQ (m + 1) (revL ((p + 1) :: ms ++ [last + 1, 1]) []) := by
    rw [repQ_cons_end]
    have hcat : (p + 1) :: ms ++ [last + 1, 1] = ((p + 1) :: ms) ++ [last + 1, 1] := rfl
    rw [hcat, revL_append]
    rfl
  rw [hL] at h7
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem hub_eat_stream_mid_to_arb :
    ∀ (as : List ℕ), AllPos as → ∀ (a p last m : ℕ) (ms : List ℕ), AllPos ms → ∀ (R : BaseR),
      BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
          (repP (last + 2) (.r1 2 :: .r3 :: repCons (.r1 3) a (encStreamRest as
            (repP (m + 1) R))))))
        (.sARB, repQ (m + 1) (revL ((p + a + as.sum + 1) :: (ms ++ [last + 1, a + 1] ++ as)) []), R)
  | [], _, 0, p, last, m, ms, _, R => by
      simp only [repCons, encStreamRest, List.sum_nil, Nat.add_zero, List.append_nil]
      exact hub_mid_to_arb_end p last m ms R
  | [], _, a' + 1, p, last, m, ms, hms, R => by
      simp only [repCons, encStreamRest, List.sum_nil, Nat.add_zero, List.append_nil]
      have h1 := hub_r1_2_step2_r13 p last ms hms (repCons (.r1 3) a' (repP (m + 1) R))
      have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
      rw [hms_eq] at h1
      have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
        allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
          trivial⟩)
      have h2 : BR 0 _ (.sEL1, [], .r1 2 :: repP (p + 1 + a') (.r3
        :: encBlocks ((ms ++ [last + 1]) ++ [2 + a']) (repP (m + 1) R))) :=
        ((BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1]) ++ [2]) hv
          (repP (m + 1) R))).mono (Nat.zero_le _)).cast_dst (by
          rw [bounceOut_append_single])
      have h3 := (hub_sweep_to_arb (p + 1 + a') (m + 1) ((ms ++ [last + 1]) ++ [2 + a']) R).cast_dst
        (by
        have hp : p + 1 + a' + 1 = p + (a' + 1) + 1 := by omega
        have hcat : (ms ++ [last + 1]) ++ [2 + a'] = ms ++ [last + 1, a' + 1 + 1] := by
          have : 2 + a' = a' + 1 + 1 := by omega
          simp [this]
        rw [hp, hcat])
      exact (h1.trans (h2.trans h3)).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, 0, p, last, m, ms, hms, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r12_r13 p last ms hms (repCons (.r1 3) b'
          (encStreamRest bs (repP (m + 1) R)))
        have ih := hub_eat_stream_mid_to_arb bs hbs b' (p + 1) 0 m (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) R
        have hp : p + 1 + b' + bs.sum + 1 = p + 0 + (b' + 1 + bs.sum) + 1 := by omega
        have hcat : ((ms ++ [last + 1]) ++ [0 + 1, b' + 1] ++ bs)
          = (ms ++ [last + 1, 0 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans ih).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, a' + 1, p, last, m, ms, hms, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r13 p last ms hms
          (repCons (.r1 3) a' (.r1 2 :: .r1 3 :: repCons (.r1 3) b'
            (encStreamRest bs (repP (m + 1) R))))
        have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
        rw [hms_eq] at h1
        have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
          allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
            trivial⟩)
        have h2 := (BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1]) ++ [2]) hv
          (.r1 2 :: .r1 3 :: repCons (.r1 3) b' (encStreamRest bs (repP (m + 1) R))))).mono
            (Nat.zero_le _)
        rw [bounceOut_append_single] at h2
        have h2a : 2 + a' = (a' + 1) + 1 := by omega
        rw [h2a] at h2
        have h3 := hub_r1_2_step1 (p + 1 + a') (a' + 1) (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) (repCons (.r1 3) b'
            (encStreamRest bs (repP (m + 1) R)))
        have ih := hub_eat_stream_mid_to_arb bs hbs b' (p + 1 + a' + 1) (a' + 1) m
          (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) R
        have hp : p + 1 + a' + 1 + b' + bs.sum + 1 = p + (a' + 1) + (b' + 1 + bs.sum)
          + 1 := by omega
        have hcat : ((ms ++ [last + 1]) ++ [a' + 1 + 1, b' + 1] ++ bs) =
            (ms ++ [last + 1, a' + 1 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans (h2.trans (h3.trans ih))).mono (by omega)

theorem hub_eat_stream_to_arb (H : ℕ) (hH : 2 ≤ H) (A : List ℕ) (hA : AllPos A)
    (m : ℕ) (hm : 1 ≤ m) (R : BaseR) :
    BR 50 (.sEL1, [], .r1 2 :: encStreamNoEnd (H :: A) (repP m R))
      (.sARB, repQ m (revL (((H :: A).sum - 1) :: H :: A) []), R) := by
  rcases H with _ | _ | h
  · omega
  · omega
  · rcases m with _ | m'
    · omega
    · rw [encStreamNoEnd_cons]
      have h0 := BR.of_reachesIn (base_sEL1_nil (.r1 2 :: .r1 3 :: .r1 3
        :: repCons (.r1 3) h (encStreamRest A (repP (m' + 1) R))))
      have h1 := BR.of_reachesIn (eatStream_base_2_entry (repCons (.r1 3) h
        (encStreamRest A (repP (m' + 1) R))))
      have h2 := (BR.of_reachesIn (hub_multi_bounce h 0 [2] trivial
        (encStreamRest A (repP (m' + 1) R)))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, Nat.zero_add] at h2
      rcases A with _ | ⟨a, as⟩
      · simp only [encStreamRest, List.sum_cons, List.sum_nil, Nat.add_zero] at h2 ⊢
        have h3 := (hub_sweep_to_arb h (m' + 1) [2 + h] R).cast_dst (by
          have h2h : 2 + h = h + 2 := by omega
          have hp : h + 1 = h + 2 - 1 := by omega
          rw [h2h, hp])
        exact (h0.trans (h1.trans (h2.trans h3))).mono (by omega)
      · rcases hA with ⟨ha, has⟩
        rcases a with _ | a'
        · omega
        · simp only [encStreamRest, repCons, List.sum_cons] at h2 ⊢
          have h2h : [2 + h] = [] ++ [(h + 1) + 1] := by
            have : 2 + h = h + 1 + 1 := by omega
            simp [this]
          rw [h2h] at h2
          have h3 := hub_r1_2_step1 h (h + 1) [] trivial (repCons (.r1 3) a'
            (encStreamRest as (repP (m' + 1) R)))
          have h4 := hub_eat_stream_mid_to_arb as has a' (h + 1) (h + 1) m' [] trivial R
          have hp : h + 1 + a' + as.sum + 1 = h + 2 + (a' + 1 + as.sum) - 1 := by omega
          rw [hp] at h4
          simp only [List.nil_append, List.cons_append] at h4
          exact (h0.trans (h1.trans (h2.trans (h3.trans h4)))).mono (by omega)

theorem hub_eat_stream_mid_to_hub :
    ∀ (as : List ℕ), AllPos as → ∀ (a p last : ℕ) (ms : List ℕ), AllPos ms →
      (match as.getLast? with | none => 1 ≤ a | some v => 2 ≤ v) → ∀ (R : BaseR),
      BR 40 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
          (repP (last + 2) (.r1 2 :: .r3 :: repCons (.r1 3) a (encStreamRest as R)))))
        (.sEL1, [], .r1 2 :: repP (p + a + as.sum) (.r3 :: encBlocks
          (ms ++ [last + 1, a + 1] ++ as) R))
  | [], _, 0, _, _, _, _, hlast, _ => by simp at hlast
  | [], _, a' + 1, p, last, ms, hms, _, R => by
      simp only [repCons, encStreamRest, List.sum_nil, Nat.add_zero, List.append_nil]
      have h1 := hub_r1_2_step2_r13 p last ms hms (repCons (.r1 3) a' R)
      have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
      rw [hms_eq] at h1
      have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
        allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
          trivial⟩)
      have h2 := (BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1])
        ++ [2]) hv R)).mono (Nat.zero_le _)
      rw [bounceOut_append_single] at h2
      have hp : p + 1 + a' = p + (a' + 1) := by omega
      have hcat : (ms ++ [last + 1]) ++ [2 + a'] = ms ++ [last + 1, a' + 1 + 1] := by
        have : 2 + a' = a' + 1 + 1 := by omega
        simp [this]
      rw [hp, hcat] at h2
      exact (h1.trans h2).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, 0, p, last, ms, hms, hlast, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r12_r13 p last ms hms (repCons (.r1 3) b' (encStreamRest bs R))
        have hlast' : match bs.getLast? with | none => 1 ≤ b' | some v => 2 ≤ v := by
          cases bs with
          | nil => simp at hlast ⊢; omega
          | cons c cs => simp only [List.getLast?_cons_cons] at hlast ⊢; exact hlast
        have ih := hub_eat_stream_mid_to_hub bs hbs b' (p + 1) 0 (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) hlast' R
        have hp : p + 1 + b' + bs.sum = p + 0 + (b' + 1 + bs.sum) := by omega
        have hcat : ((ms ++ [last + 1]) ++ [0 + 1, b' + 1] ++ bs)
          = (ms ++ [last + 1, 0 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans ih).mono (by omega)
  | b :: bs, ⟨hb, hbs⟩, a' + 1, p, last, ms, hms, hlast, R => by
      rcases b with _ | b'
      · omega
      · simp only [repCons, encStreamRest, List.sum_cons]
        have h1 := hub_r1_2_step2_r13 p last ms hms
          (repCons (.r1 3) a' (.r1 2 :: .r1 3 :: repCons (.r1 3) b' (encStreamRest bs R)))
        have hms_eq : ms ++ [last + 1, 2] = (ms ++ [last + 1]) ++ [2] := by simp
        rw [hms_eq] at h1
        have hv : ValidMids ((ms ++ [last + 1]) ++ [2]) :=
          allPos_to_validMids (allPos_append (allPos_append hms ⟨by omega, trivial⟩) ⟨by omega,
            trivial⟩)
        have h2 := (BR.of_reachesIn (hub_multi_bounce a' (p + 1) ((ms ++ [last + 1]) ++ [2]) hv
          (.r1 2 :: .r1 3 :: repCons (.r1 3) b' (encStreamRest bs R)))).mono (Nat.zero_le _)
        rw [bounceOut_append_single] at h2
        have h2a : 2 + a' = (a' + 1) + 1 := by omega
        rw [h2a] at h2
        have h3 := hub_r1_2_step1 (p + 1 + a') (a' + 1) (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) (repCons (.r1 3) b' (encStreamRest bs R))
        have hlast' : match bs.getLast? with | none => 1 ≤ b' | some v => 2 ≤ v := by
          cases bs with
          | nil => simp at hlast ⊢; omega
          | cons c cs => simp only [List.getLast?_cons_cons] at hlast ⊢; exact hlast
        have ih := hub_eat_stream_mid_to_hub bs hbs b' (p + 1 + a' + 1) (a' + 1) (ms ++ [last + 1])
          (allPos_append hms ⟨by omega, trivial⟩) hlast' R
        have hp : p + 1 + a' + 1 + b' + bs.sum = p + (a' + 1) + (b' + 1 + bs.sum) := by omega
        have hcat : ((ms ++ [last + 1]) ++ [a' + 1 + 1, b' + 1] ++ bs) =
            (ms ++ [last + 1, a' + 1 + 1] ++ (b' + 1) :: bs) := by
          simp [List.append_assoc]
        rw [hp, hcat] at ih
        exact (h1.trans (h2.trans (h3.trans ih))).mono (by omega)

theorem hub_eat_stream_to_hub (H : ℕ) (hH : 2 ≤ H) (A : List ℕ) (hA : AllPos A)
    (v : ℕ) (hv : 2 ≤ v) (R : BaseR) :
    BR 50 (.sEL1, [], .r1 2 :: encStreamNoEnd (H :: (A ++ [v])) R)
      (.sEL1, [], .r1 2 :: repP (H + A.sum + v - 2) (.r3 :: encBlocks (H :: (A ++ [v])) R)) := by
  rcases H with _ | _ | h
  · omega
  · omega
  · rw [encStreamNoEnd_cons]
    obtain ⟨a, as, h_eq⟩ : ∃ a as, A ++ [v] = a :: as := by cases A <;> simp
    have hAv : AllPos (a :: as) := h_eq ▸ allPos_append hA ⟨by omega, trivial⟩
    have hlast : (a :: as).getLast? = some v := by rw [← h_eq]; simp
    rcases hAv with ⟨ha, has⟩
    rcases a with _ | a'
    · omega
    · rw [h_eq]
      have h0 := BR.of_reachesIn (base_sEL1_nil (.r1 2 :: .r1 3 :: .r1 3
        :: repCons (.r1 3) h (encStreamRest ((a' + 1) :: as) R)))
      have h1 := BR.of_reachesIn (eatStream_base_2_entry (repCons (.r1 3) h
        (encStreamRest ((a' + 1) :: as) R)))
      have h2 := (BR.of_reachesIn (hub_multi_bounce h 0 [2] trivial
        (encStreamRest ((a' + 1) :: as) R))).mono (Nat.zero_le _)
      simp only [bounceOut, addLast, Nat.zero_add, encStreamRest, repCons] at h2
      have h2h : [2 + h] = [] ++ [(h + 1) + 1] := by
        have : 2 + h = h + 1 + 1 := by omega
        simp [this]
      rw [h2h] at h2
      have h3 := hub_r1_2_step1 h (h + 1) [] trivial (repCons (.r1 3) a' (encStreamRest as R))
      have hlast' : match as.getLast? with | none => 1 ≤ a' | some w => 2 ≤ w := by
        cases as with
        | nil => simp at hlast ⊢; omega
        | cons c cs => simp only [List.getLast?_cons_cons] at hlast ⊢; rw [hlast]; exact hv
      have h4 := hub_eat_stream_mid_to_hub as has a' (h + 1) (h + 1) [] trivial hlast' R
      have hsum : (a' + 1) + as.sum = A.sum + v := by
        have := congrArg List.sum h_eq
        simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at this
        omega
      have hp : h + 1 + a' + as.sum = h + 2 + A.sum + v - 2 := by omega
      rw [hp] at h4
      simp only [List.nil_append, List.cons_append] at h4
      exact (h0.trans (h1.trans (h2.trans (h3.trans h4)))).mono (by omega)

/-! #### `M2`/`M3` Turn Lemmas & Unified `finish_hub_climb` -/

theorem m2_m3_halt_turn (ms : List ℕ) (c : ℕ) (L : BaseL) (R : BaseR) :
    BR 50 (.sARB, L, encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
      :: .r1 3 :: R)))
      (.sEL1, (0, 0) :: repQ c (revL ms L), .r1 4 :: repP 5 (.r3 :: R)) := by
  have h1 := sARB_sweep_encBlocks ms L (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
    :: .r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_sweep_P (c + 1) (revL ms L) (.r1 2 :: .r3 :: .r1 2 :: .r3
    :: .r1 3 :: .r1 3 :: .r1 3 :: R))
  have h3 := BR.of_reachesIn (m2_m3_halt_turn_core (repQ c (revL ms L)) R)
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem m2_m3_eq_turn_nil (c : ℕ) (L : BaseL) (R : BaseR) :
    BR 80 (.sARB, (0, 1) :: (2, 0) :: L, repP c (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3
      :: .r1 3 :: .r1 3 :: R))
      (.sEL1, (0, 0) :: repQ (c + 1) ((0, 0) :: L), .r1 4 :: repP 5 (.r3 :: R)) := by
  have h1 := sARB_r3_r12_wrap c ((0, 1) :: (2, 0) :: L) (.r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
    :: .r1 3 :: R)
  have h2 := sARB_01_bounce_r13 0 (repQ c ((0, 1) :: (2, 0) :: L))
    (.r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R)
  simp only [repCons] at h2
  have h3 := BR.of_reachesIn (sEL1_r1_4_sweep_Q c ((0, 1) :: (2, 0) :: L)
    (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R))
  have h4 := BR.of_reachesIn (sEL1_01_20_r1_4 L
    (repP c (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R)))
  have h5 := m2_m3_halt_turn [] (c + 1) ((0, 0) :: L) R
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem m2_m3_eq_turn_cons (m c : ℕ) (ms : List ℕ) (hms : AllPos ms) (L : BaseL) (R : BaseR) :
    BR 80 (.sARB, (0, 1) :: (2, 0) :: L,
        encBlocks ((m + 1) :: ms) (repP c (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
          :: .r1 3 :: R)))
      (.sEL1, (0, 0) :: repQ c (revL ((m + 2) :: ms) ((0, 0) :: L)),
        .r1 4 :: repP 5 (.r3 :: R)) := by
  have h1 := sARB_sweep_encBlocks ((m + 1) :: ms) ((0, 1) :: (2, 0) :: L)
    (repP c (.r3 :: .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R))
  simp only [revL] at h1
  have h2 := sARB_r3_r12_wrap c (revL ms ((2, 0) :: repQ (m + 1) ((0, 1) :: (2, 0) :: L)))
    (.r1 3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R)
  have h3 := sARB_01_bounce_r13 0 (repQ c (revL ms ((2, 0) :: repQ (m + 1)
    ((0, 1) :: (2, 0) :: L))))
    (.r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R)
  simp only [repCons] at h3
  have h4 := sEL1_r1_4_sweep_revL_step ms hms m c ((0, 1) :: (2, 0) :: L)
    (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: R)
  have h5 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m ((0, 1) :: (2, 0) :: L)
    (.r3 :: encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3
      :: R))))
  have h6 := BR.of_reachesIn (sEL1_01_20_r1_4 L
    (repP m (.r3 :: encBlocks ms (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3
      :: .r1 3 :: R)))))
  have h7 := m2_m3_halt_turn ((m + 2) :: ms) c ((0, 0) :: L) R
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem finish_hub_climb (k d p c : ℕ) (ms : List ℕ) (hms : AllPos ms)
    (hc : fibB k + 1 ≤ c + d) :
    BR 100 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
        (repP c (.r3 :: repCons (.r1 3) d (.r1 2 :: .r3 :: baseT k)))))
      (.sARB, [], repP (p + d + 2) (.r3 :: encBlocks ms
        (repP (c + d - fibB k) (.r1 3 :: baseT (k + 1))))) := by
  have h_enc : encBlocks ms (repP c (.r3 :: repCons (.r1 3) d (.r1 2 :: .r3 :: baseT k))) =
      encBlocks (ms ++ [c]) (repCons (.r1 3) d (.r1 2 :: .r3 :: baseT k)) := by
    rw [encBlocks_append]; rfl
  rw [h_enc]
  have h1 : BR 0 _ (.sEL1, [], .r1 2 :: repP (p + d) (.r3 :: encBlocks ms
    (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k)))) :=
    ((BR.of_reachesIn (hub_multi_bounce d p (ms ++ [c]) (validMids_append_one c hms)
      (.r1 2 :: .r3 :: baseT k))).mono (Nat.zero_le _)).cast_dst (by
      rw [bounceOut_append_single]
      dsimp only
      rw [encBlocks_append]
      rfl)
  have h2 := BR.of_reachesIn (era_hub_entry_16 (repP (p + d) (.r3
    :: encBlocks ms (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k)))))
  have h3 := BR.of_reachesIn (sARB_sweep_P (p + d + 1) [] (.r3 :: encBlocks ms
    (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k))))
  have h4 := BR.of_reachesIn (base_sARB_r3_clean (repQ (p + d + 1) [])
    (encBlocks ms (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k))))
  have h5 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (p + d + 1) [])
    (repP (c + d) (.r3 :: .r1 2 :: .r3 :: baseT k))
  have h6 := (sARB_r3_r12_wrap (c + d) (revL ms ((2, 0) :: repQ (p + d + 1) []))
    (.r3 :: baseT k)).cast_dst (by
    have hq : c + d = fibB k + 1 + (c + d - fibB k - 1) := by omega
    rw [hq])
  have h7 := climbTk_pass k 0 (c + d - fibB k - 1) (revL ms ((2, 0) :: repQ (p + d + 1) []))
  simp only [Nat.zero_add] at h7
  have h8 := (sARB_01_bounce_r13 (fibB (k + 1) + 1) (repQ (c + d - fibB k - 1)
    (revL ms ((2, 0) :: repQ (p + d + 1) []))) (baseTm1 k)).cast_dst (by
    rw [baseT_succ_cons])
  have h9 := (sEL1_r1_4_sweep_chain_to_arb_H ms hms (p + d + 1) (c + d - fibB k - 1)
    (.r1 3 :: baseT (k + 1))).cast_dst (by
    have hc_eq : c + d - fibB k - 1 + 1 = c + d - fibB k := by omega
    have hp_eq : p + d + 1 + 1 = p + d + 2 := by omega
    rw [hc_eq, hp_eq])
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans
    (h7.trans (h8.trans h9)))))))).mono (by omega)

/-! #### Shared Subhub-Drain, `r1_2`-Crossing, Z-Turn, & `M2`/`M3` Finisher Lemmas -/

theorem sARB_01_20_step_to_00 (a : ℕ) (ha : 1 ≤ a) (ms : List ℕ) (hms : AllPos ms)
    (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, (0, 1) :: (2, 0) :: L, repP a (.r3 :: encBlocks ms (.r1 3 :: R)))
      (.sARB, (0, 0) :: L, repP (bounceOut 1 a ms).1 (.r3 :: encBlocks
        (bounceOut 1 a ms).2 R)) := by
  have h1 := (BR.of_reachesIn (universal_bounce_core ms (allPos_to_validMids hms) a ha
    ((0, 1) :: (2, 0) :: L) R)).mono (Nat.zero_le _)
  rcases ms with _ | ⟨m0, ms'⟩
  · simp only [coreOut, bounceOut, Nat.mul_one] at h1 ⊢
    have h2 := BR.of_reachesIn (sEL1_01_20_r1_4 L (repP a (.r3 :: encBlocks [] R)))
    exact (h1.trans h2).mono (by omega)
  · rcases a with _ | a'
    · omega
    · simp only [coreOut, bounceOut, Nat.add_sub_cancel] at h1 ⊢
      have h2 := BR.of_reachesIn (sEL1_01_20_r1_4 L
        (repP a' (.r3 :: encBlocks (addLast 1 (m0 :: ms')) R)))
      exact (h1.trans h2).mono (by omega)

theorem sARB_00_drain_r13 (a : ℕ) (ha : 1 ≤ a) (ms : List ℕ) (hms : AllPos ms)
    (msL : List ℕ) (c : ℕ) (R : BaseR) :
    BR 50 (.sARB, (0, 0) :: repQ c (revL msL []), repP a (.r3 :: encBlocks ms (.r1 3 :: R)))
      (.sEL1, [], .r1 2 :: encDrainTail (msL ++ [c])
        (repP ((coreOut a ms).1 + 1) (.r3 :: encBlocks (coreOut a ms).2 R))) := by
  have h1 := (BR.of_reachesIn (universal_bounce_core ms (allPos_to_validMids hms) a ha
    ((0, 0) :: repQ c (revL msL [])) R)).mono (Nat.zero_le _)
  have h2 := sEL1_00_drain_to_hub msL c (repP (coreOut a ms).1 (.r3
    :: encBlocks (coreOut a ms).2 R))
  exact (h1.trans h2).mono (by omega)

theorem subhub_r12_step1_nil (a : ℕ) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP a (.r3 :: .r1 2 :: .r1 3 :: R))
      (.sEL1, L, .r1 4 :: repP a (.r1 2 :: .r3 :: R)) := by
  have h1 := sARB_r3_r12_wrap a L (.r1 3 :: R)
  have h2 := sARB_01_bounce_r13 0 (repQ a L) R
  simp only [repCons] at h2
  have h3 := BR.of_reachesIn (sEL1_r1_4_sweep_Q a L (.r1 2 :: .r3 :: R))
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem subhub_r12_step1_cons (a m : ℕ) (ms : List ℕ) (hms : AllPos ms) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP (a + 1) (.r3 :: encBlocks ms (repP m (.r3 :: .r1 2 :: .r1 3 :: R))))
      (.sEL1, L, .r1 4 :: repP a (.r3 :: encBlocks ms (repP (m + 1) (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (a + 1) L (.r3 :: encBlocks ms
    (repP m (.r3 :: .r1 2 :: .r1 3 :: R))))
  have h2 := BR.of_reachesIn (base_sARB_r3_clean (repQ (a + 1) L)
    (encBlocks ms (repP m (.r3 :: .r1 2 :: .r1 3 :: R))))
  have h3 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (a + 1) L) (repP m
    (.r3 :: .r1 2 :: .r1 3 :: R))
  have h4 := sARB_r3_r12_wrap m (revL ms ((2, 0) :: repQ (a + 1) L)) (.r1 3 :: R)
  have h5 := sARB_01_bounce_r13 0 (repQ m (revL ms ((2, 0) :: repQ (a + 1) L))) R
  simp only [repCons] at h5
  have h6 := sEL1_r1_4_sweep_revL_step ms hms a m L (.r1 2 :: .r3 :: R)
  have h7 := BR.of_reachesIn (sEL1_r1_4_sweep_Q a L (.r3 :: encBlocks ms
    (repP (m + 1) (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem subhub_r12_step2_nil (m : ℕ) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))
      (.sEL1, L, .r1 4 :: repP m (.r3 :: repP 2 (.r3 :: R))) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (m + 2) L (.r1 2 :: .r3 :: .r1 3 :: R))
  have h2 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ m L) R)
  have h3 := BR.of_reachesIn (sEL1_r1_4_sweep_Q m L (.r3 :: repP 2 (.r3 :: R)))
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem subhub_r12_step2_cons (a m : ℕ) (ms : List ℕ) (hms : AllPos ms) (L : BaseL) (R : BaseR) :
    BR 40 (.sARB, L, repP (a + 1) (.r3 :: encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
      (.sEL1, L, .r1 4 :: repP a (.r3 :: encBlocks (ms ++ [m + 1, 2]) R)) := by
  have h1 := BR.of_reachesIn (sARB_sweep_P (a + 1) L (.r3 :: encBlocks ms
    (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h2 := BR.of_reachesIn (base_sARB_r3_clean (repQ (a + 1) L)
    (encBlocks ms (repP (m + 2) (.r1 2 :: .r3 :: .r1 3 :: R))))
  have h3 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (a + 1) L) (repP (m + 2)
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h4 := BR.of_reachesIn (sARB_sweep_P (m + 2) (revL ms ((2, 0) :: repQ (a + 1) L))
    (.r1 2 :: .r3 :: .r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_r12_r3_r13_turn (repQ m (revL ms ((2, 0) :: repQ (a + 1) L))) R)
  have h6 := sEL1_r1_4_sweep_revL_step ms hms a m L (.r3 :: repP 2 (.r3 :: R))
  have h7 : BR (37 * a) _ (.sEL1, L, .r1 4 :: repP a (.r3 :: encBlocks (ms ++ [m + 1, 2]) R)) :=
    (BR.of_reachesIn (sEL1_r1_4_sweep_Q a L (.r3 :: encBlocks ms (repP (m + 1)
      (.r3 :: repP 2 (.r3 :: R)))))).cast_dst (by
      rw [encBlocks_append]; rfl)
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).mono (by omega)

theorem sEL1_01_20_to_Z_turn_nil (c m : ℕ) (L : BaseL) (R : BaseR) :
    BR 80 (.sEL1, (0, 1) :: (2, 0) :: repQ (c + 1) L, .r1 4 :: repP m (.r1 3 :: R))
      (.sEL1, repQ c L, .r1 4 :: .r3 :: repCons (.r1 3) (m + 1) (.r1 2 :: .r3 :: R)) := by
  have h1 := BR.of_reachesIn (sEL1_01_20_r1_4 (repQ (c + 1) L) (repP m (.r1 3 :: R)))
  have h2 := BR.of_reachesIn (sARB_sweep_P (m + 2) ((0, 0) :: repQ (c + 1) L) (.r1 3 :: R))
  have h3 := BR.of_reachesIn (sARB_01_r13_entry (repQ (m + 1) ((0, 0) :: repQ (c + 1) L)) R)
  have h4 := BR.of_reachesIn (sEL1_10_sweep_Q (m + 1) ((0, 0) :: repQ (c + 1) L)
    (.r1 2 :: .r3 :: R))
  have h5 := BR.of_reachesIn (sEL1_10_00_Q_turn (repQ c L) (repCons (.r1 3) (m + 1)
    (.r1 2 :: .r3 :: R)))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).mono (by omega)

theorem sEL1_01_20_to_Z_turn_cons (c m0 m : ℕ) (ms : List ℕ) (L : BaseL) (R : BaseR) :
    BR 80 (.sEL1, (0, 1) :: (2, 0) :: repQ (c + 1) L,
        .r1 4 :: repP m0 (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R))))
      (.sEL1, repQ c L,
        .r1 4 :: .r3 :: repCons (.r1 3) (m0 + 2) (.r1 2 :: encStream ms
          (repCons (.r1 3) m (.r1 2 :: .r3 :: R)))) := by
  have h1 := BR.of_reachesIn (sEL1_01_20_r1_4 (repQ (c + 1) L)
    (repP m0 (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R)))))
  have h2 := BR.of_reachesIn (sARB_sweep_P (m0 + 2) ((0, 0) :: repQ (c + 1) L)
    (.r3 :: encBlocks ms (repP (m + 1) (.r1 3 :: R))))
  have h3 := BR.of_reachesIn (base_sARB_r3_clean (repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L))
    (encBlocks ms (repP (m + 1) (.r1 3 :: R))))
  have h4 := sARB_sweep_encBlocks ms ((2, 0) :: repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L))
    (repP (m + 1) (.r1 3 :: R))
  have h5 := BR.of_reachesIn (sARB_sweep_P (m + 1)
    (revL ms ((2, 0) :: repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L))) (.r1 3 :: R))
  have h6 := BR.of_reachesIn (sARB_01_r13_entry
    (repQ m (revL ms ((2, 0) :: repQ (m0 + 2) ((0, 0) :: repQ (c + 1) L)))) R)
  have h7 := sEL1_10_flush_revL ((m0 + 2) :: ms) m ((0, 0) :: repQ (c + 1) L) (.r1 2 :: .r3 :: R)
  have h8 := BR.of_reachesIn (sEL1_10_00_Q_turn (repQ c L)
    (encStream ((m0 + 2) :: ms) (repCons (.r1 3) m (.r1 2 :: .r3 :: R))))
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).mono
    (by omega)

theorem baseT_split_three (k : ℕ) :
    baseT (k + 2) = .r1 3 :: .r1 3 :: .r1 3 :: repCons (.r1 3) (fibB (k + 2) - 3)
      (.r1 2 :: .r3 :: baseT k) := by
  have hge := fibB_ge_three (k + 2) (by omega)
  have hsum : 3 + (fibB (k + 2) - 3) = fibB (k + 2) := by omega
  calc baseT (k + 2)
      = repCons (.r1 3) (3 + (fibB (k + 2) - 3)) (.r1 2 :: .r3 :: baseT k) := by simp only [baseT,
        hsum]
    _ = _ := by rw [repCons_add]; rfl

theorem m2_m3_hub_finish (k p c : ℕ) (ms : List ℕ) (hms : AllPos ms) (hc : 1 ≤ c) :
    BR 100 (.sEL1, [], .r1 2 :: repP p (.r3 :: encBlocks ms
        (repP (c + 1) (.r1 2 :: .r3 :: .r1 2 :: .r3 :: baseT (k + 2)))))
      (.sARB, [], repP (2 * p + ms.sum + c + fibB (k + 2) + 1)
        (.r3 :: encBlocks (ms ++ [c]) (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) := by
  rw [baseT_split_three k]
  have h1 := hub_sweep_to_arb p (c + 1) ms
    (.r1 2 :: .r3 :: .r1 2 :: .r3 :: .r1 3 :: .r1 3 :: .r1 3 :: repCons (.r1 3) (fibB (k + 2) - 3)
      (.r1 2 :: .r3 :: baseT k))
  have h2 := BR.of_reachesIn (m2_m3_halt_turn_core (repQ c (revL ((p + 1) :: ms) []))
    (repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have h3 := sEL1_00_drain_to_hub ((p + 1) :: ms) c
    (repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  simp only [List.cons_append] at h3
  have h4 := hub_drain_list (p + 1) (ms ++ [c]) (allPos_append hms ⟨hc, trivial⟩)
    (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have hge := fibB_ge_three (k + 2) (by omega)
  have hfib : fibB (k + 2) = fibB (k + 1) + fibB k + 2 := rfl
  have h5 := finish_hub_climb k (fibB (k + 2) - 3) (2 * (p + 1) + (ms ++ [c]).sum) 6
    (ms ++ [c]) (allPos_append hms ⟨hc, trivial⟩) (by omega)
  have hp_eq : 2 * (p + 1) + (ms ++ [c]).sum + (fibB (k + 2) - 3) + 2 =
      2 * p + ms.sum + c + fibB (k + 2) + 1 := by
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
  have hc_eq : 6 + (fibB (k + 2) - 3) - fibB k = fibB (k + 1) + 5 := by omega
  have h5' : BR 100 _ (.sARB, [], repP (2 * p + ms.sum + c + fibB (k + 2) + 1)
      (.r3 :: encBlocks (ms ++ [c]) (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) :=
    h5.cast_dst (by rw [hp_eq, hc_eq])
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5')))).mono (by omega)

theorem m2_m3_eq_pass2_r12 (k H p1 : ℕ) (hH : 3 ≤ H) (hp1 : 2 ≤ p1) (A : List ℕ) (hA : AllPos A) :
    BR 100 (.sEL1, [], .r1 2 :: encStreamNoEnd (H :: A)
        (repP p1 (.r2 :: .r1 2 :: repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
          (.r1 2 :: .r3 :: baseT k)))))
      (.sARB, [], repP (2 * (H + A.sum) + p1 + fibB (k + 2) - 4)
        (.r3 :: encBlocks (((H + A.sum - 1) :: H :: A) ++ [p1])
          (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) := by
  have h1 := hub_eat_stream_to_arb H (by omega) A hA p1 (by omega)
    (.r2 :: .r1 2 :: repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have h2 := BR.of_reachesIn (sARB_r2_r12_flush_entry
    (repQ p1 (revL (((H :: A).sum - 1) :: H :: A) []))
    (repP 5 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k))))
  have h3 := sEL1_10_flush_revL (((H :: A).sum - 1) :: H :: A) p1 []
    (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have h4 := BR.of_reachesIn (sEL1_10_nil_r12_exit
    (encStream (((H :: A).sum - 1) :: H :: A)
      (repCons (.r1 3) p1 (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
        (.r1 2 :: .r3 :: baseT k))))))
  have hsum : (H :: A).sum = H + A.sum := rfl
  have h4' : BR 6 _ (.sEL1, [], .r1 2 :: encStreamNoEnd ((H + A.sum - 1) :: ((H :: A) ++ [p1]))
      (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))) :=
    h4.cast_dst (by rw [hsum, encStream_eq_noEnd]; rfl)
  have h5 := hub_eat_stream_to_hub (H + A.sum - 1) (by omega) (H :: A) ⟨by omega, hA⟩ p1 hp1
    (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have hge := fibB_ge_three (k + 2) (by omega)
  have hfib : fibB (k + 2) = fibB (k + 1) + fibB k + 2 := rfl
  have hms_pos : AllPos ((H + A.sum - 1) :: ((H :: A) ++ [p1])) :=
    ⟨by omega, allPos_append ⟨by omega, hA⟩ ⟨by omega, trivial⟩⟩
  have h6 := finish_hub_climb k (fibB (k + 2) - 3) ((H + A.sum - 1) + (H :: A).sum + p1 - 2) 6
    ((H + A.sum - 1) :: ((H :: A) ++ [p1])) hms_pos (by omega)
  have hp_eq : (H + A.sum - 1) + (H :: A).sum + p1 - 2 + (fibB (k + 2) - 3) + 2 =
      2 * (H + A.sum) + p1 + fibB (k + 2) - 4 := by simp only [List.sum_cons]; omega
  have hc_eq : 6 + (fibB (k + 2) - 3) - fibB k = fibB (k + 1) + 5 := by omega
  have h6' : BR 100 _ (.sARB, [], repP (2 * (H + A.sum) + p1 + fibB (k + 2) - 4)
      (.r3 :: encBlocks (((H + A.sum - 1) :: H :: A) ++ [p1])
        (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) :=
    h6.cast_dst (by rw [hp_eq, hc_eq]; rfl)
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans h6'))))).mono (by omega)

theorem m2_m3_eq_pass2_r11 (k H p1 : ℕ) (hH : 3 ≤ H) (hp1 : 2 ≤ p1)
    (A : List ℕ) (hA : AllPos A) (ds : List ℕ) (hds : AllPos ds) (dLast : ℕ) (hdL : 1 ≤ dLast) :
    BR 100 (.sEL1, [], .r1 2 :: encStreamNoEnd (H :: A)
        (repP p1 (.r2 :: .r1 1 :: encDrainHead ds dLast
          (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k))))))
      (.sARB, [], repP (2 * (H + A.sum) + p1 + ds.sum + dLast + fibB (k + 2) - 4)
        (.r3 :: encBlocks (((H + A.sum - 1) :: H :: A) ++ [p1] ++ (ds ++ [dLast]))
          (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) := by
  have h1 := hub_eat_stream_to_arb H (by omega) A hA p1 (by omega)
    (.r2 :: .r1 1 :: encDrainHead ds dLast
      (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k))))
  have h2 := BR.of_reachesIn (sARB_r2_r11_flush_entry
    (repQ p1 (revL (((H :: A).sum - 1) :: H :: A) []))
    (encDrainHead ds dLast (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
      (.r1 2 :: .r3 :: baseT k)))))
  have h3 := sEL1_10_flush_revL (((H :: A).sum - 1) :: H :: A) p1 []
    (.r3 :: encDrainHead ds dLast (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
      (.r1 2 :: .r3 :: baseT k))))
  have h4 := BR.of_reachesIn (sEL1_10_nil_r12_exit
    (encStream (((H :: A).sum - 1) :: H :: A)
      (repCons (.r1 3) p1 (.r3 :: encDrainHead ds dLast
        (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))))))
  have hsum : (H :: A).sum = H + A.sum := rfl
  have h4' : BR 6 _ (.sEL1, [], .r1 2 :: encStreamNoEnd ((H + A.sum - 1) :: ((H :: A) ++ [p1]))
      (encDrainTail (ds ++ [dLast]) (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
        (.r1 2 :: .r3 :: baseT k))))) :=
    h4.cast_dst (by rw [hsum, encDrainHead_to_tail, encStream_eq_noEnd]; rfl)
  have h5 := hub_eat_stream_to_hub (H + A.sum - 1) (by omega) (H :: A) ⟨by omega, hA⟩ p1 hp1
    (encDrainTail (ds ++ [dLast]) (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3)
      (.r1 2 :: .r3 :: baseT k))))
  have hms1 : AllPos ((H + A.sum - 1) :: ((H :: A) ++ [p1])) :=
    ⟨by omega, allPos_append ⟨by omega, hA⟩ ⟨by omega, trivial⟩⟩
  have hds1 : AllPos (ds ++ [dLast]) := allPos_append hds ⟨hdL, trivial⟩
  have h6 := hub_drain_list_aux (ds ++ [dLast]) hds1
    ((H + A.sum - 1) + (H :: A).sum + p1 - 2) ((H + A.sum - 1) :: ((H :: A) ++ [p1])) hms1
    (repP 6 (.r3 :: repCons (.r1 3) (fibB (k + 2) - 3) (.r1 2 :: .r3 :: baseT k)))
  have hge := fibB_ge_three (k + 2) (by omega)
  have hfib : fibB (k + 2) = fibB (k + 1) + fibB k + 2 := rfl
  have h7 := finish_hub_climb k (fibB (k + 2) - 3)
    (((H + A.sum - 1) + (H :: A).sum + p1 - 2) + (ds ++ [dLast]).sum) 6
    (((H + A.sum - 1) :: ((H :: A) ++ [p1])) ++ (ds ++ [dLast])) (allPos_append hms1 hds1)
      (by omega)
  have hp_eq : ((H + A.sum - 1) + (H :: A).sum + p1 - 2) + (ds ++ [dLast]).sum + (fibB (k + 2) - 3)
    + 2 =
      2 * (H + A.sum) + p1 + ds.sum + dLast + fibB (k + 2) - 4 := by
    simp only [List.sum_cons, List.sum_append, List.sum_nil, Nat.add_zero]; omega
  have hc_eq : 6 + (fibB (k + 2) - 3) - fibB k = fibB (k + 1) + 5 := by omega
  have h7' : BR 100 _ (.sARB, [], repP (2 * (H + A.sum) + p1 + ds.sum + dLast + fibB (k + 2) - 4)
      (.r3 :: encBlocks (((H + A.sum - 1) :: H :: A) ++ [p1] ++ (ds ++ [dLast]))
        (repP (fibB (k + 1) + 5) (.r1 3 :: baseT (k + 1))))) :=
    h7.cast_dst (by rw [hp_eq, hc_eq]; rfl)
  exact (h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans (h6.trans h7')))))).mono (by omega)

end BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH
