/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.SolutionPart0

/-!
# Two-Phase `GoodBuf` Wall-Bounce Closure (`SolutionPart2`) for `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`

Proves `wall_bounce_sound`: from any `cfgHub0 default (([1] ^ a) +> (tail +> default))` with `10 ≤ a`
and arbitrary `tail : List (Fin 2)`, machine `tm` advances in `[tm]⊢⁺` to either a halting
configuration `F0` or a new `cfgHub0 default (([1] ^ a') +> (tail' +> default))` with
`(a + 3 ≤ a' ∧ tail'.length ≤ tail.length) ∨ (3 * a ≤ 2 * a' + 18 ∧ tail'.length ≤ tail.length + 14)`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD

open BusyBeaver

/-! ### 1. Basic `ListBlank` Power & Single-Step Helpers -/

private def mkCfgB (q : Fin 6) (h : Fin 2) (l r : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, l, r⟩⟩

private theorem wb_pow_add (w : List (Fin 2)) (m n : ℕ) (t : zB) :
    (w ^ (m + n)) +> t = (w ^ m) +> ((w ^ n) +> t) := by
  rw [BusyBeaver.list_pow_add, BusyBeaver.listblank_append_right_assoc]

private theorem wb_pow_succ_right (x : Fin 2) (n : ℕ) (t : zB) :
    (([x] : List (Fin 2)) ^ (n + 1)) +> t = (([x] : List (Fin 2)) ^ n) +> (x >> t) := by
  rw [wb_pow_add [x] n 1 t]; rfl

private theorem wb_pow_add2_right (x : Fin 2) (n : ℕ) (t : zB) :
    (([x] : List (Fin 2)) ^ (n + 2)) +> t = (([x] : List (Fin 2)) ^ n) +> (x >> x >> t) := by
  rw [wb_pow_add [x] n 2 t]; rfl

private theorem wb_step_right {q q' : Fin 6} {h a w : Fin 2}
    (hM : tm q h = some (some q', Stmt.write w Dir.right))
    (L R : zB) :
    step tm (mkCfgB q h L (a >> R)) = some (mkCfgB q' a (w >> L) R) := by
  simp [mkCfgB, step, hM, Tape.write, Tape.move]

private theorem wb_step_left {q q' : Fin 6} {h a w : Fin 2}
    (hM : tm q h = some (some q', Stmt.write w Dir.left))
    (L R : zB) :
    step tm (mkCfgB q h (a >> L) R) = some (mkCfgB q' a L (w >> R)) := by
  simp [mkCfgB, step, hM, Tape.write, Tape.move]

private theorem wb_halt_isNone (L R : zB) : (step tm (mkCfgB 5 0 L R)).isNone := rfl

/-! ### 2. Primitive Sweeps & Dominant-Wall Pump Rules -/

private theorem wb_sweep_B1_pairs :
    ∀ (q : ℕ) (L R : zB),
      (mkCfgB 1 1 L ((([1] : List (Fin 2)) ^ (2 * q)) +> R)) [tm]⊢*
        mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q)) +> L) R
  | 0, _, _ => ReachesStar.refl _ _
  | q + 1, L, R => by
    have hR : (([1] : List (Fin 2)) ^ (2 * (q + 1))) +> R =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> R) := by
      rw [show 2 * (q + 1) = 2 + 2 * q by omega, wb_pow_add]; rfl
    have hL : (([1] : List (Fin 2)) ^ (2 * (q + 1))) +> L =
        (([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> (1 : Fin 2) >> L) := by
      rw [show 2 * (q + 1) = 2 * q + 2 by omega, wb_pow_add2_right]
    rw [hR, hL]
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    exact wb_sweep_B1_pairs q ((1 : Fin 2) >> (1 : Fin 2) >> L) R

private theorem wb_sweep_C1_ones :
    ∀ (n : ℕ) (L R : zB),
      (mkCfgB 2 1 ((([1] : List (Fin 2)) ^ n) +> L) R) [tm]⊢*
        mkCfgB 2 1 L ((([1] : List (Fin 2)) ^ n) +> R)
  | 0, _, _ => ReachesStar.refl _ _
  | n + 1, L, R => by
    rw [wb_pow_succ_right (1 : Fin 2) n R]
    exact ReachesStar.head (wb_step_left rfl _ _) (wb_sweep_C1_ones n L ((1 : Fin 2) >> R))

private theorem wb_sweep_Hub1_ones :
    ∀ (n : ℕ) (L R : zB),
      (mkCfgB 0 1 ((([1] : List (Fin 2)) ^ n) +> L) ((1 : Fin 2) >> R)) [tm]⊢*
        mkCfgB 0 1 L ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> R))
  | 0, _, _ => ReachesStar.refl _ _
  | n + 1, L, R => by
    rw [wb_pow_succ_right (0 : Fin 2) n R]
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    exact wb_sweep_Hub1_ones n L ((0 : Fin 2) >> R)

private theorem wb_wall_C1_exit (a : ℕ) (R : zB) :
    (mkCfgB 2 1 ((([1] : List (Fin 2)) ^ a) +> default) R) [tm]⊢⁺
      mkCfgB 0 0 default ((([1] : List (Fin 2)) ^ (a + 2)) +> R) := by
  have hsw := wb_sweep_C1_ones a default R
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
    rw [BusyBeaver.zero_cons_default, BusyBeaver.zero_cons_default]
  have hR : (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +> R) =
      (([1] : List (Fin 2)) ^ (a + 2)) +> R := by
    rw [show a + 2 = 2 + a by omega, wb_pow_add]; rfl
  have hexit : (mkCfgB 2 1 default ((([1] : List (Fin 2)) ^ a) +> R)) [tm]⊢⁺
      mkCfgB 0 0 default ((([1] : List (Fin 2)) ^ (a + 2)) +> R) := by
    conv_lhs => rw [hdef]
    refine ReachesPlus.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    rw [hR]
  exact hsw.trans_plus hexit

private theorem wb_hub1_zero_step (L R : zB) :
    (mkCfgB 0 1 ((0 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [tm]⊢⁺
      mkCfgB 2 1 ((([1] : List (Fin 2)) ^ 3) +> L) ((1 : Fin 2) >> R) := by
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_wall_hub1_1_exit (a : ℕ) (R : zB) :
    (mkCfgB 0 1 ((([1] : List (Fin 2)) ^ (a + 2)) +> default) ((1 : Fin 2) >> R)) [tm]⊢⁺
      mkCfgB 0 0 default ((([1] : List (Fin 2)) ^ 6) +> ((([0] : List (Fin 2)) ^ a) +> R)) := by
  have hsw := wb_sweep_Hub1_ones (a + 2) default R
  have hdef : (default : zB) = (0 : Fin 2) >> default := BusyBeaver.zero_cons_default.symm
  have hmid : (mkCfgB 0 1 default ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (a + 2)) +> R))) [tm]⊢⁺
      mkCfgB 2 1 ((([1] : List (Fin 2)) ^ 3) +> default)
        ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ a) +> R)) := by
    conv_lhs => rw [hdef]
    exact wb_hub1_zero_step default ((([0] : List (Fin 2)) ^ a) +> R)
  have hfin := wb_wall_C1_exit 3 ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ a) +> R))
  have hR : (([1] : List (Fin 2)) ^ 5) +> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ a) +> R)) =
      (([1] : List (Fin 2)) ^ 6) +> ((([0] : List (Fin 2)) ^ a) +> R) := by
    rw [wb_pow_succ_right (1 : Fin 2) 5]
  rw [hR] at hfin
  exact (hsw.trans_plus hmid).trans hfin

private theorem wb_pumpL0_step (q : ℕ) (R : zB) :
    (mkCfgB 0 0 default
        ((([1] : List (Fin 2)) ^ (2 * q + 2)) +>
          ((([0] : List (Fin 2)) ^ 3) +>
            ((([1] : List (Fin 2)) ^ 4) +>
              ((([0] : List (Fin 2)) ^ 4) +> R))))) [tm]⊢⁺
      mkCfgB 0 0 default
        ((([1] : List (Fin 2)) ^ (2 * (q + 3) + 2)) +>
          ((([0] : List (Fin 2)) ^ 3) +>
            ((([1] : List (Fin 2)) ^ 4) +> R))) := by
  set Rtail :=
    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R
  have hR_init :
      ((([1] : List (Fin 2)) ^ (2 * q + 2)) +>
        ((([0] : List (Fin 2)) ^ 3) +>
          ((([1] : List (Fin 2)) ^ 4) +>
            ((([0] : List (Fin 2)) ^ 4) +> R)))) =
      (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> Rtail) := by
    rw [show 2 * q + 2 = 1 + (2 * q + 1) by omega, wb_pow_add,
        wb_pow_succ_right (1 : Fin 2) (2 * q)]
    rfl
  rw [hR_init]
  have h1 : (mkCfgB 0 0 default ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> Rtail))) [tm]⊢⁺
      mkCfgB 1 1 ((1 : Fin 2) >> default) ((([1] : List (Fin 2)) ^ (2 * q)) +> Rtail) :=
    ReachesPlus.single (wb_step_right rfl _ _)
  have h2 := wb_sweep_B1_pairs q ((1 : Fin 2) >> default) Rtail
  set Lq := (([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> default)
  have hmid1 : (mkCfgB 1 1 Lq Rtail) [tm]⊢*
      mkCfgB 0 1 ((([1] : List (Fin 2)) ^ 5) +> ((0 : Fin 2) >> ((1 : Fin 2) >> Lq)))
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R) := by
    dsimp only [Rtail]
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    exact ReachesStar.refl _ _
  have hsw5 := wb_sweep_Hub1_ones 5 ((0 : Fin 2) >> ((1 : Fin 2) >> Lq))
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)
  have hmid2 :
      (mkCfgB 0 1 ((0 : Fin 2) >> ((1 : Fin 2) >> Lq))
        ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 5) +>
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)))) [tm]⊢*
      mkCfgB 2 1 ((([1] : List (Fin 2)) ^ (2 * q + 5)) +> default)
        ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ 4) +> R))) := by
    have hL5 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lq =
        (([1] : List (Fin 2)) ^ (2 * q + 5)) +> default := by
      dsimp only [Lq]
      rw [show 2 * q + 5 = 4 + (2 * q + 1) by omega, wb_pow_add,
          wb_pow_succ_right (1 : Fin 2) (2 * q)]
      rfl
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    rw [hL5]
    exact ReachesStar.refl _ _
  have hexit := wb_wall_C1_exit (2 * q + 5)
    ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ 4) +> R)))
  have hRend :
      ((([1] : List (Fin 2)) ^ (2 * q + 5 + 2)) +>
        ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ 4) +> R)))) =
      ((([1] : List (Fin 2)) ^ (2 * (q + 3) + 2)) +>
        ((([0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ 4) +> R))) := by
    rw [show 2 * (q + 3) + 2 = (2 * q + 5 + 2) + 1 by omega, wb_pow_succ_right (1 : Fin 2) (2 * q + 5 + 2)]
  rw [hRend] at hexit
  exact (((h1.trans_star h2).trans_star hmid1).trans_star hsw5).trans_star (hmid2.trans_plus hexit).to_star

private theorem wb_pumpL0_iter :
    ∀ (K q : ℕ) (R : zB),
      (mkCfgB 0 0 default
          ((([1] : List (Fin 2)) ^ (2 * q + 2)) +>
            ((([0] : List (Fin 2)) ^ 3) +>
              ((([1] : List (Fin 2)) ^ 4) +>
                ((([0] : List (Fin 2)) ^ (4 * K)) +> R))))) [tm]⊢*
        mkCfgB 0 0 default
          ((([1] : List (Fin 2)) ^ (2 * (q + 3 * K) + 2)) +>
            ((([0] : List (Fin 2)) ^ 3) +>
              ((([1] : List (Fin 2)) ^ 4) +> R)))
  | 0, _, _ => ReachesStar.refl _ _
  | K + 1, q, R => by
    have h4 : (([0] : List (Fin 2)) ^ (4 * (K + 1))) +> R =
        (([0] : List (Fin 2)) ^ 4) +> ((([0] : List (Fin 2)) ^ (4 * K)) +> R) := by
      rw [show 4 * (K + 1) = 4 + 4 * K by omega, wb_pow_add]
    have hq : 2 * (q + 3 * (K + 1)) + 2 = 2 * ((q + 3) + 3 * K) + 2 := by omega
    rw [h4, hq]
    exact (wb_pumpL0_step q ((([0] : List (Fin 2)) ^ (4 * K)) +> R)).to_star.trans
      (wb_pumpL0_iter K (q + 3) R)

private theorem wb_hub0_1_6_zeros_pump (K rem : ℕ) (R : zB) :
    (mkCfgB 0 0 default
        ((([1] : List (Fin 2)) ^ 6) +> ((([0] : List (Fin 2)) ^ (4 * K + rem + 4)) +> R))) [tm]⊢⁺
      mkCfgB 0 0 default
        ((([1] : List (Fin 2)) ^ (6 * K + 6)) +>
          ((([0] : List (Fin 2)) ^ 3) +>
            ((([1] : List (Fin 2)) ^ 4) +> ((([0] : List (Fin 2)) ^ rem) +> R)))) := by
  have h0 : (([0] : List (Fin 2)) ^ (4 * K + rem + 4)) +> R =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        ((([0] : List (Fin 2)) ^ (4 * K)) +> ((([0] : List (Fin 2)) ^ rem) +> R)) := by
    rw [show 4 * K + rem + 4 = 4 + (4 * K + rem) by omega, wb_pow_add, wb_pow_add]; rfl
  rw [h0]
  set Rrem := (([0] : List (Fin 2)) ^ (4 * K)) +> ((([0] : List (Fin 2)) ^ rem) +> R)
  have h1 : (mkCfgB 0 0 default
      ((([1] : List (Fin 2)) ^ 6) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Rrem))) [tm]⊢⁺
      mkCfgB 0 1 ((([1] : List (Fin 2)) ^ 5) +> default)
        ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ 4) +> Rrem)) := by
    refine ReachesPlus.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    exact ReachesStar.refl _ _
  have h2 := wb_wall_hub1_1_exit 3 ((([1] : List (Fin 2)) ^ 4) +> Rrem)
  have h3 := wb_pumpL0_iter K 2 ((([0] : List (Fin 2)) ^ rem) +> R)
  have h6 : 2 * (2 + 3 * K) + 2 = 6 * K + 6 := by omega
  rw [h6] at h3
  exact (h1.trans h2).trans_star h3

/-! ### 3. Two-Phase `GoodBuf` Representation & Conservation Helpers -/

private def encBuf : List ℕ → ℕ → zB
  | [], A => (([1] : List (Fin 2)) ^ A) +> default
  | k :: bs, A => (([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encBuf bs A)

private def spanBuf : List ℕ → ℕ → ℕ
  | [], A => A
  | k :: bs, A => k + 1 + spanBuf bs A

private def GoodBuf : List ℕ → Prop
  | [] => True
  | x :: xs => (x = 1 ∨ 3 ≤ x) ∧ GoodBuf xs

private def WallTarget (a S : ℕ) (cfg' : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ a' tail',
      ((a + 3 ≤ a' ∧ tail'.length ≤ S) ∨
       (3 * a ≤ 2 * a' + 18 ∧ tail'.length ≤ S + 14)) ∧
      cfg' = cfgHub0 default ((([1] : List (Fin 2)) ^ a') +> (tail' +> default))) ∨
  (step tm cfg').isNone

private def splitOnes : List (Fin 2) → ℕ × List (Fin 2)
  | (1 : Fin 2) :: rest =>
    let res := splitOnes rest
    (res.1 + 1, res.2)
  | xs => (0, xs)

private theorem splitOnes_spec :
    ∀ xs : List (Fin 2),
      xs = (([1] : List (Fin 2)) ^ (splitOnes xs).1) ++ (splitOnes xs).2 ∧
      (splitOnes xs).1 + (splitOnes xs).2.length = xs.length ∧
      ((splitOnes xs).2 = [] ∨ ∃ r', (splitOnes xs).2 = 0 :: r')
  | [] => ⟨rfl, rfl, Or.inl rfl⟩
  | (0 : Fin 2) :: rest => ⟨rfl, by simp [splitOnes], Or.inr ⟨rest, rfl⟩⟩
  | (1 : Fin 2) :: rest => by
    obtain ⟨heq, hlen, hrest⟩ := splitOnes_spec rest
    refine ⟨?_, ?_, hrest⟩
    · simp only [splitOnes]
      rw [show (splitOnes rest).1 + 1 = 1 + (splitOnes rest).1 by omega,
          BusyBeaver.list_pow_add ([1] : List (Fin 2)) 1 (splitOnes rest).1]
      simp only [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, List.append_nil, List.cons_append,
        List.nil_append]
      exact congrArg (List.cons (1 : Fin 2)) heq
    · simp only [splitOnes, List.length_cons]; omega

private theorem addOnes_encBuf (m : ℕ) :
    ∀ (buf : List ℕ) (A : ℕ),
      ((([1] : List (Fin 2)) ^ m) +> encBuf buf A) =
        match buf with
        | [] => encBuf [] (A + m)
        | k :: bs => encBuf ((k + m) :: bs) A
  | [], A => by
    simp only [encBuf, ← wb_pow_add]
    rw [Nat.add_comm]
  | k :: bs, A => by
    simp only [encBuf, ← wb_pow_add]
    rw [Nat.add_comm]

/-! ### 4. Phase 2: Monotone Left Unwind (`phase2_left_unwind`, `List`-Inductive) -/

private theorem phase2_left_unwind_nil (a S : ℕ) (ha : 10 ≤ a) (A : ℕ) (R : List (Fin 2))
    (hspan : spanBuf [] A + R.length ≤ a + S + 4) (hA : a - 1 ≤ A) :
    ∃ cfg', ((mkCfgB 0 1 (encBuf [] A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg' := by
  cases R with
  | nil =>
    have hdef : ([] : List (Fin 2)) +> (default : zB) = (0 : Fin 2) >> default :=
      BusyBeaver.zero_cons_default.symm
    rw [hdef]
    exact ⟨mkCfgB 5 0 ((1 : Fin 2) >> encBuf [] A) default,
      ReachesPlus.single (wb_step_right rfl _ _), Or.inr (wb_halt_isNone _ _)⟩
  | cons b r' =>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact ⟨mkCfgB 5 0 ((1 : Fin 2) >> encBuf [] A) (r' +> default),
        ReachesPlus.single (wb_step_right rfl _ _), Or.inr (wb_halt_isNone _ _)⟩
    · simp only [encBuf, BusyBeaver.listblank_append_cons]
      set K := (A - 6) / 4
      set rem := (A - 6) % 4
      have hA_eq : A = (4 * K + rem + 4) + 2 := by omega
      have hrem : rem ≤ 3 := by omega
      rw [hA_eq]
      have h1 := wb_wall_hub1_1_exit (4 * K + rem + 4) (r' +> default)
      have h2 := wb_hub0_1_6_zeros_pump K rem (r' +> default)
      let tail' : List (Fin 2) := [0, 0, 0, 1, 1, 1, 1] ++ (([0] : List (Fin 2)) ^ rem) ++ r'
      have hR_eq :
          ((([0] : List (Fin 2)) ^ 3) +>
            ((([1] : List (Fin 2)) ^ 4) +> ((([0] : List (Fin 2)) ^ rem) +> (r' +> default)))) =
          tail' +> default := by
        dsimp only [tail']
        rw [BusyBeaver.listblank_append_right_assoc, BusyBeaver.listblank_append_right_assoc]
        rfl
      refine ⟨cfgHub0 default ((([1] : List (Fin 2)) ^ (6 * K + 6)) +> (tail' +> default)),
        ?_, Or.inl ⟨6 * K + 6, tail', Or.inr ⟨?_, ?_⟩, rfl⟩⟩
      · rw [← hR_eq]
        exact h1.trans h2
      · omega
      · dsimp only [tail']
        simp only [List.length_append, list_pow_length, List.length_cons, List.length_nil,
          spanBuf] at hspan ⊢
        omega

private theorem phase2_left_unwind_aux (a S : ℕ) (ha : 10 ≤ a) (bound : List ℕ) :
    ∀ (buf : List ℕ) (A : ℕ) (R : List (Fin 2)),
      buf.length ≤ bound.length →
      spanBuf buf A + R.length ≤ a + S + 4 →
      ((buf = [] ∧ a - 1 ≤ A) ∨
       (∃ k bs, buf = k :: bs ∧ a ≤ A ∧ GoodBuf bs ∧
         (2 ≤ k ∨ (k = 0 ∧ ∃ r', R = 1 :: 1 :: 1 :: r')))) →
      ∃ cfg', ((mkCfgB 0 1 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg' := by
  induction bound with
  | nil =>
    intro buf A R hlen hspan hinv
    rcases hinv with ⟨rfl, hA⟩ | ⟨_, _, rfl, _⟩
    · exact phase2_left_unwind_nil a S ha A R hspan hA
    · simp at hlen
  | cons _ bound' ih =>
    intro buf A R hlen hspan hinv
    rcases hinv with ⟨rfl, hA⟩ | ⟨k, bs, rfl, hA, hgood, hk⟩
    · exact phase2_left_unwind_nil a S ha A R hspan hA
    · rcases hk with hk2 | ⟨rfl, r', rfl⟩
      · -- Subcase `2 ≤ k`
        cases R with
        | nil =>
          have hdef : ([] : List (Fin 2)) +> (default : zB) = (0 : Fin 2) >> default :=
            BusyBeaver.zero_cons_default.symm
          rw [hdef]
          exact ⟨mkCfgB 5 0 ((1 : Fin 2) >> encBuf (k :: bs) A) default,
            ReachesPlus.single (wb_step_right rfl _ _), Or.inr (wb_halt_isNone _ _)⟩
        | cons b r' =>
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
          · exact ⟨mkCfgB 5 0 ((1 : Fin 2) >> encBuf (k :: bs) A) (r' +> default),
              ReachesPlus.single (wb_step_right rfl _ _), Or.inr (wb_halt_isNone _ _)⟩
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
            simp only [encBuf, BusyBeaver.listblank_append_cons]
            have hsw := wb_sweep_Hub1_ones (k' + 2) ((0 : Fin 2) >> encBuf bs A) (r' +> default)
            have h0pow : (([0] : List (Fin 2)) ^ (k' + 2)) +> (r' +> default) =
                (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)) := by
              rw [show k' + 2 = 2 + k' by omega, wb_pow_add]; rfl
            rw [h0pow] at hsw
            have hmid := wb_hub1_zero_step (encBuf bs A) ((([0] : List (Fin 2)) ^ k') +> (r' +> default))
            have hreach : (mkCfgB 0 1 ((([1] : List (Fin 2)) ^ (k' + 2)) +> ((0 : Fin 2) >> encBuf bs A))
                ((1 : Fin 2) >> (r' +> default))) [tm]⊢⁺
                mkCfgB 2 1 ((([1] : List (Fin 2)) ^ 3) +> encBuf bs A)
                  ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ k') +> (r' +> default))) :=
              hsw.trans_plus hmid
            cases bs with
            | nil =>
              have hL3 : (([1] : List (Fin 2)) ^ 3) +> encBuf [] A =
                  (([1] : List (Fin 2)) ^ (A + 3)) +> default :=
                addOnes_encBuf 3 [] A
              rw [hL3] at hreach
              have hexit := wb_wall_C1_exit (A + 3)
                ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))
              let tail' : List (Fin 2) := (([0] : List (Fin 2)) ^ k') ++ r'
              have hRend :
                  ((([1] : List (Fin 2)) ^ (A + 3 + 2)) +>
                    ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))) =
                  ((([1] : List (Fin 2)) ^ (A + 6)) +> (tail' +> default)) := by
                dsimp only [tail']
                rw [BusyBeaver.listblank_append_right_assoc,
                    show A + 6 = (A + 3 + 2) + 1 by omega, wb_pow_succ_right (1 : Fin 2) (A + 3 + 2)]
              rw [hRend] at hexit
              refine ⟨cfgHub0 default ((([1] : List (Fin 2)) ^ (A + 6)) +> (tail' +> default)),
                hreach.trans hexit, Or.inl ⟨A + 6, tail', Or.inl ⟨by omega, ?_⟩, rfl⟩⟩
              dsimp only [tail']
              simp only [List.length_append, list_pow_length, List.length_cons, List.length_nil,
                spanBuf] at hspan ⊢
              omega
            | cons x bs' =>
              rcases hgood with ⟨hx, hgood'⟩
              have hLx : (([1] : List (Fin 2)) ^ 3) +> encBuf (x :: bs') A =
                  (([1] : List (Fin 2)) ^ (x + 3)) +> ((0 : Fin 2) >> encBuf bs' A) :=
                addOnes_encBuf 3 (x :: bs') A
              rw [hLx] at hreach
              have hswC := wb_sweep_C1_ones (x + 3) ((0 : Fin 2) >> encBuf bs' A)
                ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))
              have hR4 : (([1] : List (Fin 2)) ^ (x + 3)) +>
                  ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ k') +> (r' +> default))) =
                  (([1] : List (Fin 2)) ^ (x + 4)) +> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)) := by
                rw [wb_pow_succ_right (1 : Fin 2) (x + 3)]
              rw [hR4] at hswC
              have hstepC1 : step tm (mkCfgB 2 1 ((0 : Fin 2) >> encBuf bs' A)
                  ((([1] : List (Fin 2)) ^ (x + 4)) +> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))) =
                  some (mkCfgB 2 0 (encBuf bs' A)
                    ((([1] : List (Fin 2)) ^ (x + 5)) +> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))) := by
                simpa [show x + 5 = 1 + (x + 4) by omega, wb_pow_add] using
                  wb_step_left (q := 2) (q' := 2) (h := 1) (a := 0) (w := 1) rfl
                    (encBuf bs' A) ((([1] : List (Fin 2)) ^ (x + 4)) +> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))
              let Rnext : List (Fin 2) := (([1] : List (Fin 2)) ^ (x + 6)) ++ (([0] : List (Fin 2)) ^ k') ++ r'
              have hRnext_eq :
                  (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (x + 5)) +> ((([0] : List (Fin 2)) ^ k') +> (r' +> default))) =
                  Rnext +> default := by
                dsimp only [Rnext]
                rw [BusyBeaver.listblank_append_right_assoc, BusyBeaver.listblank_append_right_assoc]
                conv_rhs => rw [show x + 6 = 1 + (x + 5) by omega, wb_pow_add]
                rfl
              have hRnext_len : Rnext.length = x + 6 + k' + r'.length := by
                dsimp only [Rnext]
                simp only [List.length_append, list_pow_length, List.length_cons, List.length_nil]
                omega
              cases bs' with
              | nil =>
                have hA1 : encBuf [] A = (1 : Fin 2) >> encBuf [] (A - 1) := by
                  simp only [encBuf]
                  conv_lhs => rw [show A = 1 + (A - 1) by omega, wb_pow_add]
                  rfl
                have hstepC0 : step tm (mkCfgB 2 0 (encBuf [] A)
                    ((([1] : List (Fin 2)) ^ (x + 5)) +> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))) =
                    some (mkCfgB 0 1 (encBuf [] (A - 1)) (Rnext +> default)) := by
                  rw [hA1, ← hRnext_eq]
                  exact wb_step_left rfl _ _
                have hto := ((hreach.trans_star hswC).trans_star
                  (ReachesStar.head hstepC1 (ReachesStar.single hstepC0)))
                have hih := ih [] (A - 1) Rnext
                  (by simp) (by simp only [spanBuf, List.length_cons] at hspan ⊢; omega)
                  (Or.inl ⟨rfl, by omega⟩)
                rcases hih with ⟨cfg', hrest, htgt⟩
                exact ⟨cfg', hto.trans hrest, htgt⟩
              | cons y bs'' =>
                rcases hgood' with ⟨hy, hgood''⟩
                have hy1 : 1 ≤ y := by omega
                have hLpop : encBuf (y :: bs'') A = (1 : Fin 2) >> encBuf ((y - 1) :: bs'') A := by
                  simp only [encBuf]
                  conv_lhs => rw [show y = 1 + (y - 1) by omega, wb_pow_add]
                  rfl
                have hstepC0 : step tm (mkCfgB 2 0 (encBuf (y :: bs'') A)
                    ((([1] : List (Fin 2)) ^ (x + 5)) +> ((([0] : List (Fin 2)) ^ k') +> (r' +> default)))) =
                    some (mkCfgB 0 1 (encBuf ((y - 1) :: bs'') A) (Rnext +> default)) := by
                  rw [hLpop, ← hRnext_eq]
                  exact wb_step_left rfl _ _
                have hto := ((hreach.trans_star hswC).trans_star
                  (ReachesStar.head hstepC1 (ReachesStar.single hstepC0)))
                have hy_cond : 2 ≤ y - 1 ∨ (y - 1 = 0 ∧ ∃ r0, Rnext = 1 :: 1 :: 1 :: r0) := by
                  rcases hy with rfl | hy3
                  · refine Or.inr ⟨rfl, (([1] : List (Fin 2)) ^ (x + 3)) ++ (([0] : List (Fin 2)) ^ k') ++ r', ?_⟩
                    dsimp only [Rnext]
                    rw [show x + 6 = 3 + (x + 3) by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 (x + 3)]
                    simp [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list]
                  · exact Or.inl (by omega)
                have hih := ih ((y - 1) :: bs'') A Rnext
                  (by simp only [List.length_cons] at hlen ⊢; omega)
                  (by simp only [spanBuf, List.length_cons] at hspan ⊢; omega)
                  (Or.inr ⟨y - 1, bs'', rfl, hA, hgood'', hy_cond⟩)
                rcases hih with ⟨cfg', hrest, htgt⟩
                exact ⟨cfg', hto.trans hrest, htgt⟩
      · -- Subcase `k = 0`, `R = 1 :: 1 :: 1 :: r'`
        have h6 : (mkCfgB 0 1 (encBuf (0 :: bs) A) ((1 :: 1 :: 1 :: r') +> default)) [tm]⊢⁺
            mkCfgB 0 1 ((([1] : List (Fin 2)) ^ 3) +> encBuf bs A) ((1 :: r') +> default) := by
          simp only [encBuf, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons]
          refine ReachesPlus.head (wb_step_right rfl _ _) ?_
          refine ReachesStar.head (wb_step_left rfl _ _) ?_
          refine ReachesStar.head (wb_step_left rfl _ _) ?_
          refine ReachesStar.head (wb_step_right rfl _ _) ?_
          refine ReachesStar.head (wb_step_right rfl _ _) ?_
          refine ReachesStar.head (wb_step_right rfl _ _) ?_
          exact ReachesStar.refl _ _
        cases bs with
        | nil =>
          have hL3 : (([1] : List (Fin 2)) ^ 3) +> encBuf [] A = encBuf [] (A + 3) :=
            addOnes_encBuf 3 [] A
          rw [hL3] at h6
          have hih := ih [] (A + 3) (1 :: r')
            (by simp) (by simp only [spanBuf, List.length_cons] at hspan ⊢; omega)
            (Or.inl ⟨rfl, by omega⟩)
          rcases hih with ⟨cfg', hrest, htgt⟩
          exact ⟨cfg', h6.trans hrest, htgt⟩
        | cons x bs' =>
          rcases hgood with ⟨_, hgood'⟩
          have hL3 : (([1] : List (Fin 2)) ^ 3) +> encBuf (x :: bs') A = encBuf ((x + 3) :: bs') A :=
            addOnes_encBuf 3 (x :: bs') A
          rw [hL3] at h6
          have hih := ih ((x + 3) :: bs') A (1 :: r')
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (by simp only [spanBuf, List.length_cons] at hspan ⊢; omega)
            (Or.inr ⟨x + 3, bs', rfl, hA, hgood', Or.inl (by omega)⟩)
          rcases hih with ⟨cfg', hrest, htgt⟩
          exact ⟨cfg', h6.trans hrest, htgt⟩

private theorem phase2_left_unwind (a S : ℕ) (ha : 10 ≤ a)
    (buf : List ℕ) (A : ℕ) (R : List (Fin 2))
    (hspan : spanBuf buf A + R.length ≤ a + S + 4)
    (hinv : (buf = [] ∧ a - 1 ≤ A) ∨
      (∃ k bs, buf = k :: bs ∧ a ≤ A ∧ GoodBuf bs ∧
        (2 ≤ k ∨ (k = 0 ∧ ∃ r', R = 1 :: 1 :: 1 :: r')))) :
    ∃ cfg', ((mkCfgB 0 1 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg' :=
  phase2_left_unwind_aux a S ha buf buf A R (le_refl _) hspan hinv

/-! ### 5. Helper: `finishAt0` Direct Exit / Phase-2 Handoff -/

private theorem wb_finishAt0_from_buf (a S : ℕ) (ha : 10 ≤ a)
    (buf : List ℕ) (A : ℕ) (r' : List (Fin 2))
    (hA : a ≤ A)
    (hbuf : buf = [] ∨ (∃ k bs, buf = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs))
    (hspan_direct : buf = [] → r'.length ≤ S)
    (hspan_p2 : buf ≠ [] → spanBuf buf A + r'.length + 1 ≤ a + S + 4) :
    ∃ cfg', ((mkCfgB 0 0 (encBuf buf A) ((0 : Fin 2) >> (r' +> default))) [tm]⊢⁺ cfg') ∧
      WallTarget a S cfg' := by
  have h2 : (mkCfgB 0 0 (encBuf buf A) ((0 : Fin 2) >> (r' +> default))) [tm]⊢⁺
      mkCfgB 2 1 (encBuf buf A) ((1 : Fin 2) >> (r' +> default)) := by
    refine ReachesPlus.head (wb_step_right rfl _ _) ?_
    refine ReachesStar.head (wb_step_left rfl _ _) ?_
    exact ReachesStar.refl _ _
  rcases hbuf with rfl | ⟨k, bs, rfl, hk1, hgood⟩
  · have hexit := wb_wall_C1_exit A ((1 : Fin 2) >> (r' +> default))
    have hRend : (([1] : List (Fin 2)) ^ (A + 2)) +> ((1 : Fin 2) >> (r' +> default)) =
        (([1] : List (Fin 2)) ^ (A + 3)) +> (r' +> default) := by
      rw [wb_pow_succ_right (1 : Fin 2) (A + 2)]
    rw [hRend] at hexit
    exact ⟨cfgHub0 default ((([1] : List (Fin 2)) ^ (A + 3)) +> (r' +> default)),
      h2.trans hexit, Or.inl ⟨A + 3, r', Or.inl ⟨by omega, hspan_direct rfl⟩, rfl⟩⟩
  · have hsp := hspan_p2 (by simp)
    simp only [encBuf] at h2
    have hswC := wb_sweep_C1_ones k ((0 : Fin 2) >> encBuf bs A) ((1 : Fin 2) >> (r' +> default))
    have hRk1 : (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (r' +> default)) =
        (([1] : List (Fin 2)) ^ (k + 1)) +> (r' +> default) := by
      rw [wb_pow_succ_right (1 : Fin 2) k]
    rw [hRk1] at hswC
    have hstepC1 : step tm (mkCfgB 2 1 ((0 : Fin 2) >> encBuf bs A)
        ((([1] : List (Fin 2)) ^ (k + 1)) +> (r' +> default))) =
        some (mkCfgB 2 0 (encBuf bs A) ((([1] : List (Fin 2)) ^ (k + 2)) +> (r' +> default))) := by
      simpa [show k + 2 = 1 + (k + 1) by omega, wb_pow_add] using
        wb_step_left (q := 2) (q' := 2) (h := 1) (a := 0) (w := 1) rfl
          (encBuf bs A) ((([1] : List (Fin 2)) ^ (k + 1)) +> (r' +> default))
    let Rnext : List (Fin 2) := (([1] : List (Fin 2)) ^ (k + 3)) ++ r'
    have hRnext_eq : (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (k + 2)) +> (r' +> default)) =
        Rnext +> default := by
      dsimp only [Rnext]
      rw [BusyBeaver.listblank_append_right_assoc]
      conv_rhs => rw [show k + 3 = 1 + (k + 2) by omega, wb_pow_add]
      rfl
    have hRnext_len : Rnext.length = k + 3 + r'.length := by
      dsimp only [Rnext]
      simp only [List.length_append, list_pow_length, List.length_cons, List.length_nil]
      omega
    cases bs with
    | nil =>
      have hA1 : encBuf [] A = (1 : Fin 2) >> encBuf [] (A - 1) := by
        simp only [encBuf]
        conv_lhs => rw [show A = 1 + (A - 1) by omega, wb_pow_add]
        rfl
      have hstepC0 : step tm (mkCfgB 2 0 (encBuf [] A)
          ((([1] : List (Fin 2)) ^ (k + 2)) +> (r' +> default))) =
          some (mkCfgB 0 1 (encBuf [] (A - 1)) (Rnext +> default)) := by
        rw [hA1, ← hRnext_eq]
        exact wb_step_left rfl _ _
      have hto := (h2.trans_star hswC).trans_star (ReachesStar.head hstepC1 (ReachesStar.single hstepC0))
      have hih := phase2_left_unwind a S ha [] (A - 1) Rnext
        (by simp only [spanBuf] at hsp ⊢; omega) (Or.inl ⟨rfl, by omega⟩)
      rcases hih with ⟨cfg', hrest, htgt⟩
      exact ⟨cfg', hto.trans hrest, htgt⟩
    | cons x bs' =>
      rcases hgood with ⟨hx, hgood'⟩
      have hLpop : encBuf (x :: bs') A = (1 : Fin 2) >> encBuf ((x - 1) :: bs') A := by
        simp only [encBuf]
        conv_lhs => rw [show x = 1 + (x - 1) by omega, wb_pow_add]
        rfl
      have hstepC0 : step tm (mkCfgB 2 0 (encBuf (x :: bs') A)
          ((([1] : List (Fin 2)) ^ (k + 2)) +> (r' +> default))) =
          some (mkCfgB 0 1 (encBuf ((x - 1) :: bs') A) (Rnext +> default)) := by
        rw [hLpop, ← hRnext_eq]
        exact wb_step_left rfl _ _
      have hto := (h2.trans_star hswC).trans_star (ReachesStar.head hstepC1 (ReachesStar.single hstepC0))
      have hx_cond : 2 ≤ x - 1 ∨ (x - 1 = 0 ∧ ∃ r0, Rnext = 1 :: 1 :: 1 :: r0) := by
        rcases hx with rfl | hx3
        · refine Or.inr ⟨rfl, (([1] : List (Fin 2)) ^ k) ++ r', ?_⟩
          dsimp only [Rnext]
          rw [show k + 3 = 3 + k by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 k]
          simp [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list]
        · exact Or.inl (by omega)
      have hih := phase2_left_unwind a S ha ((x - 1) :: bs') A Rnext
        (by simp only [spanBuf] at hsp ⊢; omega)
        (Or.inr ⟨x - 1, bs', rfl, hA, hgood', hx_cond⟩)
      rcases hih with ⟨cfg', hrest, htgt⟩
      exact ⟨cfg', hto.trans hrest, htgt⟩

/-! ### 6. Phase 1: Right Walk (`phase1_right_walk`, `List`-Inductive on `bound : List (Fin 2)`) -/

private theorem phase1_right_walk (a S : ℕ) (ha : 10 ≤ a) (bound : List (Fin 2)) :
    (∀ (buf : List ℕ) (A : ℕ) (R : List (Fin 2)),
      R.length ≤ bound.length →
      a ≤ A →
      spanBuf buf A + R.length ≤ a + S →
      (buf = [] ∨ ∃ k bs, buf = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs) →
      ∃ cfg', ((mkCfgB 0 0 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg') ∧
    (∀ (buf : List ℕ) (A : ℕ) (R : List (Fin 2)),
      R.length ≤ bound.length →
      a ≤ A →
      spanBuf buf A + R.length ≤ a + S →
      GoodBuf buf →
      ∃ cfg', ((mkCfgB 3 1 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg') := by
  induction bound with
  | nil =>
    constructor
    · intro buf A R hlen hA hspan hinv
      cases R with
      | nil =>
        have hdef : ([] : List (Fin 2)) +> (default : zB) = (0 : Fin 2) >> (([] : List (Fin 2)) +> default) :=
          BusyBeaver.zero_cons_default.symm
        rw [hdef]
        exact wb_finishAt0_from_buf a S ha buf A [] hA hinv
          (fun _ => by simp) (fun _ => by simp only [List.length_nil] at hspan ⊢; omega)
      | cons _ _ => simp at hlen
    · intro buf A R hlen hA hspan hinv
      cases R with
      | nil =>
        have hdef : ([] : List (Fin 2)) +> (default : zB) =
            (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
          simp only [BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
        rw [hdef]
        have h3 : (mkCfgB 3 1 (encBuf buf A)
            ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default)) [tm]⊢⁺
            mkCfgB 0 0 (encBuf (2 :: buf) A) ((0 : Fin 2) >> (default : zB)) := by
          simp only [encBuf]
          refine ReachesPlus.head (wb_step_right rfl _ _) ?_
          refine ReachesStar.head (wb_step_right rfl _ _) ?_
          refine ReachesStar.head (wb_step_right rfl _ _) ?_
          exact ReachesStar.refl _ _
        have hfin := wb_finishAt0_from_buf a S ha (2 :: buf) A [] hA
          (Or.inr ⟨2, buf, rfl, by omega, hinv⟩) (by simp)
          (fun _ => by simp only [spanBuf, List.length_nil] at hspan ⊢; omega)
        rcases hfin with ⟨cfg', hrest, htgt⟩
        exact ⟨cfg', h3.trans hrest, htgt⟩
      | cons _ _ => simp at hlen
  | cons _ bound' ih =>
    have h_hub0 :
        ∀ (buf : List ℕ) (A : ℕ) (R : List (Fin 2)),
          R.length ≤ bound'.length + 1 →
          a ≤ A →
          spanBuf buf A + R.length ≤ a + S →
          (buf = [] ∨ ∃ k bs, buf = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs) →
          ∃ cfg', ((mkCfgB 0 0 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg' := by
      intro buf A R hlen hA hspan hinv
      cases R with
      | nil =>
        have hdef : ([] : List (Fin 2)) +> (default : zB) = (0 : Fin 2) >> (([] : List (Fin 2)) +> default) :=
          BusyBeaver.zero_cons_default.symm
        rw [hdef]
        exact wb_finishAt0_from_buf a S ha buf A [] hA hinv
          (fun _ => by simp) (fun _ => by simp only [List.length_nil] at hspan ⊢; omega)
      | cons b0 r0 =>
        rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl
        · -- `R = 0 :: r0` → `finishAt0`
          simp only [BusyBeaver.listblank_append_cons]
          exact wb_finishAt0_from_buf a S ha buf A r0 hA hinv
            (fun hnil => by subst hnil; simp only [spanBuf, List.length_cons] at hspan; omega)
            (fun _ => by simp only [List.length_cons] at hspan; omega)
        · -- `R = 1 :: r0`: split leading ones via `splitOnes (1 :: r0)`
          obtain ⟨heq1, hlen1, hrest1⟩ := splitOnes_spec (1 :: r0)
          set c := (splitOnes (1 :: r0)).1
          set rest := (splitOnes (1 :: r0)).2
          have hc1 : 1 ≤ c := by simp [c, splitOnes]
          set q := (c - 1) / 2
          set rem := (c - 1) % 2
          have hc_eq : c = 1 + 2 * q + rem := by omega
          have hR_split : ((1 : Fin 2) :: r0) +> (default : zB) =
              (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +>
                ((([1] : List (Fin 2)) ^ rem) +> (rest +> default))) := by
            rw [heq1, BusyBeaver.listblank_append_right_assoc, hc_eq,
                wb_pow_add [1] (1 + 2 * q) rem, wb_pow_add [1] 1 (2 * q)]
            rfl
          rw [hR_split]
          have h_in : (mkCfgB 0 0 (encBuf buf A)
              ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +>
                ((([1] : List (Fin 2)) ^ rem) +> (rest +> default))))) [tm]⊢⁺
              mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A)
                ((([1] : List (Fin 2)) ^ rem) +> (rest +> default)) := by
            have h1 := ReachesPlus.single (wb_step_right (q := 0) (q' := 1) (h := 0) (a := 1) (w := 1) rfl
              (encBuf buf A) ((([1] : List (Fin 2)) ^ (2 * q)) +>
                ((([1] : List (Fin 2)) ^ rem) +> (rest +> default))))
            have h2 := wb_sweep_B1_pairs q ((1 : Fin 2) >> encBuf buf A)
              ((([1] : List (Fin 2)) ^ rem) +> (rest +> default))
            rw [wb_pow_succ_right (1 : Fin 2) (2 * q) (encBuf buf A)]
            exact h1.trans_star h2
          rcases Nat.mod_two_eq_zero_or_one (c - 1) with hrem0 | hrem1
          · -- `rem = 0` (`c = 2 * q + 1`)
            have hrem_eq : rem = 0 := hrem0
            rw [hrem_eq] at h_in ⊢
            simp only [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at h_in ⊢
            let buf3 : List ℕ := match buf with | [] => [] | k :: bs => (k + (2 * q + 3)) :: bs
            let A3 : ℕ := match buf with | [] => A + (2 * q + 3) | _ :: _ => A
            have hL3 : (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A) =
                encBuf buf3 A3 := by
              have hadd := addOnes_encBuf (2 * q + 3) buf A
              have h23 : (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A) =
                  (([1] : List (Fin 2)) ^ (2 * q + 3)) +> encBuf buf A := by
                conv_rhs => rw [show 2 * q + 3 = 2 + (2 * q + 1) by omega, wb_pow_add]
                rfl
              rw [h23, hadd]
              cases buf <;> rfl
            have hA3 : a ≤ A3 := by cases buf <;> dsimp only [A3] <;> omega
            have hspan3 : spanBuf buf3 A3 = spanBuf buf A + (2 * q + 3) := by
              cases buf with
              | nil => rfl
              | cons k bs => simp only [buf3, A3, spanBuf]; omega
            have hbuf3_hub0 : buf3 = [] ∨ ∃ k bs, buf3 = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs := by
              rcases hinv with rfl | ⟨k, bs, rfl, hk1, hgood⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨k + (2 * q + 3), bs, rfl, by omega, hgood⟩
            rcases hrest1 with hrest_nil | ⟨r1, hrest_cons⟩
            · -- `rest = []`: `0, 0` from `default`, then `finishAt0` on `0 >> default`
              rw [hrest_nil] at h_in ⊢
              have hdef3 : ([] : List (Fin 2)) +> (default : zB) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
                simp only [BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
              have h2 : (mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A)
                  (([] : List (Fin 2)) +> default)) [tm]⊢*
                  mkCfgB 0 0 (encBuf buf3 A3) ((0 : Fin 2) >> (default : zB)) := by
                rw [hdef3]
                refine ReachesStar.head (wb_step_right rfl _ _) ?_
                refine ReachesStar.head (wb_step_right rfl _ _) ?_
                rw [hL3]
              have hfin := wb_finishAt0_from_buf a S ha buf3 A3 [] hA3 hbuf3_hub0
                (fun _ => by simp)
                (fun _ => by
                  have : rest.length = 0 := by rw [hrest_nil]; rfl
                  simp only [List.length_nil]; omega)
              rcases hfin with ⟨cfg', hrest, htgt⟩
              exact ⟨cfg', (h_in.trans_star h2).trans hrest, htgt⟩
            · -- `rest = 0 :: r1`
              rw [hrest_cons] at h_in ⊢
              cases r1 with
              | nil =>
                have hdef2 : ([0] : List (Fin 2)) +> (default : zB) =
                    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
                  simp only [BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil,
                    BusyBeaver.zero_cons_default]
                have h2 : (mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A)
                    (([0] : List (Fin 2)) +> default)) [tm]⊢*
                    mkCfgB 0 0 (encBuf buf3 A3) ((0 : Fin 2) >> (default : zB)) := by
                  rw [hdef2]
                  refine ReachesStar.head (wb_step_right rfl _ _) ?_
                  refine ReachesStar.head (wb_step_right rfl _ _) ?_
                  rw [hL3]
                have hfin := wb_finishAt0_from_buf a S ha buf3 A3 [] hA3 hbuf3_hub0
                  (fun _ => by simp)
                  (fun _ => by
                    have : rest.length = 1 := by rw [hrest_cons]; rfl
                    simp only [List.length_nil]; omega)
                rcases hfin with ⟨cfg', hrest, htgt⟩
                exact ⟨cfg', (h_in.trans_star h2).trans hrest, htgt⟩
              | cons b2 r2 =>
                have hr_len : rest.length = r2.length + 2 := by rw [hrest_cons]; rfl
                rcases (show b2 = 0 ∨ b2 = 1 by omega) with rfl | rfl
                · -- `rest = 0 :: 0 :: r2` → stays in `hub0` with strictly shorter `r2`!
                  have h2 : (mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A)
                      (((0 : Fin 2) :: 0 :: r2) +> default)) [tm]⊢*
                      mkCfgB 0 0 (encBuf buf3 A3) (r2 +> default) := by
                    simp only [BusyBeaver.listblank_append_cons]
                    refine ReachesStar.head (wb_step_right rfl _ _) ?_
                    refine ReachesStar.head (wb_step_right rfl _ _) ?_
                    rw [hL3]
                  have hih := ih.1 buf3 A3 r2 (by omega) hA3 (by omega) hbuf3_hub0
                  rcases hih with ⟨cfg', hrest, htgt⟩
                  exact ⟨cfg', (h_in.trans_star h2).trans hrest, htgt⟩
                · -- `rest = 0 :: 1 :: r2` → hand-off to `phase2_left_unwind`!
                  have h2 : (mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A)
                      (((0 : Fin 2) :: 1 :: r2) +> default)) [tm]⊢*
                      mkCfgB 0 1 (encBuf buf3 A3) (r2 +> default) := by
                    simp only [BusyBeaver.listblank_append_cons]
                    refine ReachesStar.head (wb_step_right rfl _ _) ?_
                    refine ReachesStar.head (wb_step_right rfl _ _) ?_
                    rw [hL3]
                  have hbuf3_p2 : (buf3 = [] ∧ a - 1 ≤ A3) ∨
                      (∃ k bs, buf3 = k :: bs ∧ a ≤ A3 ∧ GoodBuf bs ∧
                        (2 ≤ k ∨ (k = 0 ∧ ∃ r', r2 = 1 :: 1 :: 1 :: r'))) := by
                    rcases hinv with rfl | ⟨k, bs, rfl, hk1, hgood⟩
                    · exact Or.inl ⟨rfl, by dsimp only [A3]; omega⟩
                    · exact Or.inr ⟨k + (2 * q + 3), bs, rfl, hA3, hgood, Or.inl (by omega)⟩
                  have hih := phase2_left_unwind a S ha buf3 A3 r2 (by omega) hbuf3_p2
                  rcases hih with ⟨cfg', hrest, htgt⟩
                  exact ⟨cfg', (h_in.trans_star h2).trans hrest, htgt⟩
          · -- `rem = 1` (`c = 2 * q + 2`) → enters `modeD1` with `GoodBuf` restored!
            have hrem_eq : rem = 1 := hrem1
            rw [hrem_eq] at h_in ⊢
            let buf2 : List ℕ := match buf with | [] => [] | k :: bs => (k + (2 * q + 2)) :: bs
            let A2 : ℕ := match buf with | [] => A + (2 * q + 2) | _ :: _ => A
            have hL2 : (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A) =
                encBuf buf2 A2 := by
              have hadd := addOnes_encBuf (2 * q + 2) buf A
              have h22 : (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A) =
                  (([1] : List (Fin 2)) ^ (2 * q + 2)) +> encBuf buf A := by
                conv_rhs => rw [show 2 * q + 2 = 1 + (2 * q + 1) by omega, wb_pow_add]
                rfl
              rw [h22, hadd]
              cases buf <;> rfl
            have h1 : (mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> encBuf buf A)
                ((([1] : List (Fin 2)) ^ 1) +> (rest +> default))) [tm]⊢*
                mkCfgB 3 1 (encBuf buf2 A2) (rest +> default) := by
              have h1r : (([1] : List (Fin 2)) ^ 1) +> (rest +> default) =
                  (1 : Fin 2) >> (rest +> default) := rfl
              rw [h1r]
              refine ReachesStar.head (wb_step_right rfl _ _) ?_
              rw [hL2]
            have hA2 : a ≤ A2 := by cases buf <;> dsimp only [A2] <;> omega
            have hspan2 : spanBuf buf2 A2 = spanBuf buf A + (2 * q + 2) := by
              cases buf with
              | nil => rfl
              | cons k bs => simp only [buf2, A2, spanBuf]; omega
            have hgood2 : GoodBuf buf2 := by
              rcases hinv with rfl | ⟨k, bs, rfl, hk1, hgood⟩
              · trivial
              · exact ⟨Or.inr (by omega), hgood⟩
            have hih := ih.2 buf2 A2 rest (by omega) hA2 (by omega) hgood2
            rcases hih with ⟨cfg', hrest, htgt⟩
            exact ⟨cfg', (h_in.trans_star h1).trans hrest, htgt⟩
    refine ⟨h_hub0, ?_⟩
    intro buf A R hlen hA hspan hinv
    cases R with
    | nil =>
      -- `R = []`: reads `0, 0, 0` from `default`, then `finishAt0` on `0 >> default`
      have hdef : ([] : List (Fin 2)) +> (default : zB) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
        simp only [BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
      rw [hdef]
      have h3 : (mkCfgB 3 1 (encBuf buf A)
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default)) [tm]⊢⁺
          mkCfgB 0 0 (encBuf (2 :: buf) A) ((0 : Fin 2) >> (default : zB)) := by
        simp only [encBuf]
        refine ReachesPlus.head (wb_step_right rfl _ _) ?_
        refine ReachesStar.head (wb_step_right rfl _ _) ?_
        refine ReachesStar.head (wb_step_right rfl _ _) ?_
        exact ReachesStar.refl _ _
      have hfin := wb_finishAt0_from_buf a S ha (2 :: buf) A [] hA
        (Or.inr ⟨2, buf, rfl, by omega, hinv⟩) (by simp)
        (fun _ => by simp only [spanBuf, List.length_nil] at hspan ⊢; omega)
      rcases hfin with ⟨cfg', hrest, htgt⟩
      exact ⟨cfg', h3.trans hrest, htgt⟩
    | cons b0 r0 =>
      rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl
      · -- `R = 0 :: r0`
        cases r0 with
        | nil =>
          have hdef : ([0] : List (Fin 2)) +> (default : zB) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
            simp only [BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil,
              BusyBeaver.zero_cons_default]
          rw [hdef]
          have h3 : (mkCfgB 3 1 (encBuf buf A)
              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default)) [tm]⊢⁺
              mkCfgB 0 0 (encBuf (2 :: buf) A) ((0 : Fin 2) >> (default : zB)) := by
            simp only [encBuf]
            refine ReachesPlus.head (wb_step_right rfl _ _) ?_
            refine ReachesStar.head (wb_step_right rfl _ _) ?_
            refine ReachesStar.head (wb_step_right rfl _ _) ?_
            exact ReachesStar.refl _ _
          have hfin := wb_finishAt0_from_buf a S ha (2 :: buf) A [] hA
            (Or.inr ⟨2, buf, rfl, by omega, hinv⟩) (by simp)
            (fun _ => by simp only [spanBuf, List.length_cons, List.length_nil] at hspan ⊢; omega)
          rcases hfin with ⟨cfg', hrest, htgt⟩
          exact ⟨cfg', h3.trans hrest, htgt⟩
        | cons b1 r1 =>
          rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl
          · -- `R = 0 :: 0 :: r1`
            cases r1 with
            | nil =>
              have hdef : ([0, 0] : List (Fin 2)) +> (default : zB) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
                simp only [BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil,
                  BusyBeaver.zero_cons_default]
              rw [hdef]
              have h3 : (mkCfgB 3 1 (encBuf buf A)
                  ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default)) [tm]⊢⁺
                  mkCfgB 0 0 (encBuf (2 :: buf) A) ((0 : Fin 2) >> (default : zB)) := by
                simp only [encBuf]
                refine ReachesPlus.head (wb_step_right rfl _ _) ?_
                refine ReachesStar.head (wb_step_right rfl _ _) ?_
                refine ReachesStar.head (wb_step_right rfl _ _) ?_
                exact ReachesStar.refl _ _
              have hfin := wb_finishAt0_from_buf a S ha (2 :: buf) A [] hA
                (Or.inr ⟨2, buf, rfl, by omega, hinv⟩) (by simp)
                (fun _ => by simp only [spanBuf, List.length_cons, List.length_nil] at hspan ⊢; omega)
              rcases hfin with ⟨cfg', hrest, htgt⟩
              exact ⟨cfg', h3.trans hrest, htgt⟩
            | cons b2 r2 =>
              rcases (show b2 = 0 ∨ b2 = 1 by omega) with rfl | rfl
              · -- `R = 0 :: 0 :: 0 :: r2`
                have h3 : (mkCfgB 3 1 (encBuf buf A) (((0 : Fin 2) :: 0 :: 0 :: r2) +> default)) [tm]⊢⁺
                    mkCfgB 0 0 (encBuf (2 :: buf) A) (r2 +> default) := by
                  simp only [encBuf, BusyBeaver.listblank_append_cons]
                  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
                  refine ReachesStar.head (wb_step_right rfl _ _) ?_
                  refine ReachesStar.head (wb_step_right rfl _ _) ?_
                  exact ReachesStar.refl _ _
                have hih := ih.1 (2 :: buf) A r2
                  (by simp only [List.length_cons] at hlen ⊢; omega) hA
                  (by simp only [spanBuf, List.length_cons] at hspan ⊢; omega)
                  (Or.inr ⟨2, buf, rfl, by omega, hinv⟩)
                rcases hih with ⟨cfg', hrest, htgt⟩
                exact ⟨cfg', h3.trans hrest, htgt⟩
              · -- `R = 0 :: 0 :: 1 :: r2` → hand-off to `phase2_left_unwind`
                have h3 : (mkCfgB 3 1 (encBuf buf A) (((0 : Fin 2) :: 0 :: 1 :: r2) +> default)) [tm]⊢⁺
                    mkCfgB 0 1 (encBuf (2 :: buf) A) (r2 +> default) := by
                  simp only [encBuf, BusyBeaver.listblank_append_cons]
                  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
                  refine ReachesStar.head (wb_step_right rfl _ _) ?_
                  refine ReachesStar.head (wb_step_right rfl _ _) ?_
                  exact ReachesStar.refl _ _
                have hih := phase2_left_unwind a S ha (2 :: buf) A r2
                  (by simp only [spanBuf, List.length_cons] at hspan ⊢; omega)
                  (Or.inr ⟨2, buf, rfl, hA, hinv, Or.inl (by omega)⟩)
                rcases hih with ⟨cfg', hrest, htgt⟩
                exact ⟨cfg', h3.trans hrest, htgt⟩
          · -- `R = 0 :: 1 :: r1`
            have h2 : (mkCfgB 3 1 (encBuf buf A) (((0 : Fin 2) :: 1 :: r1) +> default)) [tm]⊢⁺
                mkCfgB 3 1 (encBuf (1 :: buf) A) (r1 +> default) := by
              simp only [encBuf, BusyBeaver.listblank_append_cons]
              refine ReachesPlus.head (wb_step_right rfl _ _) ?_
              refine ReachesStar.head (wb_step_right rfl _ _) ?_
              exact ReachesStar.refl _ _
            have hih := ih.2 (1 :: buf) A r1
              (by simp only [List.length_cons] at hlen ⊢; omega) hA
              (by simp only [spanBuf, List.length_cons] at hspan ⊢; omega)
              ⟨Or.inl rfl, hinv⟩
            rcases hih with ⟨cfg', hrest, htgt⟩
            exact ⟨cfg', h2.trans hrest, htgt⟩
      · -- `R = 1 :: r0` → 2 steps into `hub0`
        have h2 : (mkCfgB 3 1 (encBuf buf A) (((1 : Fin 2) :: r0) +> default)) [tm]⊢⁺
            mkCfgB 0 0 (encBuf buf A) (((1 : Fin 2) :: r0) +> default) := by
          simp only [BusyBeaver.listblank_append_cons]
          refine ReachesPlus.head (wb_step_right rfl _ _) ?_
          refine ReachesStar.head (wb_step_left rfl _ _) ?_
          exact ReachesStar.refl _ _
        have hbuf_hub0 : buf = [] ∨ ∃ k bs, buf = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs := by
          cases buf with
          | nil => exact Or.inl rfl
          | cons k bs =>
            rcases hinv with ⟨hk, hgood⟩
            exact Or.inr ⟨k, bs, rfl, by omega, hgood⟩
        have hih := h_hub0 buf A (1 :: r0) hlen hA hspan hbuf_hub0
        rcases hih with ⟨cfg', hrest, htgt⟩
        exact ⟨cfg', h2.trans hrest, htgt⟩

/-! ### 7. Main Exported Theorem: `wall_bounce_sound` -/

/-- Universal Dominant-Wall Closure for `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` (invariant-agnostic). -/
theorem wall_bounce_sound (a : ℕ) (tail : List (Fin 2)) (ha : 10 ≤ a) :
    ∃ cfg', ((cfgHub0 default ((([1] : List (Fin 2)) ^ a) +> (tail +> default))) [tm]⊢⁺ cfg') ∧
      ((∃ a' tail',
          ((a + 3 ≤ a' ∧ tail'.length ≤ tail.length) ∨
           (3 * a ≤ 2 * a' + 18 ∧ tail'.length ≤ tail.length + 14)) ∧
          cfg' = cfgHub0 default ((([1] : List (Fin 2)) ^ a') +> (tail' +> default))) ∨
       (step tm cfg').isNone) := by
  let S := tail.length
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · -- Even `a = 2 * q + 2` (`q ≥ 4`)
    set q := (a - 2) / 2
    have ha_eq : a = 2 * q + 2 := by omega
    have hR : (([1] : List (Fin 2)) ^ a) +> (tail +> default) =
        (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> (tail +> default))) := by
      rw [ha_eq, show 2 * q + 2 = 1 + (2 * q + 1) by omega, wb_pow_add,
          wb_pow_succ_right (1 : Fin 2) (2 * q)]
      rfl
    have h_enter : (cfgHub0 default ((([1] : List (Fin 2)) ^ a) +> (tail +> default))) [tm]⊢⁺
        mkCfgB 3 1 (encBuf [] a) (tail +> default) := by
      rw [hR]
      have h1 : (cfgHub0 default ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +>
          ((1 : Fin 2) >> (tail +> default))))) [tm]⊢⁺
          mkCfgB 1 1 ((1 : Fin 2) >> default)
            ((([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> (tail +> default))) :=
        ReachesPlus.single (wb_step_right (q := 0) (q' := 1) (h := 0) (a := 1) (w := 1) rfl _ _)
      have h2 := wb_sweep_B1_pairs q ((1 : Fin 2) >> default) ((1 : Fin 2) >> (tail +> default))
      have h3 : (mkCfgB 1 1 ((([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> default))
          ((1 : Fin 2) >> (tail +> default))) [tm]⊢*
          mkCfgB 3 1 (encBuf [] a) (tail +> default) := by
        refine ReachesStar.head (wb_step_right rfl _ _) ?_
        have hLa : (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> default)) =
            encBuf [] a := by
          simp only [encBuf]
          rw [ha_eq, show 2 * q + 2 = 1 + (2 * q + 1) by omega, wb_pow_add,
              wb_pow_succ_right (1 : Fin 2) (2 * q)]
          rfl
        rw [hLa]
      exact (h1.trans_star h2).trans_star h3
    have hih := (phase1_right_walk a S ha tail).2 [] a tail
      (le_refl _) (le_refl a) (by simp [spanBuf, S]) trivial
    rcases hih with ⟨cfg', hrest, htgt⟩
    exact ⟨cfg', h_enter.trans hrest, htgt⟩
  · -- Odd `a = 2 * q + 1` (`q ≥ 4`)
    set q := (a - 1) / 2
    have ha_eq : a = 2 * q + 1 := by omega
    have hR : (([1] : List (Fin 2)) ^ a) +> (tail +> default) =
        (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> (tail +> default)) := by
      rw [ha_eq, show 2 * q + 1 = 1 + 2 * q by omega, wb_pow_add]; rfl
    have h_enter : (cfgHub0 default ((([1] : List (Fin 2)) ^ a) +> (tail +> default))) [tm]⊢⁺
        mkCfgB 1 1 (encBuf [] a) (tail +> default) := by
      rw [hR]
      have h1 : (cfgHub0 default ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> (tail +> default)))) [tm]⊢⁺
          mkCfgB 1 1 ((1 : Fin 2) >> default) ((([1] : List (Fin 2)) ^ (2 * q)) +> (tail +> default)) :=
        ReachesPlus.single (wb_step_right (q := 0) (q' := 1) (h := 0) (a := 1) (w := 1) rfl _ _)
      have h2 := wb_sweep_B1_pairs q ((1 : Fin 2) >> default) (tail +> default)
      have hLa : (([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> default) = encBuf [] a := by
        simp only [encBuf]
        rw [ha_eq, wb_pow_succ_right (1 : Fin 2) (2 * q)]
      rw [hLa] at h2
      exact h1.trans_star h2
    have hL1 : (1 : Fin 2) >> encBuf [] a = encBuf [] (a + 1) := by
      simp only [encBuf]
      rw [show a + 1 = 1 + a by omega, wb_pow_add]; rfl
    have hL2 : (1 : Fin 2) >> (1 : Fin 2) >> encBuf [] a = encBuf [] (a + 2) := by
      simp only [encBuf]
      rw [show a + 2 = 2 + a by omega, wb_pow_add]; rfl
    cases tail with
    | nil =>
      have hdef : ([] : List (Fin 2)) +> (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
        simp only [BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
      have h2 : (mkCfgB 1 1 (encBuf [] a) (([] : List (Fin 2)) +> default)) [tm]⊢*
          mkCfgB 0 0 (encBuf [] (a + 2)) ((0 : Fin 2) >> (default : zB)) := by
        rw [hdef]
        refine ReachesStar.head (wb_step_right rfl _ _) ?_
        refine ReachesStar.head (wb_step_right rfl _ _) ?_
        rw [hL2]
      have hfin := wb_finishAt0_from_buf a 0 ha [] (a + 2) [] (by omega) (Or.inl rfl)
        (fun _ => by simp) (fun h => absurd rfl h)
      rcases hfin with ⟨cfg', hrest, htgt⟩
      exact ⟨cfg', (h_enter.trans_star h2).trans hrest, htgt⟩
    | cons b0 t0 =>
      rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl
      · -- `tail = 0 :: t0`
        cases t0 with
        | nil =>
          have hdef : ([0] : List (Fin 2)) +> (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
            simp only [BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
          have h2 : (mkCfgB 1 1 (encBuf [] a) (([0] : List (Fin 2)) +> default)) [tm]⊢*
              mkCfgB 0 0 (encBuf [] (a + 2)) ((0 : Fin 2) >> (default : zB)) := by
            rw [hdef]
            refine ReachesStar.head (wb_step_right rfl _ _) ?_
            refine ReachesStar.head (wb_step_right rfl _ _) ?_
            rw [hL2]
          have hfin := wb_finishAt0_from_buf a 1 ha [] (a + 2) [] (by omega) (Or.inl rfl)
            (fun _ => by simp) (fun h => absurd rfl h)
          rcases hfin with ⟨cfg', hrest, htgt⟩
          exact ⟨cfg', (h_enter.trans_star h2).trans hrest, htgt⟩
        | cons b1 t1 =>
          rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl
          · -- `tail = 0 :: 0 :: t1` → `hub0 (encBuf [] (a + 2)) (t1 +> default)`
            have h2 : (mkCfgB 1 1 (encBuf [] a) (((0 : Fin 2) :: 0 :: t1) +> default)) [tm]⊢*
                mkCfgB 0 0 (encBuf [] (a + 2)) (t1 +> default) := by
              simp only [BusyBeaver.listblank_append_cons]
              refine ReachesStar.head (wb_step_right rfl _ _) ?_
              refine ReachesStar.head (wb_step_right rfl _ _) ?_
              rw [hL2]
            have hih := (phase1_right_walk a (t1.length + 2) ha t1).1 [] (a + 2) t1
              (le_refl _) (by omega) (by simp [spanBuf]; omega) (Or.inl rfl)
            rcases hih with ⟨cfg', hrest, htgt⟩
            exact ⟨cfg', (h_enter.trans_star h2).trans hrest, htgt⟩
          · -- `tail = 0 :: 1 :: t1` → hand-off to `phase2_left_unwind`
            have h2 : (mkCfgB 1 1 (encBuf [] a) (((0 : Fin 2) :: 1 :: t1) +> default)) [tm]⊢*
                mkCfgB 0 1 (encBuf [] (a + 2)) (t1 +> default) := by
              simp only [BusyBeaver.listblank_append_cons]
              refine ReachesStar.head (wb_step_right rfl _ _) ?_
              refine ReachesStar.head (wb_step_right rfl _ _) ?_
              rw [hL2]
            have hih := phase2_left_unwind a (t1.length + 2) ha [] (a + 2) t1
              (by simp [spanBuf]; omega) (Or.inl ⟨rfl, by omega⟩)
            rcases hih with ⟨cfg', hrest, htgt⟩
            exact ⟨cfg', (h_enter.trans_star h2).trans hrest, htgt⟩
      · -- `tail = 1 :: t0` → `modeD1 (encBuf [] (a + 1)) (t0 +> default)`
        have h1 : (mkCfgB 1 1 (encBuf [] a) (((1 : Fin 2) :: t0) +> default)) [tm]⊢*
            mkCfgB 3 1 (encBuf [] (a + 1)) (t0 +> default) := by
          simp only [BusyBeaver.listblank_append_cons]
          refine ReachesStar.head (wb_step_right rfl _ _) ?_
          rw [hL1]
        have hih := (phase1_right_walk a (t0.length + 1) ha t0).2 [] (a + 1) t0
          (le_refl _) (by omega) (by simp [spanBuf]; omega) trivial
        rcases hih with ⟨cfg', hrest, htgt⟩
        exact ⟨cfg', (h_enter.trans_star h1).trans hrest, htgt⟩

end BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD
