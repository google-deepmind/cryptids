/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA.SolutionPart0

/-!
# Structural-Induction Reflection & Dominant-Wall Bounce (`SolutionPart2`) for `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`

Proves `reflect_sound` over the closed 3-state subsystem `{B, C, D}` (`q ∈ {1, 2, 3}`) via outer
`Nat` induction on `r ≥ runs1 L` and inner structural `List.rec` induction (`reflect_list_step`)
over arbitrary `L : List (Fin 2)` using `tailWStar L = L.length + 8 * runs1 L + (if runs1 L = 0 then 8 else 0)`,
then composes it with the `8`-step wall shift, right-wall `A`/`B` bounces, `1^2 ++ 0^8` bootstrap,
and `drain_4` (`0^4 ↦ 1^6`) pump to prove `wall_bounce_sound` and `segmented_step_sound_tm`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA

open BusyBeaver

/-! ### 1. Basic `ListBlank` & Single-Step Helpers -/

private def mkCfgB (q : Fin 6) (h : Fin 2) (l r : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, l, r⟩⟩

private def enterCfg (q : Fin 6) (L : List (Fin 2)) (R : zB) : Cfg (Fin 2) (Fin 6) :=
  match L with
  | [] => mkCfgB q 0 default R
  | b :: rest => mkCfgB q b (rest +> default) R

private theorem wb_pow_add (w : List (Fin 2)) (m n : ℕ) (t : zB) :
    (w ^ (m + n)) +> t = (w ^ m) +> ((w ^ n) +> t) := by
  rw [BusyBeaver.list_pow_add, BusyBeaver.listblank_append_right_assoc]

private theorem wb_pow_succ_right (x : Fin 2) (n : ℕ) (t : zB) :
    (([x] : List (Fin 2)) ^ (n + 1)) +> t = (([x] : List (Fin 2)) ^ n) +> (x >> t) := by
  rw [wb_pow_add [x] n 1 t]; rfl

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

private theorem wb_step_left_list {q q' : Fin 6} {h w : Fin 2}
    (hM : tm q h = some (some q', Stmt.write w Dir.left))
    (L : List (Fin 2)) (R : zB) :
    step tm (mkCfgB q h (L +> default) R) = some (enterCfg q' L (w >> R)) := by
  cases L with
  | nil =>
    have hdef : ([] : List (Fin 2)) +> (default : zB) = (0 : Fin 2) >> default := by
      simp only [BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
    rw [hdef]
    exact wb_step_left hM default R
  | cons b rest =>
    rw [BusyBeaver.listblank_append_cons]
    exact wb_step_left hM (rest +> default) R

private theorem wb_halt_isNone (L R : zB) : (step tm (mkCfgB 4 0 L R)).isNone := rfl

/-! ### 2. `runs1` & `tailWStar` Arithmetic Lemmas -/

private theorem runs1_cons_zero (xs : List (Fin 2)) : runs1 ((0 : Fin 2) :: xs) = runs1 xs := rfl

private theorem runs1_cons_one_zero (xs : List (Fin 2)) :
    runs1 ((1 : Fin 2) :: 0 :: xs) = 1 + runs1 xs := rfl

private theorem runs1_cons_one_one (xs : List (Fin 2)) :
    runs1 ((1 : Fin 2) :: 1 :: xs) = runs1 ((1 : Fin 2) :: xs) := rfl

private theorem runs1_cons_one_pos (xs : List (Fin 2)) : 1 ≤ runs1 ((1 : Fin 2) :: xs) := by
  simp only [runs1, runs1Aux]; omega

private theorem runs1_aux_one_le_zero : ∀ (xs : List (Fin 2)), runs1Aux 1 xs ≤ runs1Aux 0 xs
  | [] => le_refl 0
  | b :: rest => by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact le_refl _
    · simp only [runs1Aux]; omega

private theorem runs1_aux_zero_le_one_succ : ∀ (xs : List (Fin 2)), runs1Aux 0 xs ≤ runs1Aux 1 xs + 1
  | [] => by simp [runs1Aux]
  | b :: rest => by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simp only [runs1Aux]; omega
    · simp only [runs1Aux]; omega

private theorem runs1_cons_one_le (xs : List (Fin 2)) :
    runs1 ((1 : Fin 2) :: xs) ≤ 1 + runs1 xs := by
  simp only [runs1, runs1Aux]
  have h := runs1_aux_one_le_zero xs
  omega

private theorem runs1_le_cons_one (xs : List (Fin 2)) :
    runs1 xs ≤ runs1 ((1 : Fin 2) :: xs) := by
  simp only [runs1, runs1Aux]
  have h := runs1_aux_zero_le_one_succ xs
  omega

private theorem runs1_zero_pow_append : ∀ (k : ℕ) (xs : List (Fin 2)),
    runs1 ((([0] : List (Fin 2)) ^ k) ++ xs) = runs1 xs
  | 0, _ => rfl
  | k + 1, xs => by
    simp only [BusyBeaver.pow_succ_list, List.cons_append, List.nil_append, runs1_cons_zero]
    exact runs1_zero_pow_append k xs

private theorem tailWStar_cons_zero (xs : List (Fin 2)) :
    tailWStar ((0 : Fin 2) :: xs) = 1 + tailWStar xs := by
  simp only [tailWStar, runs1_cons_zero, List.length_cons]
  rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
  · simp only [h0, ↓reduceIte]; omega
  · have hne : runs1 xs ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega

private theorem tailWStar_cons_one_one (xs : List (Fin 2)) :
    tailWStar ((1 : Fin 2) :: 1 :: xs) = 1 + tailWStar ((1 : Fin 2) :: xs) := by
  have hpos := runs1_cons_one_pos xs
  have hne : runs1 ((1 : Fin 2) :: xs) ≠ 0 := by omega
  simp only [tailWStar, runs1_cons_one_one, List.length_cons, hne, ↓reduceIte]
  omega

private theorem tailWStar_cons_one_zero (xs : List (Fin 2)) :
    tailWStar ((1 : Fin 2) :: 0 :: xs) =
      (if runs1 xs = 0 then 2 else 10) + tailWStar xs := by
  have hne1 : 1 + runs1 xs ≠ 0 := by omega
  simp only [tailWStar, runs1_cons_one_zero, List.length_cons, hne1, ↓reduceIte]
  rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
  · simp only [h0, ↓reduceIte]; omega
  · have hne : runs1 xs ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega

private theorem tailWStar_cons_one_le (xs : List (Fin 2)) :
    tailWStar ((1 : Fin 2) :: xs) ≤
      (if runs1 xs = 0 then 1 else 9) + tailWStar xs := by
  have h1 := runs1_cons_one_pos xs
  have h2 := runs1_cons_one_le xs
  have hne1 : runs1 ((1 : Fin 2) :: xs) ≠ 0 := by omega
  simp only [tailWStar, List.length_cons, hne1, ↓reduceIte]
  rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
  · simp only [h0, ↓reduceIte]; omega
  · have hne : runs1 xs ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega

private theorem tailWStar_le_cons_one (xs : List (Fin 2)) :
    1 + tailWStar xs ≤ tailWStar ((1 : Fin 2) :: xs) := by
  have h1 := runs1_cons_one_pos xs
  have h2 := runs1_le_cons_one xs
  have hne1 : runs1 ((1 : Fin 2) :: xs) ≠ 0 := by omega
  simp only [tailWStar, List.length_cons, hne1, ↓reduceIte]
  rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
  · simp only [h0, ↓reduceIte]; omega
  · have hne : runs1 xs ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega

private theorem tailWStar_zero_pow_append (k : ℕ) (xs : List (Fin 2)) :
    tailWStar ((([0] : List (Fin 2)) ^ k) ++ xs) = k + tailWStar xs := by
  have hlen : (([0] : List (Fin 2)) ^ k).length = k := by
    simpa using list_pow_length [0] k
  simp only [tailWStar, List.length_append, hlen, runs1_zero_pow_append]
  omega

private theorem tailWStar_KA_bound (r : ℕ) :
    (if r = 0 then 4 else 8) ≤ 8 := by split <;> omega

/-! ### 3. Base-Case & Local Prefix/Return Micro-Step Gadgets (`{B, C, D}`) -/

private theorem wb_base_B_nil (hR : Fin 2) (R : zB) :
    (enterCfg 1 [] (hR >> R)) [tm]⊢⁺
      mkCfgB 0 hR (([1, 1, 1] : List (Fin 2)) +> default) R := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  simp only [enterCfg, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_base_C_nil (hR : Fin 2) (R : zB) :
    (enterCfg 2 [] (hR >> R)) [tm]⊢⁺
      mkCfgB 0 hR (([1, 1] : List (Fin 2)) +> default) R := by
  have hdef : (default : zB) = (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  simp only [enterCfg, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_base_D_nil (hR : Fin 2) (R : zB) :
    (enterCfg 3 [] (hR >> R)) [tm]⊢⁺
      mkCfgB 0 hR (([1] : List (Fin 2)) +> default) R := by
  simp only [enterCfg, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_base_C_1 (hR : Fin 2) (R : zB) :
    (enterCfg 2 [1] (hR >> R)) [tm]⊢⁺
      mkCfgB 1 hR (([1, 1, 1, 1] : List (Fin 2)) +> default) R := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  simp only [enterCfg, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_base_D_11 (hR : Fin 2) (R : zB) :
    (enterCfg 3 [1, 1] (hR >> R)) [tm]⊢⁺
      mkCfgB 1 hR (([1, 1, 1, 1, 1, 1] : List (Fin 2)) +> default) R := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  simp only [enterCfg, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_base_D_111 (hR : Fin 2) (R : zB) :
    (enterCfg 3 [1, 1, 1] (hR >> R)) [tm]⊢⁺
      mkCfgB 0 hR (([1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) +> default) R := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  simp only [enterCfg, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_pref_C11 (xs : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (enterCfg 2 ((1 : Fin 2) :: (1 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺
      enterCfg 3 xs ((1 : Fin 2) >> ((1 : Fin 2) >> (hR >> R))) := by
  simp only [enterCfg, BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left_list rfl xs _) ?_
  exact ReachesStar.refl _ _
private theorem wb_pref_D110 (xs : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (enterCfg 3 ((1 : Fin 2) :: (1 : Fin 2) :: (0 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺
      enterCfg 1 xs ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R)))) := by
  simp only [enterCfg, BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left_list rfl xs _) ?_
  exact ReachesStar.refl _ _
private theorem wb_pref_D1110 (xs : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (enterCfg 3 ((1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: (0 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺
      enterCfg 1 xs ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R))))) := by
  simp only [enterCfg, BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left_list rfl xs _) ?_
  exact ReachesStar.refl _ _
private theorem wb_pref_D1111 (xs : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (enterCfg 3 ((1 : Fin 2) :: 1 :: 1 :: 1 :: xs) (hR >> R)) [tm]⊢⁺
      enterCfg 3 ((1 : Fin 2) :: 1 :: xs) ((1 : Fin 2) >> (1 : Fin 2) >> (hR >> R)) := by
  simp only [enterCfg, BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_11_A (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 0 (1 : Fin 2) (L +> default) ((1 : Fin 2) >> (hR >> R))) [tm]⊢⁺
      mkCfgB 0 hR (((1 : Fin 2) :: (1 : Fin 2) :: L) +> default) R := by
  simp only [BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_11_B (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 1 (1 : Fin 2) (L +> default) ((1 : Fin 2) >> (hR >> R))) [tm]⊢⁺
      mkCfgB 1 hR (((0 : Fin 2) :: (0 : Fin 2) :: L) +> default) R := by
  simp only [BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_110_A (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 0 (1 : Fin 2) (L +> default) ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R)))) [tm]⊢⁺
      mkCfgB 1 hR (((1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: L) +> default) R := by
  simp only [BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_110_B (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 1 (1 : Fin 2) (L +> default) ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R)))) [tm]⊢⁺
      mkCfgB 0 hR (((1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: L) +> default) R := by
  simp only [BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_0110_A (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 0 (0 : Fin 2) (L +> default) ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R))))) [tm]⊢⁺
      mkCfgB 0 hR (((1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: L) +> default) R := by
  simp only [BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_0110_B (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 1 (0 : Fin 2) (L +> default) ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R))))) [tm]⊢⁺
      enterCfg 2 L ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R))))) := by
  refine ReachesPlus.head (wb_step_left_list rfl L _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_1110_A (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 0 (1 : Fin 2) (L +> default) ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R))))) [tm]⊢⁺
      mkCfgB 1 hR (((1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: L) +> default) R := by
  simp only [BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _
private theorem wb_ret_1110_B (L : List (Fin 2)) (hR : Fin 2) (R : zB) :
    (mkCfgB 1 (1 : Fin 2) (L +> default) ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (hR >> R))))) [tm]⊢⁺
      mkCfgB 0 hR (((1 : Fin 2) :: (1 : Fin 2) :: (1 : Fin 2) :: (0 : Fin 2) :: L) +> default) R := by
  simp only [BusyBeaver.listblank_append_cons]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _

/-! ### 4. Core Structural Induction: `reflect_sound` on `{B, C, D}` -/

private def ReflectOut (L : List (Fin 2)) (hR : Fin 2) (R : zB) (cfg' : Cfg (Fin 2) (Fin 6)) : Prop :=
  (step tm cfg').isNone ∨
  (∃ L' L'', L' = (1 : Fin 2) :: L'' ∧
      runs1 L' ≤ runs1 L + 1 ∧
      tailWStar L' ≤ tailWStar L + (if runs1 L = 0 then 4 else 8) ∧
      cfg' = mkCfgB 0 hR (L' +> default) R) ∨
  (∃ L',
      runs1 L' ≤ runs1 L ∧
      1 ≤ runs1 L ∧
      tailWStar L' ≤ tailWStar L + 4 ∧
      cfg' = mkCfgB 1 hR (L' +> default) R)

private theorem pow_one_append_cons (k : ℕ) (xs : List (Fin 2)) :
    (([1] : List (Fin 2)) ^ k) ++ ((1 : Fin 2) :: xs) =
      (([1] : List (Fin 2)) ^ (k + 1)) ++ xs := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [BusyBeaver.pow_succ_list, List.cons_append, List.nil_append]
    rw [ih]
    rfl

private theorem runs1_ones_succ_zero (k : ℕ) (xs : List (Fin 2)) :
    runs1 ((([1] : List (Fin 2)) ^ (k + 1)) ++ ((0 : Fin 2) :: xs)) = 1 + runs1 xs := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : (([1] : List (Fin 2)) ^ (m + 2)) ++ ((0 : Fin 2) :: xs) =
        (1 : Fin 2) :: (1 : Fin 2) :: ((([1] : List (Fin 2)) ^ m) ++ ((0 : Fin 2) :: xs)) := by
      simp only [BusyBeaver.pow_succ_list, List.cons_append, List.nil_append]
    rw [h1, runs1_cons_one_one]
    exact ih

private theorem reflect_B_one (xs : List (Fin 2)) (hR : Fin 2) (R : zB) :
    ∃ cfg', ((enterCfg 1 ((1 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺ cfg') ∧
      ReflectOut ((1 : Fin 2) :: xs) hR R cfg' := by
  have hstep : (enterCfg 1 ((1 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺
      mkCfgB 1 hR (((0 : Fin 2) :: xs) +> default) R := by
    simp only [enterCfg, BusyBeaver.listblank_append_cons]
    exact ReachesPlus.single (wb_step_right rfl _ _)
  refine ⟨_, hstep, Or.inr (Or.inr ⟨0 :: xs, ?_, runs1_cons_one_pos xs, ?_, rfl⟩)⟩
  · rw [runs1_cons_zero]; exact runs1_le_cons_one xs
  · have hle := tailWStar_le_cons_one xs
    rw [tailWStar_cons_zero]; omega

private theorem reflect_D_zero (xs : List (Fin 2)) (hR : Fin 2) (R : zB) :
    ∃ cfg', ((enterCfg 3 ((0 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺ cfg') ∧
      ReflectOut ((0 : Fin 2) :: xs) hR R cfg' := by
  have hstep : (enterCfg 3 ((0 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺
      mkCfgB 0 hR (((1 : Fin 2) :: xs) +> default) R := by
    simp only [enterCfg, BusyBeaver.listblank_append_cons]
    exact ReachesPlus.single (wb_step_right rfl _ _)
  refine ⟨_, hstep, Or.inr (Or.inl ⟨1 :: xs, xs, rfl, ?_, ?_, rfl⟩)⟩
  · rw [runs1_cons_zero]; have := runs1_cons_one_le xs; omega
  · have hle := tailWStar_cons_one_le xs
    rw [tailWStar_cons_zero, runs1_cons_zero]
    rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
    · simp only [h0, ↓reduceIte] at hle ⊢; omega
    · have hne : runs1 xs ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hle ⊢; omega

private theorem reflect_C_11_lift (ys : List (Fin 2)) (hR : Fin 2) (R : zB)
    (hD : ∃ cfg', ((enterCfg 3 ys ((1 : Fin 2) >> ((1 : Fin 2) >> (hR >> R)))) [tm]⊢⁺ cfg') ∧
      ReflectOut ys 1 ((1 : Fin 2) >> (hR >> R)) cfg') :
    ∃ cfg', ((enterCfg 2 ((1 : Fin 2) :: 1 :: ys) (hR >> R)) [tm]⊢⁺ cfg') ∧
      ReflectOut ((1 : Fin 2) :: 1 :: ys) hR R cfg' := by
  have hstep := wb_pref_C11 ys hR R
  obtain ⟨cfg1, h1, hout1⟩ := hD
  rcases hout1 with hhalt | ⟨L1, L1', hL1, hr1, hw1, rfl⟩ | ⟨L1, hr1, hpos1, hw1, rfl⟩
  · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
  · have hfin := wb_ret_11_A L1 hR R
    refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨1 :: 1 :: L1, 1 :: L1, rfl, ?_, ?_, rfl⟩)⟩
    · rw [hL1, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one]
      have hle := runs1_le_cons_one ys; rw [hL1] at hr1; omega
    · have hne : runs1 ((1 : Fin 2) :: 1 :: ys) ≠ 0 := by
        have := runs1_cons_one_pos (1 :: ys); omega
      rw [hL1, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one]
      rw [hL1] at hw1
      simp only [hne, ↓reduceIte]
      have h1' := runs1_le_cons_one ys
      have hpos1' := runs1_cons_one_pos ys
      rcases Nat.eq_zero_or_pos (runs1 ys) with h0 | hpos
      · simp only [h0, ↓reduceIte] at hw1
        simp only [tailWStar, List.length_cons] at hw1 ⊢
        have hne1 : runs1 ((1 : Fin 2) :: ys) ≠ 0 := by omega
        have hne2 : runs1 ((1 : Fin 2) :: L1') ≠ 0 := by have := runs1_cons_one_pos L1'; omega
        simp only [h0, hne1, hne2, ↓reduceIte] at hw1 ⊢; omega
      · have hne_y : runs1 ys ≠ 0 := by omega
        simp only [hne_y, ↓reduceIte] at hw1
        have hle_w := tailWStar_le_cons_one ys
        omega
  · have hfin := wb_ret_11_B L1 hR R
    refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨0 :: 0 :: L1, ?_, runs1_cons_one_pos _, ?_, rfl⟩)⟩
    · rw [runs1_cons_zero, runs1_cons_zero, runs1_cons_one_one]
      have hle := runs1_le_cons_one ys; omega
    · have hle_w := tailWStar_le_cons_one ys
      rw [tailWStar_cons_zero, tailWStar_cons_zero, tailWStar_cons_one_one]
      omega

private theorem reflect_D_1111_lift (ws : List (Fin 2)) (hR : Fin 2) (R : zB)
    (hD : ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: 1 :: ws) ((1 : Fin 2) >> ((1 : Fin 2) >> (hR >> R)))) [tm]⊢⁺ cfg') ∧
      ReflectOut ((1 : Fin 2) :: 1 :: ws) 1 ((1 : Fin 2) >> (hR >> R)) cfg') :
    ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: 1 :: 1 :: 1 :: ws) (hR >> R)) [tm]⊢⁺ cfg') ∧
      ReflectOut ((1 : Fin 2) :: 1 :: 1 :: 1 :: ws) hR R cfg' := by
  have hstep := wb_pref_D1111 ws hR R
  obtain ⟨cfg1, h1, hout1⟩ := hD
  rcases hout1 with hhalt | ⟨L1, L1', hL1, hr1, hw1, rfl⟩ | ⟨L1, hr1, hpos1, hw1, rfl⟩
  · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
  · have hfin := wb_ret_11_A L1 hR R
    refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨1 :: 1 :: L1, 1 :: L1, rfl, ?_, ?_, rfl⟩)⟩
    · rw [hL1, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one]
      rw [hL1] at hr1; exact hr1
    · have hne1 : runs1 ((1 : Fin 2) :: 1 :: ws) ≠ 0 := by
        have := runs1_cons_one_pos (1 :: ws); omega
      have hne2 : runs1 ((1 : Fin 2) :: 1 :: 1 :: 1 :: ws) ≠ 0 := by
        have := runs1_cons_one_pos (1 :: 1 :: 1 :: ws); omega
      rw [hL1, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one]
      rw [hL1] at hw1
      simp only [hne1, hne2, ↓reduceIte] at hw1 ⊢; omega
  · have hfin := wb_ret_11_B L1 hR R
    refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨0 :: 0 :: L1, ?_, runs1_cons_one_pos _, ?_, rfl⟩)⟩
    · rw [runs1_cons_zero, runs1_cons_zero, runs1_cons_one_one, runs1_cons_one_one]; exact hr1
    · rw [tailWStar_cons_zero, tailWStar_cons_zero, tailWStar_cons_one_one, tailWStar_cons_one_one]; omega

private theorem reflect_D_ones_lift (base : List (Fin 2))
    (hD0 : ∀ hR R, ∃ cfg', ((enterCfg 3 base (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut base hR R cfg')
    (hD1 : ∀ hR R, ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut ((1 : Fin 2) :: base) hR R cfg')
    (hD2 : ∀ hR R, ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: 1 :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut ((1 : Fin 2) :: 1 :: base) hR R cfg')
    (hD3 : ∀ hR R, ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: 1 :: 1 :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut ((1 : Fin 2) :: 1 :: 1 :: base) hR R cfg') :
    ∀ (k : ℕ) (hR : Fin 2) (R : zB),
      ∃ cfg', ((enterCfg 3 ((([1] : List (Fin 2)) ^ k) ++ base) (hR >> R)) [tm]⊢⁺ cfg') ∧
        ReflectOut ((([1] : List (Fin 2)) ^ k) ++ base) hR R cfg'
  | 0, hR, R => hD0 hR R
  | 1, hR, R => hD1 hR R
  | 2, hR, R => hD2 hR R
  | 3, hR, R => hD3 hR R
  | k + 4, hR, R => by
    have h4 : (([1] : List (Fin 2)) ^ (k + 4)) ++ base =
        (1 : Fin 2) :: 1 :: 1 :: 1 :: ((([1] : List (Fin 2)) ^ k) ++ base) := by
      simp only [BusyBeaver.pow_succ_list, List.cons_append, List.nil_append]
    have h2 : (([1] : List (Fin 2)) ^ (k + 2)) ++ base =
        (1 : Fin 2) :: 1 :: ((([1] : List (Fin 2)) ^ k) ++ base) := by
      simp only [BusyBeaver.pow_succ_list, List.cons_append, List.nil_append]
    rw [h4]
    have hsub := reflect_D_ones_lift base hD0 hD1 hD2 hD3 (k + 2) 1 ((1 : Fin 2) >> (hR >> R))
    rw [h2] at hsub
    exact reflect_D_1111_lift ((([1] : List (Fin 2)) ^ k) ++ base) hR R hsub
termination_by k => k

private theorem reflect_ones_succ (base : List (Fin 2))
    (hC1 : ∀ hR R, ∃ cfg', ((enterCfg 2 ((1 : Fin 2) :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut ((1 : Fin 2) :: base) hR R cfg')
    (hD0 : ∀ hR R, ∃ cfg', ((enterCfg 3 base (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut base hR R cfg')
    (hD1 : ∀ hR R, ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut ((1 : Fin 2) :: base) hR R cfg')
    (hD2 : ∀ hR R, ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: 1 :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut ((1 : Fin 2) :: 1 :: base) hR R cfg')
    (hD3 : ∀ hR R, ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: 1 :: 1 :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut ((1 : Fin 2) :: 1 :: 1 :: base) hR R cfg')
    (k : ℕ) (q : Fin 6) (hq : q = 1 ∨ q = 2 ∨ q = 3) (hR : Fin 2) (R : zB) :
    ∃ cfg', ((enterCfg q ((([1] : List (Fin 2)) ^ (k + 1)) ++ base) (hR >> R)) [tm]⊢⁺ cfg') ∧
      ReflectOut ((([1] : List (Fin 2)) ^ (k + 1)) ++ base) hR R cfg' := by
  rcases hq with rfl | rfl | rfl
  · have h1 : (([1] : List (Fin 2)) ^ (k + 1)) ++ base =
        (1 : Fin 2) :: ((([1] : List (Fin 2)) ^ k) ++ base) := by
      simp only [BusyBeaver.pow_succ_list, List.cons_append, List.nil_append]
    rw [h1]
    exact reflect_B_one ((([1] : List (Fin 2)) ^ k) ++ base) hR R
  · cases k with
    | zero => exact hC1 hR R
    | succ k' =>
      have h2 : (([1] : List (Fin 2)) ^ (k' + 2)) ++ base =
          (1 : Fin 2) :: 1 :: ((([1] : List (Fin 2)) ^ k') ++ base) := by
        simp only [BusyBeaver.pow_succ_list, List.cons_append, List.nil_append]
      rw [h2]
      exact reflect_C_11_lift ((([1] : List (Fin 2)) ^ k') ++ base) hR R
        (reflect_D_ones_lift base hD0 hD1 hD2 hD3 k' 1 ((1 : Fin 2) >> (hR >> R)))
  · exact reflect_D_ones_lift base hD0 hD1 hD2 hD3 (k + 1) hR R

private theorem reflect_list_step (r : ℕ)
    (ih_r : ∀ (L0 : List (Fin 2)) (q0 : Fin 6), (q0 = 1 ∨ q0 = 2 ∨ q0 = 3) →
      ∀ (hR0 : Fin 2) (R0 : zB), runs1 L0 < r →
        ∃ cfg', ((enterCfg q0 L0 (hR0 >> R0)) [tm]⊢⁺ cfg') ∧ ReflectOut L0 hR0 R0 cfg')
    (L : List (Fin 2)) :
    ∀ (k : ℕ) (q : Fin 6), (q = 1 ∨ q = 2 ∨ q = 3) →
      ∀ (hR : Fin 2) (R : zB), runs1 ((([1] : List (Fin 2)) ^ k) ++ L) ≤ r →
        ∃ cfg', ((enterCfg q ((([1] : List (Fin 2)) ^ k) ++ L) (hR >> R)) [tm]⊢⁺ cfg') ∧
          ReflectOut ((([1] : List (Fin 2)) ^ k) ++ L) hR R cfg' := by
  induction L with
  | nil =>
    intro k q hq hR R _
    cases k with
    | zero =>
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, wb_base_B_nil hR R, Or.inr (Or.inl ⟨[1, 1, 1], [1, 1], rfl, by decide, by decide, rfl⟩)⟩
      · exact ⟨_, wb_base_C_nil hR R, Or.inr (Or.inl ⟨[1, 1], [1], rfl, by decide, by decide, rfl⟩)⟩
      · exact ⟨_, wb_base_D_nil hR R, Or.inr (Or.inl ⟨[1], [], rfl, by decide, by decide, rfl⟩)⟩
    | succ k' =>
      exact reflect_ones_succ []
        (fun hR' R' => ⟨_, wb_base_C_1 hR' R', Or.inr (Or.inr ⟨[1, 1, 1, 1], by decide, by decide, by decide, rfl⟩)⟩)
        (fun hR' R' => ⟨_, wb_base_D_nil hR' R', Or.inr (Or.inl ⟨[1], [], rfl, by decide, by decide, rfl⟩)⟩)
        (fun hR' R' =>
          have hstep : (enterCfg 3 [(1 : Fin 2)] (hR' >> R')) [tm]⊢⁺
              mkCfgB 4 0 default ((0 : Fin 2) >> hR' >> R') := by
            simp only [enterCfg, BusyBeaver.listblank_append_nil]
            exact ReachesPlus.single (wb_step_left_list rfl [] (hR' >> R'))
          ⟨_, hstep, Or.inl (wb_halt_isNone _ _)⟩)
        (fun hR' R' => ⟨_, wb_base_D_11 hR' R', Or.inr (Or.inr ⟨[1, 1, 1, 1, 1, 1], by decide, by decide, by decide, rfl⟩)⟩)
        (fun hR' R' => ⟨_, wb_base_D_111 hR' R', Or.inr (Or.inl ⟨[1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], rfl, by decide, by decide, rfl⟩)⟩)
        k' q hq hR R
  | cons b xs ih =>
    intro k q hq hR R hr
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · cases k with
      | zero =>
        simp only [BusyBeaver.pow_zero_list, List.nil_append] at hr ⊢
        have hrx : runs1 xs ≤ r := by simpa [runs1_cons_zero] using hr
        rcases hq with rfl | rfl | rfl
        · have hstep : (enterCfg 1 ((0 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺
              enterCfg 2 xs ((1 : Fin 2) >> hR >> R) :=
            ReachesPlus.single (wb_step_left_list rfl xs (hR >> R))
          obtain ⟨cfg1, h1, hout1⟩ := ih 0 2 (Or.inr (Or.inl rfl)) 1 (hR >> R) hrx
          simp only [BusyBeaver.pow_zero_list, List.nil_append] at h1 hout1
          rcases hout1 with hhalt | ⟨L1, L1', hL1, hr1, hw1, rfl⟩ | ⟨L1, hr1, hpos1, hw1, rfl⟩
          · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
          · have hfin : (mkCfgB 0 1 (L1 +> default) (hR >> R)) [tm]⊢⁺
                mkCfgB 0 hR (((1 : Fin 2) :: L1) +> default) R := by
              rw [BusyBeaver.listblank_append_cons]
              exact ReachesPlus.single (wb_step_right rfl _ _)
            refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨1 :: L1, L1, rfl, ?_, ?_, rfl⟩)⟩
            · rw [hL1, runs1_cons_one_one, runs1_cons_zero]; rw [hL1] at hr1; exact hr1
            · rw [hL1, tailWStar_cons_one_one, tailWStar_cons_zero, runs1_cons_zero]
              rw [hL1] at hw1; omega
          · have hfin : (mkCfgB 1 1 (L1 +> default) (hR >> R)) [tm]⊢⁺
                mkCfgB 1 hR (((0 : Fin 2) :: L1) +> default) R := by
              rw [BusyBeaver.listblank_append_cons]
              exact ReachesPlus.single (wb_step_right rfl _ _)
            refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨0 :: L1, ?_, ?_, ?_, rfl⟩)⟩
            · rw [runs1_cons_zero, runs1_cons_zero]; exact hr1
            · rw [runs1_cons_zero]; exact hpos1
            · rw [tailWStar_cons_zero, tailWStar_cons_zero]; omega
        · have hstep : (enterCfg 2 ((0 : Fin 2) :: xs) (hR >> R)) [tm]⊢⁺
              enterCfg 3 xs ((1 : Fin 2) >> hR >> R) :=
            ReachesPlus.single (wb_step_left_list rfl xs (hR >> R))
          obtain ⟨cfg1, h1, hout1⟩ := ih 0 3 (Or.inr (Or.inr rfl)) 1 (hR >> R) hrx
          simp only [BusyBeaver.pow_zero_list, List.nil_append] at h1 hout1
          rcases hout1 with hhalt | ⟨L1, L1', hL1, hr1, hw1, rfl⟩ | ⟨L1, hr1, hpos1, hw1, rfl⟩
          · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
          · have hfin : (mkCfgB 0 1 (L1 +> default) (hR >> R)) [tm]⊢⁺
                mkCfgB 0 hR (((1 : Fin 2) :: L1) +> default) R := by
              rw [BusyBeaver.listblank_append_cons]
              exact ReachesPlus.single (wb_step_right rfl _ _)
            refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨1 :: L1, L1, rfl, ?_, ?_, rfl⟩)⟩
            · rw [hL1, runs1_cons_one_one, runs1_cons_zero]; rw [hL1] at hr1; exact hr1
            · rw [hL1, tailWStar_cons_one_one, tailWStar_cons_zero, runs1_cons_zero]
              rw [hL1] at hw1; omega
          · have hfin : (mkCfgB 1 1 (L1 +> default) (hR >> R)) [tm]⊢⁺
                mkCfgB 1 hR (((0 : Fin 2) :: L1) +> default) R := by
              rw [BusyBeaver.listblank_append_cons]
              exact ReachesPlus.single (wb_step_right rfl _ _)
            refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨0 :: L1, ?_, ?_, ?_, rfl⟩)⟩
            · rw [runs1_cons_zero, runs1_cons_zero]; exact hr1
            · rw [runs1_cons_zero]; exact hpos1
            · rw [tailWStar_cons_zero, tailWStar_cons_zero]; omega
        · exact reflect_D_zero xs hR R
      | succ k' =>
        have hr_xs : runs1 xs < r := by
          have hseq := runs1_ones_succ_zero k' xs
          omega
        exact reflect_ones_succ ((0 : Fin 2) :: xs)
          (fun hR' R' => by
            -- `C(1 :: 0 :: xs)` → double recursion via `B(0 :: xs)` (`runs1` drops!)
            have hstep : (enterCfg 2 ((1 : Fin 2) :: 0 :: xs) (hR' >> R')) [tm]⊢⁺
                enterCfg 1 ((0 : Fin 2) :: xs) ((0 : Fin 2) >> hR' >> R') :=
              ReachesPlus.single (wb_step_left rfl _ _)
            obtain ⟨cfg1, h1, hout1⟩ :=
              ih_r ((0 : Fin 2) :: xs) 1 (Or.inl rfl) 0 (hR' >> R')
                (by simpa [runs1_cons_zero] using hr_xs)
            rcases hout1 with hhalt | ⟨L1, L1', hL1, hr1, hw1, rfl⟩ | ⟨L1, hr1, hpos1, hw1, rfl⟩
            · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
            · have hfin : (mkCfgB 0 0 (L1 +> default) (hR' >> R')) [tm]⊢⁺
                  mkCfgB 1 hR' (((1 : Fin 2) :: L1) +> default) R' := by
                rw [BusyBeaver.listblank_append_cons]
                exact ReachesPlus.single (wb_step_right rfl _ _)
              refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨1 :: L1, ?_, runs1_cons_one_pos _, ?_, rfl⟩)⟩
              · rw [hL1, runs1_cons_one_one, runs1_cons_one_zero]
                rw [hL1, runs1_cons_zero] at hr1; omega
              · rw [hL1, tailWStar_cons_one_one, tailWStar_cons_one_zero]
                rw [hL1, tailWStar_cons_zero, runs1_cons_zero] at hw1
                rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
                · simp only [h0, ↓reduceIte] at hw1 ⊢; omega
                · have hne : runs1 xs ≠ 0 := by omega
                  simp only [hne, ↓reduceIte] at hw1 ⊢; omega
            · have hre : (mkCfgB 1 0 (L1 +> default) (hR' >> R')) [tm]⊢⁺
                  enterCfg 2 L1 ((1 : Fin 2) >> hR' >> R') :=
                ReachesPlus.single (wb_step_left_list rfl L1 (hR' >> R'))
              have hr1' : runs1 L1 < r := by
                rw [runs1_cons_zero] at hr1; omega
              obtain ⟨cfg2, h2, hout2⟩ :=
                ih_r L1 2 (Or.inr (Or.inl rfl)) 1 (hR' >> R') hr1'
              have hto := ((hstep.trans h1).trans hre).trans h2
              have hw1_bound : tailWStar L1 + 5 ≤ tailWStar ((1 : Fin 2) :: 0 :: xs) := by
                rw [runs1_cons_zero] at hpos1
                rw [tailWStar_cons_zero] at hw1
                rw [tailWStar_cons_one_zero]
                have hne : runs1 xs ≠ 0 := by omega
                simp only [hne, ↓reduceIte]; omega
              rcases hout2 with hhalt2 | ⟨L2, L2', hL2, hr2, hw2, rfl⟩ | ⟨L2, hr2, hpos2, hw2, rfl⟩
              · exact ⟨cfg2, hto, Or.inl hhalt2⟩
              · have hfin : (mkCfgB 0 1 (L2 +> default) (hR' >> R')) [tm]⊢⁺
                    mkCfgB 0 hR' (((1 : Fin 2) :: L2) +> default) R' := by
                  rw [BusyBeaver.listblank_append_cons]
                  exact ReachesPlus.single (wb_step_right rfl _ _)
                refine ⟨_, hto.trans hfin, Or.inr (Or.inl ⟨1 :: L2, L2, rfl, ?_, ?_, rfl⟩)⟩
                · rw [hL2, runs1_cons_one_one, runs1_cons_one_zero]
                  rw [hL2] at hr2; rw [runs1_cons_zero] at hr1; omega
                · have hKA := tailWStar_KA_bound (runs1 L1)
                  have hne : runs1 ((1 : Fin 2) :: 0 :: xs) ≠ 0 := by rw [runs1_cons_one_zero]; omega
                  rw [hL2, tailWStar_cons_one_one]; rw [hL2] at hw2
                  simp only [hne, ↓reduceIte]; omega
              · have hfin : (mkCfgB 1 1 (L2 +> default) (hR' >> R')) [tm]⊢⁺
                    mkCfgB 1 hR' (((0 : Fin 2) :: L2) +> default) R' := by
                  rw [BusyBeaver.listblank_append_cons]
                  exact ReachesPlus.single (wb_step_right rfl _ _)
                refine ⟨_, hto.trans hfin, Or.inr (Or.inr ⟨0 :: L2, ?_, runs1_cons_one_pos _, ?_, rfl⟩)⟩
                · rw [runs1_cons_zero, runs1_cons_one_zero]; rw [runs1_cons_zero] at hr1; omega
                · rw [tailWStar_cons_zero]; omega)
          (fun hR' R' => reflect_D_zero xs hR' R')
          (fun hR' R' =>
            have hstep : (enterCfg 3 ((1 : Fin 2) :: 0 :: xs) (hR' >> R')) [tm]⊢⁺
                mkCfgB 4 0 (xs +> default) ((0 : Fin 2) >> hR' >> R') := by
              simp only [enterCfg, BusyBeaver.listblank_append_cons]
              exact ReachesPlus.single (wb_step_left rfl _ _)
            ⟨_, hstep, Or.inl (wb_halt_isNone _ _)⟩)
          (fun hR' R' => by
            -- `D(1 :: 1 :: 0 :: xs)` → single recursion `B(xs)`
            have hstep := wb_pref_D110 xs hR' R'
            obtain ⟨cfg1, h1, hout1⟩ :=
              ih_r xs 1 (Or.inl rfl) 1 ((1 : Fin 2) >> (0 : Fin 2) >> hR' >> R') hr_xs
            rcases hout1 with hhalt | ⟨L1, L1', hL1, hr1, hw1, rfl⟩ | ⟨L1, hr1, hpos1, hw1, rfl⟩
            · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
            · have hfin := wb_ret_110_A L1 hR' R'
              refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨1 :: 1 :: 1 :: L1, ?_, runs1_cons_one_pos _, ?_, rfl⟩)⟩
              · rw [hL1, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one,
                    runs1_cons_one_one, runs1_cons_one_zero]
                rw [hL1] at hr1; omega
              · rw [hL1, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one,
                    tailWStar_cons_one_one, tailWStar_cons_one_zero]
                rw [hL1] at hw1
                rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
                · simp only [h0, ↓reduceIte] at hw1 ⊢; omega
                · have hne : runs1 xs ≠ 0 := by omega
                  simp only [hne, ↓reduceIte] at hw1 ⊢; omega
            · have hfin := wb_ret_110_B L1 hR' R'
              refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨1 :: 1 :: 1 :: L1, 1 :: 1 :: L1, rfl, ?_, ?_, rfl⟩)⟩
              · have hle1 := runs1_cons_one_le L1
                rw [runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_zero]; omega
              · have hle1 := tailWStar_cons_one_le L1
                have hne : runs1 ((1 : Fin 2) :: 1 :: 0 :: xs) ≠ 0 := by
                  rw [runs1_cons_one_one, runs1_cons_one_zero]; omega
                have hne_z : runs1 xs ≠ 0 := by omega
                rw [tailWStar_cons_one_one, tailWStar_cons_one_one,
                    tailWStar_cons_one_one, tailWStar_cons_one_zero]
                simp only [hne, hne_z, ↓reduceIte]
                split at hle1 <;> omega)
          (fun hR' R' => by
            -- `D(1 :: 1 :: 1 :: 0 :: xs)` → double recursion via `B(xs)`
            have hstep := wb_pref_D1110 xs hR' R'
            obtain ⟨cfg1, h1, hout1⟩ :=
              ih_r xs 1 (Or.inl rfl) 0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> hR' >> R') hr_xs
            rcases hout1 with hhalt | ⟨L1, L1', hL1, hr1, hw1, rfl⟩ | ⟨L1, hr1, hpos1, hw1, rfl⟩
            · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
            · have hfin := wb_ret_0110_A L1 hR' R'
              refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨1 :: 1 :: 1 :: 1 :: L1, 1 :: 1 :: 1 :: L1, rfl, ?_, ?_, rfl⟩)⟩
              · rw [hL1, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one,
                    runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_zero]
                rw [hL1] at hr1; omega
              · have hne : runs1 ((1 : Fin 2) :: 1 :: 1 :: 0 :: xs) ≠ 0 := by
                  rw [runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_zero]; omega
                rw [hL1, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one,
                    tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_zero]
                rw [hL1] at hw1
                simp only [hne, ↓reduceIte]
                rcases Nat.eq_zero_or_pos (runs1 xs) with h0 | hpos
                · simp only [h0, ↓reduceIte] at hw1 ⊢; omega
                · have hne_w : runs1 xs ≠ 0 := by omega
                  simp only [hne_w, ↓reduceIte] at hw1 ⊢; omega
            · have hre := wb_ret_0110_B L1 hR' R'
              have hr1' : runs1 L1 < r := lt_of_le_of_lt hr1 hr_xs
              obtain ⟨cfg2, h2, hout2⟩ :=
                ih_r L1 2 (Or.inr (Or.inl rfl)) 1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> hR' >> R') hr1'
              have hto := ((hstep.trans h1).trans hre).trans h2
              have hw1_bound : tailWStar L1 + 8 ≤ tailWStar ((1 : Fin 2) :: 1 :: 1 :: 0 :: xs) := by
                rw [tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_zero]
                have hne_w : runs1 xs ≠ 0 := by omega
                simp only [hne_w, ↓reduceIte]; omega
              rcases hout2 with hhalt2 | ⟨L2, L2', hL2, hr2, hw2, rfl⟩ | ⟨L2, hr2, hpos2, hw2, rfl⟩
              · exact ⟨cfg2, hto, Or.inl hhalt2⟩
              · have hfin := wb_ret_1110_A L2 hR' R'
                refine ⟨_, hto.trans hfin, Or.inr (Or.inr ⟨1 :: 1 :: 1 :: 1 :: L2, ?_, runs1_cons_one_pos _, ?_, rfl⟩)⟩
                · rw [hL2, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_one,
                      runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_zero]
                  rw [hL2] at hr2; omega
                · have hKA := tailWStar_KA_bound (runs1 L1)
                  rw [hL2, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one]
                  rw [hL2] at hw2; omega
              · have hfin := wb_ret_1110_B L2 hR' R'
                refine ⟨_, hto.trans hfin, Or.inr (Or.inl ⟨1 :: 1 :: 1 :: 0 :: L2, 1 :: 1 :: 0 :: L2, rfl, ?_, ?_, rfl⟩)⟩
                · rw [runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_zero,
                      runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_zero]; omega
                · have hne : runs1 ((1 : Fin 2) :: 1 :: 1 :: 0 :: xs) ≠ 0 := by
                    rw [runs1_cons_one_one, runs1_cons_one_one, runs1_cons_one_zero]; omega
                  rw [tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_zero]
                  simp only [hne, ↓reduceIte]
                  split <;> omega)
          k' q hq hR R
    · rw [pow_one_append_cons k xs] at hr ⊢
      exact ih (k + 1) q hq hR R hr

private theorem reflect_sound :
    ∀ (r : ℕ) (q : Fin 6), (q = 1 ∨ q = 2 ∨ q = 3) →
      ∀ (L : List (Fin 2)) (hR : Fin 2) (R : zB),
      runs1 L ≤ r →
      ∃ cfg', ((enterCfg q L (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut L hR R cfg'
  | 0, q, hq, L, hR, R, hr =>
    reflect_list_step 0 (fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)) L 0 q hq hR R hr
  | r + 1, q, hq, L, hR, R, hr =>
    reflect_list_step (r + 1)
      (fun L0 q0 hq0 hR0 R0 hlt =>
        reflect_sound r q0 hq0 L0 hR0 R0 (Nat.le_of_lt_succ hlt))
      L 0 q hq hR R hr

/-- Specialization of `reflect_sound` to `D(1 :: 1 :: xs)`: any `A`-exit has `≥ 3` leading `1`s. -/
private theorem reflect_D_two_ones (xs : List (Fin 2)) (hR : Fin 2) (R : zB) :
    ∃ cfg', ((enterCfg 3 ((1 : Fin 2) :: 1 :: xs) (hR >> R)) [tm]⊢⁺ cfg') ∧
      ((step tm cfg').isNone ∨
       (∃ L_rest,
          tailWStar L_rest ≤ tailWStar ((1 : Fin 2) :: 1 :: xs) + 8 ∧
          cfg' = mkCfgB 0 hR (((1 : Fin 2) :: 1 :: 1 :: L_rest) +> default) R) ∨
       (∃ L',
          tailWStar L' ≤ tailWStar ((1 : Fin 2) :: 1 :: xs) + 4 ∧
          cfg' = mkCfgB 1 hR (L' +> default) R)) := by
  cases xs with
  | nil =>
    exact ⟨_, wb_base_D_11 hR R, Or.inr (Or.inr ⟨[1, 1, 1, 1, 1, 1], by decide, rfl⟩)⟩
  | cons b3 zs =>
    rcases (show b3 = 0 ∨ b3 = 1 by omega) with rfl | rfl
    · have hstep := wb_pref_D110 zs hR R
      obtain ⟨cfg1, h1, hout1⟩ :=
        reflect_sound (runs1 zs) 1 (Or.inl rfl) zs 1 ((1 : Fin 2) >> (0 : Fin 2) >> hR >> R)
          (le_refl _)
      rcases hout1 with hhalt | ⟨L1, L1', hL1, _, hw1, rfl⟩ | ⟨L1, _, hpos1, hw1, rfl⟩
      · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
      · have hfin := wb_ret_110_A L1 hR R
        refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨1 :: 1 :: 1 :: L1, ?_, rfl⟩)⟩
        rw [hL1, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one,
            tailWStar_cons_one_one, tailWStar_cons_one_zero]
        rw [hL1] at hw1
        rcases Nat.eq_zero_or_pos (runs1 zs) with h0 | hpos
        · simp only [h0, ↓reduceIte] at hw1 ⊢; omega
        · have hne : runs1 zs ≠ 0 := by omega
          simp only [hne, ↓reduceIte] at hw1 ⊢; omega
      · have hfin := wb_ret_110_B L1 hR R
        refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨L1, ?_, rfl⟩)⟩
        rw [tailWStar_cons_one_one, tailWStar_cons_one_zero]
        have hne_z : runs1 zs ≠ 0 := by omega
        simp only [hne_z, ↓reduceIte]; omega
    · cases zs with
      | nil =>
        exact ⟨_, wb_base_D_111 hR R, Or.inr (Or.inl ⟨[1, 1, 1, 1], by decide, rfl⟩)⟩
      | cons b4 ws =>
        rcases (show b4 = 0 ∨ b4 = 1 by omega) with rfl | rfl
        · have hstep := wb_pref_D1110 ws hR R
          obtain ⟨cfg1, h1, hout1⟩ :=
            reflect_sound (runs1 ws) 1 (Or.inl rfl) ws 0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> hR >> R)
              (le_refl _)
          rcases hout1 with hhalt | ⟨L1, L1', hL1, _, hw1, rfl⟩ | ⟨L1, _, hpos1, hw1, rfl⟩
          · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
          · have hfin := wb_ret_0110_A L1 hR R
            refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨1 :: L1, ?_, rfl⟩)⟩
            rw [hL1, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one,
                tailWStar_cons_one_zero]
            rw [hL1] at hw1
            rcases Nat.eq_zero_or_pos (runs1 ws) with h0 | hpos
            · simp only [h0, ↓reduceIte] at hw1 ⊢; omega
            · have hne_w : runs1 ws ≠ 0 := by omega
              simp only [hne_w, ↓reduceIte] at hw1 ⊢; omega
          · have hre := wb_ret_0110_B L1 hR R
            obtain ⟨cfg2, h2, hout2⟩ :=
              reflect_sound (runs1 L1) 2 (Or.inr (Or.inl rfl)) L1 1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> hR >> R)
                (le_refl _)
            have hto := ((hstep.trans h1).trans hre).trans h2
            have hw1_bound : tailWStar L1 + 8 ≤ tailWStar ((1 : Fin 2) :: 1 :: 1 :: 0 :: ws) := by
              rw [tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_zero]
              have hne_w : runs1 ws ≠ 0 := by omega
              simp only [hne_w, ↓reduceIte]; omega
            rcases hout2 with hhalt2 | ⟨L2, L2', hL2, _, hw2, rfl⟩ | ⟨L2, _, _, hw2, rfl⟩
            · exact ⟨cfg2, hto, Or.inl hhalt2⟩
            · have hfin := wb_ret_1110_A L2 hR R
              refine ⟨_, hto.trans hfin, Or.inr (Or.inr ⟨1 :: 1 :: 1 :: 1 :: L2, ?_, rfl⟩)⟩
              have hKA := tailWStar_KA_bound (runs1 L1)
              rw [hL2, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one, tailWStar_cons_one_one]
              rw [hL2] at hw2; omega
            · have hfin := wb_ret_1110_B L2 hR R
              refine ⟨_, hto.trans hfin, Or.inr (Or.inl ⟨0 :: L2, ?_, rfl⟩)⟩
              rw [tailWStar_cons_zero]; omega
        · have hstep := wb_pref_D1111 ws hR R
          obtain ⟨cfg1, h1, hout1⟩ :=
            reflect_sound (runs1 ((1 : Fin 2) :: 1 :: ws))
              3 (Or.inr (Or.inr rfl)) ((1 : Fin 2) :: 1 :: ws) 1 ((1 : Fin 2) >> hR >> R)
              (le_refl _)
          rcases hout1 with hhalt | ⟨L1, L1', hL1, _, hw1, rfl⟩ | ⟨L1, _, _, hw1, rfl⟩
          · exact ⟨cfg1, hstep.trans h1, Or.inl hhalt⟩
          · have hfin := wb_ret_11_A L1 hR R
            refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inl ⟨L1', ?_, by rw [hL1]⟩)⟩
            have hKA := tailWStar_KA_bound (runs1 ((1 : Fin 2) :: 1 :: ws))
            have hle := tailWStar_le_cons_one L1'
            rw [hL1] at hw1
            rw [tailWStar_cons_one_one, tailWStar_cons_one_one]; omega
          · have hfin := wb_ret_11_B L1 hR R
            refine ⟨_, (hstep.trans h1).trans hfin, Or.inr (Or.inr ⟨0 :: 0 :: L1, ?_, rfl⟩)⟩
            rw [tailWStar_cons_zero, tailWStar_cons_zero, tailWStar_cons_one_one, tailWStar_cons_one_one]
            omega

/-! ### 5. Wall Shift, Right-Wall `A`/`B` Returns, Bootstrap, & `drain_4` Pump -/

private theorem wb_wall_shift_step (L R : zB) :
    (mkCfgB 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) [tm]⊢⁺
      mkCfgB 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> R) := by
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_wall_shift :
    ∀ (k : ℕ) (L R : zB),
      (mkCfgB 2 0 ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> L) R) [tm]⊢*
        mkCfgB 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((([1] : List (Fin 2)) ^ (2 * k)) +> R)
  | 0, _, _ => ReachesStar.refl _ _
  | k + 1, L, R => by
    have hL : (([1] : List (Fin 2)) ^ (2 * (k + 1) + 2)) +> L =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k)) +> L) := by
      rw [show 2 * (k + 1) + 2 = 4 + 2 * k by omega, wb_pow_add]; rfl
    have hL2 : (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k)) +> L) =
        (([1] : List (Fin 2)) ^ (2 * k + 2)) +> L := by
      rw [show 2 * k + 2 = 2 + 2 * k by omega, wb_pow_add]; rfl
    have hR : (([1] : List (Fin 2)) ^ (2 * (k + 1))) +> R =
        (([1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> R) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, wb_pow_add]; rfl
    rw [hL, hR]
    have h1 := wb_wall_shift_step ((([1] : List (Fin 2)) ^ (2 * k)) +> L) R
    rw [hL2] at h1
    exact h1.to_star.trans (wb_wall_shift k L ((1 : Fin 2) >> (1 : Fin 2) >> R))

private theorem wb_sweep_A_ones :
    ∀ (n : ℕ) (L R : zB),
      (mkCfgB 0 1 L ((([1] : List (Fin 2)) ^ n) +> R)) [tm]⊢*
        mkCfgB 0 1 ((([1] : List (Fin 2)) ^ n) +> L) R
  | 0, _, _ => ReachesStar.refl _ _
  | n + 1, L, R => by
    rw [show n + 1 = 1 + n by omega, wb_pow_add [1] 1 n]
    have hL : (([1] : List (Fin 2)) ^ (1 + n)) +> L = (([1] : List (Fin 2)) ^ n) +> ((1 : Fin 2) >> L) := by
      rw [show 1 + n = n + 1 by omega, wb_pow_succ_right]
    rw [hL]
    exact ReachesStar.head (wb_step_right rfl _ _) (wb_sweep_A_ones n ((1 : Fin 2) >> L) R)

private theorem wb_sweep_B_ones :
    ∀ (n : ℕ) (L R : zB),
      (mkCfgB 1 1 L ((([1] : List (Fin 2)) ^ n) +> R)) [tm]⊢*
        mkCfgB 1 1 ((([0] : List (Fin 2)) ^ n) +> L) R
  | 0, _, _ => ReachesStar.refl _ _
  | n + 1, L, R => by
    rw [show n + 1 = 1 + n by omega, wb_pow_add [1] 1 n]
    have hL : (([0] : List (Fin 2)) ^ (1 + n)) +> L = (([0] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> L) := by
      rw [show 1 + n = n + 1 by omega, wb_pow_succ_right]
    rw [hL]
    exact ReachesStar.head (wb_step_right rfl _ _) (wb_sweep_B_ones n ((0 : Fin 2) >> L) R)

private theorem wb_bounce_A_end (L : zB) :
    (mkCfgB 0 1 L default) [tm]⊢⁺ cfgHubC0 L := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  unfold cfgHubC0
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_bounce_B_end (L : zB) :
    (mkCfgB 1 1 L ((1 : Fin 2) >> default)) [tm]⊢⁺ cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> L) := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  unfold cfgHubC0
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_exit_A_wall (n : ℕ) (L : zB) :
    (mkCfgB 0 1 L ((([1] : List (Fin 2)) ^ n) +> default)) [tm]⊢⁺
      cfgHubC0 ((([1] : List (Fin 2)) ^ n) +> L) :=
  (wb_sweep_A_ones n L default).trans_plus (wb_bounce_A_end ((([1] : List (Fin 2)) ^ n) +> L))

private theorem wb_exit_B_wall (n : ℕ) (L : zB) :
    (mkCfgB 1 1 L ((([1] : List (Fin 2)) ^ (n + 1)) +> default)) [tm]⊢⁺
      cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> L)) := by
  rw [wb_pow_succ_right (1 : Fin 2) n default]
  exact (wb_sweep_B_ones n L ((1 : Fin 2) >> default)).trans_plus
    (wb_bounce_B_end ((([0] : List (Fin 2)) ^ n) +> L))

private theorem wb_drain4_core_D (L : zB) (hR : Fin 2) (R : zB) :
    (mkCfgB 3 1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) (hR >> R)) [tm]⊢⁺
      mkCfgB 0 hR ((([1] : List (Fin 2)) ^ 7) +> L) R := by
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_drain4_step (k : ℕ) (L : zB) :
    (cfgHubC0 ((([1] : List (Fin 2)) ^ (2 * k + 3)) +> ((([0] : List (Fin 2)) ^ 4) +> L))) [tm]⊢⁺
      cfgHubC0 ((([1] : List (Fin 2)) ^ (2 * (k + 3) + 3)) +> L) := by
  have hL : (([1] : List (Fin 2)) ^ (2 * k + 3)) +> ((([0] : List (Fin 2)) ^ 4) +> L) =
      (([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 4) +> L)) := by
    rw [wb_pow_succ_right]
  unfold cfgHubC0
  rw [hL]
  have h1 := wb_wall_shift k ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 4) +> L)) ((1 : Fin 2) >> (1 : Fin 2) >> default)
  have hR1 : (([1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> default) =
      (([1] : List (Fin 2)) ^ (2 * k + 2)) +> default := by
    rw [wb_pow_add]; rfl
  rw [hR1] at h1
  have hstepC : (mkCfgB 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 4) +> L))
      ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)) [tm]⊢⁺
      mkCfgB 3 1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L)
        ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)) :=
    ReachesPlus.single (wb_step_left rfl _ _)
  have hcore := wb_drain4_core_D L 1 ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)
  have hexit := wb_exit_A_wall (2 * k + 2) ((([1] : List (Fin 2)) ^ 7) +> L)
  have hLfin : (([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((([1] : List (Fin 2)) ^ 7) +> L) =
      (([1] : List (Fin 2)) ^ (2 * (k + 3) + 3)) +> L := by
    have hsum : 2 * k + 2 + 7 = 2 * (k + 3) + 3 := by omega
    rw [← wb_pow_add, hsum]
  rw [hLfin] at hexit
  exact (h1.trans_plus hstepC).trans (hcore.trans hexit)

private theorem wb_drain4_loop :
    ∀ (q k : ℕ) (L : zB),
      (cfgHubC0 ((([1] : List (Fin 2)) ^ (2 * k + 3)) +> ((([0] : List (Fin 2)) ^ (4 * q)) +> L))) [tm]⊢*
        cfgHubC0 ((([1] : List (Fin 2)) ^ (2 * (k + 3 * q) + 3)) +> L)
  | 0, _, _ => ReachesStar.refl _ _
  | q + 1, k, L => by
    have hZ : (([0] : List (Fin 2)) ^ (4 * (q + 1))) +> L =
        (([0] : List (Fin 2)) ^ 4) +> ((([0] : List (Fin 2)) ^ (4 * q)) +> L) := by
      rw [show 4 * (q + 1) = 4 + 4 * q by omega, wb_pow_add]
    rw [hZ]
    have h1 := wb_drain4_step k ((([0] : List (Fin 2)) ^ (4 * q)) +> L)
    have h2 := wb_drain4_loop q (k + 3) L
    have heq : 2 * (k + 3 + 3 * q) + 3 = 2 * (k + 3 * (q + 1)) + 3 := by omega
    rw [heq] at h2
    exact h1.to_star.trans h2

private theorem wb_boot_hop1 (L : zB) :
    (cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L)) [tm]⊢⁺
      cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  unfold cfgHubC0
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_boot_hop2 (L : zB) :
    (cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)) [tm]⊢⁺
      cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  unfold cfgHubC0
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_boot_hop3 (L : zB) :
    (cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L)) [tm]⊢⁺
      cfgHubC0 ((([1] : List (Fin 2)) ^ 7) +> ((([0] : List (Fin 2)) ^ 4) +> ((([1] : List (Fin 2)) ^ 6) +> L))) := by
  have hdef : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
    simp only [BusyBeaver.zero_cons_default]
  unfold cfgHubC0
  conv_lhs => rw [hdef]
  refine ReachesPlus.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  refine ReachesStar.head (wb_step_right rfl _ _) ?_
  refine ReachesStar.head (wb_step_left rfl _ _) ?_
  exact ReachesStar.refl _ _

private theorem wb_boot_0_8 (L : zB) :
    (cfgHubC0 ((1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 8) +> L))) [tm]⊢⁺
      cfgHubC0 ((([1] : List (Fin 2)) ^ 19) +> L) := by
  have hZ : (([0] : List (Fin 2)) ^ 8) +> L =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) := rfl
  rw [hZ]
  have h1 := wb_boot_hop1 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L)
  have h2 := wb_boot_hop2 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L)
  have h3 := wb_boot_hop3 L
  have h4 := wb_drain4_step 2 ((([1] : List (Fin 2)) ^ 6) +> L)
  have hfin : (([1] : List (Fin 2)) ^ 13) +> ((([1] : List (Fin 2)) ^ 6) +> L) =
      (([1] : List (Fin 2)) ^ 19) +> L := by
    rw [← wb_pow_add]
  rw [hfin] at h4
  exact ((h1.trans h2).trans h3).trans h4

/-! ### 6. Main Exported Theorems: `wall_bounce_sound` & `segmented_step_sound_tm` -/

/-- Universal Dominant-Wall Closure for `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`. -/
theorem wall_bounce_sound (a : ℕ) (tail : List (Fin 2)) (ha : 40 ≤ a) :
    ∃ cfg', ((cfgHubC0 ((([1] : List (Fin 2)) ^ a) +> (tail +> default))) [tm]⊢⁺ cfg') ∧
      ((∃ a' tail',
          a + 2 ≤ a' ∧
          tailWStar tail' ≤ tailWStar tail + 20 ∧
          cfg' = cfgHubC0 ((([1] : List (Fin 2)) ^ a') +> (tail' +> default))) ∨
       (step tm cfg').isNone) := by
  -- Write `a = 2 * k + r` with `r ∈ {2, 3}` (`k ≥ 18`).
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · set k := (a - 2) / 2
    have hak : a = 2 * k + 2 := by omega
    have hL : (([1] : List (Fin 2)) ^ a) +> (tail +> default) =
        (([1] : List (Fin 2)) ^ (2 * k + 2)) +> (tail +> default) := by rw [hak]
    unfold cfgHubC0
    rw [hL]
    have hsh := wb_wall_shift k (tail +> default) ((1 : Fin 2) >> (1 : Fin 2) >> default)
    have hR1 : (([1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> default) =
        (([1] : List (Fin 2)) ^ (2 * k + 2)) +> default := by
      rw [wb_pow_add]; rfl
    rw [hR1] at hsh
    have hstepC : (mkCfgB 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (tail +> default))
        ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)) [tm]⊢⁺
        enterCfg 3 ((1 : Fin 2) :: 1 :: tail) ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)) :=
      ReachesPlus.single (wb_step_left rfl _ _)
    obtain ⟨cfg1, h1, hout1⟩ :=
      reflect_D_two_ones tail 1 ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)
    have hw_in : tailWStar ((1 : Fin 2) :: 1 :: tail) ≤ tailWStar tail + 10 := by
      rw [tailWStar_cons_one_one]
      have hle := tailWStar_cons_one_le tail
      split at hle <;> omega
    rcases hout1 with hhalt | ⟨L_rest, hw1, rfl⟩ | ⟨L', hw1, rfl⟩
    · exact ⟨cfg1, (hsh.trans_plus hstepC).trans h1, Or.inr hhalt⟩
    · have hexit := wb_exit_A_wall (2 * k + 2) (((1 : Fin 2) :: 1 :: 1 :: L_rest) +> default)
      have hLfin : (([1] : List (Fin 2)) ^ (2 * k + 2)) +> (((1 : Fin 2) :: 1 :: 1 :: L_rest) +> default) =
          (([1] : List (Fin 2)) ^ (2 * k + 5)) +> (L_rest +> default) := by
        conv_rhs => rw [show 2 * k + 5 = (2 * k + 2) + 3 by omega, wb_pow_add]
        rfl
      rw [hLfin] at hexit
      exact ⟨_, ((hsh.trans_plus hstepC).trans h1).trans hexit,
        Or.inl ⟨2 * k + 5, L_rest, by omega, by omega, rfl⟩⟩
    · have hexit := wb_exit_B_wall (2 * k + 1) (L' +> default)
      have hZ_split : (([0] : List (Fin 2)) ^ (2 * k + 1)) +> (L' +> default) =
          (([0] : List (Fin 2)) ^ 8) +> ((([0] : List (Fin 2)) ^ (2 * k - 7)) +> (L' +> default)) := by
        rw [← wb_pow_add]; congr 2; omega
      rw [hZ_split] at hexit
      set q := (2 * k - 7) / 4
      set rem := (2 * k - 7) % 4
      have hqr : 2 * k - 7 = 4 * q + rem := by omega
      have hZ2 : (([0] : List (Fin 2)) ^ (2 * k - 7)) +> (L' +> default) =
          (([0] : List (Fin 2)) ^ (4 * q)) +> (((([0] : List (Fin 2)) ^ rem) ++ L') +> default) := by
        rw [hqr, wb_pow_add, BusyBeaver.listblank_append_right_assoc]
      rw [hZ2] at hexit
      have hboot := wb_boot_0_8 ((([0] : List (Fin 2)) ^ (4 * q)) +> (((([0] : List (Fin 2)) ^ rem) ++ L') +> default))
      have hloop := wb_drain4_loop q 8 (((([0] : List (Fin 2)) ^ rem) ++ L') +> default)
      have htot := (((hsh.trans_plus hstepC).trans h1).trans hexit).trans (hboot.trans_star hloop)
      have hw_out : tailWStar ((([0] : List (Fin 2)) ^ rem) ++ L') ≤ tailWStar tail + 20 := by
        rw [tailWStar_zero_pow_append]; omega
      exact ⟨_, htot, Or.inl ⟨2 * (8 + 3 * q) + 3, (([0] : List (Fin 2)) ^ rem) ++ L',
        by omega, hw_out, rfl⟩⟩
  · set k := (a - 3) / 2
    have hak : a = 2 * k + 3 := by omega
    have hL : (([1] : List (Fin 2)) ^ a) +> (tail +> default) =
        (([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((1 : Fin 2) >> (tail +> default)) := by
      rw [hak, wb_pow_succ_right]
    unfold cfgHubC0
    rw [hL]
    have hsh := wb_wall_shift k ((1 : Fin 2) >> (tail +> default)) ((1 : Fin 2) >> (1 : Fin 2) >> default)
    have hR1 : (([1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> default) =
        (([1] : List (Fin 2)) ^ (2 * k + 2)) +> default := by
      rw [wb_pow_add]; rfl
    rw [hR1] at hsh
    have hstepC : (mkCfgB 2 0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (tail +> default))
        ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)) [tm]⊢⁺
        enterCfg 3 ((1 : Fin 2) :: 1 :: 1 :: tail) ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)) :=
      ReachesPlus.single (wb_step_left rfl _ _)
    obtain ⟨cfg1, h1, hout1⟩ :=
      reflect_D_two_ones ((1 : Fin 2) :: tail) 1 ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> default)
    have hw_in : tailWStar ((1 : Fin 2) :: 1 :: 1 :: tail) ≤ tailWStar tail + 11 := by
      rw [tailWStar_cons_one_one, tailWStar_cons_one_one]
      have hle := tailWStar_cons_one_le tail
      split at hle <;> omega
    rcases hout1 with hhalt | ⟨L_rest, hw1, rfl⟩ | ⟨L', hw1, rfl⟩
    · exact ⟨cfg1, (hsh.trans_plus hstepC).trans h1, Or.inr hhalt⟩
    · have hexit := wb_exit_A_wall (2 * k + 2) (((1 : Fin 2) :: 1 :: 1 :: L_rest) +> default)
      have hLfin : (([1] : List (Fin 2)) ^ (2 * k + 2)) +> (((1 : Fin 2) :: 1 :: 1 :: L_rest) +> default) =
          (([1] : List (Fin 2)) ^ (2 * k + 5)) +> (L_rest +> default) := by
        conv_rhs => rw [show 2 * k + 5 = (2 * k + 2) + 3 by omega, wb_pow_add]
        rfl
      rw [hLfin] at hexit
      exact ⟨_, ((hsh.trans_plus hstepC).trans h1).trans hexit,
        Or.inl ⟨2 * k + 5, L_rest, by omega, by omega, rfl⟩⟩
    · have hexit := wb_exit_B_wall (2 * k + 1) (L' +> default)
      have hZ_split : (([0] : List (Fin 2)) ^ (2 * k + 1)) +> (L' +> default) =
          (([0] : List (Fin 2)) ^ 8) +> ((([0] : List (Fin 2)) ^ (2 * k - 7)) +> (L' +> default)) := by
        rw [← wb_pow_add]; congr 2; omega
      rw [hZ_split] at hexit
      set q := (2 * k - 7) / 4
      set rem := (2 * k - 7) % 4
      have hqr : 2 * k - 7 = 4 * q + rem := by omega
      have hZ2 : (([0] : List (Fin 2)) ^ (2 * k - 7)) +> (L' +> default) =
          (([0] : List (Fin 2)) ^ (4 * q)) +> (((([0] : List (Fin 2)) ^ rem) ++ L') +> default) := by
        rw [hqr, wb_pow_add, BusyBeaver.listblank_append_right_assoc]
      rw [hZ2] at hexit
      have hboot := wb_boot_0_8 ((([0] : List (Fin 2)) ^ (4 * q)) +> (((([0] : List (Fin 2)) ^ rem) ++ L') +> default))
      have hloop := wb_drain4_loop q 8 (((([0] : List (Fin 2)) ^ rem) ++ L') +> default)
      have htot := (((hsh.trans_plus hstepC).trans h1).trans hexit).trans (hboot.trans_star hloop)
      have hw_out : tailWStar ((([0] : List (Fin 2)) ^ rem) ++ L') ≤ tailWStar tail + 20 := by
        rw [tailWStar_zero_pow_append]; omega
      exact ⟨_, htot, Or.inl ⟨2 * (8 + 3 * q) + 3, (([0] : List (Fin 2)) ^ rem) ++ L',
        by omega, hw_out, rfl⟩⟩

/-- Segmented-system step closure theorem for `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`. -/
theorem segmented_step_sound_tm (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step tm cfg').isNone) := by
  have ha : 40 ≤ wallLen s := hv.1
  have hw : tailWStar s.2.2 ≤ 20 * wallLen s := hv.2
  rw [evalCfg_eq_cfgHubC0]
  obtain ⟨cfg', hreach, hout⟩ := wall_bounce_sound (wallLen s) s.2.2 ha
  rcases hout with ⟨a', tail', ha', hw', rfl⟩ | hhalt
  · refine ⟨_, hreach, Or.inl ⟨mkSegState a' tail', ?_, (evalCfg_mkSegState a' tail').symm⟩⟩
    exact validSeg_mkSegState a' tail' (by omega) (by omega)
  · exact ⟨cfg', hreach, Or.inr hhalt⟩

end BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA
