/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Machine `1RB3LA1LA1RA3RA_2LB2RA---4RB1LB` (`IsCryptid`)

Formal `IsClosedPatternSet`, `HasCollatzReduction`, and `IsCryptid` proofs for the 2-state,
5-symbol Busy Beaver holdout `1RB3LA1LA1RA3RA_2LB2RA---4RB1LB` (near-twin of Suspect 52).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB3LA1LA1RA3RA_2LB2RAHHH4RB1LB

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3LA1LA1RA3RA_2LB2RA---4RB1LB"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

/-- Transition function for `1RB3LA1LA1RA3RA_2LB2RA---4RB1LB`. -/
private def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 2 => some (some 0, Stmt.write 1 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 1 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 3 Dir.right)
  | 1, 0 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 1, 2 => none
  | 1, 3 => some (some 1, Stmt.write 4 Dir.right)
  | 1, 4 => some (some 1, Stmt.write 1 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

local infixr:67 (priority := high) " >> " => ListBlank.cons

private def A : Fin 2 := 0
private def B : Fin 2 := 1

private theorem zPar1 (a : Fin 5) (s : Nat) (r : ListBlank (Fin 5)) :
    (([a] : List (Fin 5)) ^ s +> (([a] : List (Fin 5)) +> r)) =
    (([a] : List (Fin 5)) ^ (s + 1) +> r) := by
  rw [ListBlank.append_append, list_pow_succ']

private theorem zPal1 (a : Fin 5) (s : Nat) (l : ListBlank (Fin 5)) :
    ((l <+ ([a] : List (Fin 5))) <+ ([a] : List (Fin 5)) ^ s) =
    (l <+ ([a] : List (Fin 5)) ^ (s + 1)) := by
  rw [ListBlank.append_append, list_pow_succ']

private theorem zPsl1 (a : Fin 5) (s : Nat) (l : ListBlank (Fin 5)) :
    (l <+ ([a] : List (Fin 5)) ^ (s + 1)) =
    ((l <+ ([a] : List (Fin 5)) ^ s) <+ ([a] : List (Fin 5))) := by
  rw [ListBlank.append_append]
  rfl

local macro "finish" : tactic =>
  `(tactic| exists 0 <;> fail)
local macro "step" : tactic =>
  `(tactic| (try refine ReachesPlus.to_star ?_) <;>
    refine ReachesPlus.head (by (try simp only [Turing.ListBlank.head_cons,
        BusyBeaver.ListBlank.head_default_fin]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      BusyBeaver.ListBlank.cons_zero_default, BusyBeaver.ListBlank.head_default_fin,
          BusyBeaver.ListBlank.tail_default])
local macro "execute" : tactic =>
  `(tactic| repeat (any_goals (first | finish | step)))
local macro "run_steps" : tactic =>
  `(tactic|
    simp only [list_pow_zero, pow_succ_list, cons_append_list, append_nil_list, nil_append_list,
      listblank_append_nil, listblank_append_cons,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      BusyBeaver.ListBlank.cons_zero_default, BusyBeaver.ListBlank.head_default_fin,
          BusyBeaver.ListBlank.tail_default] <;>
    execute)

-- ============================================================================
-- Section 1: Elementary Inductive Shift Rules (`A3`, `A1`, `B3`, `B4`)
-- ============================================================================

/-- Shift Rule 1 (`A3 -> 1RA`): `A> 3^s ⊢* 1^s A>`. -/
private theorem shift_A_3 (s : Nat) (l r : ListBlank (Fin 5)) :
    (l {{A}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
    ((l <+ ([1] : List (Fin 5)) ^ s) {{A}}> r) := by
  induction s generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 : (l {{A}}> (([3] : List (Fin 5)) ^ (s + 1) +> r)) [target_tm]⊢⁺
        ((l <+ ([1] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ s +> r)) := by
      run_steps
    have h2 := ih (l <+ ([1] : List (Fin 5))) r
    have h3 := ReachesPlus.to_star (ReachesPlus.trans_star h1 h2)
    rwa [zPal1 1 s l] at h3

/-- Shift Rule 2 (`A1 -> 3LA`): `1^s <A ⊢* <A 3^s`. -/
private theorem shift_A_1 (s : Nat) (l r : ListBlank (Fin 5)) :
    ((l <+ ([1] : List (Fin 5)) ^ s) <{{A}} r) [target_tm]⊢*
    (l <{{A}} (([3] : List (Fin 5)) ^ s +> r)) := by
  induction s generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 : (((l <+ ([1] : List (Fin 5)) ^ s) <+ ([1] : List (Fin 5))) <{{A}} r) [target_tm]⊢⁺
        ((l <+ ([1] : List (Fin 5)) ^ s) <{{A}} (([3] : List (Fin 5)) +> r)) := by
      run_steps
    have h2 := ih l (([3] : List (Fin 5)) +> r)
    have h3 := ReachesPlus.to_star (ReachesPlus.trans_star h1 h2)
    rw [← zPsl1 1 s l] at h3
    rwa [zPar1 3 s r] at h3

/-- Shift Rule 3 (`B3 -> 4RB`): `B> 3^s ⊢* 4^s B>`. -/
private theorem shift_B_3 (s : Nat) (l r : ListBlank (Fin 5)) :
    (l {{B}}> (([3] : List (Fin 5)) ^ s +> r)) [target_tm]⊢*
    ((l <+ ([4] : List (Fin 5)) ^ s) {{B}}> r) := by
  induction s generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 : (l {{B}}> (([3] : List (Fin 5)) ^ (s + 1) +> r)) [target_tm]⊢⁺
        ((l <+ ([4] : List (Fin 5))) {{B}}> (([3] : List (Fin 5)) ^ s +> r)) := by
      run_steps
    have h2 := ih (l <+ ([4] : List (Fin 5))) r
    have h3 := ReachesPlus.to_star (ReachesPlus.trans_star h1 h2)
    rwa [zPal1 4 s l] at h3

/-- Shift Rule 4 (`B4 -> 1LB`): `4^s <B ⊢* <B 1^s`. -/
private theorem shift_B_4 (s : Nat) (l r : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5)) ^ s) <{{B}} r) [target_tm]⊢*
    (l <{{B}} (([1] : List (Fin 5)) ^ s +> r)) := by
  induction s generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 : (((l <+ ([4] : List (Fin 5)) ^ s) <+ ([4] : List (Fin 5))) <{{B}} r) [target_tm]⊢⁺
        ((l <+ ([4] : List (Fin 5)) ^ s) <{{B}} (([1] : List (Fin 5)) +> r)) := by
      run_steps
    have h2 := ih l (([1] : List (Fin 5)) +> r)
    have h3 := ReachesPlus.to_star (ReachesPlus.trans_star h1 h2)
    rw [← zPsl1 4 s l] at h3
    rwa [zPar1 1 s r] at h3

-- ============================================================================
-- Section 2: Universal `A4 -> 3RA` Peel & Border Bounce Combinators
-- ============================================================================

/-- 5-step right-blank bounce: `l A> 0^∞ ⊢⁺ l <A 1^2 0^∞`. -/
private theorem bounce_right_0 (l : ListBlank (Fin 5)) :
    (l {{A}}> default) [target_tm]⊢⁺ (l <{{A}} (([1, 1] : List (Fin 5)) +> default)) := by
  run_steps

/-- 7-step `B>` reflection on `1 0^∞` after `4`: `(l <+ [4]) B> 1 0^∞ ⊢⁺ (l <+ [4]) <A 1^3 0^∞`. -/
private theorem bounce_B_4_10 (l : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) {{B}}> (([1] : List (Fin 5)) +> default))
    [target_tm]⊢⁺ ((l <+ ([4] : List (Fin 5))) <{{A}} (([1, 1] : List (Fin 5)) +>
        (([1] : List (Fin 5)) +> default))) := by
  run_steps

/-- 16-step `B>` reflection on `1^2 0^∞` after `4`: `(l <+ [4]) B> 1^2 0^∞ ⊢⁺ l <A 3^3 1^2 0^∞`. -/
private theorem bounce_B_4_11 (l : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) {{B}}> (([1, 1] : List (Fin 5)) +> default))
    [target_tm]⊢⁺ (l <{{A}} (([3, 3, 3, 1, 1] : List (Fin 5)) +> default)) := by
  run_steps

/-- 3-step `B>` reflection on `1 2 0^∞`: `l B> 1 2 0^∞ ⊢⁺ l <A 1^2 0^∞`. -/
private theorem bounce_B_12 (l : ListBlank (Fin 5)) :
    (l {{B}}> (([1] : List (Fin 5)) +> (([2] : List (Fin 5)) +> default)))
    [target_tm]⊢⁺ (l <{{A}} (([1, 1] : List (Fin 5)) +> default)) := by
  run_steps

/-- 12-step `B>` reflection on `1^2 2 0^∞` after `4`: `(l <+
    [4]) B> 1^2 2 0^∞ ⊢⁺ l <A 3^3 1 0^∞`. -/
private theorem bounce_B_4_112 (l : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) {{B}}> (([1, 1] : List (Fin 5)) +> (([2] : List (Fin 5)) +>
        default)))
    [target_tm]⊢⁺ (l <{{A}} (([3, 3, 3, 1] : List (Fin 5)) +> default)) := by
  run_steps

/-- 12-step `B>` reset on `1^3 r` after `4`: `(l <+ [4]) B> 1^3 r ⊢⁺ l <A 3^4 r`. -/
private theorem bounce_B_4_111 (l r : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) {{B}}> (([1, 1, 1] : List (Fin 5)) +> r))
    [target_tm]⊢⁺ (l <{{A}} (([3, 3, 3, 3] : List (Fin 5)) +> r)) := by
  run_steps

/-- 32-step startup reflection on `1 <B 1^4 r`: `0^∞ 1 <B 1^4 r ⊢⁺ 0^∞ 1 <A 3^6 r`. -/
private theorem bounce_B_1111 (r : ListBlank (Fin 5)) :
    ((default <+ ([1] : List (Fin 5))) <{{B}} (([1, 1, 1, 1] : List (Fin 5)) +> r))
    [target_tm]⊢⁺ ((default <+ ([1] : List (Fin 5))) <{{A}} (([3, 3, 3, 3, 3, 3] : List (Fin 5)) +>
        r)) := by
  run_steps

/-- Core double-pass peel (`A4 -> 3RA` followed by `3^s 1` reflection):
    `(l <+ [4]) <A 3^s 1 r ⊢⁺ (l <+ 1^(s+2)) A> r`. -/
private theorem eat4_3s_1 (s : Nat) (l r : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +> (([1] : List (Fin 5)) +> r)))
    [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5)) ^ (s + 2)) {{A}}> r) := by
  have h1 : ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +>
      (([1] : List (Fin 5)) +> r)))
      [target_tm]⊢⁺ ((l <+ ([3] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ s +>
          (([1] : List (Fin 5)) +> r))) := by
    run_steps
  have h2 := shift_A_3 s (l <+ ([3] : List (Fin 5))) (([1] : List (Fin 5)) +> r)
  have h3 : (((l <+ ([3] : List (Fin 5))) <+
      ([1] : List (Fin 5)) ^ s) {{A}}> (([1] : List (Fin 5)) +> r))
      [target_tm]⊢⁺ (((l <+ ([3] : List (Fin 5))) <+
          ([1] : List (Fin 5)) ^ s) <{{A}} (([3] : List (Fin 5)) +> r)) := by
    run_steps
  have h4 := shift_A_1 s (l <+ ([3] : List (Fin 5))) (([3] : List (Fin 5)) +> r)
  rw [zPar1 3 s r] at h4
  have h5 : ((l <+ ([3] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ (s + 1) +> r))
      [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ (s + 1) +> r)) := by
    run_steps
  have h6 := shift_A_3 (s + 1) (l <+ ([1] : List (Fin 5))) r
  rw [zPal1 1 (s + 1) l] at h6
  exact ReachesPlus.trans_star
    (ReachesPlus.trans (ReachesPlus.trans (ReachesPlus.trans_star h1 h2) (ReachesPlus.trans_star h3
        h4)) h5) h6

/-- Peel `4` against `3^s 1^2 r`: `(l <+ [4]) <A 3^s 1^2 r ⊢⁺ l <A 3^(s+3) r`. -/
private theorem peel4_11 (s : Nat) (l r : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +> (([1, 1] : List (Fin 5)) +>
        r)))
    [target_tm]⊢⁺ (l <{{A}} (([3] : List (Fin 5)) ^ (s + 3) +> r)) := by
  have hr : (([1, 1] : List (Fin 5)) +> r) = (([1] : List (Fin 5)) +> (([1] : List (Fin 5)) +>
      r)) := rfl
  rw [hr]
  have h1 := eat4_3s_1 s l (([1] : List (Fin 5)) +> r)
  have h2 : ((l <+ ([1] : List (Fin 5)) ^ (s + 2)) {{A}}> (([1] : List (Fin 5)) +> r))
      [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5)) ^ (s + 2)) <{{A}} (([3] : List (Fin 5)) +> r)) := by
    run_steps
  have h3 := shift_A_1 (s + 2) l (([3] : List (Fin 5)) +> r)
  rw [zPar1 3 (s + 2) r] at h3
  exact ReachesPlus.trans_star (ReachesPlus.trans h1 h2) h3

/-- Peel `4` against `3^s 1 2 0^∞`: `(l <+ [4]) <A 3^s 1 2 0^∞ ⊢⁺ l <A 3^(s+2) 1 0^∞`. -/
private theorem peel4_12 (s : Nat) (l : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +> (([1] : List (Fin 5)) +>
        (([2] : List (Fin 5)) +> default))))
    [target_tm]⊢⁺ (l <{{A}} (([3] : List (Fin 5)) ^ (s + 2) +> (([1] : List (Fin 5)) +>
        default))) := by
  have h1 := eat4_3s_1 s l (([2] : List (Fin 5)) +> default)
  have h2 : ((l <+ ([1] : List (Fin 5)) ^ (s + 2)) {{A}}> (([2] : List (Fin 5)) +> default))
      [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5)) ^ (s + 2)) <{{A}} (([1] : List (Fin 5)) +>
          default)) := by
    run_steps
  have h3 := shift_A_1 (s + 2) l (([1] : List (Fin 5)) +> default)
  exact ReachesPlus.trans_star (ReachesPlus.trans h1 h2) h3

/-- Peel `4` against `3^s 1 0^∞`: `(l <+ [4]) <A 3^s 1 0^∞ ⊢⁺ l <A 3^(s+2) 1^2 0^∞`. -/
private theorem peel4_10 (s : Nat) (l : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +> (([1] : List (Fin 5)) +>
        default)))
    [target_tm]⊢⁺ (l <{{A}} (([3] : List (Fin 5)) ^ (s + 2) +> (([1, 1] : List (Fin 5)) +>
        default))) := by
  have h1 := eat4_3s_1 s l default
  have h2 := bounce_right_0 (l <+ ([1] : List (Fin 5)) ^ (s + 2))
  have h3 := shift_A_1 (s + 2) l (([1, 1] : List (Fin 5)) +> default)
  exact ReachesPlus.trans_star (ReachesPlus.trans h1 h2) h3

/-- Peel `4` against `3^s 0^∞`: `(l <+ [4]) <A 3^s 0^∞ ⊢⁺ l <A 3^(s+2) 1 0^∞`. -/
private theorem peel4_0 (s : Nat) (l : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +> default))
    [target_tm]⊢⁺ (l <{{A}} (([3] : List (Fin 5)) ^ (s + 2) +> (([1] : List (Fin 5)) +>
        default))) := by
  have h1 : ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +> default))
      [target_tm]⊢⁺ ((l <+ ([3] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ s +> default)) := by
    run_steps
  have h2 := shift_A_3 s (l <+ ([3] : List (Fin 5))) default
  have h3 := bounce_right_0 ((l <+ ([3] : List (Fin 5))) <+ ([1] : List (Fin 5)) ^ s)
  have h4 := shift_A_1 s (l <+ ([3] : List (Fin 5))) (([1, 1] : List (Fin 5)) +> default)
  have h5 : ((l <+ ([3] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +>
      (([1, 1] : List (Fin 5)) +> default)))
      [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ s +>
          (([1, 1] : List (Fin 5)) +> default))) := by
    run_steps
  have h6 := shift_A_3 s (l <+ ([1] : List (Fin 5))) (([1, 1] : List (Fin 5)) +> default)
  rw [zPal1 1 s l] at h6
  have h7 : ((l <+ ([1] : List (Fin 5)) ^ (s + 1)) {{A}}> (([1, 1] : List (Fin 5)) +> default))
      [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5)) ^ (s + 1)) <{{A}} (([3] : List (Fin 5)) +>
          (([1] : List (Fin 5)) +> default))) := by
    run_steps
  have h8 := shift_A_1 (s + 1) l (([3] : List (Fin 5)) +> (([1] : List (Fin 5)) +> default))
  rw [zPar1 3 (s + 1) (([1] : List (Fin 5)) +> default)] at h8
  exact ReachesPlus.trans_star
    (ReachesPlus.trans
      (ReachesPlus.trans
        (ReachesPlus.trans (ReachesPlus.trans_star h1 h2) (ReachesPlus.trans_star h3 h4))
        (ReachesPlus.trans_star h5 h6))
      h7)
    h8

/-- Peel `4` against `3^s 2 0^∞`: `(l <+ [4]) <A 3^s 2 0^∞ ⊢⁺ l <A 3^(s+2) 0^∞`. -/
private theorem peel4_2 (s : Nat) (l : ListBlank (Fin 5)) :
    ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +> (([2] : List (Fin 5)) +>
        default)))
    [target_tm]⊢⁺ (l <{{A}} (([3] : List (Fin 5)) ^ (s + 2) +> default)) := by
  have h1 : ((l <+ ([4] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +>
      (([2] : List (Fin 5)) +> default)))
      [target_tm]⊢⁺ ((l <+ ([3] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ s +>
          (([2] : List (Fin 5)) +> default))) := by
    run_steps
  have h2 := shift_A_3 s (l <+ ([3] : List (Fin 5))) (([2] : List (Fin 5)) +> default)
  have h3 : (((l <+ ([3] : List (Fin 5))) <+
      ([1] : List (Fin 5)) ^ s) {{A}}> (([2] : List (Fin 5)) +> default))
      [target_tm]⊢⁺ (((l <+ ([3] : List (Fin 5))) <+
          ([1] : List (Fin 5)) ^ s) <{{A}} (([1] : List (Fin 5)) +> default)) := by
    run_steps
  have h4 := shift_A_1 s (l <+ ([3] : List (Fin 5))) (([1] : List (Fin 5)) +> default)
  have h5 : ((l <+ ([3] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ s +>
      (([1] : List (Fin 5)) +> default)))
      [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5))) {{A}}> (([3] : List (Fin 5)) ^ s +>
          (([1] : List (Fin 5)) +> default))) := by
    run_steps
  have h6 := shift_A_3 s (l <+ ([1] : List (Fin 5))) (([1] : List (Fin 5)) +> default)
  rw [zPal1 1 s l] at h6
  have h7 : ((l <+ ([1] : List (Fin 5)) ^ (s + 1)) {{A}}> (([1] : List (Fin 5)) +> default))
      [target_tm]⊢⁺ ((l <+ ([1] : List (Fin 5)) ^ (s + 1)) <{{A}} (([3] : List (Fin 5)) +>
          default)) := by
    run_steps
  have h8 := shift_A_1 (s + 1) l (([3] : List (Fin 5)) +> default)
  rw [zPar1 3 (s + 1) default] at h8
  exact ReachesPlus.trans_star
    (ReachesPlus.trans
      (ReachesPlus.trans
        (ReachesPlus.trans (ReachesPlus.trans_star h1 h2) (ReachesPlus.trans_star h3 h4))
        (ReachesPlus.trans_star h5 h6))
      h7)
    h8

-- ============================================================================
-- Section 3: Canonical Configuration Families `Config_A`, `Config_C` & Border Sweeps
-- ============================================================================

private def Config_A (a b c : Nat) : Cfg (Fin 5) (Fin 2) :=
  ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ a)
    <{{A}} (([3] : List (Fin 5)) ^ b +> (([1] : List (Fin 5)) ^ c +> default))

private def Config_C (x y z : Nat) : Cfg (Fin 5) (Fin 2) :=
  ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ x)
    <{{A}} (([3] : List (Fin 5)) ^ y +> (([1] : List (Fin 5)) ^ z +> (([2] : List (Fin 5)) +>
        default)))

/-- Left-border bounce: `0^∞ 1 <A 3^m r ⊢⁺ 0^∞ 1 4^(m+1) B> r`. -/
private theorem left_border_sweep (m : Nat) (r : ListBlank (Fin 5)) :
    ((default <+ ([1] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ m +> r))
    [target_tm]⊢⁺ (((default <+ ([1] : List (Fin 5))) <+
        ([4] : List (Fin 5)) ^ (m + 1)) {{B}}> r) := by
  have h1 : ((default <+ ([1] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ m +> r))
      [target_tm]⊢⁺ ((default <+ ([1] : List (Fin 5))) {{B}}> (([3] : List (Fin 5)) +>
          (([3] : List (Fin 5)) ^ m +> r))) := by
    run_steps
  have hr : (([3] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ m +> r)) =
      (([3] : List (Fin 5)) ^ (m + 1) +> r) := rfl
  rw [hr] at h1
  have h2 := shift_B_3 (m + 1) (default <+ ([1] : List (Fin 5))) r
  exact ReachesPlus.trans_star h1 h2

/-- Left-border reflection with `1 0^∞` tail:
    `0^∞ 1 <A 3^(m+1) 1 0^∞ ⊢⁺ Config_A (m + 1) 3 1`. -/
private theorem left_border_r10 (m : Nat) :
    ((default <+ ([1] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ (m + 1) +>
        (([1] : List (Fin 5)) +> default)))
    [target_tm]⊢⁺ Config_A (m + 1) 3 1 := by
  have h1 := left_border_sweep (m + 1) (([1] : List (Fin 5)) +> default)
  rw [zPsl1 4 (m + 1) (default <+ ([1] : List (Fin 5)))] at h1
  have h2 := bounce_B_4_10 ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (m + 1))
  have h3 := peel4_11 0 ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (m + 1))
    (([1] : List (Fin 5)) +> default)
  have hz : (([3] : List (Fin 5)) ^ 0 +> (([1, 1] : List (Fin 5)) +> (([1] : List (Fin 5)) +>
      default))) =
      (([1, 1] : List (Fin 5)) +> (([1] : List (Fin 5)) +> default)) := rfl
  rw [hz] at h3
  exact ReachesPlus.trans (ReachesPlus.trans h1 h2) h3

/-- Left-border reflection with `1^2 0^∞` tail:
    `0^∞ 1 <A 3^(m+1) 1^2 0^∞ ⊢⁺ Config_A (m + 1) 3 2`. -/
private theorem left_border_r11 (m : Nat) :
    ((default <+ ([1] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ (m + 1) +>
        (([1, 1] : List (Fin 5)) +> default)))
    [target_tm]⊢⁺ Config_A (m + 1) 3 2 := by
  have h1 := left_border_sweep (m + 1) (([1, 1] : List (Fin 5)) +> default)
  rw [zPsl1 4 (m + 1) (default <+ ([1] : List (Fin 5)))] at h1
  have h2 := bounce_B_4_11 ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (m + 1))
  exact ReachesPlus.trans h1 h2

/-- Left-border reflection with blank `0^∞` tail:
    `0^∞ 1 <A 3^(m+3) 0^∞ ⊢⁺ Config_C 0 6 m`. -/
private theorem left_border_r0 (m : Nat) :
    ((default <+ ([1] : List (Fin 5))) <{{A}} (([3] : List (Fin 5)) ^ (m + 3) +> default))
    [target_tm]⊢⁺ Config_C 0 6 m := by
  have h1 := left_border_sweep (m + 3) default
  have h2 : (((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (m + 4)) {{B}}> default)
      [target_tm]⊢⁺ (((default <+ ([1] : List (Fin 5))) <+
          ([4] : List (Fin 5)) ^ (m + 4)) <{{B}} (([2] : List (Fin 5)) +> default)) := by
    run_steps
  have h3 := shift_B_4 (m + 4) (default <+ ([1] : List (Fin 5))) (([2] : List (Fin 5)) +> default)
  have h_split : (([1] : List (Fin 5)) ^ (m + 4) +> (([2] : List (Fin 5)) +> default)) =
      (([1, 1, 1, 1] : List (Fin 5)) +> (([1] : List (Fin 5)) ^ m +> (([2] : List (Fin 5)) +>
          default))) := by
    have hm : m + 4 = 4 + m := by omega
    rw [hm, list_pow_add, ← ListBlank.append_append]
    rfl
  rw [h_split] at h3
  have h4 := bounce_B_1111 (([1] : List (Fin 5)) ^ m +> (([2] : List (Fin 5)) +> default))
  exact ReachesPlus.trans (ReachesPlus.trans_star (ReachesPlus.trans h1 h2) h3) h4

-- ============================================================================
-- Section 4: Macro-Step Rules on `Config_A` and `Config_C`
-- ============================================================================

/-- Rule A0-one: `Config_A 1 b 0 ⊢⁺ Config_A (b + 2) 3 1`. -/
private theorem rule_A0_one (b : Nat) :
    (Config_A 1 b 0) [target_tm]⊢⁺ (Config_A (b + 2) 3 1) := by
  have h1 := peel4_0 b (default <+ ([1] : List (Fin 5)))
  have h2 := left_border_r10 (b + 1)
  exact ReachesPlus.trans h1 h2

/-- Rule A0-succ: `Config_A (a + 2) b 0 ⊢⁺ Config_A (a + 1) (b + 2) 1`. -/
private theorem rule_A0_succ (a b : Nat) :
    (Config_A (a + 2) b 0) [target_tm]⊢⁺ (Config_A (a + 1) (b + 2) 1) := by
  unfold Config_A
  rw [zPsl1 4 (a + 1) (default <+ ([1] : List (Fin 5)))]
  exact peel4_0 b ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (a + 1))

/-- Rule A1-one: `Config_A 1 b 1 ⊢⁺ Config_A (b + 2) 3 2`. -/
private theorem rule_A1_one (b : Nat) :
    (Config_A 1 b 1) [target_tm]⊢⁺ (Config_A (b + 2) 3 2) := by
  have h1 := peel4_10 b (default <+ ([1] : List (Fin 5)))
  have h2 := left_border_r11 (b + 1)
  exact ReachesPlus.trans h1 h2

/-- Rule A1-succ: `Config_A (a + 2) b 1 ⊢⁺ Config_A (a + 1) (b + 2) 2`. -/
private theorem rule_A1_succ (a b : Nat) :
    (Config_A (a + 2) b 1) [target_tm]⊢⁺ (Config_A (a + 1) (b + 2) 2) := by
  unfold Config_A
  rw [zPsl1 4 (a + 1) (default <+ ([1] : List (Fin 5)))]
  exact peel4_10 b ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (a + 1))

/-- Rule A2-one: `Config_A 1 b 2 ⊢⁺ Config_C 0 6 b`. -/
private theorem rule_A2_one (b : Nat) :
    (Config_A 1 b 2) [target_tm]⊢⁺ (Config_C 0 6 b) := by
  have h1 := peel4_11 b (default <+ ([1] : List (Fin 5))) default
  have h2 := left_border_r0 b
  exact ReachesPlus.trans h1 h2

/-- Rule A2-succ: `Config_A (a + 2) b 2 ⊢⁺ Config_A (a + 1) (b + 3) 0`. -/
private theorem rule_A2_succ (a b : Nat) :
    (Config_A (a + 2) b 2) [target_tm]⊢⁺ (Config_A (a + 1) (b + 3) 0) := by
  unfold Config_A
  rw [zPsl1 4 (a + 1) (default <+ ([1] : List (Fin 5)))]
  exact peel4_11 b ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (a + 1)) default

/-- Rule C0-z0 (Halting): `Config_C 0 y 0` reaches halting transition `B2 = ---`. -/
private theorem rule_C0_z0_halt (y : Nat) :
    ∃ cfg', ((Config_C 0 y 0) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨(((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (y + 1))
    {{B}}> (([2] : List (Fin 5)) +> default)),
    left_border_sweep y (([2] : List (Fin 5)) +> default), rfl⟩

/-- Rule C0-z1: `Config_C 0 y 1 ⊢⁺ Config_A (y + 1) 0 2`. -/
private theorem rule_C0_z1 (y : Nat) :
    (Config_C 0 y 1) [target_tm]⊢⁺ (Config_A (y + 1) 0 2) := by
  have h1 := left_border_sweep y (([1] : List (Fin 5)) +> (([2] : List (Fin 5)) +> default))
  have h2 := bounce_B_12 ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (y + 1))
  exact ReachesPlus.trans h1 h2

/-- Rule C0-z2 base (`y = 0`): `Config_C 0 0 2 ⊢⁺ Config_A 3 3 1`. -/
private theorem rule_C0_z2_zero :
    (Config_C 0 0 2) [target_tm]⊢⁺ (Config_A 3 3 1) := by
  unfold Config_C Config_A
  run_steps

/-- Rule C0-z2 step (`y + 1`): `Config_C 0 (y + 1) 2 ⊢⁺ Config_A (y + 1) 3 1`. -/
private theorem rule_C0_z2_succ (y : Nat) :
    (Config_C 0 (y + 1) 2) [target_tm]⊢⁺ (Config_A (y + 1) 3 1) := by
  have h1 := left_border_sweep (y + 1) (([1, 1] : List (Fin 5)) +> (([2] : List (Fin 5)) +>
      default))
  rw [zPsl1 4 (y + 1) (default <+ ([1] : List (Fin 5)))] at h1
  have h2 := bounce_B_4_112 ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (y + 1))
  exact ReachesPlus.trans h1 h2

/-- Rule C0-z3 (Reset): `Config_C 0 y (z + 3) ⊢⁺ Config_C y 4 z`. -/
private theorem rule_C0_z3 (y z : Nat) :
    (Config_C 0 y (z + 3)) [target_tm]⊢⁺ (Config_C y 4 z) := by
  have hz : (([1] : List (Fin 5)) ^ (z + 3) +> (([2] : List (Fin 5)) +> default)) =
      (([1, 1, 1] : List (Fin 5)) +> (([1] : List (Fin 5)) ^ z +> (([2] : List (Fin 5)) +>
          default))) := by
    have h3 : z + 3 = 3 + z := by omega
    rw [h3, list_pow_add, ← ListBlank.append_append]
    rfl
  have h1 := left_border_sweep y (([1] : List (Fin 5)) ^ (z + 3) +> (([2] : List (Fin 5)) +>
      default))
  rw [hz, zPsl1 4 y (default <+ ([1] : List (Fin 5)))] at h1
  have h2 := bounce_B_4_111 ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ y)
    (([1] : List (Fin 5)) ^ z +> (([2] : List (Fin 5)) +> default))
  exact ReachesPlus.trans h1 h2

/-- Rule C1-z0 (`x = 0, y = 0`): `Config_C 1 0 0 ⊢⁺ Config_A 5 3 1`. -/
private theorem rule_C1_x1_y0_z0 :
    (Config_C 1 0 0) [target_tm]⊢⁺ (Config_A 5 3 1) := by
  unfold Config_C Config_A
  run_steps

/-- Rule C1-z0 (`x = 0, y + 1`): `Config_C 1 (y + 1) 0 ⊢⁺ Config_C 0 6 y`. -/
private theorem rule_C1_x1_ysucc_z0 (y : Nat) :
    (Config_C 1 (y + 1) 0) [target_tm]⊢⁺ (Config_C 0 6 y) := by
  have h1 := peel4_2 (y + 1) (default <+ ([1] : List (Fin 5)))
  have h2 := left_border_r0 y
  exact ReachesPlus.trans h1 h2

/-- Rule C1-z0 (`x + 1`): `Config_C (x + 2) y 0 ⊢⁺ Config_A (x + 1) (y + 2) 0`. -/
private theorem rule_C1_x2_z0 (x y : Nat) :
    (Config_C (x + 2) y 0) [target_tm]⊢⁺ (Config_A (x + 1) (y + 2) 0) := by
  unfold Config_C Config_A
  rw [zPsl1 4 (x + 1) (default <+ ([1] : List (Fin 5)))]
  exact peel4_2 y ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (x + 1))

/-- Rule C1-z1 (`x = 0`): `Config_C 1 y 1 ⊢⁺ Config_A (y + 2) 3 1`. -/
private theorem rule_C1_x1_z1 (y : Nat) :
    (Config_C 1 y 1) [target_tm]⊢⁺ (Config_A (y + 2) 3 1) := by
  have h1 := peel4_12 y (default <+ ([1] : List (Fin 5)))
  have h2 := left_border_r10 (y + 1)
  exact ReachesPlus.trans h1 h2

/-- Rule C1-z1 (`x + 1`): `Config_C (x + 2) y 1 ⊢⁺ Config_A (x + 1) (y + 2) 1`. -/
private theorem rule_C1_x2_z1 (x y : Nat) :
    (Config_C (x + 2) y 1) [target_tm]⊢⁺ (Config_A (x + 1) (y + 2) 1) := by
  unfold Config_C Config_A
  rw [zPsl1 4 (x + 1) (default <+ ([1] : List (Fin 5)))]
  exact peel4_12 y ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ (x + 1))

/-- Rule C1-shift (`z + 2`): `Config_C (x + 1) y (z + 2) ⊢⁺ Config_C x (y + 3) z`. -/
private theorem rule_C1_z2_shift (x y z : Nat) :
    (Config_C (x + 1) y (z + 2)) [target_tm]⊢⁺ (Config_C x (y + 3) z) := by
  unfold Config_C
  rw [zPsl1 4 x (default <+ ([1] : List (Fin 5)))]
  have hz : (([1] : List (Fin 5)) ^ (z + 2) +> (([2] : List (Fin 5)) +> default)) =
      (([1, 1] : List (Fin 5)) +> (([1] : List (Fin 5)) ^ z +> (([2] : List (Fin 5)) +>
          default))) := by
    have h2 : z + 2 = 2 + z := by omega
    rw [h2, list_pow_add, ← ListBlank.append_append]
    rfl
  rw [hz]
  exact peel4_11 y ((default <+ ([1] : List (Fin 5))) <+ ([4] : List (Fin 5)) ^ x)
    (([1] : List (Fin 5)) ^ z +> (([2] : List (Fin 5)) +> default))

-- ============================================================================
-- Section 5: 5-Entry Closed `TapePatternSet` `ps` & Blank-Tape Reachability
-- ============================================================================

def pat_A0 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 .default) }

def pat_A1 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 .default)) }

def pat_A2 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.sym 1 (.sym 1 .default))) }

def pat_C0 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .default
    head  := some (0 : Fin 2)
    right := .sym 1 (.rep [3] 0 (.rep [1] 1 (.sym 2 .default))) }

def pat_C1 : TapePattern (Fin 5) (Fin 2) :=
  { left  := .rep [4] 0 (.sym 1 .default)
    head  := some (0 : Fin 2)
    right := .sym 4 (.rep [3] 1 (.rep [1] 2 (.sym 2 .default))) }

def ps : TapePatternSet (Fin 5) (Fin 2) :=
  [(pat_A0, .true), (pat_A1, .true), (pat_A2, .true), (pat_C0, .true), (pat_C1, .true)]

private theorem eval_pat_A0 (vars : Nat → Nat) :
    evalTapePattern pat_A0 vars = Config_A (vars 0 + 1) (vars 1) 0 := by
  simp only [evalTapePattern, evalTapeExpr, pat_A0, Config_A,
    list_pow_succ, list_pow_zero, List.singleton_append,
    ListBlank.append_cons, ListBlank.append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rfl

private theorem eval_pat_A1 (vars : Nat → Nat) :
    evalTapePattern pat_A1 vars = Config_A (vars 0 + 1) (vars 1) 1 := by
  simp only [evalTapePattern, evalTapeExpr, pat_A1, Config_A,
    list_pow_succ, list_pow_zero, List.singleton_append,
    ListBlank.append_cons, ListBlank.append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rfl

private theorem eval_pat_A2 (vars : Nat → Nat) :
    evalTapePattern pat_A2 vars = Config_A (vars 0 + 1) (vars 1) 2 := by
  simp only [evalTapePattern, evalTapeExpr, pat_A2, Config_A,
    list_pow_succ, list_pow_zero, List.singleton_append,
    ListBlank.append_cons, ListBlank.append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rfl

private theorem eval_pat_C0 (vars : Nat → Nat) :
    evalTapePattern pat_C0 vars = Config_C 0 (vars 0) (vars 1) := by
  simp only [evalTapePattern, evalTapeExpr, pat_C0, Config_C, list_pow_zero,
    ListBlank.append_cons, ListBlank.append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rfl

private theorem eval_pat_C1 (vars : Nat → Nat) :
    evalTapePattern pat_C1 vars = Config_C (vars 0 + 1) (vars 1) (vars 2) := by
  simp only [evalTapePattern, evalTapeExpr, pat_C1, Config_C, list_pow_succ,
    List.singleton_append, ListBlank.append_cons, ListBlank.append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rfl

private theorem mem_ps_A0 (a b : Nat) : IsInPatternSet ps (Config_A (a + 1) b 0) := by
  let vars : Nat → Nat := fun | 0 => a | 1 => b | _ => 0
  refine ⟨(pat_A0, .true), by simp [ps], vars, ?_, trivial⟩
  exact (eval_pat_A0 vars).symm

private theorem mem_ps_A1 (a b : Nat) : IsInPatternSet ps (Config_A (a + 1) b 1) := by
  let vars : Nat → Nat := fun | 0 => a | 1 => b | _ => 0
  refine ⟨(pat_A1, .true), by simp [ps], vars, ?_, trivial⟩
  exact (eval_pat_A1 vars).symm

private theorem mem_ps_A2 (a b : Nat) : IsInPatternSet ps (Config_A (a + 1) b 2) := by
  let vars : Nat → Nat := fun | 0 => a | 1 => b | _ => 0
  refine ⟨(pat_A2, .true), by simp [ps], vars, ?_, trivial⟩
  exact (eval_pat_A2 vars).symm

private theorem mem_ps_C (x y z : Nat) : IsInPatternSet ps (Config_C x y z) := by
  cases x with
  | zero =>
    let vars : Nat → Nat := fun | 0 => y | 1 => z | _ => 0
    refine ⟨(pat_C0, .true), by simp [ps], vars, ?_, trivial⟩
    exact (eval_pat_C0 vars).symm
  | succ x' =>
    let vars : Nat → Nat := fun | 0 => x' | 1 => y | 2 => z | _ => 0
    refine ⟨(pat_C1, .true), by simp [ps], vars, ?_, trivial⟩
    exact (eval_pat_C1 vars).symm

/-- Blank tape `init []` reaches `Config_A 4 3 1` in 51 steps. -/
private theorem init_reaches_A431 : (init []) [target_tm]⊢⁺ (Config_A 4 3 1) := by
  unfold init Config_A
  run_steps

private theorem is_closed_pattern_set_tm : IsClosedPatternSet target_tm ps := by
  refine ⟨⟨Config_A 4 3 1, ReachesPlus.to_star init_reaches_A431, mem_ps_A1 3 3⟩, ?_⟩
  rintro cfg ⟨entry, hentry, vars, rfl, _⟩
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl
  · rw [eval_pat_A0]
    rcases vars 0 with _ | a'
    · exact ⟨Config_A (vars 1 + 2) 3 1, rule_A0_one (vars 1), Or.inl (mem_ps_A1 (vars 1 + 1) 3)⟩
    · exact ⟨Config_A (a' + 1) (vars 1 + 2) 1, rule_A0_succ a' (vars 1),
        Or.inl (mem_ps_A1 a' (vars 1 + 2))⟩
  · rw [eval_pat_A1]
    rcases vars 0 with _ | a'
    · exact ⟨Config_A (vars 1 + 2) 3 2, rule_A1_one (vars 1), Or.inl (mem_ps_A2 (vars 1 + 1) 3)⟩
    · exact ⟨Config_A (a' + 1) (vars 1 + 2) 2, rule_A1_succ a' (vars 1),
        Or.inl (mem_ps_A2 a' (vars 1 + 2))⟩
  · rw [eval_pat_A2]
    rcases vars 0 with _ | a'
    · exact ⟨Config_C 0 6 (vars 1), rule_A2_one (vars 1), Or.inl (mem_ps_C 0 6 (vars 1))⟩
    · exact ⟨Config_A (a' + 1) (vars 1 + 3) 0, rule_A2_succ a' (vars 1),
        Or.inl (mem_ps_A0 a' (vars 1 + 3))⟩
  · rw [eval_pat_C0]
    rcases vars 1 with _ | _ | _ | z'
    · obtain ⟨cfg', hplus, hnone⟩ := rule_C0_z0_halt (vars 0)
      exact ⟨cfg', hplus, Or.inr hnone⟩
    · exact ⟨Config_A (vars 0 + 1) 0 2, rule_C0_z1 (vars 0), Or.inl (mem_ps_A2 (vars 0) 0)⟩
    · rcases vars 0 with _ | y'
      · exact ⟨Config_A 3 3 1, rule_C0_z2_zero, Or.inl (mem_ps_A1 2 3)⟩
      · exact ⟨Config_A (y' + 1) 3 1, rule_C0_z2_succ y', Or.inl (mem_ps_A1 y' 3)⟩
    · exact ⟨Config_C (vars 0) 4 z', rule_C0_z3 (vars 0) z', Or.inl (mem_ps_C (vars 0) 4 z')⟩
  · rw [eval_pat_C1]
    rcases vars 2 with _ | _ | z'
    · rcases vars 0 with _ | x'
      · rcases vars 1 with _ | y'
        · exact ⟨Config_A 5 3 1, rule_C1_x1_y0_z0, Or.inl (mem_ps_A1 4 3)⟩
        · exact ⟨Config_C 0 6 y', rule_C1_x1_ysucc_z0 y', Or.inl (mem_ps_C 0 6 y')⟩
      · exact ⟨Config_A (x' + 1) (vars 1 + 2) 0, rule_C1_x2_z0 x' (vars 1),
          Or.inl (mem_ps_A0 x' (vars 1 + 2))⟩
    · rcases vars 0 with _ | x'
      · exact ⟨Config_A (vars 1 + 2) 3 1, rule_C1_x1_z1 (vars 1),
          Or.inl (mem_ps_A1 (vars 1 + 1) 3)⟩
      · exact ⟨Config_A (x' + 1) (vars 1 + 2) 1, rule_C1_x2_z1 x' (vars 1),
          Or.inl (mem_ps_A1 x' (vars 1 + 2))⟩
    · exact ⟨Config_C (vars 0) (vars 1 + 3) z', rule_C1_z2_shift (vars 0) (vars 1) z',
        Or.inl (mem_ps_C (vars 0) (vars 1 + 3) z')⟩

/-- `ps` is a closed pattern set for `target`. -/
theorem is_closed_pattern_set : IsClosedPatternSet target ps :=
  target_eq_target_tm ▸ is_closed_pattern_set_tm

/-- `target` has a Collatz-like reduction via `ps`. -/
theorem has_collatz_reduction : HasCollatzReduction target :=
  ⟨ps, is_closed_pattern_set⟩

/-- `target` admits a compact closed `TapePatternSet` cryptid certificate (`ps.length ≤ 16`). -/
theorem is_cryptid : IsCryptid target :=
  ⟨ps, by decide, is_closed_pattern_set⟩

end BusyBeaver.M_1RB3LA1LA1RA3RA_2LB2RAHHH4RB1LB
