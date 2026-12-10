/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`

Formal `HasOdometerReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`.
-/

@[expose] public section

namespace BusyBeaver.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH

open Mathlib Relation Nat Turing BusyBeaver

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

private theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  match b with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private inductive OdomTok where
  | L0
  | L1
  | L2
  | L3
  | L4
deriving DecidableEq, Repr

@[simp]
private def odomWord : OdomTok → List (Fin 2)
  | .L0 => [0, 0, 1, 0]
  | .L1 => [1, 0, 1, 0]
  | .L2 => [1, 1, 0]
  | .L3 => [1, 1, 0, 0, 0, 1, 0]
  | .L4 => [0, 1, 0]

@[simp]
private def encOdom : List OdomTok → ListBlank (Fin 2)
  | [] => [1] +> default
  | t :: l => odomWord t +> encOdom l

private theorem encOdom_L3 (l : List OdomTok) : encOdom (.L3 :: l) =
  encOdom (.L2 :: .L0 :: l) := rfl

private theorem encOdom_non_surjective :
    ∃ t : ListBlank (Fin 2), ∀ stk : List OdomTok, encOdom stk ≠ t := by
  refine ⟨default, fun stk h => ?_⟩
  cases stk with
  | nil =>
    have h1 : (encOdom []).head = (default : ListBlank (Fin 2)).head := congrArg ListBlank.head h
    simp only [encOdom, ListBlank.append, ListBlank.head_cons, ListBlank.head_default_fin] at h1
    revert h1; decide
  | cons t tl =>
    cases t with
    | L0 =>
      have h1 : (encOdom (.L0 :: tl)).tail.tail.head =
        (default : ListBlank (Fin 2)).tail.tail.head :=
        congrArg (fun x => x.tail.tail.head) h
      simp only [encOdom, odomWord, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons,
        ListBlank.tail_default, ListBlank.head_default_fin] at h1
      revert h1; decide
    | L1 =>
      have h1 : (encOdom (.L1 :: tl)).head =
        (default : ListBlank (Fin 2)).head := congrArg ListBlank.head h
      simp only [encOdom, odomWord, ListBlank.append, ListBlank.head_cons,
        ListBlank.head_default_fin] at h1
      revert h1; decide
    | L2 =>
      have h1 : (encOdom (.L2 :: tl)).head =
        (default : ListBlank (Fin 2)).head := congrArg ListBlank.head h
      simp only [encOdom, odomWord, ListBlank.append, ListBlank.head_cons,
        ListBlank.head_default_fin] at h1
      revert h1; decide
    | L3 =>
      have h1 : (encOdom (.L3 :: tl)).head =
        (default : ListBlank (Fin 2)).head := congrArg ListBlank.head h
      simp only [encOdom, odomWord, ListBlank.append, ListBlank.head_cons,
        ListBlank.head_default_fin] at h1
      revert h1; decide
    | L4 =>
      have h1 : (encOdom (.L4 :: tl)).tail.head = (default : ListBlank (Fin 2)).tail.head :=
        congrArg (fun x => x.tail.head) h
      simp only [encOdom, odomWord, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons,
        ListBlank.tail_default, ListBlank.head_default_fin] at h1
      revert h1; decide

@[simp] private def cfg_R (l : List OdomTok) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  evalOdomR .leftOdom 1 [1, 0] (encOdom l) r

@[simp] private def cfg_L (l : List OdomTok) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  evalOdomL .leftOdom 2 [1, 0] (encOdom l) r

@[simp] private def cfg_D (l : List OdomTok) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ([1, 0] +> encOdom l) {{3}}> r

private def IsInOdomSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ stk w, cfg = evalOdomR .leftOdom 1 [1, 0] (encOdom stk) w

private theorem append_list_assoc (xs ys : List (Fin 2)) (w : ListBlank (Fin 2)) :
    (xs ++ ys) +> w = xs +> (ys +> w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem pow0_succ (k : Nat) (w : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (k + 1)) +> w = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ k) +> w) := by
  rfl

private theorem pow0_add3 (k : Nat) (w : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (k + 3)) +> w =
      (0 : Fin 2) >> 0 >> 0 >> ((([0] : List (Fin 2)) ^ k) +> w) := by
  rw [show k + 3 = (k + 2) + 1 by omega, pow0_succ,
      show k + 2 = (k + 1) + 1 by omega, pow0_succ, pow0_succ]

-- ============================================================================
-- Concrete Symbolic Transitions
-- ============================================================================

private theorem step_init_9 : (init []) [target_tm]⊢⁺ cfg_R [] ((1 : Fin 2) >> default) := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
    ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [h_init]; simp only [cfg_R, evalOdomR, encOdom, ListBlank.append]; bb_steps

private theorem step_R_0 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> r) := by
  simp only [cfg_L, cfg_R, evalOdomL, evalOdomR, ListBlank.append]; bb_steps

private theorem step_R_11 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 1 >> r)) [target_tm]⊢⁺ cfg_L l ((0 : Fin 2) >> 0 >> r) := by
  simp only [cfg_L, cfg_R, evalOdomL, evalOdomR, ListBlank.append]; bb_steps

private theorem step_R_100 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_R_1010 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_R_1011_to_D (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 0 >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_D (.L0 :: l) r := by
  simp only [cfg_R, cfg_D, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_D_1_halt (l : List OdomTok) (r : ListBlank (Fin 2)) :
    ∃ cfg_halt,
      ((cfg_D l ((1 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  refine ⟨⟨some 5, ⟨1, (0 : Fin 2) >> encOdom l, (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
  simp only [cfg_D, ListBlank.append]; bb_steps

private theorem step_D_00 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_D l ((0 : Fin 2) >> 0 >> r)) [target_tm]⊢⁺ cfg_R l ((0 : Fin 2) >> 0 >> r) := by
  simp only [cfg_D, cfg_R, evalOdomR, ListBlank.append]; bb_steps

private theorem step_D_010 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_D l ((0 : Fin 2) >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L4 :: l) r := by
  simp only [cfg_D, cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_D_011 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_D l ((0 : Fin 2) >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_D (.L4 :: l) r := by
  simp only [cfg_D, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_R_blk_div (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ([1, 0, 1, 0, 1, 0, 0] +> r)) [target_tm]⊢⁺ cfg_R (.L3 :: l) r := by
  change (cfg_R l ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L3 :: l) r
  have h1 := step_R_1010 l ((1 : Fin 2) >> 0 >> 0 >> r)
  have h2 := step_R_100 (.L0 :: l) r
  simpa only [cfg_R, encOdom_L3] using ReachesPlus.trans h1 h2

private theorem step_L_nil (r : ListBlank (Fin 2)) :
    (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] ((1 : Fin 2) >> 0 >> r) := by
  simp only [cfg_L, cfg_R, evalOdomL, evalOdomR, encOdom, ListBlank.append]; bb_steps

private theorem step_L_L0 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r := by
  simp only [cfg_L, cfg_R, evalOdomL, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_L_L1 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r) := by
  simp only [cfg_L, evalOdomL, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_L_L4 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L4 :: l) r) [target_tm]⊢⁺ cfg_R (.L2 :: l) r := by
  simp only [cfg_L, cfg_R, evalOdomL, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_C_L2 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    ((encOdom (.L2 :: l)) <{{2}} r) [target_tm]⊢⁺ ((encOdom l) <{{2}} ((0 : Fin 2) >> 0 >> 0 >> r))
      := by
  simp only [encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_C_nil_0 (r : ListBlank (Fin 2)) :
    ((encOdom []) <{{2}} ((0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_R [] ((0 : Fin 2) >> r) := by
  simp only [cfg_R, evalOdomR, encOdom, ListBlank.append]; bb_steps

private theorem step_C_L1_0 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    ((encOdom (.L1 :: l)) <{{2}} ((0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_R l ((0 : Fin 2) >> 0 >> 0
      >> r) := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_C_L0_00 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    ((encOdom (.L0 :: l)) <{{2}} ((0 : Fin 2) >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L1 :: l) r := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_C_L4_0 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    ((encOdom (.L4 :: l)) <{{2}} ((0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_R l ((1 : Fin 2) >> 0 >> r)
      := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_C_L4_00 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    ((encOdom (.L4 :: l)) <{{2}} ((0 : Fin 2) >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r :=
  ReachesPlus.trans (step_C_L4_0 l ((0 : Fin 2) >> r)) (step_R_100 l r)

-- ============================================================================
-- Universal Odometer Step, Potential, Capacity, Decrement, and Drain
-- ============================================================================

private def stepR1With (stepFn : List OdomTok → Sum (List OdomTok) (List (Fin 2))) :
    Nat → List OdomTok → Sum (List OdomTok) (List (Fin 2))
  | 0, s =>
    match stepFn s with
    | .inr dr1 => .inr (dr1 ++ [1, 1, 0])
    | .inl s1 =>
      match stepFn s1 with
      | .inr dr2 => .inr (dr2 ++ [0, 0, 0])
      | .inl s2 =>
        match stepFn s2 with
        | .inr dr3 => .inr (dr3 ++ [1, 0, 0])
        | .inl s3 => .inl (.L2 :: s3)
  | q + 1, s =>
    match stepFn s with
    | .inr dr1 => .inr (dr1 ++ [1] ++ (([0] : List (Fin 2)) ^ (3 * q + 3)) ++ [1, 0])
    | .inl s1 => stepR1With stepFn q (.L2 :: s1)

private def stepR2With (stepFn : List OdomTok → Sum (List OdomTok) (List (Fin 2))) :
    Nat → List OdomTok → Sum (List OdomTok) (List (Fin 2))
  | 0, s =>
    match stepFn s with
    | .inr dr1 => .inr (dr1 ++ [1, 0, 1, 0])
    | .inl s1 => .inl (.L0 :: s1)
  | q + 1, s =>
    match stepFn s with
    | .inr dr1 => .inr (dr1 ++ [1] ++ (([0] : List (Fin 2)) ^ (3 * q + 4)) ++ [1, 0])
    | .inl s1 => stepR2With stepFn q (.L2 :: s1)

private def stepL2With (stepFn : List OdomTok → Sum (List OdomTok) (List (Fin 2))) :
    Nat → List OdomTok → Sum (List OdomTok) (List (Fin 2))
  | m, [] => .inr ((([0] : List (Fin 2)) ^ (3 * m + 3)) ++ [1, 0])
  | m, .L2 :: tl => stepL2With stepFn (m + 1) tl
  | m, .L0 :: u => stepR1With stepFn m (.L1 :: u)
  | m, .L4 :: u => stepR1With stepFn m (.L2 :: u)
  | m, .L1 :: u => stepR2With stepFn (m + 1) u
  | m, .L3 :: u =>
    match stepFn u with
    | .inr dru => .inr (dru ++ [1, 0, 1, 0, 1] ++ (([0] : List (Fin 2)) ^ (3 * m + 3)) ++ [1, 0])
    | .inl u1 => stepR1With stepFn m (.L3 :: u1)

private def stepOne_fuel : Nat → List OdomTok → Sum (List OdomTok) (List (Fin 2))
  | 0, _ => .inr [1, 0]
  | _ + 1, [] => .inr [1, 0]
  | _ + 1, .L0 :: tl => .inl (.L1 :: tl)
  | _ + 1, .L4 :: tl => .inl (.L2 :: tl)
  | n + 1, .L1 :: tl =>
    match stepOne_fuel n tl with
    | .inr dr => .inr (dr ++ [1, 0, 1, 0])
    | .inl tl1 => .inl (.L0 :: tl1)
  | n + 1, .L3 :: tl =>
    match stepOne_fuel n tl with
    | .inr dr1 => .inr (dr1 ++ [1, 0, 1, 0, 1, 1, 0])
    | .inl tl1 =>
      match stepOne_fuel n tl1 with
      | .inr dr2 => .inr (dr2 ++ [1, 0, 1, 0, 1, 0, 0])
      | .inl tl2 => .inl (.L3 :: tl2)
  | n + 1, .L2 :: tl => stepL2With (stepOne_fuel n) 0 tl

private def stepOne (stk : List OdomTok) : Sum (List OdomTok) (List (Fin 2)) :=
  stepOne_fuel stk.length stk

private theorem stepR1With_len {stepFn : List OdomTok → Sum (List OdomTok) (List (Fin 2))} {N : Nat}
    (hlen : ∀ s, s.length ≤ N → ∀ s', stepFn s = .inl s' → s'.length = s.length) :
    ∀ q s, q + s.length ≤ N →
      ∀ res, stepR1With stepFn q s = .inl res → res.length = q + 1 + s.length
  | 0, s, hqs, res, h => by
    simp only [stepR1With, Nat.zero_add] at hqs h
    rcases h1 : stepFn s with s1 | _ <;> simp only [h1] at h
    · have hl1 : s1.length = s.length := hlen s hqs s1 h1
      rcases h2 : stepFn s1 with s2 | _ <;> simp only [h2] at h
      · have hl2 : s2.length = s1.length := hlen s1 (by omega) s2 h2
        rcases h3 : stepFn s2 with s3 | _ <;> simp only [h3] at h
        · have hl3 : s3.length = s2.length := hlen s2 (by omega) s3 h3
          injection h with h; subst h; simp [hl1, hl2, hl3]; omega
        · cases h
      · cases h
    · cases h
  | q + 1, s, hqs, res, h => by
    simp only [stepR1With] at h
    rcases h1 : stepFn s with s1 | _ <;> simp only [h1] at h
    · have hl1 : s1.length = s.length := hlen s (by omega) s1 h1
      have ih := stepR1With_len hlen q (.L2 :: s1) (by simp [hl1]; omega) res h
      simp [hl1] at ih; omega
    · cases h

private theorem stepR2With_len {stepFn : List OdomTok → Sum (List OdomTok) (List (Fin 2))} {N : Nat}
    (hlen : ∀ s, s.length ≤ N → ∀ s', stepFn s = .inl s' → s'.length = s.length) :
    ∀ q s, q + s.length ≤ N →
      ∀ res, stepR2With stepFn q s = .inl res → res.length = q + 1 + s.length
  | 0, s, hqs, res, h => by
    simp only [stepR2With, Nat.zero_add] at hqs h
    rcases h1 : stepFn s with s1 | _ <;> simp only [h1] at h
    · have hl1 : s1.length = s.length := hlen s hqs s1 h1
      injection h with h; subst h; simp [hl1]; omega
    · cases h
  | q + 1, s, hqs, res, h => by
    simp only [stepR2With] at h
    rcases h1 : stepFn s with s1 | _ <;> simp only [h1] at h
    · have hl1 : s1.length = s.length := hlen s (by omega) s1 h1
      have ih := stepR2With_len hlen q (.L2 :: s1) (by simp [hl1]; omega) res h
      simp [hl1] at ih; omega
    · cases h

private theorem stepL2With_len {stepFn : List OdomTok → Sum (List OdomTok) (List (Fin 2))} {N : Nat}
    (hlen : ∀ s, s.length ≤ N → ∀ s', stepFn s = .inl s' → s'.length = s.length) :
    ∀ rest m, m + rest.length ≤ N →
      ∀ res, stepL2With stepFn m rest = .inl res → res.length = m + 1 + rest.length
  | [], _, _, _, h => by simp [stepL2With] at h
  | .L2 :: tl, m, hm, res, h => by
    simp only [stepL2With] at h
    have ih := stepL2With_len hlen tl (m + 1) (by simp at hm; omega) res h
    simp; omega
  | .L0 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    have ih := stepR1With_len hlen m (.L1 :: u) (by simp at hm ⊢; omega) res h
    simp at ih ⊢; omega
  | .L4 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    have ih := stepR1With_len hlen m (.L2 :: u) (by simp at hm ⊢; omega) res h
    simp at ih ⊢; omega
  | .L1 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    have ih := stepR2With_len hlen (m + 1) u (by simp at hm; omega) res h
    simp; omega
  | .L3 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    rcases hu : stepFn u with u1 | _ <;> simp only [hu] at h
    · have hlu : u1.length = u.length := hlen u (by simp at hm; omega) u1 hu
      have ih := stepR1With_len hlen m (.L3 :: u1) (by simp [hlu] at hm ⊢; omega) res h
      simp [hlu] at ih ⊢; omega
    · cases h

private theorem stepOne_fuel_len :
    ∀ (n : Nat) (stk : List OdomTok), stk.length ≤ n →
      ∀ stk', stepOne_fuel n stk = .inl stk' → stk'.length = stk.length
  | 0, _, _, _, h => by simp [stepOne_fuel] at h
  | n + 1, [], _, _, h => by simp [stepOne_fuel] at h
  | n + 1, .L0 :: tl, _, stk', h => by
    simp only [stepOne_fuel, Sum.inl.injEq] at h; subst h; rfl
  | n + 1, .L4 :: tl, _, stk', h => by
    simp only [stepOne_fuel, Sum.inl.injEq] at h; subst h; rfl
  | n + 1, .L1 :: tl, hlen, stk', h => by
    simp only [stepOne_fuel] at h
    rcases h1 : stepOne_fuel n tl with tl1 | _ <;> simp only [h1] at h
    · injection h with h; subst h
      have ih := stepOne_fuel_len n tl (by simp at hlen; omega) tl1 h1
      simp [ih]
    · cases h
  | n + 1, .L3 :: tl, hlen, stk', h => by
    simp only [stepOne_fuel] at h
    have htl : tl.length ≤ n := by simp at hlen; omega
    rcases h1 : stepOne_fuel n tl with tl1 | _ <;> simp only [h1] at h
    · have hl1 : tl1.length = tl.length := stepOne_fuel_len n tl htl tl1 h1
      rcases h2 : stepOne_fuel n tl1 with tl2 | _ <;> simp only [h2] at h
      · injection h with h; subst h
        have hl2 : tl2.length = tl1.length := stepOne_fuel_len n tl1 (by omega) tl2 h2
        simp [hl1, hl2]
      · cases h
    · cases h
  | n + 1, .L2 :: tl, hlen, stk', h => by
    simp only [stepOne_fuel] at h
    have ih := stepL2With_len (fun s hs => stepOne_fuel_len n s hs) tl 0
      (by simp only [List.length_cons] at hlen; omega) stk' h
    simp at ih ⊢; omega

private theorem stepR1With_congr {f g : List OdomTok → Sum (List OdomTok) (List (Fin 2))} {N : Nat}
    (heq : ∀ s, s.length ≤ N → f s = g s)
    (hlen : ∀ s, s.length ≤ N → ∀ s', f s = .inl s' → s'.length = s.length) :
    ∀ q s, q + s.length ≤ N → stepR1With f q s = stepR1With g q s
  | 0, s, hqs => by
    simp only [stepR1With, Nat.zero_add] at hqs ⊢
    rw [← heq s hqs]
    rcases h1 : f s with s1 | _ <;> simp only []
    · have hl1 := hlen s hqs s1 h1
      rw [← heq s1 (by omega)]
      rcases h2 : f s1 with s2 | _ <;> simp only []
      · have hl2 := hlen s1 (by omega) s2 h2
        rw [← heq s2 (by omega)]
  | q + 1, s, hqs => by
    simp only [stepR1With]
    rw [← heq s (by omega)]
    rcases h1 : f s with s1 | _ <;> simp only []
    · have hl1 := hlen s (by omega) s1 h1
      exact stepR1With_congr heq hlen q (.L2 :: s1) (by simp [hl1]; omega)

private theorem stepR2With_congr {f g : List OdomTok → Sum (List OdomTok) (List (Fin 2))} {N : Nat}
    (heq : ∀ s, s.length ≤ N → f s = g s)
    (hlen : ∀ s, s.length ≤ N → ∀ s', f s = .inl s' → s'.length = s.length) :
    ∀ q s, q + s.length ≤ N → stepR2With f q s = stepR2With g q s
  | 0, s, hqs => by
    simp only [stepR2With, Nat.zero_add] at hqs ⊢
    rw [← heq s hqs]
  | q + 1, s, hqs => by
    simp only [stepR2With]
    rw [← heq s (by omega)]
    rcases h1 : f s with s1 | _ <;> simp only []
    · have hl1 := hlen s (by omega) s1 h1
      exact stepR2With_congr heq hlen q (.L2 :: s1) (by simp [hl1]; omega)

private theorem stepL2With_congr {f g : List OdomTok → Sum (List OdomTok) (List (Fin 2))} {N : Nat}
    (heq : ∀ s, s.length ≤ N → f s = g s)
    (hlen : ∀ s, s.length ≤ N → ∀ s', f s = .inl s' → s'.length = s.length) :
    ∀ rest m, m + rest.length ≤ N → stepL2With f m rest = stepL2With g m rest
  | [], _, _ => rfl
  | .L2 :: tl, m, hm => stepL2With_congr heq hlen tl (m + 1) (by simp at hm; omega)
  | .L0 :: u, m, hm => stepR1With_congr heq hlen m (.L1 :: u) (by simp at hm ⊢; omega)
  | .L4 :: u, m, hm => stepR1With_congr heq hlen m (.L2 :: u) (by simp at hm ⊢; omega)
  | .L1 :: u, m, hm => stepR2With_congr heq hlen (m + 1) u (by simp at hm; omega)
  | .L3 :: u, m, hm => by
    simp only [stepL2With]
    rw [← heq u (by simp at hm; omega)]
    rcases hu : f u with u1 | _ <;> simp only []
    · have hlu := hlen u (by simp at hm; omega) u1 hu
      exact stepR1With_congr heq hlen m (.L3 :: u1) (by simp [hlu] at hm ⊢; omega)

private theorem stepOne_fuel_eq :
    ∀ (f₁ f₂ : Nat) (stk : List OdomTok),
      stk.length ≤ f₁ → stk.length ≤ f₂ → stepOne_fuel f₁ stk = stepOne_fuel f₂ stk
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, [], _, _ => rfl
  | 0, _ + 1, _ :: _, h1, _ => by simp at h1
  | _ + 1, 0, [], _, _ => rfl
  | _ + 1, 0, _ :: _, _, h2 => by simp at h2
  | n₁ + 1, n₂ + 1, stk, h1, h2 => by
    cases stk with
    | nil => rfl
    | cons t tl =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h1 h2
      cases t with
      | L0 => rfl
      | L4 => rfl
      | L1 =>
        simp only [stepOne_fuel]
        rw [stepOne_fuel_eq n₁ n₂ tl h1 h2]
      | L3 =>
        simp only [stepOne_fuel]
        have heq1 := stepOne_fuel_eq n₁ n₂ tl h1 h2
        rw [← heq1]
        rcases htl1 : stepOne_fuel n₁ tl with tl1 | _ <;> simp only []
        · have hl1 := stepOne_fuel_len n₁ tl h1 tl1 htl1
          rw [stepOne_fuel_eq n₁ n₂ tl1 (by omega) (by omega)]
      | L2 =>
        simp only [stepOne_fuel]
        exact @stepL2With_congr _ _ (min n₁ n₂)
          (fun s hs => stepOne_fuel_eq n₁ n₂ s (by omega) (by omega))
          (fun s hs => stepOne_fuel_len n₁ s (by omega))
          tl 0 (by simp; omega)

private theorem stepOne_eq_fuel (n : Nat) (stk : List OdomTok) (h : stk.length ≤ n) :
    stepOne_fuel n stk = stepOne stk :=
  stepOne_fuel_eq n stk.length stk h (Nat.le_refl _)

private theorem stepOne_len (stk stk' : List OdomTok) (h : stepOne stk = .inl stk') :
    stk'.length = stk.length :=
  stepOne_fuel_len stk.length stk (Nat.le_refl _) stk' h

@[simp] private theorem stepOne_nil : stepOne [] = .inr [1, 0] := rfl
@[simp] private theorem stepOne_L0 (tl : List OdomTok) : stepOne (.L0 :: tl) =
  .inl (.L1 :: tl) := rfl
@[simp] private theorem stepOne_L4 (tl : List OdomTok) : stepOne (.L4 :: tl) =
  .inl (.L2 :: tl) := rfl

private theorem stepOne_L1 (tl : List OdomTok) :
    stepOne (.L1 :: tl) =
      match stepOne tl with
      | .inr dr => .inr (dr ++ [1, 0, 1, 0])
      | .inl tl1 => .inl (.L0 :: tl1) := by
  change stepOne_fuel (tl.length + 1) (.L1 :: tl) = _
  simp only [stepOne_fuel]
  rw [stepOne_eq_fuel tl.length tl (Nat.le_refl _)]

private theorem stepOne_L3 (tl : List OdomTok) :
    stepOne (.L3 :: tl) =
      match stepOne tl with
      | .inr dr1 => .inr (dr1 ++ [1, 0, 1, 0, 1, 1, 0])
      | .inl tl1 =>
        match stepOne tl1 with
        | .inr dr2 => .inr (dr2 ++ [1, 0, 1, 0, 1, 0, 0])
        | .inl tl2 => .inl (.L3 :: tl2) := by
  change stepOne_fuel (tl.length + 1) (.L3 :: tl) = _
  simp only [stepOne_fuel]
  rw [stepOne_eq_fuel tl.length tl (Nat.le_refl _)]
  rcases h1 : stepOne tl with tl1 | _ <;> simp only []
  · have hl1 := stepOne_len tl tl1 h1
    rw [stepOne_eq_fuel tl.length tl1 (by omega)]

private theorem stepOne_L2 (tl : List OdomTok) :
    stepOne (.L2 :: tl) = stepL2With stepOne 0 tl := by
  change stepOne_fuel (tl.length + 1) (.L2 :: tl) = _
  simp only [stepOne_fuel]
  exact stepL2With_congr
    (fun s hs => stepOne_eq_fuel tl.length s hs)
    (fun s hs => stepOne_fuel_len tl.length s hs)
    tl 0 (by simp)

-- ============================================================================
-- Potential Bound & Capacity Equations
-- ============================================================================

@[simp]
private def pot : List OdomTok → Nat
  | [] => 0
  | .L0 :: tl => 2 * pot tl + 1
  | .L1 :: tl => 2 * pot tl
  | .L2 :: tl => pot tl
  | .L3 :: tl => pot tl
  | .L4 :: tl => pot tl + 1

private theorem stepR1_pot {N : Nat}
    (ih : ∀ s, s.length ≤ N → ∀ s', stepOne s = .inl s' → pot s' < pot s) :
    ∀ q s, q + s.length ≤ N → ∀ res, stepR1With stepOne q s = .inl res → pot res < pot s
  | 0, s, hqs, res, h => by
    simp only [stepR1With, Nat.zero_add] at hqs h
    rcases h1 : stepOne s with s1 | _ <;> simp only [h1] at h
    · have hp1 := ih s hqs s1 h1
      have hl1 := stepOne_len s s1 h1
      rcases h2 : stepOne s1 with s2 | _ <;> simp only [h2] at h
      · have hp2 := ih s1 (by omega) s2 h2
        have hl2 := stepOne_len s1 s2 h2
        rcases h3 : stepOne s2 with s3 | _ <;> simp only [h3] at h
        · have hp3 := ih s2 (by omega) s3 h3
          injection h with h; subst h; simp; omega
        · cases h
      · cases h
    · cases h
  | q + 1, s, hqs, res, h => by
    simp only [stepR1With] at h
    rcases h1 : stepOne s with s1 | _ <;> simp only [h1] at h
    · have hp1 := ih s (by omega) s1 h1
      have hl1 := stepOne_len s s1 h1
      have hp2 := stepR1_pot ih q (.L2 :: s1) (by simp [hl1]; omega) res h
      simp at hp2; omega
    · cases h

private theorem stepR2_pot {N : Nat}
    (ih : ∀ s, s.length ≤ N → ∀ s', stepOne s = .inl s' → pot s' < pot s) :
    ∀ q s, q + s.length ≤ N → ∀ res, stepR2With stepOne q s = .inl res → pot res + 1 ≤ 2 * pot s
  | 0, s, hqs, res, h => by
    simp only [stepR2With, Nat.zero_add] at hqs h
    rcases h1 : stepOne s with s1 | _ <;> simp only [h1] at h
    · have hp1 := ih s hqs s1 h1
      injection h with h; subst h; simp; omega
    · cases h
  | q + 1, s, hqs, res, h => by
    simp only [stepR2With] at h
    rcases h1 : stepOne s with s1 | _ <;> simp only [h1] at h
    · have hp1 := ih s (by omega) s1 h1
      have hl1 := stepOne_len s s1 h1
      have hp2 := stepR2_pot ih q (.L2 :: s1) (by simp [hl1]; omega) res h
      simp at hp2; omega
    · cases h

private theorem stepL2_pot {N : Nat}
    (ih : ∀ s, s.length ≤ N → ∀ s', stepOne s = .inl s' → pot s' < pot s) :
    ∀ rest m, m + rest.length ≤ N → ∀ res, stepL2With stepOne m rest = .inl res → pot res < pot rest
  | [], _, _, _, h => by simp [stepL2With] at h
  | .L2 :: tl, m, hm, res, h => by
    simp only [stepL2With] at h
    simpa using stepL2_pot ih tl (m + 1) (by simp at hm; omega) res h
  | .L0 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    have hp := stepR1_pot ih m (.L1 :: u) (by simp at hm ⊢; omega) res h
    simp at hp ⊢; omega
  | .L4 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    have hp := stepR1_pot ih m (.L2 :: u) (by simp at hm ⊢; omega) res h
    simp at hp ⊢; omega
  | .L1 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    have hp := stepR2_pot ih (m + 1) u (by simp at hm; omega) res h
    simp; omega
  | .L3 :: u, m, hm, res, h => by
    simp only [stepL2With] at h
    rcases hu : stepOne u with u1 | _ <;> simp only [hu] at h
    · have hpu := ih u (by simp at hm; omega) u1 hu
      have hlu := stepOne_len u u1 hu
      have hp := stepR1_pot ih m (.L3 :: u1) (by simp [hlu] at hm ⊢; omega) res h
      simp at hp ⊢; omega
    · cases h

private theorem stepOne_pot_aux (n : Nat) :
    ∀ stk : List OdomTok, stk.length ≤ n → ∀ stk',
      stepOne stk = .inl stk' → pot stk' < pot stk := by
  induction n with
  | zero =>
    intro stk hlen _ h
    cases stk with
    | nil => simp at h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro stk hlen stk' h
    cases stk with
    | nil => simp at h
    | cons t tl =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      cases t with
      | L0 => rw [stepOne_L0] at h; injection h with h; subst h; simp
      | L4 => rw [stepOne_L4] at h; injection h with h; subst h; simp
      | L1 =>
        rw [stepOne_L1] at h
        rcases h1 : stepOne tl with tl1 | _ <;> simp only [h1] at h
        · injection h with h; subst h
          have hp := ih tl hlen tl1 h1
          simp; omega
        · cases h
      | L3 =>
        rw [stepOne_L3] at h
        rcases h1 : stepOne tl with tl1 | _ <;> simp only [h1] at h
        · have hp1 := ih tl hlen tl1 h1
          have hl1 := stepOne_len tl tl1 h1
          rcases h2 : stepOne tl1 with tl2 | _ <;> simp only [h2] at h
          · injection h with h; subst h
            have hp2 := ih tl1 (by omega) tl2 h2
            simp; omega
          · cases h
        · cases h
      | L2 =>
        rw [stepOne_L2] at h
        simpa using stepL2_pot ih tl 0 (by omega) stk' h

private theorem stepOne_pot (stk stk' : List OdomTok) (h : stepOne stk =
  .inl stk') : pot stk' < pot stk :=
  stepOne_pot_aux stk.length stk (Nat.le_refl _) stk' h

private def iterCap : Nat → List OdomTok → Nat
  | 0, _ => 0
  | n + 1, stk =>
    match stepOne stk with
    | .inr _ => 0
    | .inl stk' => 1 + iterCap n stk'

private def cap (stk : List OdomTok) : Nat := iterCap (pot stk) stk

private def dec (stk : List OdomTok) : List OdomTok :=
  match stepOne stk with
  | .inl stk' => stk'
  | .inr _ => stk

private def drain (stk : List OdomTok) : List (Fin 2) :=
  match stepOne stk with
  | .inl _ => [1]
  | .inr dr => dr

private theorem iterCap_eq_aux (k : Nat) :
    ∀ (fuel : Nat) (stk : List OdomTok),
      pot stk ≤ k → pot stk ≤ fuel → iterCap fuel stk = cap stk := by
  induction k with
  | zero =>
    intro fuel stk hp _
    have hp0 : pot stk = 0 := by omega
    unfold cap; rw [hp0]
    cases fuel with
    | zero => rfl
    | succ f =>
      simp only [iterCap]
      rcases hs : stepOne stk with stk' | _ <;> simp only []
      · exfalso; have := stepOne_pot stk stk' hs; omega
  | succ k ih =>
    intro fuel stk hp hpf
    by_cases hp0 : pot stk = 0
    · unfold cap; rw [hp0]
      cases fuel with
      | zero => rfl
      | succ f =>
        simp only [iterCap]
        rcases hs : stepOne stk with stk' | _ <;> simp only []
        · exfalso; have := stepOne_pot stk stk' hs; omega
    · obtain ⟨p, hp'⟩ : ∃ p, pot stk = p + 1 := ⟨pot stk - 1, by omega⟩
      obtain ⟨f, hf'⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold cap; rw [hp', hf']
      simp only [iterCap]
      rcases hs : stepOne stk with stk' | _ <;> simp only []
      · have hpot' : pot stk' < p + 1 := by rw [← hp']; exact stepOne_pot stk stk' hs
        have ih1 := ih f stk' (by omega) (by omega)
        have ih2 := ih p stk' (by omega) (by omega)
        rw [ih1, ih2]

private theorem cap_of_inr {stk : List OdomTok} {dr : List (Fin 2)} (h : stepOne stk = .inr dr) :
    cap stk = 0 := by
  unfold cap
  cases pot stk with
  | zero => rfl
  | succ p => simp [iterCap, h]

private theorem cap_of_inl {stk stk' : List OdomTok} (h : stepOne stk = .inl stk') :
    cap stk = 1 + cap stk' := by
  have hpot := stepOne_pot stk stk' h
  obtain ⟨p, hp⟩ : ∃ p, pot stk = p + 1 := ⟨pot stk - 1, by omega⟩
  nth_rw 1 [cap]
  rw [hp]
  simp only [iterCap, h]
  rw [iterCap_eq_aux p p stk' (by omega) (by omega)]

@[simp] private theorem cap_nil : cap [] = 0 := rfl

private theorem length_dec (stk : List OdomTok) : (dec stk).length = stk.length := by
  unfold dec
  rcases h : stepOne stk with stk' | _ <;> simp only []
  · exact stepOne_len stk stk' h

private theorem cap_dec (stk : List OdomTok) (h : cap stk ≥ 1) : cap (dec stk) = cap stk - 1 := by
  unfold dec
  rcases hs : stepOne stk with stk' | dr
  · have hc := cap_of_inl hs; dsimp only; omega
  · have hc := cap_of_inr hs; omega

private theorem cap_L0_L1_aux (n : Nat) :
    ∀ tl : List OdomTok, pot tl ≤ n →
      cap (.L0 :: tl) = 2 * cap tl + 1 ∧ cap (.L1 :: tl) = 2 * cap tl := by
  induction n with
  | zero =>
    intro tl hp
    have h1 : cap (.L1 :: tl) = 0 ∧ cap tl = 0 := by
      rcases hs : stepOne tl with tl1 | dr
      · exfalso; have := stepOne_pot tl tl1 hs; omega
      · have h_l1 : stepOne (.L1 :: tl) = .inr (dr ++ [1, 0, 1, 0]) := by rw [stepOne_L1, hs]
        exact ⟨cap_of_inr h_l1, cap_of_inr hs⟩
    have h0 : cap (.L0 :: tl) = 1 + cap (.L1 :: tl) := cap_of_inl (stepOne_L0 tl)
    omega
  | succ n ih =>
    intro tl hp
    have h0 : cap (.L0 :: tl) = 1 + cap (.L1 :: tl) := cap_of_inl (stepOne_L0 tl)
    rcases hs : stepOne tl with tl1 | dr
    · have hpot1 : pot tl1 ≤ n := by have := stepOne_pot tl tl1 hs; omega
      have h_l1 : stepOne (.L1 :: tl) = .inl (.L0 :: tl1) := by rw [stepOne_L1, hs]
      have hc_tl : cap tl = 1 + cap tl1 := cap_of_inl hs
      have hc_l1 : cap (.L1 :: tl) = 1 + cap (.L0 :: tl1) := cap_of_inl h_l1
      have ⟨ih0, _⟩ := ih tl1 hpot1
      omega
    · have h_l1 : stepOne (.L1 :: tl) = .inr (dr ++ [1, 0, 1, 0]) := by rw [stepOne_L1, hs]
      have hc_tl := cap_of_inr hs
      have hc_l1 := cap_of_inr h_l1
      omega

@[simp] private theorem cap_L0 (tl : List OdomTok) : cap (.L0 :: tl) = 2 * cap tl + 1 :=
  (cap_L0_L1_aux (pot tl) tl (Nat.le_refl _)).1

@[simp] private theorem cap_L1 (tl : List OdomTok) : cap (.L1 :: tl) = 2 * cap tl :=
  (cap_L0_L1_aux (pot tl) tl (Nat.le_refl _)).2

private theorem cap_L3_aux (n : Nat) :
    ∀ tl : List OdomTok, pot tl ≤ n → cap (.L3 :: tl) = cap tl / 2 := by
  induction n with
  | zero =>
    intro tl hp
    rcases hs : stepOne tl with tl1 | dr
    · exfalso; have := stepOne_pot tl tl1 hs; omega
    · have h_l3 : stepOne (.L3 :: tl) = .inr (dr ++ [1, 0, 1, 0, 1, 1, 0]) := by
        rw [stepOne_L3]; simp only [hs]
      rw [cap_of_inr h_l3, cap_of_inr hs]
  | succ n ih =>
    intro tl hp
    rcases hs1 : stepOne tl with tl1 | dr1
    · have hp1 : pot tl1 ≤ n := by have := stepOne_pot tl tl1 hs1; omega
      have hc1 : cap tl = 1 + cap tl1 := cap_of_inl hs1
      rcases hs2 : stepOne tl1 with tl2 | dr2
      · have hp2 : pot tl2 ≤ n := by have := stepOne_pot tl1 tl2 hs2; omega
        have hc2 : cap tl1 = 1 + cap tl2 := cap_of_inl hs2
        have h_l3 : stepOne (.L3 :: tl) = .inl (.L3 :: tl2) := by
          rw [stepOne_L3]; simp only [hs1, hs2]
        rw [cap_of_inl h_l3, ih tl2 hp2]; omega
      · have hc2 : cap tl1 = 0 := cap_of_inr hs2
        have h_l3 : stepOne (.L3 :: tl) = .inr (dr2 ++ [1, 0, 1, 0, 1, 0, 0]) := by
          rw [stepOne_L3]; simp only [hs1, hs2]
        rw [cap_of_inr h_l3]; omega
    · have h_l3 : stepOne (.L3 :: tl) = .inr (dr1 ++ [1, 0, 1, 0, 1, 1, 0]) := by
        rw [stepOne_L3]; simp only [hs1]
      rw [cap_of_inr h_l3, cap_of_inr hs1]

@[simp] private theorem cap_L3 (tl : List OdomTok) : cap (.L3 :: tl) = cap tl / 2 :=
  cap_L3_aux (pot tl) tl (Nat.le_refl _)

-- ============================================================================
-- Soundness of `stepOne` (`runHL_dec`, `run_drain`, and `drain_onto_L0`)
-- ============================================================================

private def StepOneSoundAt (stk : List OdomTok) : Prop :=
  match stepOne stk with
  | .inl stk' => ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
      (cfg_L (stk ++ rest) w) [target_tm]⊢⁺ cfg_R (stk' ++ rest) w
  | .inr dr   => dr ≠ [] ∧
      (∀ w : ListBlank (Fin 2), (cfg_L stk w) [target_tm]⊢⁺ cfg_R [] (dr +> w)) ∧
      ∃ pfx : List (Fin 2), ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
        (cfg_L (stk ++ .L0 :: rest) w) [target_tm]⊢⁺ cfg_R (.L1 :: rest) (pfx +> w)

private theorem stepR1_sound {N : Nat} (ih : ∀ s, s.length ≤ N → StepOneSoundAt s) :
    ∀ q s, q + s.length ≤ N →
      match stepR1With stepOne q s with
      | .inl res => ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
          (cfg_R (s ++ rest) ((([0] : List (Fin 2)) ^ (3 * q +
            1)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R (res ++ rest) w
      | .inr dr => dr ≠ [] ∧
          (∀ w : ListBlank (Fin 2),
            (cfg_R s ((([0] : List (Fin 2)) ^ (3 * q +
              1)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
              cfg_R [] (dr +> w)) ∧
          ∃ pfx : List (Fin 2), ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
            (cfg_R (s ++ .L0 :: rest) ((([0] : List (Fin 2)) ^ (3 * q +
              1)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
              cfg_R (.L1 :: rest) (pfx +> w)
  | 0, s, hqs => by
    simp only [stepR1With, Nat.zero_add] at hqs ⊢
    have hs := ih s hqs
    unfold StepOneSoundAt at hs
    rcases h1 : stepOne s with s1 | dr1 <;> simp only [h1] at hs ⊢
    · have hl1 := stepOne_len s s1 h1
      have hs1 := ih s1 (by omega)
      unfold StepOneSoundAt at hs1
      rcases h2 : stepOne s1 with s2 | dr2 <;> simp only [h2] at hs1 ⊢
      · have hl2 := stepOne_len s1 s2 h2
        have hs2 := ih s2 (by omega)
        unfold StepOneSoundAt at hs2
        rcases h3 : stepOne s2 with s3 | dr3 <;> simp only [h3] at hs2 ⊢
        · intro rest w
          change (cfg_R (s ++ rest) ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺ cfg_R (.L2 :: (s3
            ++ rest)) w
          exact ReachesPlus.trans (step_R_0 (s ++ rest) ((1 : Fin 2) >> 0 >> w))
            (ReachesPlus.trans (hs rest ((1 : Fin 2) >> 1 >> 0 >> w))
              (ReachesPlus.trans (step_R_11 (s1 ++ rest) ((0 : Fin 2) >> w))
                (ReachesPlus.trans (hs1 rest ((0 : Fin 2) >> 0 >> 0 >> w))
                  (ReachesPlus.trans (step_R_0 (s2 ++ rest) ((0 : Fin 2) >> 0 >> w))
                    (ReachesPlus.trans (hs2 rest ((1 : Fin 2) >> 0 >> 0 >> w))
                      (step_R_100 (s3 ++ rest) w))))))
        · rcases hs2 with ⟨hne2, hdr2, ⟨pfx3, hpfx3⟩⟩
          refine ⟨List.append_ne_nil_of_left_ne_nil hne2 _, ?_, ⟨pfx3 ++ [1, 0, 0], ?_⟩⟩
          · intro w
            change (cfg_R s ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
            rw [append_list_assoc]
            have hs_nil : ∀ u, (cfg_L s u) [target_tm]⊢⁺ cfg_R s1 u := by simpa using hs []
            have hs1_nil : ∀ u, (cfg_L s1 u) [target_tm]⊢⁺ cfg_R s2 u := by simpa using hs1 []
            exact ReachesPlus.trans (step_R_0 s ((1 : Fin 2) >> 0 >> w))
              (ReachesPlus.trans (hs_nil ((1 : Fin 2) >> 1 >> 0 >> w))
                (ReachesPlus.trans (step_R_11 s1 ((0 : Fin 2) >> w))
                  (ReachesPlus.trans (hs1_nil ((0 : Fin 2) >> 0 >> 0 >> w))
                    (ReachesPlus.trans (step_R_0 s2 ((0 : Fin 2) >> 0 >> w))
                      (hdr2 ([1, 0, 0] +> w))))))
          · intro rest w
            change (cfg_R (s ++ .L0 :: rest) ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
            rw [append_list_assoc]
            exact ReachesPlus.trans (step_R_0 (s ++ .L0 :: rest) ((1 : Fin 2) >> 0 >> w))
              (ReachesPlus.trans (hs (.L0 :: rest) ((1 : Fin 2) >> 1 >> 0 >> w))
                (ReachesPlus.trans (step_R_11 (s1 ++ .L0 :: rest) ((0 : Fin 2) >> w))
                  (ReachesPlus.trans (hs1 (.L0 :: rest) ((0 : Fin 2) >> 0 >> 0 >> w))
                    (ReachesPlus.trans (step_R_0 (s2 ++ .L0 :: rest) ((0 : Fin 2) >> 0 >> w))
                      (hpfx3 rest ([1, 0, 0] +> w))))))
      · rcases hs1 with ⟨hne1, hdr1, ⟨pfx2, hpfx2⟩⟩
        refine ⟨List.append_ne_nil_of_left_ne_nil hne1 _, ?_, ⟨pfx2 ++ [0, 0, 0], ?_⟩⟩
        · intro w
          change (cfg_R s ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
          rw [append_list_assoc]
          have hs_nil : ∀ u, (cfg_L s u) [target_tm]⊢⁺ cfg_R s1 u := by simpa using hs []
          exact ReachesPlus.trans (step_R_0 s ((1 : Fin 2) >> 0 >> w))
            (ReachesPlus.trans (hs_nil ((1 : Fin 2) >> 1 >> 0 >> w))
              (ReachesPlus.trans (step_R_11 s1 ((0 : Fin 2) >> w))
                (hdr1 ([0, 0, 0] +> w))))
        · intro rest w
          change (cfg_R (s ++ .L0 :: rest) ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
          rw [append_list_assoc]
          exact ReachesPlus.trans (step_R_0 (s ++ .L0 :: rest) ((1 : Fin 2) >> 0 >> w))
            (ReachesPlus.trans (hs (.L0 :: rest) ((1 : Fin 2) >> 1 >> 0 >> w))
              (ReachesPlus.trans (step_R_11 (s1 ++ .L0 :: rest) ((0 : Fin 2) >> w))
                (hpfx2 rest ([0, 0, 0] +> w))))
    · rcases hs with ⟨hne, hdr, ⟨pfx1, hpfx1⟩⟩
      refine ⟨List.append_ne_nil_of_left_ne_nil hne _, ?_, ⟨pfx1 ++ [1, 1, 0], ?_⟩⟩
      · intro w
        change (cfg_R s ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
        rw [append_list_assoc]
        exact ReachesPlus.trans (step_R_0 s ((1 : Fin 2) >> 0 >> w)) (hdr ([1, 1, 0] +> w))
      · intro rest w
        change (cfg_R (s ++ .L0 :: rest) ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
        rw [append_list_assoc]
        exact ReachesPlus.trans (step_R_0 (s ++ .L0 :: rest) ((1 : Fin 2) >> 0 >> w))
          (hpfx1 rest ([1, 1, 0] +> w))
  | q + 1, s, hqs => by
    simp only [stepR1With]
    have hs := ih s (by omega)
    unfold StepOneSoundAt at hs
    rcases h1 : stepOne s with s1 | dr1 <;> simp only [h1] at hs ⊢
    · have hl1 := stepOne_len s s1 h1
      have ihr := stepR1_sound ih q (.L2 :: s1) (by simp [hl1]; omega)
      have hstep : ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
          (cfg_R (s ++ rest) ((([0] : List (Fin 2)) ^ (3 * (q + 1) +
            1)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R ((.L2 :: s1) ++ rest) ((([0] : List (Fin 2)) ^ (3 * q +
              1)) +> ((1 : Fin 2) >> 0 >> w)) := by
        intro rest w
        rw [show 3 * (q + 1) + 1 = (3 * q + 1) + 3 by omega, pow0_add3]
        exact ReachesPlus.trans (step_R_0 (s ++ rest) _)
          (ReachesPlus.trans (hs rest _) (step_R_100 (s1 ++ rest) _))
      rcases hr : stepR1With stepOne q (.L2 :: s1) with res | dr <;> simp only [hr] at ihr ⊢
      · intro rest w; exact ReachesPlus.trans (hstep rest w) (ihr rest w)
      · rcases ihr with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
        refine ⟨hne, ?_, ⟨pfx,
          fun rest w => ReachesPlus.trans (hstep (.L0 :: rest) w) (hpfx rest w)⟩⟩
        intro w
        have hstep_nil : (cfg_R s ((([0] : List (Fin 2)) ^ (3 * (q + 1) +
          1)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R (.L2 :: s1) ((([0] : List (Fin 2)) ^ (3 * q +
              1)) +> ((1 : Fin 2) >> 0 >> w)) := by
          simpa using hstep [] w
        exact ReachesPlus.trans hstep_nil (hdr w)
    · rcases hs with ⟨hne, hdr, ⟨pfx1, hpfx1⟩⟩
      refine ⟨by simp, ?_, ⟨pfx1 ++ [1] ++ (([0] : List (Fin 2)) ^ (3 * q + 3)) ++ [1, 0], ?_⟩⟩
      · intro w
        rw [show 3 * (q + 1) + 1 = (3 * q + 3) + 1 by omega, pow0_succ]
        have h0 := step_R_0 s ((([0] : List (Fin 2)) ^ (3 * q + 3)) +> ((1 : Fin 2) >> 0 >> w))
        have hd := hdr ((([1] : List (Fin 2)) ++ (([0] : List (Fin 2)) ^ (3 * q + 3)) ++ [1,
          0]) +> w)
        simp only [List.append_assoc, append_list_assoc, ListBlank.append] at hd ⊢
        exact ReachesPlus.trans h0 hd
      · intro rest w
        rw [show 3 * (q + 1) + 1 = (3 * q + 3) + 1 by omega, pow0_succ]
        have h0 := step_R_0 (s ++ .L0 :: rest) ((([0] : List (Fin 2)) ^ (3 * q +
          3)) +> ((1 : Fin 2) >> 0 >> w))
        have hd := hpfx1 rest ((([1] : List (Fin 2)) ++ (([0] : List (Fin 2)) ^ (3 * q +
          3)) ++ [1, 0]) +> w)
        simp only [List.append_assoc, append_list_assoc, ListBlank.append] at hd ⊢
        exact ReachesPlus.trans h0 hd

private theorem stepR2_sound {N : Nat} (ih : ∀ s, s.length ≤ N → StepOneSoundAt s) :
    ∀ q s, q + s.length ≤ N →
      match stepR2With stepOne q s with
      | .inl res => ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
          (cfg_R (s ++ rest) ((([0] : List (Fin 2)) ^ (3 * q +
            2)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R (res ++ rest) w
      | .inr dr => dr ≠ [] ∧
          (∀ w : ListBlank (Fin 2),
            (cfg_R s ((([0] : List (Fin 2)) ^ (3 * q +
              2)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
              cfg_R [] (dr +> w)) ∧
          ∃ pfx : List (Fin 2), ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
            (cfg_R (s ++ .L0 :: rest) ((([0] : List (Fin 2)) ^ (3 * q +
              2)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
              cfg_R (.L1 :: rest) (pfx +> w)
  | 0, s, hqs => by
    simp only [stepR2With, Nat.zero_add] at hqs ⊢
    have hs := ih s hqs
    unfold StepOneSoundAt at hs
    rcases h1 : stepOne s with s1 | dr1 <;> simp only [h1] at hs ⊢
    · intro rest w
      change (cfg_R (s ++ rest) ((0 : Fin 2) >> 0 >> 1 >> 0 >> w)) [target_tm]⊢⁺ cfg_R (.L0 :: (s1
        ++ rest)) w
      exact ReachesPlus.trans (step_R_0 (s ++ rest) ((0 : Fin 2) >> 1 >> 0 >> w))
        (ReachesPlus.trans (hs rest ((1 : Fin 2) >> 0 >> 1 >> 0 >> w))
          (step_R_1010 (s1 ++ rest) w))
    · rcases hs with ⟨hne, hdr, ⟨pfx1, hpfx1⟩⟩
      refine ⟨List.append_ne_nil_of_left_ne_nil hne _, ?_, ⟨pfx1 ++ [1, 0, 1, 0], ?_⟩⟩
      · intro w
        change (cfg_R s ((0 : Fin 2) >> 0 >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
        rw [append_list_assoc]
        exact ReachesPlus.trans (step_R_0 s ((0 : Fin 2) >> 1 >> 0 >> w)) (hdr ([1, 0, 1, 0] +> w))
      · intro rest w
        change (cfg_R (s ++ .L0 :: rest) ((0 : Fin 2) >> 0 >> 1 >> 0 >> w)) [target_tm]⊢⁺ _
        rw [append_list_assoc]
        exact ReachesPlus.trans (step_R_0 (s ++ .L0 :: rest) ((0 : Fin 2) >> 1 >> 0 >> w))
          (hpfx1 rest ([1, 0, 1, 0] +> w))
  | q + 1, s, hqs => by
    simp only [stepR2With]
    have hs := ih s (by omega)
    unfold StepOneSoundAt at hs
    rcases h1 : stepOne s with s1 | dr1 <;> simp only [h1] at hs ⊢
    · have hl1 := stepOne_len s s1 h1
      have ihr := stepR2_sound ih q (.L2 :: s1) (by simp [hl1]; omega)
      have hstep : ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
          (cfg_R (s ++ rest) ((([0] : List (Fin 2)) ^ (3 * (q + 1) +
            2)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R ((.L2 :: s1) ++ rest) ((([0] : List (Fin 2)) ^ (3 * q +
              2)) +> ((1 : Fin 2) >> 0 >> w)) := by
        intro rest w
        rw [show 3 * (q + 1) + 2 = (3 * q + 2) + 3 by omega, pow0_add3]
        exact ReachesPlus.trans (step_R_0 (s ++ rest) _)
          (ReachesPlus.trans (hs rest _) (step_R_100 (s1 ++ rest) _))
      rcases hr : stepR2With stepOne q (.L2 :: s1) with res | dr <;> simp only [hr] at ihr ⊢
      · intro rest w; exact ReachesPlus.trans (hstep rest w) (ihr rest w)
      · rcases ihr with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
        refine ⟨hne, ?_, ⟨pfx,
          fun rest w => ReachesPlus.trans (hstep (.L0 :: rest) w) (hpfx rest w)⟩⟩
        intro w
        have hstep_nil : (cfg_R s ((([0] : List (Fin 2)) ^ (3 * (q + 1) +
          2)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R (.L2 :: s1) ((([0] : List (Fin 2)) ^ (3 * q +
              2)) +> ((1 : Fin 2) >> 0 >> w)) := by
          simpa using hstep [] w
        exact ReachesPlus.trans hstep_nil (hdr w)
    · rcases hs with ⟨hne, hdr, ⟨pfx1, hpfx1⟩⟩
      refine ⟨by simp, ?_, ⟨pfx1 ++ [1] ++ (([0] : List (Fin 2)) ^ (3 * q + 4)) ++ [1, 0], ?_⟩⟩
      · intro w
        rw [show 3 * (q + 1) + 2 = (3 * q + 4) + 1 by omega, pow0_succ]
        have h0 := step_R_0 s ((([0] : List (Fin 2)) ^ (3 * q + 4)) +> ((1 : Fin 2) >> 0 >> w))
        have hd := hdr ((([1] : List (Fin 2)) ++ (([0] : List (Fin 2)) ^ (3 * q + 4)) ++ [1,
          0]) +> w)
        simp only [List.append_assoc, append_list_assoc, ListBlank.append] at hd ⊢
        exact ReachesPlus.trans h0 hd
      · intro rest w
        rw [show 3 * (q + 1) + 2 = (3 * q + 4) + 1 by omega, pow0_succ]
        have h0 := step_R_0 (s ++ .L0 :: rest) ((([0] : List (Fin 2)) ^ (3 * q +
          4)) +> ((1 : Fin 2) >> 0 >> w))
        have hd := hpfx1 rest ((([1] : List (Fin 2)) ++ (([0] : List (Fin 2)) ^ (3 * q +
          4)) ++ [1, 0]) +> w)
        simp only [List.append_assoc, append_list_assoc, ListBlank.append] at hd ⊢
        exact ReachesPlus.trans h0 hd

private theorem stepL2_sound {N : Nat} (ih : ∀ s, s.length ≤ N → StepOneSoundAt s) :
    ∀ rest m, m + rest.length ≤ N →
      match stepL2With stepOne m rest with
      | .inl res => ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
          ((encOdom (rest ++ rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
            3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R (res ++ rest_stk) w
      | .inr dr => dr ≠ [] ∧
          (∀ w : ListBlank (Fin 2),
            ((encOdom rest) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
              3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
              cfg_R [] (dr +> w)) ∧
          ∃ pfx : List (Fin 2), ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
            ((encOdom (rest ++ .L0 :: rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
              3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
              cfg_R (.L1 :: rest_stk) (pfx +> w)
  | [], m, _ => by
    simp only [stepL2With, List.nil_append]
    refine ⟨by simp, ?_, ⟨(([0] : List (Fin 2)) ^ (3 * m + 1)) ++ [1, 0], ?_⟩⟩
    · intro w
      rw [show 3 * m + 3 = (3 * m + 2) + 1 by omega, pow0_succ, append_list_assoc, pow0_succ]
      exact step_C_nil_0 _
    · intro rest_stk w
      rw [show 3 * m + 3 = (3 * m + 2) + 1 by omega, pow0_succ,
          show 3 * m + 2 = (3 * m + 1) + 1 by omega, pow0_succ,
          append_list_assoc]
      exact step_C_L0_00 rest_stk _
  | .L2 :: tl, m, hm => by
    simp only [stepL2With]
    have ihr := stepL2_sound ih tl (m + 1) (by simp at hm; omega)
    have hstep : ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
        ((encOdom ((.L2 :: tl) ++ rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
          3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
          ((encOdom (tl ++ rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * (m + 1) +
            3)) +> ((1 : Fin 2) >> 0 >> w))) := by
      intro rest_stk w
      rw [show 3 * (m + 1) + 3 = (3 * m + 3) + 3 by omega, pow0_add3]
      exact step_C_L2 (tl ++ rest_stk) _
    rcases hr : stepL2With stepOne (m + 1) tl with res | dr <;> simp only [hr] at ihr ⊢
    · intro rest_stk w; exact ReachesPlus.trans (hstep rest_stk w) (ihr rest_stk w)
    · rcases ihr with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
      refine ⟨hne, ?_, ⟨pfx,
        fun rest_stk w => ReachesPlus.trans (hstep (.L0 :: rest_stk) w) (hpfx rest_stk w)⟩⟩
      intro w
      have hstep_nil := hstep [] w
      simp only [List.append_nil] at hstep_nil
      exact ReachesPlus.trans hstep_nil (hdr w)
  | .L0 :: u, m, hm => by
    simp only [stepL2With]
    have ihr := stepR1_sound ih m (.L1 :: u) (by simp at hm ⊢; omega)
    have hstep : ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
        ((encOdom ((.L0 :: u) ++ rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
          3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
          cfg_R ((.L1 :: u) ++ rest_stk) ((([0] : List (Fin 2)) ^ (3 * m +
            1)) +> ((1 : Fin 2) >> 0 >> w)) := by
      intro rest_stk w
      rw [show 3 * m + 3 = (3 * m + 2) + 1 by omega, pow0_succ,
          show 3 * m + 2 = (3 * m + 1) + 1 by omega, pow0_succ]
      exact step_C_L0_00 (u ++ rest_stk) _
    rcases hr : stepR1With stepOne m (.L1 :: u) with res | dr <;> simp only [hr] at ihr ⊢
    · intro rest_stk w; exact ReachesPlus.trans (hstep rest_stk w) (ihr rest_stk w)
    · rcases ihr with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
      refine ⟨hne, ?_, ⟨pfx,
        fun rest_stk w => ReachesPlus.trans (hstep (.L0 :: rest_stk) w) (hpfx rest_stk w)⟩⟩
      intro w
      have hstep_nil := hstep [] w
      simp only [List.append_nil] at hstep_nil
      exact ReachesPlus.trans hstep_nil (hdr w)
  | .L4 :: u, m, hm => by
    simp only [stepL2With]
    have ihr := stepR1_sound ih m (.L2 :: u) (by simp at hm ⊢; omega)
    have hstep : ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
        ((encOdom ((.L4 :: u) ++ rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
          3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
          cfg_R ((.L2 :: u) ++ rest_stk) ((([0] : List (Fin 2)) ^ (3 * m +
            1)) +> ((1 : Fin 2) >> 0 >> w)) := by
      intro rest_stk w
      rw [show 3 * m + 3 = (3 * m + 2) + 1 by omega, pow0_succ,
          show 3 * m + 2 = (3 * m + 1) + 1 by omega, pow0_succ]
      exact step_C_L4_00 (u ++ rest_stk) _
    rcases hr : stepR1With stepOne m (.L2 :: u) with res | dr <;> simp only [hr] at ihr ⊢
    · intro rest_stk w; exact ReachesPlus.trans (hstep rest_stk w) (ihr rest_stk w)
    · rcases ihr with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
      refine ⟨hne, ?_, ⟨pfx,
        fun rest_stk w => ReachesPlus.trans (hstep (.L0 :: rest_stk) w) (hpfx rest_stk w)⟩⟩
      intro w
      have hstep_nil := hstep [] w
      simp only [List.append_nil] at hstep_nil
      exact ReachesPlus.trans hstep_nil (hdr w)
  | .L1 :: u, m, hm => by
    simp only [stepL2With]
    have ihr := stepR2_sound ih (m + 1) u (by simp at hm; omega)
    have hstep : ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
        ((encOdom ((.L1 :: u) ++ rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
          3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
          cfg_R (u ++ rest_stk) ((([0] : List (Fin 2)) ^ (3 * (m + 1) +
            2)) +> ((1 : Fin 2) >> 0 >> w)) := by
      intro rest_stk w
      rw [show 3 * m + 3 = (3 * m + 2) + 1 by omega, pow0_succ,
          show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by omega, pow0_add3]
      exact step_C_L1_0 (u ++ rest_stk) _
    rcases hr : stepR2With stepOne (m + 1) u with res | dr <;> simp only [hr] at ihr ⊢
    · intro rest_stk w; exact ReachesPlus.trans (hstep rest_stk w) (ihr rest_stk w)
    · rcases ihr with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
      refine ⟨hne, ?_, ⟨pfx,
        fun rest_stk w => ReachesPlus.trans (hstep (.L0 :: rest_stk) w) (hpfx rest_stk w)⟩⟩
      intro w
      have hstep_nil := hstep [] w
      simp only [List.append_nil] at hstep_nil
      exact ReachesPlus.trans hstep_nil (hdr w)
  | .L3 :: u, m, hm => by
    simp only [stepL2With]
    have hu_sound := ih u (by simp at hm; omega)
    unfold StepOneSoundAt at hu_sound
    have hpre : ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
        ((encOdom ((.L3 :: u) ++ rest_stk)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * m +
          3)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
          cfg_R ((.L1 :: u) ++ rest_stk) ((([0] : List (Fin 2)) ^ (3 * m +
            4)) +> ((1 : Fin 2) >> 0 >> w)) := by
      intro rest_stk w
      change ((encOdom (.L3 :: (u ++ rest_stk))) <{{2}} _) [target_tm]⊢⁺ _
      rw [encOdom_L3]
      have h1 := step_C_L2 (.L0 :: (u ++ rest_stk)) ((([0] : List (Fin 2)) ^ (3 * m +
        3)) +> ((1 : Fin 2) >> 0 >> w))
      have h2 := step_C_L0_00 (u ++ rest_stk) ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (3 * m +
        3)) +> ((1 : Fin 2) >> 0 >> w)))
      rw [show 3 * m + 4 = (3 * m + 3) + 1 by omega, pow0_succ]
      exact ReachesPlus.trans h1 h2
    rcases hu : stepOne u with u1 | dru <;> simp only [hu] at hu_sound ⊢
    · have hlu := stepOne_len u u1 hu
      have ihr := stepR1_sound ih m (.L3 :: u1) (by simp [hlu] at hm ⊢; omega)
      have hmid : ∀ rest_stk : List OdomTok, ∀ w : ListBlank (Fin 2),
          (cfg_R ((.L1 :: u) ++ rest_stk) ((([0] : List (Fin 2)) ^ (3 * m +
            4)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R ((.L3 :: u1) ++ rest_stk) ((([0] : List (Fin 2)) ^ (3 * m +
              1)) +> ((1 : Fin 2) >> 0 >> w)) := by
        intro rest_stk w
        rw [show 3 * m + 4 = (3 * m + 1) + 3 by omega, pow0_add3]
        change _ [target_tm]⊢⁺ cfg_R (.L3 :: (u1 ++ rest_stk)) _
        simpa only [cfg_R, encOdom_L3, List.cons_append] using
          ReachesPlus.trans (step_R_0 (.L1 :: (u ++ rest_stk)) _)
            (ReachesPlus.trans (step_L_L1 (u ++ rest_stk) _)
              (ReachesPlus.trans (hu_sound rest_stk _)
                (ReachesPlus.trans (step_R_1010 (u1 ++ rest_stk) _)
                  (step_R_100 (.L0 :: (u1 ++ rest_stk)) _))))
      rcases hr : stepR1With stepOne m (.L3 :: u1) with res | dr <;> simp only [hr] at ihr ⊢
      · intro rest_stk w;
        exact ReachesPlus.trans (hpre rest_stk w) (ReachesPlus.trans (hmid rest_stk w) (ihr
        rest_stk w))
      · rcases ihr with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
        refine ⟨hne, ?_, ⟨pfx,
          fun rest_stk w => ReachesPlus.trans (hpre (.L0 :: rest_stk) w) (ReachesPlus.trans (hmid
          (.L0 :: rest_stk) w) (hpfx rest_stk w))⟩⟩
        intro w
        have hp_nil := hpre [] w
        have hm_nil := hmid [] w
        simp only [List.append_nil] at hp_nil hm_nil
        exact ReachesPlus.trans hp_nil (ReachesPlus.trans hm_nil (hdr w))
    · rcases hu_sound with ⟨hne, hdru, ⟨pfxu, hpfxu⟩⟩
      refine ⟨by simp, ?_, ⟨pfxu ++ [1, 0, 1, 0, 1] ++ (([0] : List (Fin 2)) ^ (3 * m + 3)) ++ [1,
        0], ?_⟩⟩
      · intro w
        have hp_nil := hpre [] w
        simp only [List.append_nil] at hp_nil
        have h0 : (cfg_R (.L1 :: u) ((([0] : List (Fin 2)) ^ (3 * m +
          4)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R [] ((dru ++ [1, 0, 1, 0, 1] ++ (([0] : List (Fin 2)) ^ (3 * m + 3)) ++ [1,
              0]) +> w) := by
          rw [show 3 * m + 4 = (3 * m + 3) + 1 by omega, pow0_succ]
          have ha := step_R_0 (.L1 :: u) ((([0] : List (Fin 2)) ^ (3 * m +
            3)) +> ((1 : Fin 2) >> 0 >> w))
          have hb := step_L_L1 u ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (3 * m +
            3)) +> ((1 : Fin 2) >> 0 >> w)))
          have hc := hdru (([1, 0, 1, 0, 1] ++ (([0] : List (Fin 2)) ^ (3 * m + 3)) ++ [1, 0]) +> w)
          simp only [List.append_assoc, append_list_assoc, ListBlank.append] at hc ⊢
          exact ReachesPlus.trans ha (ReachesPlus.trans hb hc)
        exact ReachesPlus.trans hp_nil h0
      · intro rest_stk w
        have h0 : (cfg_R ((.L1 :: u) ++ .L0 :: rest_stk) ((([0] : List (Fin 2)) ^ (3 * m +
          4)) +> ((1 : Fin 2) >> 0 >> w))) [target_tm]⊢⁺
            cfg_R (.L1 :: rest_stk) ((pfxu ++ [1, 0, 1, 0,
              1] ++ (([0] : List (Fin 2)) ^ (3 * m + 3)) ++ [1, 0]) +> w) := by
          rw [show 3 * m + 4 = (3 * m + 3) + 1 by omega, pow0_succ]
          have ha := step_R_0 (.L1 :: (u ++ .L0 :: rest_stk)) ((([0] : List (Fin 2)) ^ (3 * m +
            3)) +> ((1 : Fin 2) >> 0 >> w))
          have hb := step_L_L1 (u ++ .L0 :: rest_stk) ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (3 *
            m + 3)) +> ((1 : Fin 2) >> 0 >> w)))
          have hc := hpfxu rest_stk (([1, 0, 1, 0,
            1] ++ (([0] : List (Fin 2)) ^ (3 * m + 3)) ++ [1, 0]) +> w)
          simp only [List.append_assoc, append_list_assoc, ListBlank.append] at hc ⊢
          exact ReachesPlus.trans ha (ReachesPlus.trans hb hc)
        exact ReachesPlus.trans (hpre (.L0 :: rest_stk) w) h0

private theorem stepOne_sound_aux (n : Nat) :
    ∀ stk : List OdomTok, stk.length ≤ n → StepOneSoundAt stk := by
  induction n with
  | zero =>
    intro stk hlen
    cases stk with
    | nil =>
      unfold StepOneSoundAt; simp only [stepOne_nil, List.nil_append]
      exact ⟨by decide, fun w => step_L_nil w, ⟨[], fun rest w => step_L_L0 rest w⟩⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro stk hlen
    cases stk with
    | nil =>
      unfold StepOneSoundAt; simp only [stepOne_nil, List.nil_append]
      exact ⟨by decide, fun w => step_L_nil w, ⟨[], fun rest w => step_L_L0 rest w⟩⟩
    | cons t tl =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      cases t with
      | L0 =>
        unfold StepOneSoundAt; simp only [stepOne_L0]
        intro rest w; exact step_L_L0 (tl ++ rest) w
      | L4 =>
        unfold StepOneSoundAt; simp only [stepOne_L4]
        intro rest w; exact step_L_L4 (tl ++ rest) w
      | L1 =>
        unfold StepOneSoundAt; rw [stepOne_L1]
        have htl := ih tl hlen
        unfold StepOneSoundAt at htl
        rcases hs : stepOne tl with tl1 | dr <;> simp only [hs] at htl ⊢
        · intro rest w
          exact ReachesPlus.trans (step_L_L1 (tl ++ rest) w)
            (ReachesPlus.trans (htl rest ((1 : Fin 2) >> 0 >> 1 >> 0 >> w)) (step_R_1010 (tl1 ++
              rest) w))
        · rcases htl with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
          refine ⟨List.append_ne_nil_of_left_ne_nil hne _, ?_, ⟨pfx ++ [1, 0, 1, 0], ?_⟩⟩
          · intro w
            rw [append_list_assoc]
            exact ReachesPlus.trans (step_L_L1 tl w) (hdr ([1, 0, 1, 0] +> w))
          · intro rest w
            rw [append_list_assoc]
            exact ReachesPlus.trans (step_L_L1 (tl ++ .L0 :: rest) w) (hpfx rest ([1, 0, 1,
              0] +> w))
      | L3 =>
        unfold StepOneSoundAt; rw [stepOne_L3]
        have htl := ih tl hlen
        unfold StepOneSoundAt at htl
        have hpre : ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
            (cfg_L ((.L3 :: tl) ++ rest) w) [target_tm]⊢⁺ cfg_R ((.L1 :: tl) ++ rest) ((0 : Fin 2)
              >> 1 >> 0 >> w) := by
          intro rest w
          change (cfg_L (.L3 :: (tl ++ rest)) w) [target_tm]⊢⁺ _
          simp only [cfg_L, evalOdomL, encOdom_L3, ListBlank.append]
          exact ReachesPlus.trans (step_C_L2 (.L0 :: (tl ++ rest)) ((1 : Fin 2) >> 0 >> w))
            (step_C_L0_00 (tl ++ rest) ((0 : Fin 2) >> 1 >> 0 >> w))
        rcases hs1 : stepOne tl with tl1 | dr1 <;> simp only [hs1] at htl ⊢
        · have hl1 := stepOne_len tl tl1 hs1
          have htl1 := ih tl1 (by omega)
          unfold StepOneSoundAt at htl1
          rcases hs2 : stepOne tl1 with tl2 | dr2 <;> simp only [hs2] at htl1 ⊢
          · intro rest w
            have hpost :=
              ReachesPlus.trans (step_R_0 (.L1 :: (tl ++ rest)) ((1 : Fin 2) >> 0 >> w))
                (ReachesPlus.trans (step_L_L1 (tl ++ rest) ((1 : Fin 2) >> 1 >> 0 >> w))
                  (ReachesPlus.trans (htl rest ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 1 >> 0 >> w))
                    (ReachesPlus.trans (step_R_1010 (tl1 ++ rest) ((1 : Fin 2) >> 1 >> 0 >> w))
                      (ReachesPlus.trans (step_R_11 (.L0 :: (tl1 ++ rest)) ((0 : Fin 2) >> w))
                        (ReachesPlus.trans (step_L_L0 (tl1 ++ rest) ((0 : Fin 2) >> 0 >> 0 >> w))
                           (ReachesPlus.trans (step_R_0 (.L1 :: (tl1 ++ rest)) ((0 : Fin 2) >> 0 >>
                             w))
                            (ReachesPlus.trans (step_L_L1 (tl1 ++ rest) ((1 : Fin 2) >> 0 >> 0 >>
                              w))
                              (ReachesPlus.trans (htl1 rest ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 0
                                >> 0 >> w))
                                (step_R_blk_div (tl2 ++ rest) w)))))))))
            exact ReachesPlus.trans (hpre rest w) hpost
          · rcases htl1 with ⟨hne1, hdr1, ⟨pfx2, hpfx2⟩⟩
            refine ⟨List.append_ne_nil_of_left_ne_nil hne1 _, ?_, ⟨pfx2 ++ [1, 0, 1, 0, 1, 0, 0],
              ?_⟩⟩
            · intro w
              rw [append_list_assoc]
              have hp_nil := hpre [] w
              have htl_nil : ∀ u, (cfg_L tl u) [target_tm]⊢⁺ cfg_R tl1 u := by simpa using htl []
              simp only [List.append_nil] at hp_nil
              have hpost :=
                ReachesPlus.trans (step_R_0 (.L1 :: tl) ((1 : Fin 2) >> 0 >> w))
                  (ReachesPlus.trans (step_L_L1 tl ((1 : Fin 2) >> 1 >> 0 >> w))
                    (ReachesPlus.trans (htl_nil ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 1 >> 0 >> w))
                      (ReachesPlus.trans (step_R_1010 tl1 ((1 : Fin 2) >> 1 >> 0 >> w))
                        (ReachesPlus.trans (step_R_11 (.L0 :: tl1) ((0 : Fin 2) >> w))
                          (ReachesPlus.trans (step_L_L0 tl1 ((0 : Fin 2) >> 0 >> 0 >> w))
                            (ReachesPlus.trans (step_R_0 (.L1 :: tl1) ((0 : Fin 2) >> 0 >> w))
                              (ReachesPlus.trans (step_L_L1 tl1 ((1 : Fin 2) >> 0 >> 0 >> w))
                                (hdr1 ([1, 0, 1, 0, 1, 0, 0] +> w)))))))))
              exact ReachesPlus.trans hp_nil hpost
            · intro rest w
              rw [append_list_assoc]
              have hpost :=
                ReachesPlus.trans (step_R_0 (.L1 :: (tl ++ .L0 :: rest)) ((1 : Fin 2) >> 0 >> w))
                  (ReachesPlus.trans (step_L_L1 (tl ++ .L0 :: rest) ((1 : Fin 2) >> 1 >> 0 >> w))
                    (ReachesPlus.trans (htl (.L0 :: rest) ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 1 >>
                      0 >> w))
                      (ReachesPlus.trans (step_R_1010 (tl1 ++ .L0 :: rest) ((1 : Fin 2) >> 1 >> 0
                        >> w))
                        (ReachesPlus.trans (step_R_11 (.L0 :: (tl1 ++ .L0 :: rest)) ((0 : Fin 2) >>
                          w))
                          (ReachesPlus.trans (step_L_L0 (tl1 ++ .L0 :: rest) ((0 : Fin 2) >> 0 >> 0
                            >> w))
                            (ReachesPlus.trans (step_R_0 (.L1 :: (tl1 ++ .L0 :: rest)) ((0 : Fin 2)
                              >> 0 >> w))
                              (ReachesPlus.trans (step_L_L1 (tl1 ++ .L0 :: rest) ((1 : Fin 2) >> 0
                                >> 0 >> w))
                                (hpfx2 rest ([1, 0, 1, 0, 1, 0, 0] +> w)))))))))
              exact ReachesPlus.trans (hpre (.L0 :: rest) w) hpost
        · rcases htl with ⟨hne, hdr, ⟨pfx1, hpfx1⟩⟩
          refine ⟨List.append_ne_nil_of_left_ne_nil hne _, ?_, ⟨pfx1 ++ [1, 0, 1, 0, 1, 1, 0], ?_⟩⟩
          · intro w
            rw [append_list_assoc]
            have hp_nil := hpre [] w
            simp only [List.append_nil] at hp_nil
            have hpost :=
              ReachesPlus.trans (step_R_0 (.L1 :: tl) ((1 : Fin 2) >> 0 >> w))
                (ReachesPlus.trans (step_L_L1 tl ((1 : Fin 2) >> 1 >> 0 >> w))
                  (hdr ([1, 0, 1, 0, 1, 1, 0] +> w)))
            exact ReachesPlus.trans hp_nil hpost
          · intro rest w
            rw [append_list_assoc]
            have hpost :=
              ReachesPlus.trans (step_R_0 (.L1 :: (tl ++ .L0 :: rest)) ((1 : Fin 2) >> 0 >> w))
                (ReachesPlus.trans (step_L_L1 (tl ++ .L0 :: rest) ((1 : Fin 2) >> 1 >> 0 >> w))
                  (hpfx1 rest ([1, 0, 1, 0, 1, 1, 0] +> w)))
            exact ReachesPlus.trans (hpre (.L0 :: rest) w) hpost
      | L2 =>
        unfold StepOneSoundAt; rw [stepOne_L2]
        have hl2 := stepL2_sound ih tl 0 (by omega)
        have hpre : ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
            (cfg_L ((.L2 :: tl) ++ rest) w) [target_tm]⊢⁺
              ((encOdom (tl ++ rest)) <{{2}} ((([0] : List (Fin 2)) ^ (3 * 0 +
                3)) +> ((1 : Fin 2) >> 0 >> w))) := by
          intro rest w
          have heq : ((([0] : List (Fin 2)) ^ (3 * 0 + 3)) +> ((1 : Fin 2) >> 0 >> w)) =
              (0 : Fin 2) >> 0 >> 0 >> 1 >> 0 >> w := rfl
          rw [heq]
          simpa only [cfg_L, evalOdomL, ListBlank.append, List.cons_append] using
            step_C_L2 (tl ++ rest) ((1 : Fin 2) >> 0 >> w)
        rcases hr : stepL2With stepOne 0 tl with res | dr <;> simp only [hr] at hl2 ⊢
        · intro rest w; exact ReachesPlus.trans (hpre rest w) (hl2 rest w)
        · rcases hl2 with ⟨hne, hdr, ⟨pfx, hpfx⟩⟩
          refine ⟨hne, ?_, ⟨pfx,
            fun rest w => ReachesPlus.trans (hpre (.L0 :: rest) w) (hpfx rest w)⟩⟩
          intro w
          have hp_nil := hpre [] w
          simp only [List.append_nil] at hp_nil
          exact ReachesPlus.trans hp_nil (hdr w)

private theorem stepOne_sound (stk : List OdomTok) : StepOneSoundAt stk :=
  stepOne_sound_aux stk.length stk (Nat.le_refl _)

private theorem runHL_dec_append (u rest : List OdomTok) (w : ListBlank (Fin 2)) (h : cap u ≥ 1) :
    (cfg_L (u ++ rest) w) [target_tm]⊢⁺ cfg_R (dec u ++ rest) w := by
  have hs := stepOne_sound u
  unfold StepOneSoundAt at hs
  unfold dec
  rcases h1 : stepOne u with u' | dr <;> simp only [h1] at hs ⊢
  · exact hs rest w
  · exfalso; have := cap_of_inr h1; omega

private theorem runHL_dec (stk : List OdomTok) (w : ListBlank (Fin 2)) (h : cap stk ≥ 1) :
    (cfg_L stk w) [target_tm]⊢⁺ cfg_R (dec stk) w := by
  simpa using runHL_dec_append stk [] w h

private theorem drain_ne_nil (stk : List OdomTok) (_ : cap stk = 0) : drain stk ≠ [] := by
  have hs := stepOne_sound stk
  unfold StepOneSoundAt at hs
  unfold drain
  rcases h1 : stepOne stk with stk' | dr <;> simp only [h1] at hs ⊢
  · decide
  · exact hs.1

private theorem run_drain (stk : List OdomTok) (w : ListBlank (Fin 2)) (h : cap stk = 0) :
    (cfg_L stk w) [target_tm]⊢⁺ cfg_R [] (drain stk +> w) := by
  have hs := stepOne_sound stk
  unfold StepOneSoundAt at hs
  unfold drain
  rcases h1 : stepOne stk with stk' | dr <;> simp only [h1] at hs ⊢
  · exfalso; have := cap_of_inl h1; omega
  · exact hs.2.1 w

private theorem drain_onto_L0 (u : List OdomTok) (h : cap u = 0) :
    ∃ pfx : List (Fin 2), ∀ rest : List OdomTok, ∀ w : ListBlank (Fin 2),
      (cfg_L (u ++ .L0 :: rest) w) [target_tm]⊢⁺ cfg_R (.L1 :: rest) (pfx +> w) := by
  have hs := stepOne_sound u
  unfold StepOneSoundAt at hs
  rcases h1 : stepOne u with u' | dr <;> simp only [h1] at hs
  · exfalso; have := cap_of_inl h1; omega
  · exact hs.2.2

-- ============================================================================
-- Shielded Right-Scan & Hub Partition Closure
-- ============================================================================

private theorem stepL_shield (u rest : List OdomTok) (w : ListBlank (Fin 2)) :
    (∃ w', (cfg_L (u ++ .L0 :: rest) w) [target_tm]⊢⁺ cfg_R (.L1 :: rest) w') ∨
    (pot (dec u) < pot u ∧
      (cfg_L (u ++ .L0 :: rest) w) [target_tm]⊢⁺ cfg_R (dec u ++ .L0 :: rest) w) := by
  by_cases hcap : cap u ≥ 1
  · right
    refine ⟨?_, runHL_dec_append u (.L0 :: rest) w hcap⟩
    unfold dec
    rcases hs : stepOne u with u' | dr
    · exact stepOne_pot u u' hs
    · exfalso; have := cap_of_inr hs; omega
  · left
    obtain ⟨pfx, hpfx⟩ := drain_onto_L0 u (by omega)
    exact ⟨pfx +> w, hpfx rest w⟩

private theorem listBlank_mk_eq (xs : List (Fin 2)) : ListBlank.mk xs = xs +> default := by
  induction xs with
  | nil => exact ListBlank.mk_nil
  | cons a xs ih => rw [← ListBlank.cons_mk, ih]; rfl

private theorem exists_list_rep (w : ListBlank (Fin 2)) : ∃ xs : List (Fin 2), w = xs +> default :=
  ListBlank.induction_on w (fun xs => ⟨xs, listBlank_mk_eq xs⟩)

private def trimLen : List (Fin 2) → Nat
  | [] => 0
  | b :: xs =>
    if b = 0 then
      if trimLen xs = 0 then 0 else trimLen xs + 1
    else
      trimLen xs + 2

@[simp]
private theorem trimLen_cons_zero (zs : List (Fin 2)) :
    trimLen ((0 : Fin 2) :: zs) = if trimLen zs = 0 then 0 else trimLen zs + 1 := rfl

@[simp]
private theorem trimLen_cons_one (zs : List (Fin 2)) : trimLen ((1 : Fin 2) :: zs) = trimLen zs +
  2 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [trimLen, ite_eq_right hne]

private theorem trimLen_le_cons_zero (zs : List (Fin 2)) : trimLen ((0 : Fin 2) :: zs) ≤ trimLen zs
  + 1 := by
  simp only [trimLen_cons_zero]
  split_ifs <;> omega

private theorem trimLen_le_cons_zero_self (zs : List (Fin 2)) : trimLen zs ≤ trimLen ((0 : Fin 2)
  :: zs) := by
  simp only [trimLen_cons_zero]
  split_ifs <;> omega

private theorem trimLen_zero_one (zs : List (Fin 2)) :
    trimLen ((0 : Fin 2) :: (1 : Fin 2) :: zs) = trimLen zs + 3 := by
  rw [trimLen_cons_zero, trimLen_cons_one]
  split_ifs <;> omega

private theorem pad1 (ys : List (Fin 2)) :
    ∃ (b : Fin 2) (zs : List (Fin 2)),
      ys +> default = b >> (zs +> default) ∧ trimLen ys = trimLen (b :: zs) := by
  cases ys with
  | nil =>
    refine ⟨0, [], ?_, rfl⟩
    simp only [ListBlank.append]
    conv_lhs => rw [← ListBlank.cons_head_tail (default : ListBlank (Fin 2))]
    simp only [ListBlank.head_default_fin, ListBlank.tail_default]
  | cons b zs => exact ⟨b, zs, rfl, rfl⟩

private theorem eq_default_of_trimLen_zero : ∀ xs : List (Fin 2),
  trimLen xs = 0 → xs +> default = default
  | [], _ => rfl
  | b :: xs, h => by
    rcases fin2_cases b with rfl | rfl
    · simp only [trimLen_cons_zero] at h
      split_ifs at h with hz
      simp only [ListBlank.append, eq_default_of_trimLen_zero xs hz]
      symm
      conv_lhs => rw [← ListBlank.cons_head_tail (default : ListBlank (Fin 2))]
      simp only [ListBlank.head_default_fin, ListBlank.tail_default]
    · rw [trimLen_cons_one] at h; omega

private def ShieldOutcome (c : Cfg (Fin 2) (Fin 6)) (stk : List OdomTok) : Prop :=
  (∃ t w', c [target_tm]⊢⁺ cfg_R (t :: stk) w') ∨
  (∃ cfg', (c [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone)

private theorem run_D :
    ∀ (n : Nat) (rs : List (Fin 2)), trimLen rs ≤ n →
      ∀ (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok),
        (c [target_tm]⊢⁺ cfg_D (u ++ .L0 :: stk) (rs +> default)) →
        (∃ cfg', (c [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) ∨
        ∃ (u' : List OdomTok) (out_xs : List (Fin 2)),
          trimLen out_xs ≤ trimLen rs ∧
          (c [target_tm]⊢⁺ cfg_R (u' ++ .L0 :: stk) (out_xs +> default)) := by
  intro n
  induction n with
  | zero =>
    intro rs hrs c u stk hc
    obtain ⟨b0, rs1, heq1, ht1⟩ := pad1 rs
    rcases fin2_cases b0 with rfl | rfl
    · obtain ⟨b1, rs2, heq2, ht2⟩ := pad1 rs1
      rcases fin2_cases b1 with rfl | rfl
      · right
        refine ⟨u, 0 :: 0 :: rs2, ?_, ?_⟩
        · rw [trimLen_cons_zero, ht2, ← trimLen_cons_zero] at ht1
          omega
        · rw [heq1, heq2] at hc
          exact ReachesPlus.trans hc (step_D_00 (u ++ .L0 :: stk) (rs2 +> default))
      · exfalso
        rw [trimLen_cons_zero, ht2, trimLen_cons_one] at ht1
        split_ifs at ht1 <;> omega
    · exfalso
      rw [ht1, trimLen_cons_one] at hrs; omega
  | succ n ih =>
    intro rs hrs c u stk hc
    obtain ⟨b0, rs1, heq1, ht1⟩ := pad1 rs
    rcases fin2_cases b0 with rfl | rfl
    · obtain ⟨b1, rs2, heq2, ht2⟩ := pad1 rs1
      rcases fin2_cases b1 with rfl | rfl
      · right
        refine ⟨u, 0 :: 0 :: rs2, ?_, ?_⟩
        · rw [trimLen_cons_zero, ht2, ← trimLen_cons_zero] at ht1
          omega
        · rw [heq1, heq2] at hc
          exact ReachesPlus.trans hc (step_D_00 (u ++ .L0 :: stk) (rs2 +> default))
      · obtain ⟨b2, rs3, heq3, ht3⟩ := pad1 rs2
        have h01 : trimLen rs = trimLen rs2 + 3 := by
          rw [ht1, trimLen_cons_zero, ht2, ← trimLen_cons_zero, trimLen_zero_one]
        rcases fin2_cases b2 with rfl | rfl
        · right
          refine ⟨.L4 :: u, rs3, ?_, ?_⟩
          · have hle := trimLen_le_cons_zero_self rs3
            rw [h01, ht3]; omega
          · rw [heq1, heq2, heq3] at hc
            exact ReachesPlus.trans hc (step_D_010 (u ++ .L0 :: stk) (rs3 +> default))
        · have htr : trimLen rs = trimLen rs3 + 5 := by
            rw [h01, ht3, trimLen_cons_one]
          rw [heq1, heq2, heq3] at hc
          have hstep := ReachesPlus.trans hc (step_D_011 (u ++ .L0 :: stk) (rs3 +> default))
          rcases ih rs3 (by omega) c (.L4 :: u) stk hstep with hhalt | ⟨u', out_xs, hout_le, hout⟩
          · exact Or.inl hhalt
          · exact Or.inr ⟨u', out_xs, by omega, hout⟩
    · left
      rw [heq1] at hc
      rcases step_D_1_halt (u ++ .L0 :: stk) (rs1 +> default) with ⟨cfg_halt, hh, hnone⟩
      exact ⟨cfg_halt, ReachesPlus.trans hc hh, hnone⟩

private theorem step_from_one (ys : List (Fin 2)) (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok)
    (hc : c [target_tm]⊢⁺ cfg_R (u ++ .L0 :: stk) (((1 : Fin 2) :: ys) +> default)) :
    ShieldOutcome c stk ∨
    ∃ (u' : List OdomTok) (out_xs : List (Fin 2)),
      trimLen out_xs + 2 ≤ trimLen ((1 : Fin 2) :: ys) ∧
      (c [target_tm]⊢⁺ cfg_R (u' ++ .L0 :: stk) (out_xs +> default)) := by
  obtain ⟨b1, ys1, heq1, ht1⟩ := pad1 ys
  rcases fin2_cases b1 with rfl | rfl
  · obtain ⟨b2, ys2, heq2, ht2⟩ := pad1 ys1
    rcases fin2_cases b2 with rfl | rfl
    · right
      refine ⟨.L2 :: u, ys2, ?_, ?_⟩
      · have h0 := trimLen_le_cons_zero_self ys2
        have h1 := trimLen_le_cons_zero_self (0 :: ys2)
        have htr : trimLen ys = trimLen ((0 : Fin 2) :: 0 :: ys2) := by
          rw [trimLen_cons_zero, ht2, ← trimLen_cons_zero] at ht1; exact ht1
        rw [trimLen_cons_one, htr]; omega
      · change c [target_tm]⊢⁺ cfg_R _ ((1 : Fin 2) >> (ys +> default)) at hc
        rw [heq1, heq2] at hc
        exact ReachesPlus.trans hc (step_R_100 (u ++ .L0 :: stk) (ys2 +> default))
    · obtain ⟨b3, ys3, heq3, ht3⟩ := pad1 ys2
      have h01 : trimLen ys = trimLen ys2 + 3 := by
        rw [ht1, trimLen_cons_zero, ht2, ← trimLen_cons_zero, trimLen_zero_one]
      rcases fin2_cases b3 with rfl | rfl
      · right
        refine ⟨.L0 :: u, ys3, ?_, ?_⟩
        · have h0 := trimLen_le_cons_zero_self ys3
          rw [trimLen_cons_one, h01, ht3]; omega
        · change c [target_tm]⊢⁺ cfg_R _ ((1 : Fin 2) >> (ys +> default)) at hc
          rw [heq1, heq2, heq3] at hc
          exact ReachesPlus.trans hc (step_R_1010 (u ++ .L0 :: stk) (ys3 +> default))
      · change c [target_tm]⊢⁺ cfg_R _ ((1 : Fin 2) >> (ys +> default)) at hc
        rw [heq1, heq2, heq3] at hc
        have hd : c [target_tm]⊢⁺ cfg_D ((.L0 :: u) ++ .L0 :: stk) (ys3 +> default) :=
          ReachesPlus.trans hc (step_R_1011_to_D (u ++ .L0 :: stk) (ys3 +> default))
        rcases run_D (trimLen ys3) ys3 (Nat.le_refl _) c (.L0 :: u) stk hd with hhalt | ⟨u',
          out_xs, hout_le, hout⟩
        · exact Or.inl (Or.inr hhalt)
        · right
          refine ⟨u', out_xs, ?_, hout⟩
          rw [trimLen_cons_one, h01, ht3, trimLen_cons_one]; omega
  · change c [target_tm]⊢⁺ cfg_R _ ((1 : Fin 2) >> (ys +> default)) at hc
    rw [heq1] at hc
    have h11 := ReachesPlus.trans hc (step_R_11 (u ++ .L0 :: stk) (ys1 +> default))
    rcases stepL_shield u stk (((0 : Fin 2) :: 0 :: ys1) +> default) with ⟨w', hw'⟩ | ⟨_, hdec⟩
    · exact Or.inl (Or.inl ⟨.L1, w', ReachesPlus.trans h11 hw'⟩)
    · right
      refine ⟨dec u, 0 :: 0 :: ys1, ?_, ReachesPlus.trans h11 hdec⟩
      have h0 := trimLen_le_cons_zero ys1
      have h1 := trimLen_le_cons_zero (0 :: ys1)
      rw [trimLen_cons_one, ht1, trimLen_cons_one]; omega

private theorem drain_zero :
    ∀ (P : Nat) (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok),
      pot u ≤ P →
      (c [target_tm]⊢⁺ cfg_R (u ++ .L0 :: stk) default) →
      ShieldOutcome c stk := by
  intro P
  induction P with
  | zero =>
    intro c u stk hpot hc
    have hdef : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := by
      conv_lhs => rw [← ListBlank.cons_head_tail (default : ListBlank (Fin 2))]
      simp only [ListBlank.head_default_fin, ListBlank.tail_default]
    rw [hdef] at hc
    have h0 := ReachesPlus.trans hc (step_R_0 (u ++ .L0 :: stk) (default : ListBlank (Fin 2)))
    rcases stepL_shield u stk ((1 : Fin 2) >> (default : ListBlank (Fin 2))) with ⟨w', hw'⟩ | ⟨hp,
      _⟩
    · exact Or.inl ⟨.L1, w', ReachesPlus.trans h0 hw'⟩
    · omega
  | succ P ih =>
    intro c u stk hpot hc
    have hdef : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := by
      conv_lhs => rw [← ListBlank.cons_head_tail (default : ListBlank (Fin 2))]
      simp only [ListBlank.head_default_fin, ListBlank.tail_default]
    have h1def : ((1 : Fin 2) >> (default : ListBlank (Fin 2))) =
      (1 : Fin 2) >> 0 >> 0 >> (default : ListBlank (Fin 2)) :=
      congrArg ((1 : Fin 2) >> ·) (hdef.trans (congrArg ((0 : Fin 2) >> ·) hdef))
    nth_rw 1 [hdef] at hc
    have h0 := ReachesPlus.trans hc (step_R_0 (u ++ .L0 :: stk) (default : ListBlank (Fin 2)))
    rcases stepL_shield u stk ((1 : Fin 2) >> (default : ListBlank (Fin 2))) with ⟨w', hw'⟩ | ⟨hp,
      hdec⟩
    · exact Or.inl ⟨.L1, w', ReachesPlus.trans h0 hw'⟩
    · have hmid := ReachesPlus.trans h0 hdec
      rw [h1def] at hmid
      have h100 := ReachesPlus.trans hmid (step_R_100 (dec u ++ .L0 :: stk) (default : ListBlank
        (Fin 2)))
      exact ih c (.L2 :: dec u) stk (by simp; omega) h100

private theorem drain_shield :
    ∀ (T : Nat) (xs : List (Fin 2)), trimLen xs ≤ T →
      ∀ (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok),
        (c [target_tm]⊢⁺ cfg_R (u ++ .L0 :: stk) (xs +> default)) →
        ShieldOutcome c stk := by
  intro T
  induction T with
  | zero =>
    intro xs hxs c u stk hc
    have hz : trimLen xs = 0 := by omega
    rw [eq_default_of_trimLen_zero xs hz] at hc
    exact drain_zero (pot u) c u stk (Nat.le_refl _) hc
  | succ T ih =>
    intro xs hxs c u stk hc
    by_cases hz : trimLen xs = 0
    · rw [eq_default_of_trimLen_zero xs hz] at hc
      exact drain_zero (pot u) c u stk (Nat.le_refl _) hc
    · obtain ⟨b0, ys, heq0, ht0⟩ := pad1 xs
      rcases fin2_cases b0 with rfl | rfl
      · have htr_xs : trimLen xs = trimLen ys + 1 := by
          simp only [trimLen, ↓reduceIte] at ht0
          split_ifs at ht0 with hyz
          · omega
          · exact ht0
        rw [heq0] at hc
        have h0 := ReachesPlus.trans hc (step_R_0 (u ++ .L0 :: stk) (ys +> default))
        rcases stepL_shield u stk (((1 : Fin 2) :: ys) +> default) with ⟨w', hw'⟩ | ⟨_, hdec⟩
        · exact Or.inl ⟨.L1, w', ReachesPlus.trans h0 hw'⟩
        · rcases step_from_one ys c (dec u) stk (ReachesPlus.trans h0 hdec) with hout | ⟨u',
          out_xs, hbound, hout⟩
          · exact hout
          · rw [trimLen_cons_one] at hbound
            exact ih out_xs (by omega) c u' stk hout
      · rw [heq0] at hc
        rcases step_from_one ys c u stk hc with hout | ⟨u', out_xs, hbound, hout⟩
        · exact hout
        · rw [← ht0] at hbound
          exact ih out_xs (by omega) c u' stk hout

private theorem step_R_1011_partition (stk : List OdomTok) (r : ListBlank (Fin 2)) :
    ShieldOutcome (cfg_R stk ((1 : Fin 2) >> 0 >> 1 >> 1 >> r)) stk := by
  obtain ⟨rs, rfl⟩ := exists_list_rep r
  have hd : (cfg_R stk ((1 : Fin 2) >> 0 >> 1 >> 1 >> (rs +> default))) [target_tm]⊢⁺
      cfg_D ([] ++ .L0 :: stk) (rs +> default) := step_R_1011_to_D stk (rs +> default)
  rcases run_D (trimLen rs) rs (Nat.le_refl _) _ [] stk hd with hhalt | ⟨u', out_xs, _, hout⟩
  · exact Or.inr hhalt
  · exact drain_shield (trimLen out_xs) out_xs (Nat.le_refl _) _ u' stk hout

private def stepL_state (l : List OdomTok) (w : ListBlank (Fin 2)) : List OdomTok × ListBlank (Fin
  2) :=
  if cap l ≥ 1 then (dec l, w) else ([], drain l +> w)

private theorem stepL_state_sound (l : List OdomTok) (w : ListBlank (Fin 2)) :
    (cfg_L l w) [target_tm]⊢⁺ cfg_R (stepL_state l w).1 (stepL_state l w).2 := by
  unfold stepL_state
  split_ifs with hcap
  · exact runHL_dec l w hcap
  · have hz : cap l = 0 := by omega
    exact run_drain l w hz

private theorem step_R_partition (l : List OdomTok) (w : ListBlank (Fin 2)) :
    (∃ t w', (cfg_R l w) [target_tm]⊢⁺ cfg_R (t :: l) w') ∨
    (∃ w', (cfg_R l w) [target_tm]⊢⁺ cfg_L l w') ∨
    (∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) := by
  have hw0 : w = w.head >> w.tail := (ListBlank.cons_head_tail w).symm
  rw [hw0]
  rcases fin2_cases w.head with h0 | h1
  · rw [h0]
    exact Or.inr (Or.inl ⟨(1 : Fin 2) >> w.tail, step_R_0 l w.tail⟩)
  · rw [h1]
    have hw1 : w.tail = w.tail.head >> w.tail.tail := (ListBlank.cons_head_tail w.tail).symm
    rw [hw1]
    rcases fin2_cases w.tail.head with h10 | h11
    · rw [h10]
      have hw2 : w.tail.tail = w.tail.tail.head >> w.tail.tail.tail :=
        (ListBlank.cons_head_tail w.tail.tail).symm
      rw [hw2]
      rcases fin2_cases w.tail.tail.head with h100 | h101
      · rw [h100]
        exact Or.inl ⟨.L2, w.tail.tail.tail, step_R_100 l w.tail.tail.tail⟩
      · rw [h101]
        have hw3 : w.tail.tail.tail = w.tail.tail.tail.head >> w.tail.tail.tail.tail :=
          (ListBlank.cons_head_tail w.tail.tail.tail).symm
        rw [hw3]
        rcases fin2_cases w.tail.tail.tail.head with h1010 | h1011
        · rw [h1010]
          exact Or.inl ⟨.L0, w.tail.tail.tail.tail, step_R_1010 l w.tail.tail.tail.tail⟩
        · rw [h1011]
          rcases step_R_1011_partition l w.tail.tail.tail.tail with hpush | hhalt
          · exact Or.inl hpush
          · exact Or.inr (Or.inr hhalt)
    · rw [h11]
      exact Or.inr (Or.inl ⟨(0 : Fin 2) >> 0 >> w.tail.tail, step_R_11 l w.tail.tail⟩)

private theorem step_R_closed (l : List OdomTok) (w : ListBlank (Fin 2)) :
    ∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧
      (IsInOdomSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases step_R_partition l w with ⟨t, w', h1⟩ | ⟨w', h2⟩ | ⟨cfg_halt, hh, hnone⟩
  · exact ⟨cfg_R (t :: l) w', h1, Or.inl ⟨t :: l, w', rfl⟩⟩
  · exact ⟨cfg_R (stepL_state l w').1 (stepL_state l w').2,
      ReachesPlus.trans h2 (stepL_state_sound l w'),
      Or.inl ⟨(stepL_state l w').1, (stepL_state l w').2, rfl⟩⟩
  · exact ⟨cfg_halt, hh, Or.inr hnone⟩

private theorem step_init_47 :
    (init []) [target_tm]⊢⁺ cfg_R [.L0] ((0 : Fin 2) >> 1 >> 0 >> 1 >> default) := by
  have h1 : (cfg_R [] ((1 : Fin 2) >> default)) [target_tm]⊢⁺
      cfg_R [.L0] ((0 : Fin 2) >> 1 >> 0 >> 1 >> default) := by
    simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps
  exact ReachesPlus.trans step_init_9 h1

private theorem step_47_to_88 :
    (cfg_R [.L0] ((0 : Fin 2) >> 1 >> 0 >> 1 >> default)) [target_tm]⊢⁺
      cfg_R [.L2, .L0] ((0 : Fin 2) >> 0 >> 1 >> default) := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_88_to_129 :
    (cfg_R [.L2, .L0] ((0 : Fin 2) >> 0 >> 1 >> default)) [target_tm]⊢⁺
      cfg_R [.L0] ((1 : Fin 2) >> 0 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> default) := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_129_to_153 :
    (cfg_R [.L0] ((1 : Fin 2) >> 0 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> default)) [target_tm]⊢⁺
      cfg_R [.L0, .L0] ((1 : Fin 2) >> 0 >> 0 >> 0 >> 1 >> 0 >> 1 >> default) := by
  simp only [cfg_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_init_nontrivial :
    (init []) [target_tm]⊢⁺ cfg_R [.L0,
      .L0] ((1 : Fin 2) >> 0 >> 0 >> 0 >> 1 >> 0 >> 1 >> default) :=
  ReachesPlus.trans step_init_47
    (ReachesPlus.trans step_47_to_88
      (ReachesPlus.trans step_88_to_129
        step_129_to_153))

/-- `target` satisfies `HasOdometerReduction`. -/
private theorem has_unguarded_odometer_reduction :
    ∃ (OdomTok : Type)
    (side : OdomSide)
    (q_R : List OdomTok → Fin 6)
    (q_L : Fin 6)
    (pfx_R pfx_L odomBase : List (Fin 2))
    (odomWord : OdomTok → List (Fin 2))
    (encOdom : List OdomTok → ListBlank (Fin 2))
    (cap : List OdomTok → ℕ)
    (dec : List OdomTok → List OdomTok)
    (decPfx : List OdomTok → List (Fin 2))
    (drain : List OdomTok → List (Fin 2))
    (IsInOdomSystem : Cfg (Fin 2) (Fin 6) → Prop),
    (∃ toks : List OdomTok, 2 ≤ toks.length ∧ toks.length ≤ 6 ∧ ∀ t : OdomTok, t ∈ toks) ∧
    odomBase ≠ [] ∧
    (∀ t : OdomTok, 2 ≤ (odomWord t).length) ∧
    encOdom [] = ListBlank.append odomBase default ∧
    (∀ t stk, encOdom (t :: stk) = ListBlank.append (odomWord t) (encOdom stk)) ∧
    (∃ t : ListBlank (Fin 2), ∀ stk : List OdomTok, encOdom stk ≠ t) ∧
    cap [] = 0 ∧
    (∃ (t_inc t_even t_div : OdomTok) (b : ℕ) (blk_inc blk_div : List (Fin 2)),
      2 ≤ b ∧ 2 ≤ blk_inc.length ∧ 2 ≤ blk_div.length ∧
      (∀ stk, cap (t_inc :: stk) = 2 * cap stk + 1) ∧
      (∀ stk, cap (t_even :: stk) = 2 * cap stk) ∧
      (∀ stk, cap (t_div :: stk) = cap stk / b) ∧
      (∀ stk w,
        ReachesPlus target
          (evalOdomR side (q_R stk) pfx_R (encOdom stk) (ListBlank.append blk_inc w))
          (evalOdomR side (q_R (t_inc :: stk)) pfx_R (encOdom (t_inc :: stk)) w)) ∧
      (∀ stk w,
        ReachesPlus target
          (evalOdomR side (q_R stk) pfx_R (encOdom stk) (ListBlank.append blk_div w))
          (evalOdomR side (q_R (t_div :: stk)) pfx_R (encOdom (t_div :: stk)) w))) ∧
    (∀ stk, (dec stk).length = stk.length) ∧
    (∀ stk, cap stk ≥ 1 → cap (dec stk) = cap stk - 1) ∧
    (∀ stk w, cap stk ≥ 1 →
      ReachesPlus target
        (evalOdomL side q_L pfx_L (encOdom stk) w)
        (evalOdomR side (q_R (dec stk)) pfx_R (encOdom (dec stk))
          (ListBlank.append (decPfx stk) w))) ∧
    (∀ stk, cap stk = 0 → drain stk ≠ []) ∧
    (∀ stk w, cap stk = 0 →
      ReachesPlus target
        (evalOdomL side q_L pfx_L (encOdom stk) w)
        (evalOdomR side (q_R []) pfx_R (encOdom []) (ListBlank.append (drain stk) w))) ∧
    (∀ stk w,
      ReachesPlus target
        (evalOdomR side (q_R stk) pfx_R (encOdom stk) (ListBlank.cons (0 : Fin 2) w))
        (evalOdomL side q_L pfx_L (encOdom stk) (ListBlank.cons (1 : Fin 2) w))) ∧
    (∀ stk w,
      (∃ t w',
        ReachesPlus target
          (evalOdomR side (q_R stk) pfx_R (encOdom stk) w)
          (evalOdomR side (q_R (t :: stk)) pfx_R (encOdom (t :: stk)) w')) ∨
      (∃ w',
        ReachesPlus target
          (evalOdomR side (q_R stk) pfx_R (encOdom stk) w)
          (evalOdomL side q_L pfx_L (encOdom stk) w')) ∨
      (∃ cfg',
        ReachesPlus target (evalOdomR side (q_R stk) pfx_R (encOdom stk) w) cfg' ∧
          (step target cfg').isNone)) ∧
    (∀ cfg, IsInOdomSystem cfg ↔
      ∃ stk w, cfg = evalOdomR side (q_R stk) pfx_R (encOdom stk) w) ∧
    (∃ (stk₀ : List OdomTok) (w₀ : ListBlank (Fin 2)),
      ReachesPlus target (init []) (evalOdomR side (q_R stk₀) pfx_R (encOdom stk₀) w₀) ∧
      2 ≤ stk₀.length ∧ 1 ≤ cap stk₀) ∧
    (∀ stk w,
      ∃ cfg', ReachesPlus target (evalOdomR side (q_R stk) pfx_R (encOdom stk) w) cfg' ∧
        (IsInOdomSystem cfg' ∨ (step target cfg').isNone)) := by
  rw [target_eq_target_tm]
  refine ⟨OdomTok, .leftOdom, (fun _ => 1), 2, [1, 0], [1, 0], [1], odomWord, encOdom, cap, dec,
    (fun _ => []), drain, IsInOdomSystem, ?_, ?_, ?_, rfl, ?_, encOdom_non_surjective, rfl, ?_,
    length_dec, cap_dec, runHL_dec, drain_ne_nil, run_drain,
    step_R_0, (fun stk w => step_R_partition stk w), (fun _ => Iff.rfl),
    ⟨[.L0, .L0], (1 : Fin 2) >> 0 >> 0 >> 0 >> 1 >> 0 >> 1 >> default, step_init_nontrivial,
      by decide, ?_⟩,
    (fun stk w => step_R_closed stk w)⟩
  · refine ⟨[.L0, .L1, .L2, .L3, .L4], by decide, by decide, ?_⟩
    intro t; cases t <;> decide
  · decide
  · intro t; cases t <;> decide
  · intro t stk; rfl
  · refine ⟨.L0, .L1, .L3, 2, [1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 0],
      by decide, by decide, by decide, cap_L0, cap_L1, cap_L3,
      step_R_1010, step_R_blk_div⟩
  · simp only [cap_L0, cap_nil]; omega


/-- `target` satisfies `HasOdometerReduction`. -/
theorem has_odometer_reduction : HasOdometerReduction target := by
  rcases has_unguarded_odometer_reduction with
    ⟨OdomTok, side, q_R, q_L, pfx_R, pfx_L, odomBase, odomWord, encOdom, cap, dec, decPfx,
      drain, IsInOdomSystem, htoks, hbase, hword, hnil, hcons, hns, hcap0, hstep, hlen, hcapdec,
      hrundec, hdrainne, hrundrain, h0, hpart, hsys, hinit, hclosed⟩
  exact ⟨OdomTok, side, q_R, q_L, pfx_R, pfx_L, odomBase, odomWord, encOdom, cap, dec, decPfx,
    drain, IsInOdomSystem, htoks, hbase, hword, hnil, hcons, hns, hcap0, hstep, hlen, hcapdec,
    hrundec, hdrainne, hrundrain, h0, fun stk w _ => hpart stk w, hsys, hinit,
    fun stk w _ => hclosed stk w⟩

end BusyBeaver.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH
