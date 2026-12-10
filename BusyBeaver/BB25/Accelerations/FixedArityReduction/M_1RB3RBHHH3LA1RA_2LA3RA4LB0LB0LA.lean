/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB3RB---3LA1RA_2LA3RA4LB0LB0LA` (Hydra)

Formal `IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid`, and `IsValidAcceleration`
proofs for the 2-state, 5-symbol Busy Beaver holdout `1RB3RB---3LA1RA_2LA3RA4LB0LB0LA`
(**Hydra**; analyzed by Daniel Yuan in 2024, see <https://wiki.bbchallenge.org/wiki/Hydra>).

Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
$$C(a, b) := 0^\infty\,\mathrm{A}{>}\,0\,2\,0^a\,3^b\,2\,0^\infty \quad (a, b \in \mathbb{N})$$
at $C(3, 0)$ in 20 raw Turing machine steps, and advances in `ReachesPlus` according to:
- `C (2 * k) 0 -> Halt` (transition `A2 = ---`)
- `C (2 * k) (b + 1) -> C (3 * k + 3) b`
- `C (2 * k + 1) b -> C (3 * k + 3) (b + 2)`
-/

@[expose] public section

namespace BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB0LA

open Turing
local infixr:67 (priority := high) " >> " => ListBlank.cons

/-- The `(2, 5)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 2 5 :=
  load_rle_machine% "1RB3RB---3LA1RA_2LA3RA4LB0LB0LA"

/-- The `(2, 5)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 5) (Fin 2) :=
  machine.toBB

/-! ## Level B: Collatz-like Acceleration (`State`, `start`, `encode`, `next`) -/

/-- Canonical configuration family
$C(a, b) = 0^\infty\,\mathrm{A}{>}\,0\,2\,0^a\,3^b\,2\,0^\infty$. -/
inductive State where
  | C (a b : ℕ)
  deriving DecidableEq, Repr

/-- Initial accelerated state $C(3, 0)$, reached from `init []` in 20 steps. -/
def start : State := .C 3 0

/-- Decode an accelerated `State` into its concrete Turing machine configuration. -/
@[simp]
def encode : State → Cfg (Fin 5) (Fin 2)
  | .C a b =>
      Cfg.headRight (0 : Fin 2) default
        ((0 : Fin 5) >> (2 : Fin 5) >>
          ((([0] : List (Fin 5)) ^ a) +>
            ((([3] : List (Fin 5)) ^ b) +> ((2 : Fin 5) >> default))))

/-- Total Collatz-like acceleration step for BB(2, 5) Hydra (`none` denotes halting at
`(2 * k, 0)`). -/
def next : State → Option State
  | .C a b =>
      if a % 2 = 0 then
        if b = 0 then none
        else some (.C (3 * (a / 2) + 3) (b - 1))
      else
        some (.C (3 * (a / 2) + 3) (b + 2))

/-! ## Elementary Shift & Sweep Lemmas -/

private abbrev qA : Fin 2 := 0
private abbrev qB : Fin 2 := 1

private theorem list_pow_append_single (u : List (Fin 5)) (k : ℕ) :
    u ^ k ++ u = u ^ (k + 1) := by
  induction k with
  | zero => simp [list_pow_zero, list_pow_succ]
  | succ k ih => rw [list_pow_succ, List.append_assoc, ih, ← list_pow_succ]

private theorem listblank_prepend_single (u : List (Fin 5)) (k : ℕ)
    (r : ListBlank (Fin 5)) :
    (u +> (u ^ k +> r)) = (u ^ (k + 1) +> r) := by
  rw [ListBlank.append_append, ← list_pow_succ]

private theorem listblank_append_single (u : List (Fin 5)) (k : ℕ)
    (r : ListBlank (Fin 5)) :
    (u ^ k +> (u +> r)) = (u ^ (k + 1) +> r) := by
  rw [ListBlank.append_append, list_pow_append_single]

private theorem listblank_append_right_single (l : ListBlank (Fin 5))
    (u : List (Fin 5)) (k : ℕ) :
    ((l <+ u ^ k) <+ u) = (l <+ u ^ (k + 1)) := by
  rw [ListBlank.append_append, ← list_pow_succ]

private theorem shift_A_3 (s : ℕ) (l r : ListBlank (Fin 5)) :
    ((l <+ ([3] : List (Fin 5)) ^ s) {{qA}}> (([3] : List (Fin 5)) +> r)) [target]⊢*
      (l {{qA}}> (([3] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ s +> r))) := by
  induction s generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 :
        (((l <+ ([3] : List (Fin 5)) ^ s) <+ ([3] : List (Fin 5))) {{qA}}>
            (([3] : List (Fin 5)) +> r)) [target]⊢⁺
          ((l <+ ([3] : List (Fin 5)) ^ s) {{qA}}>
            (([3] : List (Fin 5)) +> (([3] : List (Fin 5)) +> r))) := by
      bb_steps
    have h2 := ih l (([3] : List (Fin 5)) +> r)
    have h3 := (h1.trans_star h2).to_star
    have h_l :
        ((l <+ ([3] : List (Fin 5)) ^ s) <+ ([3] : List (Fin 5))) =
          (l <+ ([3] : List (Fin 5)) ^ (s + 1)) :=
      listblank_append_right_single l [3] s
    have h_r :
        (([3] : List (Fin 5)) ^ s +> (([3] : List (Fin 5)) +> r)) =
          (([3] : List (Fin 5)) ^ (s + 1) +> r) :=
      listblank_append_single [3] s r
    simpa only [← h_l, ← h_r] using h3

private theorem shift_B_3 (s : ℕ) (l r : ListBlank (Fin 5)) :
    ((l <+ ([3] : List (Fin 5)) ^ s) {{qB}}> (([3] : List (Fin 5)) +> r)) [target]⊢*
      (l {{qB}}> (([3] : List (Fin 5)) +> (([0] : List (Fin 5)) ^ s +> r))) := by
  induction s generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 :
        (((l <+ ([3] : List (Fin 5)) ^ s) <+ ([3] : List (Fin 5))) {{qB}}>
            (([3] : List (Fin 5)) +> r)) [target]⊢⁺
          ((l <+ ([3] : List (Fin 5)) ^ s) {{qB}}>
            (([3] : List (Fin 5)) +> (([0] : List (Fin 5)) +> r))) := by
      bb_steps
    have h2 := ih l (([0] : List (Fin 5)) +> r)
    have h3 := (h1.trans_star h2).to_star
    have h_l :
        ((l <+ ([3] : List (Fin 5)) ^ s) <+ ([3] : List (Fin 5))) =
          (l <+ ([3] : List (Fin 5)) ^ (s + 1)) :=
      listblank_append_right_single l [3] s
    have h_r :
        (([0] : List (Fin 5)) ^ s +> (([0] : List (Fin 5)) +> r)) =
          (([0] : List (Fin 5)) ^ (s + 1) +> r) :=
      listblank_append_single [0] s r
    simpa only [← h_l, ← h_r] using h3

private theorem walk_A_03 (s : ℕ) (l r : ListBlank (Fin 5)) :
    (l {{qA}}> (([0] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ s +> r))) [target]⊢*
      ((l <+ ([3] : List (Fin 5)) ^ s) {{qA}}> (([0] : List (Fin 5)) +> r)) := by
  induction s generalizing l r with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    have h1 :
        (l {{qA}}> (([0] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ (s + 1) +> r)))
          [target]⊢⁺
          ((l <+ ([3] : List (Fin 5))) {{qA}}>
            (([0] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ s +> r))) := by
      rw [← listblank_prepend_single]
      bb_steps
    have h2 := ih (l <+ ([3] : List (Fin 5))) r
    have h3 := (h1.trans_star h2).to_star
    have h_l :
        ((l <+ ([3] : List (Fin 5))) <+ ([3] : List (Fin 5)) ^ s) =
          (l <+ ([3] : List (Fin 5)) ^ (s + 1)) := by
      rw [ListBlank.append_append, list_pow_append_single]
    simpa only [← h_l] using h3

private def Config_P (m : ℕ) (r : ListBlank (Fin 5)) : Cfg (Fin 5) (Fin 2) :=
  ((default <+ ([3] : List (Fin 5)) ^ m) {{qA}}> ((0 : Fin 5) >> (2 : Fin 5) >> r))

private theorem P_step (m : ℕ) (r : ListBlank (Fin 5)) :
    (Config_P m ((0 : Fin 5) >> (0 : Fin 5) >> r)) [target]⊢⁺ (Config_P (m + 3) r) := by
  have h1 :
      (Config_P m ((0 : Fin 5) >> (0 : Fin 5) >> r)) [target]⊢⁺
        ((default <+ ([3] : List (Fin 5)) ^ (m + 2)) {{qA}}>
          (([3] : List (Fin 5)) +> ((2 : Fin 5) >> r))) := by
    unfold Config_P
    have h_l :
        (default <+ ([3] : List (Fin 5)) ^ (m + 2)) =
          ((default <+ ([3] : List (Fin 5)) ^ m) <+ ([3, 3] : List (Fin 5))) := by
      rw [Nat.add_comm m 2, list_pow_add, ← ListBlank.append_append]; rfl
    rw [h_l]
    bb_steps
  have h2 := shift_A_3 (m + 2) default ((2 : Fin 5) >> r)
  have h12 := h1.trans_star h2
  have h3 :
      (default {{qA}}> (([3] : List (Fin 5)) +>
          (([3] : List (Fin 5)) ^ (m + 2) +> ((2 : Fin 5) >> r)))) [target]⊢⁺
        (default {{qA}}> (([0] : List (Fin 5)) +>
          (([3] : List (Fin 5)) ^ (m + 3) +> ((2 : Fin 5) >> r)))) := by
    have h_r := listblank_prepend_single ([3] : List (Fin 5)) (m + 2) ((2 : Fin 5) >> r)
    rw [← h_r]
    bb_steps
  have h123 := h12.trans h3
  have h4 := walk_A_03 (m + 3) default ((2 : Fin 5) >> r)
  exact ReachesPlus.trans_star h123 h4

private theorem P_loop (k m : ℕ) (r : ListBlank (Fin 5)) :
    (Config_P m (([0] : List (Fin 5)) ^ (2 * k) +> r)) [target]⊢*
      (Config_P (m + 3 * k) r) := by
  induction k generalizing m with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h_in :
        (([0] : List (Fin 5)) ^ (2 * (k + 1)) +> r) =
          ((0 : Fin 5) >> (0 : Fin 5) >> (([0] : List (Fin 5)) ^ (2 * k) +> r)) := by
      have h_mul : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h_mul, list_pow_add, ← ListBlank.append_append]; rfl
    rw [h_in]
    have h1 := P_step m (([0] : List (Fin 5)) ^ (2 * k) +> r)
    have h2 := ih (m + 3)
    have h_idx : m + 3 + 3 * k = m + 3 * (k + 1) := by omega
    rw [h_idx] at h2
    exact (ReachesPlus.trans_star h1 h2).to_star

private theorem finish_B_3 (m : ℕ) (r : ListBlank (Fin 5)) :
    ((default <+ ([3] : List (Fin 5)) ^ (m + 1)) {{qB}}>
        (([3] : List (Fin 5)) +> ((0 : Fin 5) >> r))) [target]⊢⁺
      (default {{qA}}> ((0 : Fin 5) >> (2 : Fin 5) >> (([0] : List (Fin 5)) ^ (m + 3) +> r))) := by
  have h1 := shift_B_3 (m + 1) default ((0 : Fin 5) >> r)
  have h_l_eq :
      (([0] : List (Fin 5)) ^ (m + 1) +> ((0 : Fin 5) >> r)) =
        ((0 : Fin 5) >> (([0] : List (Fin 5)) ^ (m + 1) +> r)) := by
    change ([0] : List (Fin 5)) ^ (m + 1) +> (([0] : List (Fin 5)) +> r) =
      ([0] : List (Fin 5)) +> (([0] : List (Fin 5)) ^ (m + 1) +> r)
    rw [ListBlank.append_append, ListBlank.append_append, list_pow_append_single, ← list_pow_succ]
  rw [h_l_eq] at h1
  have h2 :
      (default {{qB}}> (([3] : List (Fin 5)) +>
          ((0 : Fin 5) >> (([0] : List (Fin 5)) ^ (m + 1) +> r)))) [target]⊢⁺
        (default {{qA}}>
          ((0 : Fin 5) >> (2 : Fin 5) >>
            (([0] : List (Fin 5)) ^ (m + 3) +> r))) := by
    have h_r :
        (([0] : List (Fin 5)) ^ (m + 3) +> r) =
          (([0, 0] : List (Fin 5)) +> (([0] : List (Fin 5)) ^ (m + 1) +> r)) := by
      rw [Nat.add_comm m 3]
      have h_idx : 3 + m = 2 + (m + 1) := by omega
      rw [h_idx, list_pow_add, ← ListBlank.append_append]; rfl
    rw [h_r]
    bb_steps
  exact ReachesStar.trans_plus h1 h2

/-! ## Blank-Tape Reachability and Macro-Step Rules -/

private theorem init_to_C30 : (init ([] : List (Fin 5))) [target]⊢⁺ encode start := by
  unfold init encode start
  bb_steps

private theorem step_C_even_zero (k : ℕ) :
    ∃ cfg', ((encode (.C (2 * k) 0)) [target]⊢* cfg') ∧ (step target cfg').isNone := by
  have h1 :
      (encode (.C (2 * k) 0)) [target]⊢* (Config_P (3 * k) ((2 : Fin 5) >> default)) := by
    have hp := P_loop k 0 ((2 : Fin 5) >> default)
    simpa [encode, Config_P, Cfg.headRight] using hp
  have h2 :
      (Config_P (3 * k) ((2 : Fin 5) >> default)) [target]⊢⁺
        ((((default <+ ([3] : List (Fin 5)) ^ (3 * k)) <+ ([3] : List (Fin 5))) <+
            ([1] : List (Fin 5))) {{qA}}> ((2 : Fin 5) >> default)) := by
    unfold Config_P
    bb_steps
  refine ⟨_, h1.trans h2.to_star, ?_⟩
  simp [step, target, machine, qA, ListBlank.head_cons, Tape.write, Tape.move]
  rfl

private theorem step_C_even_succ (k b : ℕ) :
    (encode (.C (2 * k) (b + 1))) [target]⊢⁺ encode (.C (3 * k + 3) b) := by
  have h1 :
      (encode (.C (2 * k) (b + 1))) [target]⊢*
        (Config_P (3 * k) (([3] : List (Fin 5)) ^ (b + 1) +> ((2 : Fin 5) >> default))) := by
    have hp := P_loop k 0 (([3] : List (Fin 5)) ^ (b + 1) +> ((2 : Fin 5) >> default))
    simpa [encode, Config_P, Cfg.headRight] using hp
  have h_r :
      (([3] : List (Fin 5)) ^ (b + 1) +> ((2 : Fin 5) >> default)) =
        (([3] : List (Fin 5)) +> (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default))) :=
    (listblank_prepend_single [3] b ((2 : Fin 5) >> default)).symm
  rw [h_r] at h1
  have h2 :
      (Config_P (3 * k) (([3] : List (Fin 5)) +>
          (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default)))) [target]⊢⁺
        ((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) {{qB}}>
          (([3] : List (Fin 5)) +> ((0 : Fin 5) >>
            (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default))))) := by
    unfold Config_P
    have h_l :
        (default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) =
          ((default <+ ([3] : List (Fin 5)) ^ (3 * k)) <+ ([3] : List (Fin 5))) :=
      (listblank_append_right_single default [3] (3 * k)).symm
    rw [h_l]
    bb_steps
  have h3 := finish_B_3 (3 * k) (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default))
  exact ReachesPlus.trans (ReachesStar.trans_plus h1 h2) h3

private theorem step_C_odd (k b : ℕ) :
    (encode (.C (2 * k + 1) b)) [target]⊢⁺ encode (.C (3 * k + 3) (b + 2)) := by
  have h1 :
      (encode (.C (2 * k + 1) b)) [target]⊢*
        (Config_P (3 * k)
          ((0 : Fin 5) >> (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default)))) := by
    have h_a :
        (([0] : List (Fin 5)) ^ (2 * k + 1) +>
            (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default))) =
          (([0] : List (Fin 5)) ^ (2 * k) +>
            ((0 : Fin 5) >> (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default)))) := by
      have h_e : ([0] : List (Fin 5)) ^ (2 * k + 1) = ([0] : List (Fin 5)) ^ (2 * k) ++ [0] :=
        (list_pow_append_single [0] (2 * k)).symm
      rw [h_e, ← ListBlank.append_append]; rfl
    have hp :=
      P_loop k 0 ((0 : Fin 5) >> (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default)))
    simpa [encode, Config_P, Cfg.headRight, h_a] using hp
  have h2 :
      (Config_P (3 * k)
          ((0 : Fin 5) >> (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default)))) [target]⊢⁺
        (((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5))) {{qA}}>
          ((0 : Fin 5) >> (([3] : List (Fin 5)) ^ b +> ((2 : Fin 5) >> default)))) := by
    unfold Config_P
    have h_l :
        (default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) =
          ((default <+ ([3] : List (Fin 5)) ^ (3 * k)) <+ ([3] : List (Fin 5))) :=
      (listblank_append_right_single default [3] (3 * k)).symm
    rw [h_l]
    bb_steps
  have h12 := ReachesStar.trans_plus h1 h2
  have h3 := walk_A_03 b ((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5)))
    ((2 : Fin 5) >> default)
  have h123 := ReachesPlus.trans_star h12 h3
  have h4 :
      ((((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5))) <+
          ([3] : List (Fin 5)) ^ b) {{qA}}> ((0 : Fin 5) >> (2 : Fin 5) >> default)) [target]⊢⁺
        ((((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5))) <+
            ([3] : List (Fin 5)) ^ (b + 2)) {{qA}}>
          (([3] : List (Fin 5)) +> ((2 : Fin 5) >> default))) := by
    have h_lb :
        (((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5))) <+
            ([3] : List (Fin 5)) ^ (b + 2)) =
          ((((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5))) <+
              ([3] : List (Fin 5)) ^ b) <+ ([3, 3] : List (Fin 5))) := by
      rw [Nat.add_comm b 2, list_pow_add, ← ListBlank.append_append]; rfl
    rw [h_lb]
    bb_steps
  have h1234 := ReachesPlus.trans h123 h4
  have h5 := shift_A_3 (b + 2)
    ((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5)))
    ((2 : Fin 5) >> default)
  have h12345 := ReachesPlus.trans_star h1234 h5
  have h6 :
      (((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) <+ ([1] : List (Fin 5))) {{qA}}>
          (([3] : List (Fin 5)) +>
            (([3] : List (Fin 5)) ^ (b + 2) +> ((2 : Fin 5) >> default)))) [target]⊢⁺
        ((default <+ ([3] : List (Fin 5)) ^ (3 * k + 1)) {{qB}}>
          (([3] : List (Fin 5)) +> ((0 : Fin 5) >>
            (([3] : List (Fin 5)) ^ (b + 2) +> ((2 : Fin 5) >> default))))) := by
    bb_steps
  have h7 := finish_B_3 (3 * k) (([3] : List (Fin 5)) ^ (b + 2) +> ((2 : Fin 5) >> default))
  exact ReachesPlus.trans (ReachesPlus.trans h12345 h6) h7

/-! ## Level B Acceleration Verification -/

private theorem step_state_plus (s : State) :
    match next s with
    | some s' => (encode s) [target]⊢⁺ (encode s')
    | none => ∃ cfg', ((encode s) [target]⊢⁺ cfg') ∧ (step target cfg').isNone := by
  rcases s with ⟨a, b⟩
  dsimp only [next]
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    simp only [hm, ↓reduceIte, hd]
    cases b with
    | zero =>
      simp only [↓reduceIte]
      obtain ⟨cfg', hstar, hnone⟩ := step_C_even_zero k
      have hne : encode (.C (2 * k) 0) ≠ cfg' := by
        intro heq
        subst heq
        have hf : (step target (encode (.C (2 * k) 0))).isNone = false := by
          simp [encode, target, machine, step, Cfg.headRight, ListBlank.head_cons]; rfl
        rw [hf] at hnone
        cases hnone
      exact ⟨cfg', ReachesPlus.of_star_ne hstar hne, hnone⟩
    | succ b' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact step_C_even_succ k b'
  · have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    simp only [hm, ↓reduceIte, hd]
    exact step_C_odd k b

/-- `next` is a valid Collatz-like acceleration of `target`. -/
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by
  refine IsValidAcceleration.of_step init_to_C30.to_star (fun s => ?_)
  have hs := step_state_plus s
  rcases hnext : next s with _ | s'
  · rw [hnext] at hs
    obtain ⟨cfg', hplus, hnone⟩ := hs
    exact ⟨cfg', hplus.to_star, hnone⟩
  · rw [hnext] at hs
    exact hs

/-- `target` halts iff the accelerated transition function `next` halts from `start`. -/
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start :=
  is_valid_acceleration.isHalt_iff

/-! ## Level A: Closed `TapePatternSet` (`HasCollatzReduction`, `IsCryptid`) -/

/-- Tape pattern for $C(a, b) = 0^\infty\,\mathrm{A}{>}\,0\,2\,0^a\,3^b\,2\,0^\infty$. -/
def pat_C : TapePattern (Fin 5) (Fin 2) :=
  { left := .default
    head := some (0 : Fin 2)
    right := .sym 0 (.sym 2 (.rep [0] 0 (.rep [3] 1 (.sym 2 .default)))) }

/-- Full `TapePatternSet` for `1RB3RB---3LA1RA_2LA3RA4LB0LB0LA`. -/
def ps : TapePatternSet (Fin 5) (Fin 2) :=
  [(pat_C, .true)]

private theorem eval_pat_C (vars : ℕ → ℕ) :
    evalTapePattern pat_C vars = encode (.C (vars 0) (vars 1)) :=
  rfl

private theorem mem_encode (s : State) : IsInPatternSet ps (encode s) := by
  rcases s with ⟨a, b⟩
  let vars : ℕ → ℕ := fun i => match i with | 0 => a | 1 => b | _ => 0
  exact ⟨(pat_C, .true), List.Mem.head _, vars, (eval_pat_C vars).symm, trivial⟩

private theorem encode_of_mem (cfg : Cfg (Fin 5) (Fin 2))
    (h : IsInPatternSet ps cfg) : ∃ s : State, cfg = encode s := by
  rcases h with ⟨entry, hentry, vars, rfl, _⟩
  rcases List.mem_singleton.mp hentry with rfl
  exact ⟨.C (vars 0) (vars 1), eval_pat_C vars⟩

/-- `ps` is a closed pattern set for `target`. -/
theorem is_closed_pattern_set : IsClosedPatternSet target ps := by
  refine is_valid_acceleration.isClosedPatternSet mem_encode encode_of_mem (fun s hnext => ?_)
  have hs := step_state_plus s
  rw [hnext] at hs
  exact hs

/-- `target` has a Collatz-like reduction via `ps`. -/
theorem has_collatz_reduction : HasCollatzReduction target :=
  ⟨ps, is_closed_pattern_set⟩

/-- `target` admits a compact closed `TapePatternSet` cryptid certificate (`ps.length ≤ 16`). -/
theorem is_cryptid : IsCryptid target :=
  ⟨ps, by decide, is_closed_pattern_set⟩

end BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB0LA
