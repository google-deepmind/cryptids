/- 
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Calculi.ProofKit

/-!
# Busy Beaver Machine `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` — `has_odometer_reduction` (`HasOdometerReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open scoped BusyBeaver.ProofKit

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  match b with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

inductive OdomTok where
  | L0
  | L1
  | L2
deriving DecidableEq, Repr

@[simp]
def odomWord : OdomTok → List (Fin 2)
  | .L0 => [1, 0, 1, 1]
  | .L1 => [1, 0, 1, 0]
  | .L2 => [1, 1]

@[simp]
def encOdom : List OdomTok → zB
  | [] => [0] +> default
  | t :: l => odomWord t +> encOdom l

theorem encOdom_non_surjective :
    ∃ t : zB, ∀ stk : List OdomTok, encOdom stk ≠ t := by
  refine ⟨(0 : Fin 2) >> 1 >> default, fun stk h => ?_⟩
  cases stk with
  | nil =>
    have h1 : (encOdom []).tail.head = ((0 : Fin 2) >> 1 >> default).tail.head :=
      congrArg (fun x => x.tail.head) h
    simp only [encOdom, ListBlank.append, z00, zDt, zDh, ListBlank.tail_cons, ListBlank.head_cons] at h1
    revert h1; decide
  | cons t tl =>
    have h1 : (encOdom (t :: tl)).head = ((0 : Fin 2) >> 1 >> default).head :=
      congrArg ListBlank.head h
    cases t <;> {
      simp only [encOdom, odomWord, ListBlank.append, ListBlank.head_cons] at h1
      revert h1; decide
    }

@[simp] def state_R (_ : List OdomTok) : Fin 6 := 1

@[simp] def cfg_R (l : List OdomTok) (r : zB) : Cfg (Fin 2) (Fin 6) :=
  evalOdomR .leftOdom (state_R l) [1] (encOdom l) r

@[simp] def cfg_L (l : List OdomTok) (r : zB) : Cfg (Fin 2) (Fin 6) :=
  evalOdomL .leftOdom 2 [0] (encOdom l) r

def IsInOdomSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ stk w, cfg = evalOdomR .leftOdom (state_R stk) [1] (encOdom stk) w

theorem step_R_0 (l : List OdomTok) (r : zB) :
    (cfg_R l ((0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> r) := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, ListBlank.append, z00]; execute

theorem step_R_10 (l : List OdomTok) (r : zB) :
    (cfg_R l ((1 : Fin 2) >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r := by
  simp only [cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append, z00]; execute

theorem step_R_1100 (l : List OdomTok) (r : zB) :
    (cfg_R l ((1 : Fin 2) >> 1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r := by
  simp only [cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append, z00]; execute

theorem step_L_L0 (l : List OdomTok) (r : zB) :
    (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, encOdom, odomWord, ListBlank.append, z00]; execute

theorem step_L_L1 (l : List OdomTok) (r : zB) :
    (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> 1 >> 0 >> 0 >> r) := by
  simp only [cfg_L, evalOdomL, encOdom, odomWord, ListBlank.append, z00]; execute

theorem step_L_L2 (l : List OdomTok) (r : zB) :
    (cfg_L (.L2 :: l) r) [target_tm]⊢⁺ cfg_L l ((0 : Fin 2) >> 0 >> r) := by
  simp only [cfg_L, evalOdomL, encOdom, odomWord, ListBlank.append, z00]; execute

theorem step_L_nil (r : zB) :
    (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] ((1 : Fin 2) >> 1 >> 0 >> r) := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, encOdom, ListBlank.append, z00]; execute

@[simp]
def cap : List OdomTok → Nat
  | [] => 0
  | .L0 :: l => 2 * cap l + 1
  | .L1 :: l => 2 * cap l
  | .L2 :: l => cap l / 2

@[simp]
def dec_fuel : Nat → List OdomTok → List OdomTok
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, .L0 :: l => .L1 :: l
  | n + 1, .L1 :: l => .L0 :: dec_fuel n l
  | n + 1, .L2 :: l => .L2 :: dec_fuel n (dec_fuel n l)

def dec (l : List OdomTok) : List OdomTok := dec_fuel l.length l

@[simp]
theorem length_dec_fuel (n : Nat) (l : List OdomTok) : (dec_fuel n l).length = l.length := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons t tl => cases t <;> simp [dec_fuel, ih]

@[simp]
theorem length_dec (l : List OdomTok) : (dec l).length = l.length :=
  length_dec_fuel l.length l

@[simp] lemma dec_L0 (l : List OdomTok) : dec (.L0 :: l) = .L1 :: l := rfl
@[simp] lemma dec_L1 (l : List OdomTok) : dec (.L1 :: l) = .L0 :: dec l := rfl
@[simp] lemma dec_L2 (l : List OdomTok) : dec (.L2 :: l) = .L2 :: dec (dec l) := by
  simp only [dec, List.length_cons, dec_fuel, length_dec_fuel]

theorem cap_dec_aux (n : Nat) :
    ∀ l : List OdomTok, l.length ≤ n → cap l ≥ 1 → cap (dec l) = cap l - 1 := by
  induction n with
  | zero =>
    intro l hlen h
    cases l <;> simp at hlen h
  | succ n ih =>
    intro l hlen h
    cases l with
    | nil => simp at h
    | cons t l =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      cases t with
      | L0 => simp
      | L1 =>
        simp only [cap, dec_L1] at h ⊢
        have h1 : cap l ≥ 1 := by omega
        rw [ih l hlen h1]; omega
      | L2 =>
        simp only [cap, dec_L2] at h ⊢
        have h2 : cap l ≥ 1 := by omega
        have ih1 := ih l hlen h2
        have h3 : cap (dec l) ≥ 1 := by omega
        have ih2 := ih (dec l) (by rw [length_dec]; exact hlen) h3
        rw [ih2, ih1]; omega

theorem cap_dec (l : List OdomTok) (h : cap l ≥ 1) : cap (dec l) = cap l - 1 :=
  cap_dec_aux l.length l (Nat.le_refl _) h

theorem runHL_dec_aux (n : Nat) :
    ∀ (l : List OdomTok) (r : zB), l.length ≤ n → cap l ≥ 1 →
      (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r := by
  induction n with
  | zero =>
    intro l _ hlen h
    cases l <;> simp at hlen h
  | succ n ih =>
    intro l r hlen h
    cases l with
    | nil => simp at h
    | cons t l =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      cases t with
      | L0 =>
        simp only [dec_L0]
        exact step_L_L0 l r
      | L1 =>
        simp only [cap, dec_L1] at h ⊢
        have h1 : cap l ≥ 1 := by omega
        exact zPpp (step_L_L1 l r)
          (zPpp (ih l _ hlen h1) (step_R_1100 (dec l) r))
      | L2 =>
        simp only [cap, dec_L2] at h ⊢
        have h2 : cap l ≥ 1 := by omega
        have h3 : cap (dec l) ≥ 1 := by have := cap_dec l h2; omega
        have hlen2 : (dec l).length ≤ n := by rw [length_dec]; exact hlen
        exact zPpp (step_L_L2 l r)
          (zPpp (ih l _ hlen h2)
            (zPpp (step_R_0 (dec l) _)
              (zPpp (ih (dec l) _ hlen2 h3)
                (step_R_10 (dec (dec l)) r))))

theorem runHL_dec (l : List OdomTok) (r : zB) (h : cap l ≥ 1) :
    (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r :=
  runHL_dec_aux l.length l r (Nat.le_refl _) h

@[simp]
def drain : List OdomTok → List (Fin 2)
  | [] => [1, 1, 0]
  | .L0 :: tl => drain tl ++ [1, 1, 0, 0]
  | .L1 :: tl => drain tl ++ [1, 1, 0, 0]
  | .L2 :: tl => drain tl ++ (if cap tl % 2 = 0 then [0, 0] else [1, 0])

theorem drain_ne_nil : ∀ l : List OdomTok, drain l ≠ []
  | [] => by decide
  | .L0 :: tl => List.append_ne_nil_of_left_ne_nil (drain_ne_nil tl) _
  | .L1 :: tl => List.append_ne_nil_of_left_ne_nil (drain_ne_nil tl) _
  | .L2 :: tl => List.append_ne_nil_of_left_ne_nil (drain_ne_nil tl) _

theorem drain_dec_aux (n : Nat) :
    ∀ l : List OdomTok, l.length ≤ n → cap l ≥ 1 → drain (dec l) = drain l := by
  induction n with
  | zero =>
    intro l hlen hcap
    cases l <;> simp at hlen hcap
  | succ n ih =>
    intro l hlen hcap
    cases l with
    | nil => simp at hcap
    | cons t tl =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      cases t with
      | L0 => rfl
      | L1 =>
        simp only [cap, dec_L1, drain] at hcap ⊢
        rw [ih tl hlen (by omega)]
      | L2 =>
        simp only [cap, dec_L2, drain] at hcap ⊢
        have hc2 : cap tl ≥ 2 := by omega
        have hdec1_cap : cap (dec tl) = cap tl - 1 := cap_dec tl (by omega)
        have hdec2_cap : cap (dec (dec tl)) = cap tl - 2 := by
          rw [cap_dec (dec tl) (by omega), hdec1_cap]; omega
        have hpar : (cap (dec (dec tl)) % 2 = 0) ↔ (cap tl % 2 = 0) := by omega
        have ih1 := ih tl hlen (by omega)
        have ih2 := ih (dec tl) (by rw [length_dec]; exact hlen) (by omega)
        have hif : (if cap (dec (dec tl)) % 2 = 0 then ([0, 0] : List (Fin 2)) else [1, 0]) =
                   (if cap tl % 2 = 0 then ([0, 0] : List (Fin 2)) else [1, 0]) := by
          rcases (by omega : cap tl % 2 = 0 ∨ ¬(cap tl % 2 = 0)) with h1 | h1
          · rw [if_pos h1, if_pos (hpar.mpr h1)]
          · rw [if_neg h1, if_neg (mt hpar.mp h1)]
        rw [ih2, ih1, hif]

theorem drain_dec (l : List OdomTok) (hcap : cap l ≥ 1) : drain (dec l) = drain l :=
  drain_dec_aux l.length l (Nat.le_refl _) hcap

theorem append_list_assoc (xs ys : List (Fin 2)) (w : zB) :
    (xs ++ ys) +> w = xs +> (ys +> w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem run_drain_aux (n : Nat) :
    ∀ (l : List OdomTok) (w : zB), l.length ≤ n → cap l = 0 →
      (cfg_L l w) [target_tm]⊢⁺ cfg_R [] (drain l +> w) := by
  induction n with
  | zero =>
    intro l w hlen _
    cases l with
    | nil => exact step_L_nil w
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l w hlen hcap
    cases l with
    | nil => exact step_L_nil w
    | cons t tl =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      cases t with
      | L0 => simp only [cap] at hcap; omega
      | L1 =>
        simp only [cap] at hcap
        have htl : cap tl = 0 := by omega
        simp only [drain, append_list_assoc]
        exact zPpp (step_L_L1 tl w) (ih tl ([1, 1, 0, 0] +> w) hlen htl)
      | L2 =>
        simp only [cap] at hcap
        simp only [drain, append_list_assoc]
        rcases (by omega : cap tl = 0 ∨ cap tl = 1) with h0 | hc1
        · have hpar : cap tl % 2 = 0 := by omega
          rw [if_pos hpar]
          exact zPpp (step_L_L2 tl w) (ih tl ([0, 0] +> w) hlen h0)
        · have hpar : ¬(cap tl % 2 = 0) := by omega
          rw [if_neg hpar]
          have hdec_cap : cap (dec tl) = 0 := by have := cap_dec tl (by omega); omega
          have hdec_len : (dec tl).length ≤ n := by rw [length_dec]; exact hlen
          have h_ih := ih (dec tl) ([1, 0] +> w) hdec_len hdec_cap
          rw [drain_dec tl (by omega)] at h_ih
          exact zPpp (step_L_L2 tl w)
            (zPpp (runHL_dec tl ((0 : Fin 2) >> 0 >> w) (by omega))
              (zPpp (step_R_0 (dec tl) ((0 : Fin 2) >> w)) h_ih))

theorem run_drain (l : List OdomTok) (w : zB) (hcap : cap l = 0) :
    (cfg_L l w) [target_tm]⊢⁺ cfg_R [] (drain l +> w) :=
  run_drain_aux l.length l w (Nat.le_refl _) hcap

def stepL_state (l : List OdomTok) (w : zB) : List OdomTok × zB :=
  if cap l ≥ 1 then (dec l, w) else ([], drain l +> w)

theorem stepL_state_sound (l : List OdomTok) (w : zB) :
    (cfg_L l w) [target_tm]⊢⁺ cfg_R (stepL_state l w).1 (stepL_state l w).2 := by
  unfold stepL_state
  split_ifs with hcap
  · exact runHL_dec l w hcap
  · have hz : cap l = 0 := by omega
    exact run_drain l w hz

theorem step_R_partition (l : List OdomTok) (w : zB)
    (hguard : w.head = 0 ∨ (w.tail.head = 0 ∧ (w.tail.tail.head = 0 ∨ w.tail.tail.tail.head = 0))) :
    (∃ t w', (cfg_R l w) [target_tm]⊢⁺ cfg_R (t :: l) w') ∨
    (∃ w', (cfg_R l w) [target_tm]⊢⁺ cfg_L l w') ∨
    (∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) := by
  rcases fin2_cases w.head with h0 | h1
  · have hw0 : w = (0 : Fin 2) >> w.tail := by
      conv_lhs => rw [← ListBlank.cons_head_tail w, h0]
    rw [hw0]
    exact Or.inr (Or.inl ⟨(1 : Fin 2) >> w.tail, step_R_0 l w.tail⟩)
  · rcases fin2_cases w.tail.head with h10 | h11
    · have hw : w = (1 : Fin 2) >> 0 >> w.tail.tail := by
        conv_lhs =>
          rw [← ListBlank.cons_head_tail w, h1,
              ← ListBlank.cons_head_tail w.tail, h10]
      rw [hw]
      exact Or.inl ⟨.L2, w.tail.tail, step_R_10 l w.tail.tail⟩
    · rcases hguard with hg0 | ⟨hg1, _⟩
      · rw [h1] at hg0; nomatch hg0
      · rw [h11] at hg1; nomatch hg1

theorem step_R_closed (l : List OdomTok) (w : zB)
    (hguard : w.head = 0 ∨ (w.tail.head = 0 ∧ (w.tail.tail.head = 0 ∨ w.tail.tail.tail.head = 0))) :
    ∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧
      (IsInOdomSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases step_R_partition l w hguard with ⟨t, w', hpush⟩ | ⟨w', hrefl⟩ | ⟨cfg_halt, hhalt, hnone⟩
  · exact ⟨cfg_R (t :: l) w', hpush, Or.inl ⟨t :: l, w', rfl⟩⟩
  · exact ⟨cfg_R (stepL_state l w').1 (stepL_state l w').2,
      zPpp hrefl (stepL_state_sound l w'),
      Or.inl ⟨(stepL_state l w').1, (stepL_state l w').2, rfl⟩⟩
  · exact ⟨cfg_halt, hhalt, Or.inr hnone⟩

def ic0 : Cfg (Fin 2) (Fin 6) := ((default : zB) {{(0 : Fin 6)}}> (default : zB))
def ic1 : Cfg (Fin 2) (Fin 6) := ((([1, 0, 1, 1] : List (Fin 2)) +> (default : zB)) {{(2 : Fin 6)}}> (([0, 0, 0, 1] : List (Fin 2)) +> (default : zB)))
def ic2 : Cfg (Fin 2) (Fin 6) := ((([1, 0, 1, 1] : List (Fin 2)) +> (default : zB)) {{(2 : Fin 6)}}> (([1, 1, 1, 1, 0, 0, 1] : List (Fin 2)) +> (default : zB)))
def ic3 : Cfg (Fin 2) (Fin 6) := ((([1, 1, 0, 0, 0, 1, 1, 1, 0, 1] : List (Fin 2)) +> (default : zB)) {{(0 : Fin 6)}}> (default : zB))
def ic4 : Cfg (Fin 2) (Fin 6) := ((([1, 1, 1, 1, 1, 0, 1] : List (Fin 2)) +> (default : zB)) {{(2 : Fin 6)}}> (([0, 0, 0, 1, 1] : List (Fin 2)) +> (default : zB)))
def ic5 : Cfg (Fin 2) (Fin 6) := ((([1, 1, 0, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) +> (default : zB)) {{(3 : Fin 6)}}> (([1, 1, 0, 0, 1] : List (Fin 2)) +> (default : zB)))
def ic6 : Cfg (Fin 2) (Fin 6) := ((([1, 0, 1, 0, 1, 1, 1, 0, 1] : List (Fin 2)) +> (default : zB)) {{(0 : Fin 6)}}> (([0, 0, 1, 0, 0, 0, 0, 1] : List (Fin 2)) +> (default : zB)))
def ic7 : Cfg (Fin 2) (Fin 6) := ((([1] : List (Fin 2)) +> (default : zB)) {{(1 : Fin 6)}}> (([0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] : List (Fin 2)) +> (default : zB)))
def ic8 : Cfg (Fin 2) (Fin 6) := ((([0, 1, 0, 1, 1] : List (Fin 2)) +> (default : zB)) {{(3 : Fin 6)}}> (([0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1] : List (Fin 2)) +> (default : zB)))
def ic9 : Cfg (Fin 2) (Fin 6) := ((([1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] : List (Fin 2)) +> (default : zB)) {{(1 : Fin 6)}}> (([0, 0, 1] : List (Fin 2)) +> (default : zB)))
def ic10 : Cfg (Fin 2) (Fin 6) := ((([1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] : List (Fin 2)) +> (default : zB)) {{(2 : Fin 6)}}> (([1, 1] : List (Fin 2)) +> (default : zB)))
def ic11 : Cfg (Fin 2) (Fin 6) := ((([1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] : List (Fin 2)) +> (default : zB)) {{(0 : Fin 6)}}> (([1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1] : List (Fin 2)) +> (default : zB)))

theorem step_init_nontrivial :
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L1, .L2, .L0] (([1, 1, 0, 1, 0, 0, 0, 1] : List (Fin 2)) +> default) := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ic0 := rfl
  rw [h_init]
  have h1 : ic0 [target_tm]⊢⁺ ic1 := by
    simp only [ic0, ic1, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h2 : ic1 [target_tm]⊢⁺ ic2 := by
    simp only [ic1, ic2, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h3 : ic2 [target_tm]⊢⁺ ic3 := by
    simp only [ic2, ic3, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h4 : ic3 [target_tm]⊢⁺ ic4 := by
    simp only [ic3, ic4, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h5 : ic4 [target_tm]⊢⁺ ic5 := by
    simp only [ic4, ic5, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h6 : ic5 [target_tm]⊢⁺ ic6 := by
    simp only [ic5, ic6, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h7 : ic6 [target_tm]⊢⁺ ic7 := by
    simp only [ic6, ic7, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h8 : ic7 [target_tm]⊢⁺ ic8 := by
    simp only [ic7, ic8, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h9 : ic8 [target_tm]⊢⁺ ic9 := by
    simp only [ic8, ic9, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h10 : ic9 [target_tm]⊢⁺ ic10 := by
    simp only [ic9, ic10, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h11 : ic10 [target_tm]⊢⁺ ic11 := by
    simp only [ic10, ic11, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  have h12 : ic11 [target_tm]⊢⁺ cfg_R [.L0, .L1, .L2, .L0] (([1, 1, 0, 1, 0, 0, 0, 1] : List (Fin 2)) +> default) := by
    simp only [ic11, cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, z00, zDh, zDt]; execute
  exact zPpp h1 (zPpp h2 (zPpp h3 (zPpp h4 (zPpp h5 (zPpp h6 (zPpp h7 (zPpp h8 (zPpp h9 (zPpp h10 (zPpp h11 h12))))))))))

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_odometer_reduction_tm : HasOdometerReduction target_tm := by
  refine ⟨OdomTok, .leftOdom, state_R, 2, [1], [0], [0], odomWord, encOdom, cap, dec,
    (fun _ => []), drain, IsInOdomSystem, ?_, ?_, ?_, rfl, ?_, encOdom_non_surjective, rfl, ?_,
    length_dec, cap_dec, runHL_dec, (fun stk _ => drain_ne_nil stk), run_drain,
    step_R_0, step_R_partition, (fun _ => Iff.rfl),
    ⟨[.L0, .L1, .L2, .L0], (([1, 1, 0, 1, 0, 0, 0, 1] : List (Fin 2)) +> default), step_init_nontrivial, by decide, by decide⟩, step_R_closed⟩
  · refine ⟨[.L0, .L1, .L2], by decide, by decide, ?_⟩
    intro t; cases t <;> decide
  · decide
  · intro t; cases t <;> decide
  · intro t stk; rfl
  · refine ⟨.L0, .L1, .L2, 2, [1, 1, 0, 0], [1, 0],
      by decide, by decide, by decide, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
      step_R_1100, step_R_10⟩

end BusyBeaver.M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RAHHH
