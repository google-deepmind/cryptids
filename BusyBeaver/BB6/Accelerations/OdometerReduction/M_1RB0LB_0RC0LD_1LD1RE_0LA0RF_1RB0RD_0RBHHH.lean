/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`

Formal `HasOdometerReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`.
-/

@[expose] public section

namespace BusyBeaver.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH

open Mathlib Relation Nat Turing BusyBeaver

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

section Exploratory

private theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  match b with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private inductive OdomTok where
  | L0
  | L1
  | L2
deriving DecidableEq, Repr

@[simp]
private def odomWord : OdomTok → List (Fin 2)
  | .L0 => [0, 0, 1, 0]
  | .L1 => [1, 0, 1, 0]
  | .L2 => [1, 1, 0]

@[simp]
private def encOdom : List OdomTok → ListBlank (Fin 2)
  | [] => [1] +> default
  | t :: l => odomWord t +> encOdom l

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

@[simp] private def state_R (_ : List OdomTok) : Fin 6 := 2

@[simp] private def cfg_R (l : List OdomTok) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  evalOdomR .leftOdom (state_R l) [0] (encOdom l) r

@[simp] private def cfg_L (l : List OdomTok) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  evalOdomL .leftOdom 0 [0] (encOdom l) r

private def IsInOdomSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ stk w, cfg = evalOdomR .leftOdom (state_R stk) [0] (encOdom stk) w

private def init_w0 : ListBlank (Fin 2) := default

private theorem step_init : (init []) [target_tm]⊢⁺ cfg_R [] init_w0 := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
    ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [h_init]; simp only [cfg_R, state_R, init_w0, evalOdomR, encOdom, ListBlank.append]; bb_steps

private theorem step_R_0 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> r) := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, ListBlank.append]; bb_steps

private theorem step_R_100 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r := by
  simp only [cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_R_1010 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r := by
  simp only [cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_R_1011 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 0 >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) ((0 : Fin 2) >> r)
      := by
  simp only [cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_R_110 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r := by
  simp only [cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_R_11101_to_L (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 1 >> 1 >> 0 >> 1 >> r)) [target_tm]⊢⁺
      cfg_L (.L0 :: l) ((0 : Fin 2) >> r) := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, encOdom, odomWord, ListBlank.append]
  bb_steps

private theorem step_L_L0 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, encOdom, odomWord, ListBlank.append];
    bb_steps

private theorem step_R_11101 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 1 >> 1 >> 0 >> 1 >> r)) [target_tm]⊢⁺
      cfg_R (.L1 :: l) ((0 : Fin 2) >> r) :=
  ReachesPlus.trans (step_R_11101_to_L l r) (step_L_L0 l ((0 : Fin 2) >> r))

private theorem step_R_1111_halt (l : List OdomTok) (r : ListBlank (Fin 2)) :
    ∃ cfg_halt,
      ((cfg_R l ((1 : Fin 2) >> 1 >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  refine ⟨⟨some 5, ⟨1, (0 : Fin 2) >> 0 >> 1 >> 0 >> encOdom l, r⟩⟩, ?_, rfl⟩
  simp only [cfg_R, state_R, evalOdomR, ListBlank.append]; bb_steps

private theorem step_L_L1 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r) := by
  simp only [cfg_L, evalOdomL, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_L_L2 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L2 :: l) r) [target_tm]⊢⁺ cfg_L l ((0 : Fin 2) >> 0 >> 0 >> r) := by
  simp only [cfg_L, evalOdomL, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_L_nil (r : ListBlank (Fin 2)) :
    (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] ((1 : Fin 2) >> 0 >> r) := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, encOdom, ListBlank.append]; bb_steps

@[simp]
private def cap : List OdomTok → Nat
  | [] => 0
  | .L0 :: l => 2 * cap l + 1
  | .L1 :: l => 2 * cap l
  | .L2 :: l => cap l / 2

@[simp]
private def dec_fuel : Nat → List OdomTok → List OdomTok
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, .L0 :: l => .L1 :: l
  | n + 1, .L1 :: l => .L0 :: dec_fuel n l
  | n + 1, .L2 :: l => .L2 :: dec_fuel n (dec_fuel n l)

private def dec (l : List OdomTok) : List OdomTok := dec_fuel l.length l

@[simp]
private theorem length_dec_fuel (n : Nat) (l : List OdomTok) : (dec_fuel n l).length =
  l.length := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons t tl => cases t <;> simp [dec_fuel, ih]

@[simp]
private theorem length_dec (l : List OdomTok) : (dec l).length = l.length :=
  length_dec_fuel l.length l

@[simp] private theorem dec_L0 (l : List OdomTok) : dec (.L0 :: l) = .L1 :: l := rfl
@[simp] private theorem dec_L1 (l : List OdomTok) : dec (.L1 :: l) = .L0 :: dec l := rfl
@[simp] private theorem dec_L2 (l : List OdomTok) : dec (.L2 :: l) = .L2 :: dec (dec l) := by
  simp only [dec, List.length_cons, dec_fuel, length_dec_fuel]

private theorem cap_dec_aux (n : Nat) :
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

private theorem cap_dec (l : List OdomTok) (h : cap l ≥ 1) : cap (dec l) = cap l - 1 :=
  cap_dec_aux l.length l (Nat.le_refl _) h

private theorem runHL_dec_aux (n : Nat) :
    ∀ (l : List OdomTok) (r : ListBlank (Fin 2)), l.length ≤ n → cap l ≥ 1 →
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
        exact ReachesPlus.trans (step_L_L1 l r)
          (ReachesPlus.trans (ih l _ hlen h1) (step_R_1010 (dec l) r))
      | L2 =>
        simp only [cap, dec_L2] at h ⊢
        have h2 : cap l ≥ 1 := by omega
        have h3 : cap (dec l) ≥ 1 := by have := cap_dec l h2; omega
        have hlen2 : (dec l).length ≤ n := by rw [length_dec]; exact hlen
        exact ReachesPlus.trans (step_L_L2 l r)
          (ReachesPlus.trans (ih l _ hlen h2)
            (ReachesPlus.trans (step_R_0 (dec l) _)
              (ReachesPlus.trans (ih (dec l) _ hlen2 h3)
                (step_R_100 (dec (dec l)) r))))

private theorem runHL_dec (l : List OdomTok) (r : ListBlank (Fin 2)) (h : cap l ≥ 1) :
    (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r :=
  runHL_dec_aux l.length l r (Nat.le_refl _) h

@[simp]
private def drain : List OdomTok → List (Fin 2)
  | [] => [1, 0]
  | .L0 :: tl => drain tl ++ [1, 0, 1, 0]
  | .L1 :: tl => drain tl ++ [1, 0, 1, 0]
  | .L2 :: tl => drain tl ++ (if cap tl % 2 = 0 then [0, 0, 0] else [1, 0, 0])

private theorem drain_ne_nil : ∀ l : List OdomTok, drain l ≠ []
  | [] => by decide
  | .L0 :: tl => List.append_ne_nil_of_left_ne_nil (drain_ne_nil tl) _
  | .L1 :: tl => List.append_ne_nil_of_left_ne_nil (drain_ne_nil tl) _
  | .L2 :: tl => List.append_ne_nil_of_left_ne_nil (drain_ne_nil tl) _

private theorem drain_dec_aux (n : Nat) :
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
        have hif : (if cap (dec (dec tl)) % 2 = 0 then ([0, 0, 0] : List (Fin 2)) else [1, 0, 0]) =
                   (if cap tl % 2 = 0 then ([0, 0, 0] : List (Fin 2)) else [1, 0, 0]) := by
          rcases (by omega : cap tl % 2 = 0 ∨ ¬(cap tl % 2 = 0)) with h1 | h1
          · rw [ite_eq_left h1, ite_eq_left (hpar.mpr h1)]
          · rw [ite_eq_right h1, ite_eq_right (mt hpar.mp h1)]
        rw [ih2, ih1, hif]

private theorem drain_dec (l : List OdomTok) (hcap : cap l ≥ 1) : drain (dec l) = drain l :=
  drain_dec_aux l.length l (Nat.le_refl _) hcap

private theorem append_list_assoc (xs ys : List (Fin 2)) (w : ListBlank (Fin 2)) :
    (xs ++ ys) +> w = xs +> (ys +> w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem run_drain_aux (n : Nat) :
    ∀ (l : List OdomTok) (w : ListBlank (Fin 2)), l.length ≤ n → cap l = 0 →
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
        exact ReachesPlus.trans (step_L_L1 tl w) (ih tl ([1, 0, 1, 0] +> w) hlen htl)
      | L2 =>
        simp only [cap] at hcap
        simp only [drain, append_list_assoc]
        rcases (by omega : cap tl = 0 ∨ cap tl = 1) with h0 | hc1
        · have hpar : cap tl % 2 = 0 := by omega
          rw [ite_eq_left hpar]
          exact ReachesPlus.trans (step_L_L2 tl w) (ih tl ([0, 0, 0] +> w) hlen h0)
        · have hpar : ¬(cap tl % 2 = 0) := by omega
          rw [ite_eq_right hpar]
          have hdec_cap : cap (dec tl) = 0 := by have := cap_dec tl (by omega); omega
          have hdec_len : (dec tl).length ≤ n := by rw [length_dec]; exact hlen
          have h_ih := ih (dec tl) ([1, 0, 0] +> w) hdec_len hdec_cap
          rw [drain_dec tl (by omega)] at h_ih
          exact ReachesPlus.trans (step_L_L2 tl w)
            (ReachesPlus.trans (runHL_dec tl ((0 : Fin 2) >> 0 >> 0 >> w) (by omega))
              (ReachesPlus.trans (step_R_0 (dec tl) ((0 : Fin 2) >> 0 >> w)) h_ih))

private theorem run_drain (l : List OdomTok) (w : ListBlank (Fin 2)) (hcap : cap l = 0) :
    (cfg_L l w) [target_tm]⊢⁺ cfg_R [] (drain l +> w) :=
  run_drain_aux l.length l w (Nat.le_refl _) hcap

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

/-! ### Shield Resolution (`11100` Excursion) -/

private inductive ShieldTok where
  | T0
  | T1
  | T2
  | T3
  | T4
deriving DecidableEq, Repr

@[simp]
private def shieldWord : ShieldTok → List (Fin 2)
  | .T0 => [0, 0, 1, 0]
  | .T1 => [1, 0, 1, 0]
  | .T2 => [1, 1, 0]
  | .T3 => [0, 0, 0, 1, 0]
  | .T4 => [1, 0, 0, 1, 0]

@[simp]
private def encShield : List ShieldTok → List OdomTok → ListBlank (Fin 2)
  | [], stk => encOdom stk
  | t :: u, stk => shieldWord t +> encShield u stk

private inductive ShieldMode where
  | L
  | R
  | A
deriving DecidableEq, Repr

@[simp]
private def evalShield (stk : List OdomTok) : ShieldMode → List ShieldTok → ListBlank (Fin 2) →
  Cfg (Fin 2) (Fin 6)
  | .L, u, w => (encShield u stk) <{{0}} ([0] +> w)
  | .R, u, w => ([0] +> encShield u stk) {{2}}> w
  | .A, u, w => ([1, 1, 0] +> encShield u stk) {{1}}> w

private def ShieldDone (stk : List OdomTok) (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ w', c = cfg_L stk w' ∨ (c [target_tm]⊢⁺ cfg_L stk w')) ∨
  (∃ cfg', (c [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone)

private theorem ShieldDone.step_plus {stk : List OdomTok} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : (c₁ [target_tm]⊢⁺ c₂)) (h₂ : ShieldDone stk c₂) : ShieldDone stk c₁ := by
  rcases h₂ with ⟨w', rfl | hp⟩ | ⟨cfg', hp, hnone⟩
  · exact Or.inl ⟨w', Or.inr h₁⟩
  · exact Or.inl ⟨w', Or.inr (ReachesPlus.trans h₁ hp)⟩
  · exact Or.inr ⟨cfg', ReachesPlus.trans h₁ hp, hnone⟩

private theorem ShieldDone.step_eq_or_plus {stk : List OdomTok} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ = c₂ ∨ (c₁ [target_tm]⊢⁺ c₂)) (h₂ : ShieldDone stk c₂) : ShieldDone stk c₁ := by
  rcases h₁ with rfl | hp
  · exact h₂
  · exact h₂.step_plus hp

private theorem eq_or_plus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ = c₂ ∨ (c₁ [target_tm]⊢⁺ c₂))
    (h₂ : c₂ = c₃ ∨ (c₂ [target_tm]⊢⁺ c₃)) :
    c₁ = c₃ ∨ (c₁ [target_tm]⊢⁺ c₃) := by
  rcases h₁ with rfl | p₁
  · exact h₂
  · rcases h₂ with rfl | p₂
    · exact Or.inr p₁
    · exact Or.inr (ReachesPlus.trans p₁ p₂)

private theorem isNone_state5_one (L w : ListBlank (Fin 2)) :
    (step target_tm (L {{5}}> ((1 : Fin 2) >> w))).isNone = true := by
  simp [step, target_tm, ListBlank.head_cons]

private theorem step_R_11100_enter (stk : List OdomTok) (w : ListBlank (Fin 2)) :
    (cfg_R stk ((1 : Fin 2) >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R [.T3] w := by
  simp only [cfg_R, state_R, evalOdomR, evalShield, encShield, shieldWord, ListBlank.append]
  bb_steps

private theorem step_LS_nil (stk : List OdomTok) (w : ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk .L [] w) :=
  Or.inl ⟨w, Or.inl rfl⟩

private theorem step_RS_1111 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk .R u ((1 : Fin 2) >> 1 >> 1 >> 1 >> w)) := by
  refine Or.inr ⟨([0, 0, 1, 0] +> encShield u stk) {{5}}> ((1 : Fin 2) >> w), ?_,
    isNone_state5_one _ _⟩
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_LS_T0 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T0 :: u) w) [target_tm]⊢⁺ evalShield stk .R (.T1 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_LS_T1 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T1 :: u) w) [target_tm]⊢⁺
      evalShield stk .L u ([1, 0, 1, 0] +> w) := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_LS_T2 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T2 :: u) w) [target_tm]⊢⁺
      evalShield stk .L u ([0, 0, 0] +> w) := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_LS_T3 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T3 :: u) w) [target_tm]⊢⁺ evalShield stk .R (.T4 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_LS_T4 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T4 :: u) w) [target_tm]⊢⁺ evalShield stk .A (.T2 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_RS_0 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((0 : Fin 2) >> w)) [target_tm]⊢⁺
      evalShield stk .L u ((1 : Fin 2) >> w) := by
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_RS_10 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .A u w := by
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_RS_110 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T2 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_RS_11100 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T3 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_RS_11101 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 1 >> 1 >> 0 >> 1 >> w)) [target_tm]⊢⁺
      evalShield stk .L (.T0 :: u) ((0 : Fin 2) >> w) := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_0 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((0 : Fin 2) >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T2 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_10 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((1 : Fin 2) >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T0 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_11 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((1 : Fin 2) >> 1 >> w)) [target_tm]⊢⁺
      evalShield stk .L (.T2 :: u) ((1 : Fin 2) >> w) := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

/-! ### Finite-Buffer Scanner & Base-1/2 Lyapunov Termination -/

private inductive S7 where
  | R_nil | R_1 | R_11 | R_111 | R_1110
  | A_nil | A_1
deriving DecidableEq, Repr

@[simp]
private def S7.isA : S7 → Bool
  | .A_nil | .A_1 => true
  | _ => false

@[simp]
private def S7.mode (s : S7) : ShieldMode := if s.isA then .A else .R

@[simp]
private def S7.buf : S7 → List (Fin 2)
  | .R_nil => []
  | .R_1 => [1]
  | .R_11 => [1, 1]
  | .R_111 => [1, 1, 1]
  | .R_1110 => [1, 1, 1, 0]
  | .A_nil => []
  | .A_1 => [1]

private def cred2 : S7 → Nat
  | .R_nil => 0
  | .R_1 => 1
  | .R_11 => 2
  | .R_111 => 2
  | .R_1110 => 2
  | .A_nil => 1
  | .A_1 => 1

@[simp] private theorem cred2_R_nil : cred2 .R_nil = 0 := rfl
@[simp] private theorem cred2_A_nil : cred2 .A_nil = 1 := rfl

private inductive StepBufOut where
  | exit (rem : List (Fin 2))
  | halt
  | need (s : S7) (u : List ShieldTok)
  | step (m : ShieldMode) (u : List ShieldTok) (buf : List (Fin 2))
deriving DecidableEq, Repr

private def stepBuf : ShieldMode → List ShieldTok → List (Fin 2) → StepBufOut
  | .L, [], buf => .exit buf
  | .L, .T0 :: tl, buf => .step .R (.T1 :: tl) buf
  | .L, .T1 :: tl, buf => .step .L tl ([1, 0, 1, 0] ++ buf)
  | .L, .T2 :: tl, buf => .step .L tl ([0, 0, 0] ++ buf)
  | .L, .T3 :: tl, buf => .step .R (.T4 :: tl) buf
  | .L, .T4 :: tl, buf => .step .A (.T2 :: tl) buf
  | .R, u, [] => .need .R_nil u
  | .R, u, b0 :: r0 =>
    if b0 = 0 then .step .L u (1 :: r0)
    else match r0 with
      | [] => .need .R_1 u
      | b1 :: r1 =>
        if b1 = 0 then .step .A u r1
        else match r1 with
          | [] => .need .R_11 u
          | b2 :: r2 =>
            if b2 = 0 then .step .R (.T2 :: u) r2
            else match r2 with
              | [] => .need .R_111 u
              | b3 :: r3 =>
                if b3 = 1 then .halt
                else match r3 with
                  | [] => .need .R_1110 u
                  | b4 :: r4 =>
                    if b4 = 0 then .step .R (.T3 :: u) r4
                    else .step .L (.T0 :: u) (0 :: r4)
  | .A, u, [] => .need .A_nil u
  | .A, u, b0 :: r0 =>
    if b0 = 0 then .step .R (.T2 :: u) r0
    else match r0 with
      | [] => .need .A_1 u
      | b1 :: r1 =>
        if b1 = 0 then .step .R (.T0 :: u) r1
        else .step .L (.T2 :: u) (1 :: r1)

private inductive BufDone where
  | exit (rem : List (Fin 2))
  | halt
  | need (s : S7) (u : List ShieldTok)
deriving DecidableEq, Repr

private def runSteps : Nat → ShieldMode → List ShieldTok → List (Fin 2) → Option BufDone
  | 0, m, u, buf =>
    match stepBuf m u buf with
    | .need s' u' => some (.need s' u')
    | _ => none
  | n + 1, m, u, buf =>
    match stepBuf m u buf with
    | .exit rem => if n = 0 then some (.exit rem) else none
    | .halt => if n = 0 then some .halt else none
    | .need _ _ => none
    | .step m' u' buf' => runSteps n m' u' buf'

private theorem fin2_eq_one_of_ne_zero {b : Fin 2} (h : b ≠ 0) : b = 1 := by
  rcases fin2_cases b with rfl | rfl
  · exact absurd rfl h
  · rfl

private theorem fin2_eq_zero_of_ne_one {b : Fin 2} (h : b ≠ 1) : b = 0 := by
  rcases fin2_cases b with rfl | rfl
  · rfl
  · exact absurd rfl h

private theorem stepBuf_need_inv {m : ShieldMode} {u : List ShieldTok} {buf : List (Fin 2)}
    {s' : S7} {u' : List ShieldTok} (h : stepBuf m u buf = .need s' u') :
    m = s'.mode ∧ u = u' ∧ buf = s'.buf := by
  cases m with
  | L =>
    cases u with
    | nil => simp [stepBuf] at h
    | cons t tl => cases t <;> simp [stepBuf] at h
  | R =>
    rcases buf with _ | ⟨b0, r0⟩
    · simp only [stepBuf] at h; rcases h with ⟨rfl, rfl⟩; simp
    · dsimp [stepBuf] at h
      split_ifs at h with hb0
      have hb0' := fin2_eq_one_of_ne_zero hb0; subst hb0'
      rcases r0 with _ | ⟨b1, r1⟩
      · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
      · dsimp at h
        split_ifs at h with hb1
        have hb1' := fin2_eq_one_of_ne_zero hb1; subst hb1'
        rcases r1 with _ | ⟨b2, r2⟩
        · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
        · dsimp at h
          split_ifs at h with hb2
          have hb2' := fin2_eq_one_of_ne_zero hb2; subst hb2'
          rcases r2 with _ | ⟨b3, r3⟩
          · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
          · dsimp at h
            split_ifs at h with hb3
            have hb3' := fin2_eq_zero_of_ne_one hb3; subst hb3'
            rcases r3 with _ | ⟨b4, r4⟩
            · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
            · dsimp at h; split_ifs at h
  | A =>
    rcases buf with _ | ⟨b0, r0⟩
    · simp only [stepBuf] at h; rcases h with ⟨rfl, rfl⟩; simp
    · dsimp [stepBuf] at h
      split_ifs at h with hb0
      have hb0' := fin2_eq_one_of_ne_zero hb0; subst hb0'
      rcases r0 with _ | ⟨b1, r1⟩
      · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
      · dsimp at h; split_ifs at h

private theorem stepBuf_sound (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok)
    (buf : List (Fin 2)) (w : ListBlank (Fin 2)) :
    match stepBuf m u buf with
    | .exit _ => ShieldDone stk (evalShield stk m u (buf +> w))
    | .halt => ShieldDone stk (evalShield stk m u (buf +> w))
    | .need s' u' => evalShield stk m u (buf +> w) = evalShield stk s'.mode u' (s'.buf +> w)
    | .step m' u' buf' =>
        (evalShield stk m u (buf +> w)) [target_tm]⊢⁺ evalShield stk m' u' (buf' +> w) := by
  cases h : stepBuf m u buf with
  | need s' u' =>
    obtain ⟨hm, hu, hb⟩ := stepBuf_need_inv h
    subst hm; subst hu; subst hb; rfl
  | exit rem =>
    cases m with
    | L =>
      cases u with
      | nil => exact step_LS_nil stk (buf +> w)
      | cons t tl => cases t <;> simp [stepBuf] at h
    | R =>
      rcases buf with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, r4⟩⟩⟩⟩⟩ <;>
        simp [stepBuf] at h <;> split_ifs at h
    | A =>
      rcases buf with _ | ⟨b0, _ | ⟨b1, r1⟩⟩ <;>
        simp [stepBuf] at h <;> split_ifs at h
  | halt =>
    cases m with
    | L =>
      cases u with
      | nil => simp [stepBuf] at h
      | cons t tl => cases t <;> simp [stepBuf] at h
    | R =>
      rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at h
      dsimp [stepBuf] at h; split_ifs at h with hb0
      have := fin2_eq_one_of_ne_zero hb0; subst this
      rcases r0 with _ | ⟨b1, r1⟩; · simp at h
      dsimp at h; split_ifs at h with hb1
      have := fin2_eq_one_of_ne_zero hb1; subst this
      rcases r1 with _ | ⟨b2, r2⟩; · simp at h
      dsimp at h; split_ifs at h with hb2
      have := fin2_eq_one_of_ne_zero hb2; subst this
      rcases r2 with _ | ⟨b3, r3⟩; · simp at h
      dsimp at h; split_ifs at h with hb3
      · subst hb3
        exact step_RS_1111 stk u (r3 +> w)
      · rcases r3 with _ | ⟨b4, r4⟩
        · simp at h
        · simp at h; split_ifs at h
    | A =>
      rcases buf with _ | ⟨b0, _ | ⟨b1, r1⟩⟩ <;>
        simp [stepBuf] at h <;> split_ifs at h
  | step m' u' buf' =>
    dsimp only
    cases m with
    | L =>
      cases u with
      | nil => simp [stepBuf] at h
      | cons t tl =>
        cases t <;> simp only [stepBuf, StepBufOut.step.injEq, List.cons_append,
          List.nil_append] at h <;> rcases h with ⟨rfl, rfl, rfl⟩
        · exact step_LS_T0 stk tl (buf +> w)
        · simpa only [ListBlank.append] using step_LS_T1 stk tl (buf +> w)
        · simpa only [ListBlank.append] using step_LS_T2 stk tl (buf +> w)
        · exact step_LS_T3 stk tl (buf +> w)
        · exact step_LS_T4 stk tl (buf +> w)
    | R =>
      rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at h
      dsimp [stepBuf] at h; split_ifs at h with hb0
      · subst hb0; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_RS_0 stk u (r0 +> w)
      · have := fin2_eq_one_of_ne_zero hb0; subst this
        rcases r0 with _ | ⟨b1, r1⟩; · simp at h
        dsimp at h; split_ifs at h with hb1
        · subst hb1; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_RS_10 stk u (r1 +> w)
        · have := fin2_eq_one_of_ne_zero hb1; subst this
          rcases r1 with _ | ⟨b2, r2⟩; · simp at h
          dsimp at h; split_ifs at h with hb2
          · subst hb2; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
            exact step_RS_110 stk u (r2 +> w)
          · have := fin2_eq_one_of_ne_zero hb2; subst this
            rcases r2 with _ | ⟨b3, r3⟩; · simp at h
            dsimp at h; split_ifs at h with hb3
            have := fin2_eq_zero_of_ne_one hb3; subst this
            rcases r3 with _ | ⟨b4, r4⟩; · simp at h
            dsimp at h; split_ifs at h with hb4
            · subst hb4; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              exact step_RS_11100 stk u (r4 +> w)
            · have := fin2_eq_one_of_ne_zero hb4; subst this
              simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              exact step_RS_11101 stk u (r4 +> w)
    | A =>
      rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at h
      dsimp [stepBuf] at h; split_ifs at h with hb0
      · subst hb0; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_AS_0 stk u (r0 +> w)
      · have := fin2_eq_one_of_ne_zero hb0; subst this
        rcases r0 with _ | ⟨b1, r1⟩; · simp at h
        dsimp at h; split_ifs at h with hb1
        · subst hb1; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_AS_10 stk u (r1 +> w)
        · have := fin2_eq_one_of_ne_zero hb1; subst this
          simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_AS_11 stk u (r1 +> w)

private def BufDoneSpec (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok)
    (buf : List (Fin 2)) (w : ListBlank (Fin 2)) : BufDone → Prop
  | .exit _ => ShieldDone stk (evalShield stk m u (buf +> w))
  | .halt => ShieldDone stk (evalShield stk m u (buf +> w))
  | .need s' u' =>
      evalShield stk m u (buf +> w) = evalShield stk s'.mode u' (s'.buf +> w) ∨
        (evalShield stk m u (buf +> w)) [target_tm]⊢⁺ evalShield stk s'.mode u' (s'.buf +> w)

private theorem runSteps_sound (stk : List OdomTok) (n : Nat) (m : ShieldMode) (u : List ShieldTok)
    (buf : List (Fin 2)) (out : BufDone) (h : runSteps n m u buf =
      some out) (w : ListBlank (Fin 2)) :
    BufDoneSpec stk m u buf w out := by
  induction n generalizing m u buf with
  | zero =>
    dsimp [runSteps] at h
    have hs := stepBuf_sound stk m u buf w
    cases hsb : stepBuf m u buf <;> rw [hsb] at h hs <;> simp only [Option.some.injEq,
      reduceCtorEq] at h
    subst h; exact Or.inl hs
  | succ n ih =>
    dsimp [runSteps] at h
    have hs := stepBuf_sound stk m u buf w
    cases hsb : stepBuf m u buf <;> rw [hsb] at h hs <;> dsimp only at hs
    · split_ifs at h with hn; simp only [Option.some.injEq] at h; subst h; exact hs
    · split_ifs at h with hn; simp only [Option.some.injEq] at h; subst h; exact hs
    · simp at h
    · rename_i m' u' buf'
      have hrec := ih m' u' buf' h
      cases out with
      | exit _ => exact hrec.step_plus hs
      | halt => exact hrec.step_plus hs
      | need s' u'' =>
        dsimp only [BufDoneSpec] at hrec ⊢
        rcases hrec with heq | hp
        · rw [← heq]; exact Or.inr hs
        · exact Or.inr (ReachesPlus.trans hs hp)

private theorem stepBuf_append (m : ShieldMode) (u : List ShieldTok) (b1 b2 : List (Fin 2)) :
    match stepBuf m u b1 with
    | .exit r => stepBuf m u (b1 ++ b2) = .exit (r ++ b2)
    | .halt => stepBuf m u (b1 ++ b2) = .halt
    | .need _ _ => True
    | .step m' u' b1' => stepBuf m u (b1 ++ b2) = .step m' u' (b1' ++ b2) := by
  cases m with
  | L =>
    cases u with
    | nil => rfl
    | cons t tl => cases t <;> simp [stepBuf]
  | R =>
    rcases b1 with _ | ⟨x0, r0⟩; · trivial
    dsimp [stepBuf]; split_ifs with hx0; · rfl
    rcases r0 with _ | ⟨x1, r1⟩; · trivial
    dsimp; split_ifs with hx1; · rfl
    rcases r1 with _ | ⟨x2, r2⟩; · trivial
    dsimp; split_ifs with hx2; · rfl
    rcases r2 with _ | ⟨x3, r3⟩; · trivial
    dsimp; split_ifs with hx3; · rfl
    rcases r3 with _ | ⟨x4, r4⟩; · trivial
    dsimp; split_ifs <;> rfl
  | A =>
    rcases b1 with _ | ⟨x0, r0⟩; · trivial
    dsimp [stepBuf]; split_ifs with hx0; · rfl
    rcases r0 with _ | ⟨x1, r1⟩; · trivial
    dsimp; split_ifs <;> rfl

private theorem runSteps_split {n : Nat} {m : ShieldMode} {u : List ShieldTok} {b1 b2 : List (Fin
  2)}
    {s' : S7} {u' : List ShieldTok}
    (h : runSteps n m u (b1 ++ b2) = some (.need s' u')) :
    ∃ n1 n2 s1 u1, n1 + n2 = n ∧
      runSteps n1 m u b1 = some (.need s1 u1) ∧
      runSteps n2 s1.mode u1 (s1.buf ++ b2) = some (.need s' u') := by
  induction n generalizing m u b1 with
  | zero =>
    have hap := stepBuf_append m u b1 b2
    cases hsb : stepBuf m u b1 <;> rw [hsb] at hap
    · dsimp [runSteps] at h; rw [hap] at h; simp at h
    · dsimp [runSteps] at h; rw [hap] at h; simp at h
    · rename_i s1 u1
      obtain ⟨hm, hu, hb⟩ := stepBuf_need_inv hsb
      subst hm; subst hu; subst hb
      exact ⟨0, 0, s1, u, rfl, by simp only [runSteps, hsb], h⟩
    · dsimp [runSteps] at h; rw [hap] at h; simp at h
  | succ n ih =>
    have hap := stepBuf_append m u b1 b2
    cases hsb : stepBuf m u b1 <;> rw [hsb] at hap
    · dsimp [runSteps] at h; rw [hap] at h; split_ifs at h; simp at h
    · dsimp [runSteps] at h; rw [hap] at h; split_ifs at h; simp at h
    · rename_i s1 u1
      obtain ⟨hm, hu, hb⟩ := stepBuf_need_inv hsb
      subst hm; subst hu; subst hb
      exact ⟨0, n + 1, s1, u, Nat.zero_add _, by simp only [runSteps, hsb], h⟩
    · rename_i m1 u1 b1'
      dsimp [runSteps] at h; rw [hap] at h
      obtain ⟨n1, n2, sm, um, hsum, hr1, hr2⟩ := ih h
      exact ⟨n1 + 1, n2, sm, um, by omega, by simp only [runSteps, hsb, hr1], hr2⟩

@[simp]
private def lenT : ShieldTok → Nat
  | .T0 | .T1 => 4
  | .T2 => 3
  | .T3 | .T4 => 5

@[simp]
private def cells : List ShieldTok → Nat
  | [] => 0
  | t :: tl => lenT t + cells tl

@[simp]
private def offM : ShieldMode → Nat
  | .L | .R => 1
  | .A => 3

@[simp]
private def wT : ShieldTok → Nat
  | .T0 => 13
  | .T1 => 11
  | .T2 => 7
  | .T3 => 11
  | .T4 => 10

@[simp]
private def wM : ShieldMode → Nat
  | .L => 0
  | .R => 16
  | .A => 18

@[simp]
private def phiU (N : Nat) : List ShieldTok → Nat
  | [] => 0
  | t :: tl => wT t * 2 ^ (N - cells tl) + phiU N tl

@[simp]
private def phiR (pos N : Nat) : List (Fin 2) → Nat
  | [] => 0
  | b :: tl => (if b = 1 then 16 * 2 ^ (N - pos) else 0) + phiR (pos + 1) N tl

private def phiN (N : Nat) (m : ShieldMode) (u : List ShieldTok) (buf : List (Fin 2)) : Nat :=
  phiU N u + wM m * 2 ^ (N - cells u) + phiR (cells u + offM m) N buf

private theorem pow_N_at {N B x m : Nat} (hN : B ≤ N) (hx : x + m = B) :
    2 ^ (N - x) = 2 ^ m * 2 ^ (N - B) := by
  have heq : N - x = m + (N - B) := by omega
  rw [heq, Nat.pow_add]

private theorem phiR_pos_congr {p1 p2 : Nat} (h : p1 = p2) (N : Nat) (xs : List (Fin 2)) :
    phiR p1 N xs = phiR p2 N xs := congrArg (fun p => phiR p N xs) h

private theorem stepBuf_phi {N : Nat} {m m' : ShieldMode} {u u' : List ShieldTok}
    {buf buf' : List (Fin 2)}
    (hstep : stepBuf m u buf = .step m' u' buf')
    (hN : cells u + offM m + buf.length + 8 ≤ N) :
    cells u' + offM m' + buf'.length = cells u + offM m + buf.length ∧
      phiN N m' u' buf' < phiN N m u buf := by
  cases m with
  | L =>
    cases u with
    | nil => simp [stepBuf] at hstep
    | cons t tl =>
      cases t <;> simp only [stepBuf, StepBufOut.step.injEq, List.cons_append,
        List.nil_append] at hstep <;> rcases hstep with ⟨rfl, rfl, rfl⟩
      · refine ⟨rfl, ?_⟩
        have hK : cells tl + 5 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 5)) := Nat.one_le_two_pow
        simp only [phiN, phiU, wT, wM, cells, lenT, offM]
        rw [pow_N_at hK (x := cells tl) (m := 5) (by omega),
            pow_N_at hK (x := 4 + cells tl) (m := 1) (by omega)]; omega
      · refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells tl + 5 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 5)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := 4 + cells tl + 1) (by omega),
            pow_N_at hK (x := cells tl) (m := 5) (by omega),
            pow_N_at hK (x := cells tl + 1) (m := 4) (by omega),
            pow_N_at hK (x := cells tl + 1 + 1 + 1) (m := 2) (by omega),
            pow_N_at hK (x := 4 + cells tl) (m := 1) (by omega)]; omega
      · refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells tl + 4 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 4)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := 3 + cells tl + 1) (by omega),
            pow_N_at hK (x := cells tl) (m := 4) (by omega),
            pow_N_at hK (x := 3 + cells tl) (m := 1) (by omega)]; omega
      · refine ⟨rfl, ?_⟩
        have hK : cells tl + 6 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 6)) := Nat.one_le_two_pow
        simp only [phiN, phiU, wT, wM, cells, lenT, offM]
        rw [pow_N_at hK (x := cells tl) (m := 6) (by omega),
            pow_N_at hK (x := 5 + cells tl) (m := 1) (by omega)]; omega
      · refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells tl + 6 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 6)) := Nat.one_le_two_pow
        simp only [phiN, phiU, wT, wM, cells, lenT, offM]
        rw [phiR_pos_congr (p2 := 5 + cells tl + 1) (by omega),
            pow_N_at hK (x := cells tl) (m := 6) (by omega),
            pow_N_at hK (x := 3 + cells tl) (m := 3) (by omega),
            pow_N_at hK (x := 5 + cells tl) (m := 1) (by omega)]; omega
  | R =>
    rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at hstep
    dsimp [stepBuf] at hstep; split_ifs at hstep with hb0
    · subst hb0; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      have hK : cells u + 2 ≤ N := by simp [offM] at hN; omega
      have hd : 1 ≤ 2 ^ (N - (cells u + 2)) := Nat.one_le_two_pow
      simp only [phiN, phiR, wM, offM, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
      rw [pow_N_at hK (x := cells u) (m := 2) (by omega),
          pow_N_at hK (x := cells u + 1) (m := 1) (by omega)]; omega
    · have := fin2_eq_one_of_ne_zero hb0; subst this
      rcases r0 with _ | ⟨b1, r1⟩; · simp at hstep
      dsimp at hstep; split_ifs at hstep with hb1
      · subst hb1; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
        refine ⟨by simp [offM]; omega, ?_⟩
        have hK : cells u + 3 ≤ N := by simp [offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells u + 3)) := Nat.one_le_two_pow
        simp only [phiN, phiR, wM, offM, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := cells u + 1 + 1 + 1) (by omega),
            pow_N_at hK (x := cells u) (m := 3) (by omega),
            pow_N_at hK (x := cells u + 1) (m := 2) (by omega)]; omega
      · have := fin2_eq_one_of_ne_zero hb1; subst this
        rcases r1 with _ | ⟨b2, r2⟩; · simp at hstep
        dsimp at hstep; split_ifs at hstep with hb2
        · subst hb2; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
          have hK : cells u + 4 ≤ N := by simp [offM] at hN; omega
          have hd : 1 ≤ 2 ^ (N - (cells u + 4)) := Nat.one_le_two_pow
          simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
            (by decide : (0 : Fin 2) ≠ 1)]
          rw [phiR_pos_congr (p2 := cells u + 1 + 1 + 1 + 1) (by omega),
              pow_N_at hK (x := cells u) (m := 4) (by omega),
              pow_N_at hK (x := 3 + cells u) (m := 1) (by omega),
              pow_N_at hK (x := cells u + 1) (m := 3) (by omega),
              pow_N_at hK (x := cells u + 1 + 1) (m := 2) (by omega)]; omega
        · have := fin2_eq_one_of_ne_zero hb2; subst this
          rcases r2 with _ | ⟨b3, r3⟩; · simp at hstep
          dsimp at hstep; split_ifs at hstep with hb3
          have := fin2_eq_zero_of_ne_one hb3; subst this
          rcases r3 with _ | ⟨b4, r4⟩; · simp at hstep
          dsimp at hstep; split_ifs at hstep with hb4
          · subst hb4; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
            have hK : cells u + 6 ≤ N := by simp [offM] at hN; omega
            have hd : 1 ≤ 2 ^ (N - (cells u + 6)) := Nat.one_le_two_pow
            simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
              (by decide : (0 : Fin 2) ≠ 1)]
            rw [phiR_pos_congr (p2 := cells u + 1 + 1 + 1 + 1 + 1 + 1) (by omega),
                pow_N_at hK (x := cells u) (m := 6) (by omega),
                pow_N_at hK (x := 5 + cells u) (m := 1) (by omega),
                pow_N_at hK (x := cells u + 1) (m := 5) (by omega),
                pow_N_at hK (x := cells u + 1 + 1) (m := 4) (by omega),
                pow_N_at hK (x := cells u + 1 + 1 + 1) (m := 3) (by omega)]; omega
          · have := fin2_eq_one_of_ne_zero hb4; subst this
            simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
            have hK : cells u + 6 ≤ N := by simp [offM] at hN; omega
            have hd : 1 ≤ 2 ^ (N - (cells u + 6)) := Nat.one_le_two_pow
            simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
              (by decide : (0 : Fin 2) ≠ 1)]
            rw [phiR_pos_congr (p2 := cells u + 1 + 1 + 1 + 1 + 1 + 1) (by omega),
                pow_N_at hK (x := cells u) (m := 6) (by omega),
                pow_N_at hK (x := 4 + cells u) (m := 2) (by omega),
                pow_N_at hK (x := cells u + 1) (m := 5) (by omega),
                pow_N_at hK (x := cells u + 1 + 1) (m := 4) (by omega),
                pow_N_at hK (x := cells u + 1 + 1 + 1) (m := 3) (by omega),
                pow_N_at hK (x := cells u + 1 + 1 + 1 + 1 + 1) (m := 1) (by omega)]; omega
  | A =>
    rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at hstep
    dsimp [stepBuf] at hstep; split_ifs at hstep with hb0
    · subst hb0; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
      refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
      have hK : cells u + 4 ≤ N := by simp [offM] at hN; omega
      have hd : 1 ≤ 2 ^ (N - (cells u + 4)) := Nat.one_le_two_pow
      simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
        (by decide : (0 : Fin 2) ≠ 1)]
      rw [phiR_pos_congr (p2 := cells u + 3 + 1) (by omega),
          pow_N_at hK (x := cells u) (m := 4) (by omega),
          pow_N_at hK (x := 3 + cells u) (m := 1) (by omega)]; omega
    · have := fin2_eq_one_of_ne_zero hb0; subst this
      rcases r0 with _ | ⟨b1, r1⟩; · simp at hstep
      dsimp at hstep; split_ifs at hstep with hb1
      · subst hb1; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
        refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells u + 5 ≤ N := by simp [offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells u + 5)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
          (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := cells u + 3 + 1 + 1) (by omega),
            pow_N_at hK (x := cells u) (m := 5) (by omega),
            pow_N_at hK (x := 4 + cells u) (m := 1) (by omega),
            pow_N_at hK (x := cells u + 3) (m := 2) (by omega)]; omega
      · have := fin2_eq_one_of_ne_zero hb1; subst this
        simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
        refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells u + 5 ≤ N := by simp [offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells u + 5)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte]
        rw [phiR_pos_congr (p2 := cells u + 3 + 1 + 1) (by omega),
            pow_N_at hK (x := cells u) (m := 5) (by omega),
            pow_N_at hK (x := 3 + cells u) (m := 2) (by omega),
            pow_N_at hK (x := 3 + cells u + 1) (m := 1) (by omega),
            pow_N_at hK (x := cells u + 3) (m := 2) (by omega),
            pow_N_at hK (x := cells u + 3 + 1) (m := 1) (by omega)]; omega

private theorem runSteps_exists_aux (N P : Nat) :
    ∀ m u buf, cells u + offM m + buf.length + 8 ≤ N → phiN N m u buf ≤ P →
      ∃ n out, runSteps n m u buf = some out := by
  induction P using Nat.strong_induction_on with
  | h P ih =>
    intro m u buf hN hP
    cases hsb : stepBuf m u buf with
    | exit rem => exact ⟨1, .exit rem, by simp [runSteps, hsb]⟩
    | halt => exact ⟨1, .halt, by simp [runSteps, hsb]⟩
    | need s' u' => exact ⟨0, .need s' u', by simp [runSteps, hsb]⟩
    | step m' u' buf' =>
      obtain ⟨hcons, hlt⟩ := stepBuf_phi hsb hN
      have hN' : cells u' + offM m' + buf'.length + 8 ≤ N := by omega
      obtain ⟨n', out, hr⟩ := ih (phiN N m' u' buf') (by omega) m' u' buf' hN' (Nat.le_refl _)
      exact ⟨n' + 1, out, by simp [runSteps, hsb, hr]⟩

private theorem runSteps_exists (m : ShieldMode) (u : List ShieldTok) (buf : List (Fin 2)) :
    ∃ n out, runSteps n m u buf = some out :=
  let N := cells u + offM m + buf.length + 8
  runSteps_exists_aux N (phiN N m u buf) m u buf (Nat.le_refl _) (Nat.le_refl _)

/-! ### Deterministic R/A Block Stepper & Finite Remainder Cost Closure -/

@[simp]
private def is34 : ShieldTok → Bool
  | .T3 | .T4 => true
  | _ => false

@[simp]
private def count34 : List ShieldTok → Nat
  | [] => 0
  | t :: tl => (if is34 t then 1 else 0) + count34 tl

private theorem count34_append (xs ys : List ShieldTok) :
    count34 (xs ++ ys) = count34 xs + count34 ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private inductive RAOut where
  | halt
  | need (s : S7) (pushed : List ShieldTok)
  | hitL (pushed : List ShieldTok) (rem : List (Fin 2))
deriving DecidableEq, Repr

private def evalRA_go : Bool → List ShieldTok → List (Fin 2) → RAOut
  | false, p, [] => .need .R_nil p
  | false, p, b0 :: r0 =>
    if b0 = 0 then .hitL p (1 :: r0)
    else match r0 with
      | [] => .need .R_1 p
      | b1 :: r1 =>
        if b1 = 0 then evalRA_go true p r1
        else match r1 with
          | [] => .need .R_11 p
          | b2 :: r2 =>
            if b2 = 0 then evalRA_go false (.T2 :: p) r2
            else match r2 with
              | [] => .need .R_111 p
              | b3 :: r3 =>
                if b3 = 1 then .halt
                else match r3 with
                  | [] => .need .R_1110 p
                  | b4 :: r4 =>
                    if b4 = 0 then evalRA_go false (.T3 :: p) r4
                    else .hitL (.T0 :: p) (0 :: r4)
  | true, p, [] => .need .A_nil p
  | true, p, b0 :: r0 =>
    if b0 = 0 then evalRA_go false (.T2 :: p) r0
    else match r0 with
      | [] => .need .A_1 p
      | b1 :: r1 =>
        if b1 = 0 then evalRA_go false (.T0 :: p) r1
        else .hitL (.T2 :: p) (1 :: r1)

private def evalRA (isA : Bool) (buf : List (Fin 2)) : RAOut := evalRA_go isA [] buf

private theorem evalRA_go_sound (len : Nat) :
    ∀ (isA : Bool) (p u : List ShieldTok) (buf : List (Fin 2)) (n : Nat)
      (s' : S7) (u' : List ShieldTok),
      buf.length ≤ len →
      runSteps n (if isA then .A else .R) (p ++ u) buf = some (.need s' u') →
      match evalRA_go isA p buf with
      | .halt => False
      | .need s1 p1 => s' = s1 ∧ u' = p1 ++ u
      | .hitL p1 rem => ∃ n_rem < n, runSteps n_rem .L (p1 ++ u) rem = some (.need s' u') := by
  induction len with
  | zero =>
    intro isA p u buf n s' u' hlen hr
    cases buf with
    | nil =>
      cases isA <;> cases n <;> simp only [evalRA_go, runSteps, stepBuf, Option.some.injEq,
        BufDone.need.injEq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      · exact ⟨hr.1.symm, hr.2.symm⟩
      · exact ⟨hr.1.symm, hr.2.symm⟩
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro isA p u buf n s' u' hlen hr
    cases isA with
    | false =>
      rcases buf with _ | ⟨b0, r0⟩
      · cases n <;> simp only [evalRA_go, runSteps, stepBuf, Option.some.injEq,
        BufDone.need.injEq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        exact ⟨hr.1.symm, hr.2.symm⟩
      · rw [evalRA_go.eq_def]; dsimp only
        split_ifs with hb0
        · subst hb0;
          cases n <;> simp only [runSteps, stepBuf, reduceCtorEq, Bool.false_eq_true,
          ↓reduceIte] at hr
          exact ⟨_, Nat.lt_succ_self _, hr⟩
        · rcases r0 with _ | ⟨b1, r1⟩
          · cases n <;> simp only [runSteps, stepBuf, hb0, Option.some.injEq, BufDone.need.injEq,
            reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            exact ⟨hr.1.symm, hr.2.symm⟩
          · dsimp only; split_ifs with hb1
            · subst hb1;
              cases n <;> simp only [runSteps, stepBuf, hb0, reduceCtorEq, Bool.false_eq_true,
              ↓reduceIte] at hr
              rename_i n1
              have hsub := ih true p u r1 n1 s' u' (by simp at hlen; omega) hr
              cases he : evalRA_go true p r1 with
              | halt => rw [he] at hsub; exact hsub
              | need s1 p1 => rw [he] at hsub; exact hsub
              | hitL p1 rem =>
                rw [he] at hsub; dsimp only at hsub
                rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
            · rcases r1 with _ | ⟨b2, r2⟩
              · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, Option.some.injEq,
                BufDone.need.injEq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
                exact ⟨hr.1.symm, hr.2.symm⟩
              · dsimp only; split_ifs with hb2
                · subst hb2;
                  cases n <;> simp only [runSteps, stepBuf, hb0, hb1, reduceCtorEq,
                  Bool.false_eq_true, ↓reduceIte] at hr;
                  rename_i n1
                  have hsub := ih false (.T2 :: p) u r2 n1 s' u' (by simp at hlen; omega) hr
                  cases he : evalRA_go false (.T2 :: p) r2 with
                  | halt => rw [he] at hsub; exact hsub
                  | need s1 p1 => rw [he] at hsub; exact hsub
                  | hitL p1 rem =>
                    rw [he] at hsub; dsimp only at hsub
                    rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                · rcases r2 with _ | ⟨b3, r3⟩
                  · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, Option.some.injEq,
                    BufDone.need.injEq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
                    exact ⟨hr.1.symm, hr.2.symm⟩
                  · dsimp only; split_ifs with hb3
                    · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, hb3, reduceCtorEq,
                      Bool.false_eq_true,
                        ↓reduceIte] at hr; split_ifs at hr; simp only [Option.some.injEq,
                        reduceCtorEq] at hr
                    · rcases r3 with _ | ⟨b4, r4⟩
                      · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, hb3,
                        Option.some.injEq, BufDone.need.injEq, reduceCtorEq, Bool.false_eq_true,
                        ↓reduceIte] at hr
                        exact ⟨hr.1.symm, hr.2.symm⟩
                      · dsimp only; split_ifs with hb4
                        · subst hb4;
                          cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, hb3,
                          reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr;
                          rename_i n1
                          have hsub := ih false (.T3 :: p) u r4 n1 s' u' (by simp at hlen; omega) hr
                          cases he : evalRA_go false (.T3 :: p) r4 with
                          | halt => rw [he] at hsub; exact hsub
                          | need s1 p1 => rw [he] at hsub; exact hsub
                          | hitL p1 rem =>
                            rw [he] at hsub; dsimp only at hsub
                            rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                        · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, hb3, hb4,
                          reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr;
                          exact ⟨_, Nat.lt_succ_self _, hr⟩
    | true =>
      rcases buf with _ | ⟨b0, r0⟩
      · cases n <;> simp only [evalRA_go, runSteps, stepBuf, Option.some.injEq,
        BufDone.need.injEq, reduceCtorEq, ↓reduceIte] at hr ⊢
        exact ⟨hr.1.symm, hr.2.symm⟩
      · rw [evalRA_go.eq_def]; dsimp only
        split_ifs with hb0
        · subst hb0; cases n <;> simp only [runSteps, stepBuf, reduceCtorEq, ↓reduceIte] at hr;
          rename_i n1
          have hsub := ih false (.T2 :: p) u r0 n1 s' u' (by simp at hlen; omega) hr
          cases he : evalRA_go false (.T2 :: p) r0 with
          | halt => rw [he] at hsub; exact hsub
          | need s1 p1 => rw [he] at hsub; exact hsub
          | hitL p1 rem =>
            rw [he] at hsub; dsimp only at hsub
            rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
        · rcases r0 with _ | ⟨b1, r1⟩
          · cases n <;> simp only [runSteps, stepBuf, hb0, Option.some.injEq, BufDone.need.injEq,
            reduceCtorEq, ↓reduceIte] at hr
            exact ⟨hr.1.symm, hr.2.symm⟩
          · dsimp only; split_ifs with hb1
            · subst hb1;
              cases n <;> simp only [runSteps, stepBuf, hb0, reduceCtorEq, ↓reduceIte] at hr;
              rename_i n1
              have hsub := ih false (.T0 :: p) u r1 n1 s' u' (by simp at hlen; omega) hr
              cases he : evalRA_go false (.T0 :: p) r1 with
              | halt => rw [he] at hsub; exact hsub
              | need s1 p1 => rw [he] at hsub; exact hsub
              | hitL p1 rem =>
                rw [he] at hsub; dsimp only at hsub
                rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
            · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, reduceCtorEq, ↓reduceIte] at hr;
              exact ⟨_, Nat.lt_succ_self _, hr⟩

private theorem evalRA_sound (s : S7) (u : List ShieldTok) (buf : List (Fin 2))
    (n : Nat) (s' : S7) (u' : List ShieldTok)
    (hr : runSteps n s.mode u buf = some (.need s' u')) :
    match evalRA s.isA buf with
    | .halt => False
    | .need s1 p1 => s' = s1 ∧ u' = p1 ++ u
    | .hitL p1 rem => ∃ n_rem < n, runSteps n_rem .L (p1 ++ u) rem = some (.need s' u') :=
  evalRA_go_sound buf.length s.isA [] u buf n s' u' (Nat.le_refl _) hr

private inductive Rem10 where
  | r0 | r1 | r00 | r10 | r000 | r010 | r100 | r110 | r0010 | r1010
deriving DecidableEq, Repr

@[simp]
private def remBits : Rem10 → List (Fin 2)
  | .r0 => [0]
  | .r1 => [1]
  | .r00 => [0, 0]
  | .r10 => [1, 0]
  | .r000 => [0, 0, 0]
  | .r010 => [0, 1, 0]
  | .r100 => [1, 0, 0]
  | .r110 => [1, 1, 0]
  | .r0010 => [0, 0, 1, 0]
  | .r1010 => [1, 0, 1, 0]

@[simp]
private def remCost : Rem10 → Nat
  | .r1010 | .r000 | .r100 => 0
  | .r1 | .r00 | .r10 | .r110 | .r0010 => 1
  | .r0 | .r010 => 2

private def parseRem10 (xs : List (Fin 2)) : Option Rem10 :=
  if xs = [0] then some .r0
  else if xs = [1] then some .r1
  else if xs = [0, 0] then some .r00
  else if xs = [1, 0] then some .r10
  else if xs = [0, 0, 0] then some .r000
  else if xs = [0, 1, 0] then some .r010
  else if xs = [1, 0, 0] then some .r100
  else if xs = [1, 1, 0] then some .r110
  else if xs = [0, 0, 1, 0] then some .r0010
  else if xs = [1, 0, 1, 0] then some .r1010
  else none

private def allS7 : List S7 :=
  [.R_nil, .R_1, .R_11, .R_111, .R_1110, .A_nil, .A_1]

private theorem mem_allS7 (s : S7) : s ∈ allS7 := by cases s <;> decide

private def allRem10 : List Rem10 :=
  [.r0, .r1, .r00, .r10, .r000, .r010, .r100, .r110, .r0010, .r1010]

private theorem mem_allRem10 (r : Rem10) : r ∈ allRem10 := by cases r <;> decide

private def checkFinPair (s : S7) (r : Rem10) : Bool :=
  match evalRA s.isA (s.buf ++ remBits r) with
  | .halt => true
  | .need s1 p1 => decide (count34 p1 + cred2 s1 ≤ cred2 s + remCost r)
  | .hitL p1 rem =>
    match parseRem10 rem with
    | none => false
    | some r2 => decide (remBits r2 = rem ∧ count34 p1 + remCost r2 ≤ cred2 s + remCost r)

private theorem checkFinPair_all :
    ∀ s ∈ allS7, ∀ r ∈ allRem10, checkFinPair s r = true := by decide

private theorem rem_and_runL_bound (n : Nat) :
    (∀ u s' u', runSteps n .L u [] = some (.need s' u') →
      count34 u' + cred2 s' ≤ count34 u) ∧
    (∀ s u r s' u',
      runSteps n s.mode u (s.buf ++ remBits r) = some (.need s' u') →
      count34 u' + cred2 s' ≤ count34 u + cred2 s + remCost r) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine ⟨?_, ?_⟩
    · intro u s' u' hr
      cases u with
      | nil => cases n<;> simp only [runSteps, stepBuf,
        reduceCtorEq] at hr; split_ifs at hr; simp only [Option.some.injEq, reduceCtorEq] at hr
      | cons t tl =>
        cases n with
        | zero => cases t <;> simp only [runSteps, stepBuf, List.cons_append, List.nil_append,
          reduceCtorEq] at hr
        | succ n' =>
          cases t with
          | T0 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩; simp
          | T3 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩; simp
          | T4 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩; simp [Nat.add_comm]
          | T1 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits .r1010) = some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, _, h1, h2⟩ := runSteps_split hr'
            have b1 := (ih n1 (by omega)).1 tl s1 u1 h1
            have b2 := (ih n2 (by omega)).2 s1 u1 .r1010 s' u' h2
            simp [count34, remCost] at b2 ⊢; omega
          | T2 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits .r000) = some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, _, h1, h2⟩ := runSteps_split hr'
            have b1 := (ih n1 (by omega)).1 tl s1 u1 h1
            have b2 := (ih n2 (by omega)).2 s1 u1 .r000 s' u' h2
            simp [count34, remCost] at b2 ⊢; omega
    · intro s u r s' u' hr
      have hchk := checkFinPair_all s (mem_allS7 s) r (mem_allRem10 r)
      unfold checkFinPair at hchk
      have hsnd := evalRA_sound s u (s.buf ++ remBits r) n s' u' hr
      cases he : evalRA s.isA (s.buf ++ remBits r) with
      | halt =>
        rw [he] at hsnd; exact False.elim hsnd
      | need s1 p1 =>
        rw [he] at hchk hsnd; dsimp only at hchk hsnd
        rcases hsnd with ⟨rfl, rfl⟩
        simp only [decide_eq_true_eq] at hchk
        rw [count34_append]; omega
      | hitL p1 rem =>
        rw [he] at hchk hsnd; dsimp only at hchk hsnd
        cases hp : parseRem10 rem with
        | none => rw [hp] at hchk; simp at hchk
        | some r2 =>
          rw [hp] at hchk; dsimp only at hchk
          simp only [decide_eq_true_eq] at hchk
          rcases hchk with ⟨hbits, hcost⟩
          rcases hsnd with ⟨n_rem, hlt, hrun⟩
          rw [← hbits] at hrun
          have hrun' : runSteps n_rem .L (p1 ++ u) ([] ++ remBits r2) = some (.need s' u') := hrun
          obtain ⟨n1, n2, sm, um, _, h1, h2⟩ := runSteps_split hrun'
          have b1 := (ih n1 (by omega)).1 (p1 ++ u) sm um h1
          have b2 := (ih n2 (by omega)).2 sm um r2 s' u' h2
          rw [count34_append] at b1; omega

private theorem runL_bound {n : Nat} {u : List ShieldTok} {s' : S7} {u' : List ShieldTok}
    (h : runSteps n .L u [] = some (.need s' u')) :
    count34 u' + cred2 s' ≤ count34 u :=
  (rem_and_runL_bound n).1 u s' u' h

private theorem rem_bound {n : Nat} {s : S7} {u : List ShieldTok} {r : Rem10}
    {s' : S7} {u' : List ShieldTok}
    (h : runSteps n s.mode u (s.buf ++ remBits r) = some (.need s' u')) :
    count34 u' + cred2 s' ≤ count34 u + cred2 s + remCost r :=
  (rem_and_runL_bound n).2 s u r s' u' h

/-! ### Zero-Drop Valuation (`tvFull`) & Strict Decrease -/

@[simp]
private def tvFull : List ShieldTok → Nat
  | [] => 0
  | .T0 :: tl => 2 * tvFull tl + 1
  | .T1 :: tl => 2 * tvFull tl
  | .T2 :: tl => tvFull tl
  | .T3 :: tl => 2 * tvFull tl + 1
  | .T4 :: tl => 2 * tvFull tl

private def isS4 (s : S7) : Prop := s = .R_nil ∨ s = .R_1 ∨ s = .R_11 ∨ s = .A_nil

private def PostZL (u : List ShieldTok) (s' : S7) (u' : List ShieldTok) : Prop :=
  isS4 s' ∧ (s' = .R_nil → tvFull u' < tvFull u)

private theorem postZL_R_nil {u u' : List ShieldTok} (h : tvFull u' < tvFull u) : PostZL u .R_nil
  u' :=
  ⟨Or.inl rfl, fun _ => h⟩

private theorem postZL_R_1 (u u' : List ShieldTok) : PostZL u .R_1 u' :=
  ⟨Or.inr (Or.inl rfl), fun h0 => nomatch h0⟩

private theorem postZL_R_11 (u u' : List ShieldTok) : PostZL u .R_11 u' :=
  ⟨Or.inr (Or.inr (Or.inl rfl)), fun h0 => nomatch h0⟩

private theorem postZL_A_nil (u u' : List ShieldTok) : PostZL u .A_nil u' :=
  ⟨Or.inr (Or.inr (Or.inr rfl)), fun h0 => nomatch h0⟩

private inductive ZRem5 where
  | r1 | r10 | r1010 | r100 | r000
deriving DecidableEq, Repr

@[simp]
private def zremShape : ZRem5 → Rem10
  | .r1 => .r1
  | .r10 => .r10
  | .r1010 => .r1010
  | .r100 => .r100
  | .r000 => .r000

private def PostZRem : ZRem5 → S7 → List ShieldTok → S7 → List ShieldTok → Prop
  | .r1, _, _, s', _ => s' = .R_1 ∨ s' = .R_11
  | .r10, _, _, s', _ => s' = .A_nil
  | .r1010, s, u, s', u' => (s = .R_nil ∧ s' = .R_nil ∧ u' = .T0 :: u) ∨ s' = .A_nil
  | .r100, s, u, s', u' =>
      (s = .R_nil ∧ s' = .R_nil ∧ u' = .T2 :: u) ∨ (s' = .R_1 ∨ s' = .R_11)
  | .r000, s, u, s', u' =>
      (s = .R_nil ∧ s' = .R_nil ∧ tvFull u' < tvFull u) ∨
      (s' = .R_1 ∨ s' = .R_11) ∨ s' = .A_nil

private theorem zrem_strict_drop_false {n : Nat} {s s' : S7} {u u' p1 : List ShieldTok}
    {z : ZRem5} {r2 : Rem10}
    (heval : evalRA s.isA (s.buf ++ remBits (zremShape z)) = .hitL p1 (remBits r2))
    (hstrict : count34 p1 + remCost r2 < cred2 s + remCost (zremShape z))
    (hr : runSteps n s.mode u (s.buf ++ remBits (zremShape z)) = some (.need s' u'))
    (heq : count34 u' + cred2 s' = count34 u + cred2 s + remCost (zremShape z)) : False := by
  have hsnd := evalRA_sound s u (s.buf ++ remBits (zremShape z)) n s' u' hr
  rw [heval] at hsnd; dsimp only at hsnd
  rcases hsnd with ⟨nr, _, hrun⟩
  have hrun' : runSteps nr .L (p1 ++ u) ([] ++ remBits r2) = some (.need s' u') := hrun
  obtain ⟨n1, n2, sm, um, _, h1, h2⟩ := runSteps_split hrun'
  have b1 := runL_bound h1
  have b2 := rem_bound h2
  rw [count34_append] at b1
  omega

private theorem zrem_need_strict_false {n : Nat} {s s1 s' : S7} {u u' p1 : List ShieldTok}
    {z : ZRem5}
    (heval : evalRA s.isA (s.buf ++ remBits (zremShape z)) = .need s1 p1)
    (hstrict : count34 p1 + cred2 s1 < cred2 s + remCost (zremShape z))
    (hr : runSteps n s.mode u (s.buf ++ remBits (zremShape z)) = some (.need s' u'))
    (heq : count34 u' + cred2 s' = count34 u + cred2 s + remCost (zremShape z)) : False := by
  have hsnd := evalRA_sound s u (s.buf ++ remBits (zremShape z)) n s' u' hr
  rw [heval] at hsnd; dsimp only at hsnd
  rcases hsnd with ⟨rfl, rfl⟩
  rw [count34_append] at heq
  omega

private theorem zdrop_mutual (n : Nat) :
    (∀ u s' u', runSteps n .L u [] = some (.need s' u') →
      count34 u' + cred2 s' = count34 u → PostZL u s' u') ∧
    (∀ z s u s' u', isS4 s →
      runSteps n s.mode u (s.buf ++ remBits (zremShape z)) = some (.need s' u') →
      count34 u' + cred2 s' = count34 u + cred2 s + remCost (zremShape z) →
      PostZRem z s u s' u') := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine ⟨?_, ?_⟩
    · intro u s' u' hr heq
      cases u with
      | nil => cases n<;> simp only [runSteps, stepBuf,
        reduceCtorEq] at hr; split_ifs at hr; simp only [Option.some.injEq, reduceCtorEq] at hr
      | cons t tl =>
        cases n with
        | zero => cases t <;> simp only [runSteps, stepBuf, List.cons_append, List.nil_append,
          reduceCtorEq] at hr
        | succ n' =>
          cases t with
          | T0 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            exact postZL_R_nil (by simp [tvFull])
          | T3 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            exact postZL_R_nil (by simp [tvFull])
          | T4 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            exact postZL_A_nil _ _
          | T1 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (zremShape .r1010)) =
                some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, _, h1, h2⟩ := runSteps_split hr'
            have b1 := runL_bound h1
            have b2 := rem_bound h2
            simp [zremShape, remCost, count34, is34] at b2 heq
            have hz1 : count34 u1 + cred2 s1 = count34 tl := by omega
            have hz2 : count34 u' + cred2 s' =
                count34 u1 + cred2 s1 + remCost (zremShape .r1010) := by
              simp [zremShape, remCost]; omega
            obtain ⟨hs1, hok1⟩ := (ih n1 (by omega)).1 tl s1 u1 h1 hz1
            have hpz := (ih n2 (by omega)).2 .r1010 s1 u1 s' u' hs1 h2 hz2
            rcases hpz with ⟨rfl, rfl, rfl⟩ | rfl
            · have hlt := hok1 rfl
              exact postZL_R_nil (by simp [tvFull]; omega)
            · exact postZL_A_nil _ _
          | T2 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (zremShape .r000)) =
                some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, _, h1, h2⟩ := runSteps_split hr'
            have b1 := runL_bound h1
            have b2 := rem_bound h2
            simp [zremShape, remCost, count34, is34] at b2 heq
            have hz1 : count34 u1 + cred2 s1 = count34 tl := by omega
            have hz2 : count34 u' + cred2 s' =
                count34 u1 + cred2 s1 + remCost (zremShape .r000) := by
              simp [zremShape, remCost]; omega
            obtain ⟨hs1, hok1⟩ := (ih n1 (by omega)).1 tl s1 u1 h1 hz1
            have hpz := (ih n2 (by omega)).2 .r000 s1 u1 s' u' hs1 h2 hz2
            rcases hpz with ⟨rfl, rfl, hlt2⟩ | (rfl | rfl) | rfl
            · have hlt1 := hok1 rfl
              exact postZL_R_nil (by simp [tvFull]; omega)
            · exact postZL_R_1 _ _
            · exact postZL_R_11 _ _
            · exact postZL_A_nil _ _
    · intro z s u s' u' hs4 hr heq
      have chain_zrem : ∀ {p1 : List ShieldTok} {z2 : ZRem5},
          evalRA s.isA (s.buf ++ remBits (zremShape z)) = .hitL p1 (remBits (zremShape z2)) →
          count34 p1 + remCost (zremShape z2) = cred2 s + remCost (zremShape z) →
          ∃ sm um, isS4 sm ∧
            count34 um + cred2 sm = count34 (p1 ++ u) ∧
            PostZL (p1 ++ u) sm um ∧
            PostZRem z2 sm um s' u' := by
        intro p1 z2 heval hce
        have hsnd := evalRA_sound s u (s.buf ++ remBits (zremShape z)) n s' u' hr
        rw [heval] at hsnd; dsimp only at hsnd
        rcases hsnd with ⟨nr, hlt, hrun⟩
        have hrun' : runSteps nr .L (p1 ++ u) ([] ++ remBits (zremShape z2)) =
            some (.need s' u') := hrun
        obtain ⟨n1, n2, sm, um, _, h1, h2⟩ := runSteps_split hrun'
        have b1 := runL_bound h1
        have b2 := rem_bound h2
        rw [count34_append] at b1
        have hz1 : count34 um + cred2 sm = count34 (p1 ++ u) := by rw [count34_append]; omega
        have hz2 : count34 u' + cred2 s' =
            count34 um + cred2 sm + remCost (zremShape z2) := by
          rw [count34_append] at hz1; omega
        obtain ⟨hsm, hok1⟩ := (ih n1 (by omega)).1 (p1 ++ u) sm um h1 hz1
        have hpz := (ih n2 (by omega)).2 z2 sm um s' u' hsm h2 hz2
        exact ⟨sm, um, hsm, hz1, ⟨hsm, hok1⟩, hpz⟩
      cases z with
      | r1 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA S7.R_nil.isA (S7.R_nil.buf ++ remBits (zremShape .r1)) =
              .need .R_1 [] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; exact Or.inl rfl
        · have hev : evalRA S7.R_1.isA (S7.R_1.buf ++ remBits (zremShape .r1)) =
              .need .R_11 [] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; exact Or.inr rfl
        · exact False.elim (zrem_need_strict_false (s1 := .R_111) (p1 := [])
            (by decide) (by decide) hr heq)
        · exact False.elim (zrem_need_strict_false (s1 := .A_1) (p1 := [])
            (by decide) (by decide) hr heq)
      | r10 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA S7.R_nil.isA (S7.R_nil.buf ++ remBits (zremShape .r10)) =
              .need .A_nil [] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; rfl
        · exact False.elim (zrem_need_strict_false (s1 := .R_nil) (p1 := [.T2])
            (by decide) (by decide) hr heq)
        · exact False.elim (zrem_need_strict_false (s1 := .R_1110) (p1 := [])
            (by decide) (by decide) hr heq)
        · exact False.elim (zrem_need_strict_false (s1 := .R_nil) (p1 := [.T0])
            (by decide) (by decide) hr heq)
      | r1010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA S7.R_nil.isA (S7.R_nil.buf ++ remBits (zremShape .r1010)) =
              .need .R_nil [.T0] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
        · have hev : evalRA S7.R_1.isA (S7.R_1.buf ++ remBits (zremShape .r1010)) =
              .need .A_nil [.T2] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; exact Or.inr rfl
        · exact False.elim (zrem_strict_drop_false (p1 := [.T0]) (r2 := .r00)
            (by decide) (by decide) hr heq)
        · have hev : evalRA S7.A_nil.isA (S7.A_nil.buf ++ remBits (zremShape .r1010)) =
              .need .A_nil [.T0] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; exact Or.inr rfl
      | r100 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA S7.R_nil.isA (S7.R_nil.buf ++ remBits (zremShape .r100)) =
              .need .R_nil [.T2] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, _, _, _, hpz⟩ :=
            chain_zrem (p1 := [.T2]) (z2 := .r1) (by decide) (by decide)
          exact Or.inr hpz
        · exact False.elim (zrem_need_strict_false (s1 := .R_nil) (p1 := [.T3])
            (by decide) (by decide) hr heq)
        · obtain ⟨_, _, _, _, _, hpz⟩ :=
            chain_zrem (p1 := [.T0]) (z2 := .r1) (by decide) (by decide)
          exact Or.inr hpz
      | r000 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨sm, um, _, _, ⟨_, hok1⟩, hpz⟩ :=
            chain_zrem (p1 := []) (z2 := .r100) (by decide) (by decide)
          rcases hpz with ⟨rfl, rfl, rfl⟩ | h11
          · exact Or.inl ⟨rfl, rfl, by simpa [tvFull] using hok1 rfl⟩
          · exact Or.inr (Or.inl h11)
        · obtain ⟨_, _, _, _, _, hpz⟩ :=
            chain_zrem (p1 := [.T2]) (z2 := .r1) (by decide) (by decide)
          exact Or.inr (Or.inl hpz)
        · exact False.elim (zrem_strict_drop_false (p1 := [.T2]) (r2 := .r10)
            (by decide) (by decide) hr heq)
        · obtain ⟨_, _, _, _, _, hpz⟩ :=
            chain_zrem (p1 := [.T2]) (z2 := .r10) (by decide) (by decide)
          exact Or.inr (Or.inr hpz)

/-! ### Checkpoint Reachability & Blank-Tape Shield Termination -/

private theorem listBlank_mk_eq (xs : List (Fin 2)) : ListBlank.mk xs = xs +> default := by
  induction xs with
  | nil => exact ListBlank.mk_nil
  | cons a xs ih => rw [← ListBlank.cons_mk, ih]; rfl

private theorem exists_list_rep (w : ListBlank (Fin 2)) : ∃ xs : List (Fin 2), w = xs +> default :=
  ListBlank.induction_on w (fun xs => ⟨xs, listBlank_mk_eq xs⟩)

private theorem s7_on_default (stk : List OdomTok) (s : S7) (u : List ShieldTok) :
    ∃ u_end : List ShieldTok,
      (evalShield stk s.mode u (s.buf +> default) = evalShield stk .R u_end default ∨
        (evalShield stk s.mode u (s.buf +> default)) [target_tm]⊢⁺
          evalShield stk .R u_end default) ∧
      (s = .R_nil → u_end = u) ∧
      (s ≠ .R_nil → count34 u_end < count34 u + cred2 s) := by
  cases s with
  | R_nil =>
    exact ⟨u, Or.inl rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩
  | R_1 =>
    refine ⟨.T2 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count34, is34, cred2, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h1 := step_RS_10 stk u default; rw [ListBlank.cons_zero_default] at h1
    have h2 := step_AS_0 stk u default; rw [ListBlank.cons_zero_default] at h2
    exact ReachesPlus.trans h1 h2
  | R_11 =>
    refine ⟨.T2 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count34, is34, cred2, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_RS_110 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | R_111 =>
    refine ⟨.T3 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count34, is34, cred2, ↓reduceIte]; omega)⟩
    have h := step_RS_11100 stk u default;
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default] at h; exact h
  | R_1110 =>
    refine ⟨.T3 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count34, is34, cred2, ↓reduceIte]; omega)⟩
    have h := step_RS_11100 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | A_nil =>
    refine ⟨.T2 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count34, is34, cred2, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_AS_0 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | A_1 =>
    refine ⟨.T0 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count34, is34, cred2, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_AS_10 stk u default; rw [ListBlank.cons_zero_default] at h; exact h

private theorem reach_checkpoint (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok) (w :
  ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk m u w) ∨
      ∃ u', evalShield stk m u w = evalShield stk .R u' default ∨
        (evalShield stk m u w) [target_tm]⊢⁺ evalShield stk .R u' default := by
  obtain ⟨xs, rfl⟩ := exists_list_rep w
  obtain ⟨n, out, hr⟩ := runSteps_exists m u xs
  have hsnd := runSteps_sound stk n m u xs out hr default
  cases out with
  | exit _ => exact Or.inl hsnd
  | halt => exact Or.inl hsnd
  | need s' u' =>
    dsimp only [BufDoneSpec] at hsnd
    obtain ⟨u_end, hdef, _, _⟩ := s7_on_default stk s' u'
    exact Or.inr ⟨u_end, eq_or_plus_trans hsnd hdef⟩

private theorem blank_RS_done_tv (stk : List OdomTok) (C : Nat)
    (ihC : ∀ c < C, ∀ u, count34 u = c → ShieldDone stk (evalShield stk .R u default))
    (V : Nat) :
    ∀ u, count34 u = C → tvFull u ≤ V → ShieldDone stk (evalShield stk .R u default) := by
  induction V using Nat.strong_induction_on with
  | h V ihV =>
    intro u hC hV
    have hstep0 : (evalShield stk .R u default) [target_tm]⊢⁺
        evalShield stk .L u ([1, 0, 0] +> default) := by
      have h := step_RS_0 stk u default
      rw [ListBlank.cons_zero_default] at h
      have hz : ((1 : Fin 2) >> default) = ([1, 0, 0] +> default) := by
        simp [ListBlank.append, ListBlank.cons_zero_default]
      rwa [hz] at h
    obtain ⟨n, out, hr⟩ := runSteps_exists .L u ([] ++ remBits (zremShape .r100))
    have hsnd := runSteps_sound stk n .L u ([1, 0, 0]) out hr default
    cases out with
    | exit _ => exact hsnd.step_plus hstep0
    | halt => exact hsnd.step_plus hstep0
    | need s2 u2 =>
      dsimp only [BufDoneSpec] at hsnd
      obtain ⟨n1, n2, s1, u1, _, h1, h2⟩ := runSteps_split hr
      have b1 := runL_bound h1
      have b2 := rem_bound h2
      simp only [zremShape, remCost] at b2
      obtain ⟨u_end, hdef, hnil, hne⟩ := s7_on_default stk s2 u2
      have hreach : (evalShield stk .R u default) [target_tm]⊢⁺
          evalShield stk .R u_end default := by
        have h12 := eq_or_plus_trans hsnd hdef
        rcases h12 with heq | hp
        · rwa [heq] at hstep0
        · exact ReachesPlus.trans hstep0 hp
      cases hs2b : decide (s2 = .R_nil) with
      | true =>
        have hs2 : s2 = .R_nil := of_decide_eq_true hs2b
        subst hs2
        rw [hnil rfl] at hreach
        simp at b2
        rcases (by omega : count34 u2 < C ∨ ¬(count34 u2 < C)) with hltC | hgeC
        · exact (ihC (count34 u2) hltC u2 rfl).step_plus hreach
        · have heqC : count34 u2 = C := by omega
          have hz1 : count34 u1 + cred2 s1 = count34 u := by omega
          have hz2 : count34 u2 + cred2 S7.R_nil =
              count34 u1 + cred2 s1 + remCost (zremShape .r100) := by
            simp [zremShape, remCost]; omega
          obtain ⟨hs1, hok1⟩ := (zdrop_mutual n1).1 u s1 u1 h1 hz1
          have hpz := (zdrop_mutual n2).2 .r100 s1 u1 .R_nil u2 hs1 h2 hz2
          rcases hpz with ⟨rfl, _, rfl⟩ | (hbad | hbad)
          · have htv : tvFull (.T2 :: u1) < tvFull u := by
              simpa [tvFull] using hok1 rfl
            exact (ihV (tvFull (.T2 :: u1)) (by omega) (.T2 :: u1) heqC (Nat.le_refl _)).step_plus
              hreach
          · cases hbad
          · cases hbad
      | false =>
        have hs2 : s2 ≠ .R_nil := of_decide_eq_false hs2b
        have hltC : count34 u_end < C := by
          have := hne hs2; omega
        exact (ihC (count34 u_end) hltC u_end rfl).step_plus hreach

private theorem blank_RS_done_c (stk : List OdomTok) (C : Nat) :
    ∀ u, count34 u = C → ShieldDone stk (evalShield stk .R u default) := by
  induction C using Nat.strong_induction_on with
  | h C ihC =>
    intro u hC
    exact blank_RS_done_tv stk C ihC (tvFull u) u hC (Nat.le_refl _)

private theorem shield_terminates (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok) (w :
  ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk m u w) := by
  rcases reach_checkpoint stk m u w with hdone | ⟨u', hreach⟩
  · exact hdone
  · exact (blank_RS_done_c stk (count34 u') u' rfl).step_eq_or_plus hreach

private theorem step_R_11100_shielded (stk : List OdomTok) (w : ListBlank (Fin 2)) :
    (∃ w', (cfg_R stk ((1 : Fin 2) >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺ cfg_L stk w') ∨
    (∃ cfg', ((cfg_R stk ((1 : Fin 2) >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone) := by
  have henter := step_R_11100_enter stk w
  rcases shield_terminates stk .R [.T3] w with ⟨w', heq | hp⟩ | ⟨cfg', hp, hnone⟩
  · rw [heq] at henter; exact Or.inl ⟨w', henter⟩
  · exact Or.inl ⟨w', ReachesPlus.trans henter hp⟩
  · exact Or.inr ⟨cfg', ReachesPlus.trans henter hp, hnone⟩

private theorem step_R_partition (l : List OdomTok) (w : ListBlank (Fin 2)) :
    (∃ t w', (cfg_R l w) [target_tm]⊢⁺ cfg_R (t :: l) w') ∨
    (∃ w', (cfg_R l w) [target_tm]⊢⁺ cfg_L l w') ∨
    (∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) := by
  rcases fin2_cases w.head with h0 | h1
  · have hw0 : w = (0 : Fin 2) >> w.tail := by
      conv_lhs => rw [← ListBlank.cons_head_tail w, h0]
    rw [hw0]
    exact Or.inr (Or.inl ⟨(1 : Fin 2) >> w.tail, step_R_0 l w.tail⟩)
  · rcases fin2_cases w.tail.head with h10 | h11
    · rcases fin2_cases w.tail.tail.head with h100 | h101
      · have hw : w = (1 : Fin 2) >> 0 >> 0 >> w.tail.tail.tail := by
          conv_lhs =>
            rw [← ListBlank.cons_head_tail w, h1,
                ← ListBlank.cons_head_tail w.tail, h10,
                ← ListBlank.cons_head_tail w.tail.tail, h100]
        rw [hw]
        exact Or.inl ⟨.L2, w.tail.tail.tail, step_R_100 l w.tail.tail.tail⟩
      · rcases fin2_cases w.tail.tail.tail.head with h1010 | h1011
        · have hw : w = (1 : Fin 2) >> 0 >> 1 >> 0 >> w.tail.tail.tail.tail := by
            conv_lhs =>
              rw [← ListBlank.cons_head_tail w, h1,
                  ← ListBlank.cons_head_tail w.tail, h10,
                  ← ListBlank.cons_head_tail w.tail.tail, h101,
                  ← ListBlank.cons_head_tail w.tail.tail.tail, h1010]
          rw [hw]
          exact Or.inl ⟨.L0, w.tail.tail.tail.tail, step_R_1010 l w.tail.tail.tail.tail⟩
        · have hw : w = (1 : Fin 2) >> 0 >> 1 >> 1 >> w.tail.tail.tail.tail := by
            conv_lhs =>
              rw [← ListBlank.cons_head_tail w, h1,
                  ← ListBlank.cons_head_tail w.tail, h10,
                  ← ListBlank.cons_head_tail w.tail.tail, h101,
                  ← ListBlank.cons_head_tail w.tail.tail.tail, h1011]
          rw [hw]
          exact Or.inl ⟨.L2, (0 : Fin 2) >> w.tail.tail.tail.tail,
            step_R_1011 l w.tail.tail.tail.tail⟩
    · rcases fin2_cases w.tail.tail.head with h110 | h111
      · have hw : w = (1 : Fin 2) >> 1 >> 0 >> w.tail.tail.tail := by
          conv_lhs =>
            rw [← ListBlank.cons_head_tail w, h1,
                ← ListBlank.cons_head_tail w.tail, h11,
                ← ListBlank.cons_head_tail w.tail.tail, h110]
        rw [hw]
        exact Or.inl ⟨.L2, w.tail.tail.tail, step_R_110 l w.tail.tail.tail⟩
      · rcases fin2_cases w.tail.tail.tail.head with h1110 | h1111
        · rcases fin2_cases w.tail.tail.tail.tail.head with h11100 | h11101
          · have hw : w = (1 : Fin 2) >> 1 >> 1 >> 0 >> 0 >> w.tail.tail.tail.tail.tail := by
              conv_lhs =>
                rw [← ListBlank.cons_head_tail w, h1,
                    ← ListBlank.cons_head_tail w.tail, h11,
                    ← ListBlank.cons_head_tail w.tail.tail, h111,
                    ← ListBlank.cons_head_tail w.tail.tail.tail, h1110,
                    ← ListBlank.cons_head_tail w.tail.tail.tail.tail, h11100]
            rw [hw]
            exact Or.inr (step_R_11100_shielded l w.tail.tail.tail.tail.tail)
          · have hw : w = (1 : Fin 2) >> 1 >> 1 >> 0 >> 1 >> w.tail.tail.tail.tail.tail := by
              conv_lhs =>
                rw [← ListBlank.cons_head_tail w, h1,
                    ← ListBlank.cons_head_tail w.tail, h11,
                    ← ListBlank.cons_head_tail w.tail.tail, h111,
                    ← ListBlank.cons_head_tail w.tail.tail.tail, h1110,
                    ← ListBlank.cons_head_tail w.tail.tail.tail.tail, h11101]
            rw [hw]
            exact Or.inl ⟨.L1, (0 : Fin 2) >> w.tail.tail.tail.tail.tail,
              step_R_11101 l w.tail.tail.tail.tail.tail⟩
        · have hw : w = (1 : Fin 2) >> 1 >> 1 >> 1 >> w.tail.tail.tail.tail := by
            conv_lhs =>
              rw [← ListBlank.cons_head_tail w, h1,
                  ← ListBlank.cons_head_tail w.tail, h11,
                  ← ListBlank.cons_head_tail w.tail.tail, h111,
                  ← ListBlank.cons_head_tail w.tail.tail.tail, h1111]
          rw [hw]
          exact Or.inr (Or.inr (step_R_1111_halt l w.tail.tail.tail.tail))

private theorem step_R_closed (l : List OdomTok) (w : ListBlank (Fin 2)) :
    ∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧
      (IsInOdomSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases step_R_partition l w with ⟨t, w', hpush⟩ | ⟨w', hrefl⟩ | ⟨cfg_halt, hhalt, hnone⟩
  · exact ⟨cfg_R (t :: l) w', hpush, Or.inl ⟨t :: l, w', rfl⟩⟩
  · exact ⟨cfg_R (stepL_state l w').1 (stepL_state l w').2,
      ReachesPlus.trans hrefl (stepL_state_sound l w'),
      Or.inl ⟨(stepL_state l w').1, (stepL_state l w').2, rfl⟩⟩
  · exact ⟨cfg_halt, hhalt, Or.inr hnone⟩

private theorem step_init_nontrivial :
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L0] ((0 : Fin 2) >> 1 >> 0 >> 1 >> default) := by
  have h0 : (init []) [target_tm]⊢⁺ cfg_R [] default := step_init
  have h1 : (cfg_R [] default) [target_tm]⊢⁺ cfg_L [] ((1 : Fin 2) >> default) := by
    have h := step_R_0 [] default; rwa [ListBlank.cons_zero_default] at h
  have h2 := step_L_nil ((1 : Fin 2) >> default)
  have h3 : (cfg_R [] ((1 : Fin 2) >> 0 >> 1 >> default)) [target_tm]⊢⁺ cfg_R [.L0] default := by
    have h := step_R_1010 [] default; rwa [ListBlank.cons_zero_default] at h
  have h4 : (cfg_R [.L0] default) [target_tm]⊢⁺ cfg_L [.L0] ((1 : Fin 2) >> default) := by
    have h := step_R_0 [.L0] default; rwa [ListBlank.cons_zero_default] at h
  have h5 := step_L_L0 [] ((1 : Fin 2) >> default)
  have h6 : (cfg_R [.L1] ((1 : Fin 2) >> default)) [target_tm]⊢⁺ cfg_R [.L2, .L1] default := by
    have h := step_R_100 [.L1] default;
      rwa [ListBlank.cons_zero_default, ListBlank.cons_zero_default] at h
  have h7 : (cfg_R [.L2, .L1] default) [target_tm]⊢⁺ cfg_L [.L2, .L1] ((1 : Fin 2) >> default) := by
    have h := step_R_0 [.L2, .L1] default; rwa [ListBlank.cons_zero_default] at h
  have h8 : (cfg_L [.L2, .L1] ((1 : Fin 2) >> default)) [target_tm]⊢⁺
      cfg_R [] ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> 0 >> 0 >> 1 >> default) :=
    run_drain [.L2, .L1] ((1 : Fin 2) >> default) rfl
  have h9 := step_R_1010 [] ((1 : Fin 2) >> 0 >> 0 >> 0 >> 0 >> 1 >> default)
  have h10 := step_R_100 [.L0] ((0 : Fin 2) >> 0 >> 1 >> default)
  have h11 := step_R_0 [.L2, .L0] ((0 : Fin 2) >> 1 >> default)
  have h12 : (cfg_L [.L2, .L0] ((1 : Fin 2) >> 0 >> 1 >> default)) [target_tm]⊢⁺
      cfg_R [] ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> 1 >> 0 >> 1 >> default) :=
    run_drain [.L2, .L0] ((1 : Fin 2) >> 0 >> 1 >> default) rfl
  have h13 := step_R_1010 [] ((1 : Fin 2) >> 0 >> 1 >> 0 >> 0 >> 1 >> 0 >> 1 >> default)
  have h14 := step_R_1010 [.L0] ((0 : Fin 2) >> 1 >> 0 >> 1 >> default)
  exact ReachesPlus.trans h0 (ReachesPlus.trans h1 (ReachesPlus.trans h2 (ReachesPlus.trans h3
    (ReachesPlus.trans h4 (ReachesPlus.trans h5 (ReachesPlus.trans h6
    (ReachesPlus.trans h7 (ReachesPlus.trans h8 (ReachesPlus.trans h9 (ReachesPlus.trans h10
      (ReachesPlus.trans h11 (ReachesPlus.trans h12 (ReachesPlus.trans h13 h14)))))))))))))

end Exploratory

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
  refine ⟨OdomTok, .leftOdom, state_R, 0, [0], [0], [1], odomWord, encOdom, cap, dec,
    (fun _ => []), drain, IsInOdomSystem, ?_, ?_, ?_, rfl, ?_, encOdom_non_surjective, rfl, ?_,
    length_dec, cap_dec, runHL_dec, (fun stk _ => drain_ne_nil stk), run_drain,
    step_R_0, step_R_partition, (fun _ => Iff.rfl),
    ⟨[.L0, .L0], (0 : Fin 2) >> 1 >> 0 >> 1 >> default, step_init_nontrivial, by decide, by decide⟩,
    step_R_closed⟩
  · refine ⟨[.L0, .L1, .L2], by decide, by decide, ?_⟩
    intro t; cases t <;> decide
  · decide
  · intro t; cases t <;> decide
  · intro t stk; rfl
  · refine ⟨.L0, .L1, .L2, 2, [1, 0, 1, 0], [1, 0, 0],
      by decide, by decide, by decide, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
      step_R_1010, step_R_100⟩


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

end BusyBeaver.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH
