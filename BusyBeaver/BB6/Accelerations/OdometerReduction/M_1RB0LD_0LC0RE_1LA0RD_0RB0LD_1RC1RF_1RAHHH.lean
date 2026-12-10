/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`

Formal `HasOdometerReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`.
-/

@[expose] public section

namespace BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH

open Mathlib Relation Nat Turing BusyBeaver

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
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
  evalOdomR .leftOdom (state_R l) [1, 0] (encOdom l) r

@[simp] private def cfg_L (l : List OdomTok) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  evalOdomL .leftOdom 0 [1, 0] (encOdom l) r

private def IsInOdomSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ stk w, cfg = evalOdomR .leftOdom (state_R stk) [1, 0] (encOdom stk) w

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

private theorem step_R_11 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 1 >> r)) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> 0 >> r) := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, ListBlank.append]; bb_steps

private theorem step_R_1010 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_R l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r := by
  simp only [cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_L_L0 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, encOdom, odomWord, ListBlank.append];
    bb_steps

private theorem step_L_L1 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r) := by
  simp only [cfg_L, evalOdomL, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_L_L2 (l : List OdomTok) (r : ListBlank (Fin 2)) :
    (cfg_L (.L2 :: l) r) [target_tm]⊢⁺ cfg_L l ((0 : Fin 2) >> 1 >> 0 >> r) := by
  simp only [cfg_L, evalOdomL, encOdom, odomWord, ListBlank.append]; bb_steps

private theorem step_L_nil (r : ListBlank (Fin 2)) :
    (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] ((1 : Fin 2) >> 0 >> r) := by
  simp only [cfg_L, cfg_R, state_R, evalOdomL, evalOdomR, encOdom, ListBlank.append]; bb_steps

@[simp]
private def cap : List OdomTok → Nat
  | [] => 0
  | .L0 :: l => 2 * cap l + 1
  | .L1 :: l => 2 * cap l
  | .L2 :: l => cap l / 3

@[simp]
private def dec_fuel : Nat → List OdomTok → List OdomTok
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, .L0 :: l => .L1 :: l
  | n + 1, .L1 :: l => .L0 :: dec_fuel n l
  | n + 1, .L2 :: l => .L2 :: dec_fuel n (dec_fuel n (dec_fuel n l))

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

@[simp] private theorem dec_nil : dec [] = [] := rfl
@[simp] private theorem dec_L0 (l : List OdomTok) : dec (.L0 :: l) = .L1 :: l := rfl
@[simp] private theorem dec_L1 (l : List OdomTok) : dec (.L1 :: l) = .L0 :: dec l := rfl
@[simp] private theorem dec_L2 (l : List OdomTok) : dec (.L2 :: l) = .L2 :: dec (dec (dec l)) := by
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
        have h1 : cap l ≥ 3 := by omega
        have ih1 := ih l hlen (by omega)
        have hlen1 : (dec l).length ≤ n := by rw [length_dec]; exact hlen
        have ih2 := ih (dec l) hlen1 (by omega)
        have hlen2 : (dec (dec l)).length ≤ n := by rw [length_dec, length_dec]; exact hlen
        have ih3 := ih (dec (dec l)) hlen2 (by omega)
        rw [ih3, ih2, ih1]; omega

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
        have hc3 : cap l ≥ 3 := by omega
        have hdec1 : cap (dec l) = cap l - 1 := cap_dec l (by omega)
        have hdec2 : cap (dec (dec l)) = cap l - 2 := by
          rw [cap_dec (dec l) (by omega), hdec1]; omega
        have hlen1 : (dec l).length ≤ n := by rw [length_dec]; exact hlen
        have hlen2 : (dec (dec l)).length ≤ n := by rw [length_dec]; exact hlen1
        exact ReachesPlus.trans (step_L_L2 l r)
          (ReachesPlus.trans (ih l _ hlen (by omega))
            (ReachesPlus.trans (step_R_0 (dec l) _)
              (ReachesPlus.trans (ih (dec l) _ hlen1 (by omega))
                (ReachesPlus.trans (step_R_11 (dec (dec l)) _)
                  (ReachesPlus.trans (ih (dec (dec l)) _ hlen2 (by omega))
                    (step_R_100 (dec (dec (dec l))) r))))))

private theorem runHL_dec (l : List OdomTok) (r : ListBlank (Fin 2)) (h : cap l ≥ 1) :
    (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r :=
  runHL_dec_aux l.length l r (Nat.le_refl _) h

@[simp]
private def mod3Bits (c : Nat) : List (Fin 2) :=
  if c % 3 = 0 then [0, 1, 0]
  else if c % 3 = 1 then [1, 1, 0]
  else [1, 0, 0]

@[simp]
private def drain : List OdomTok → List (Fin 2)
  | [] => [1, 0]
  | .L0 :: tl => drain tl ++ [1, 0, 1, 0]
  | .L1 :: tl => drain tl ++ [1, 0, 1, 0]
  | .L2 :: tl => drain tl ++ mod3Bits (cap tl)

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
        have hc3 : cap tl ≥ 3 := by omega
        have hdec1' : cap (dec tl) = cap tl - 1 := cap_dec tl (by omega)
        have hdec2 : cap (dec (dec tl)) = cap tl - 2 := by
          rw [cap_dec (dec tl) (by omega), hdec1']; omega
        have hdec3 : cap (dec (dec (dec tl))) = cap tl - 3 := by
          rw [cap_dec (dec (dec tl)) (by omega), hdec2]; omega
        have hlen1 : (dec tl).length ≤ n := by rw [length_dec]; exact hlen
        have hlen2 : (dec (dec tl)).length ≤ n := by rw [length_dec]; exact hlen1
        have ih1 := ih tl hlen (by omega)
        have ih2 := ih (dec tl) hlen1 (by omega)
        have ih3 := ih (dec (dec tl)) hlen2 (by omega)
        have hmod : mod3Bits (cap (dec (dec (dec tl)))) = mod3Bits (cap tl) := by
          simp only [mod3Bits, hdec3]
          have hrem : (cap tl - 3) % 3 = cap tl % 3 := by omega
          rw [hrem]
        rw [ih3, ih2, ih1, hmod]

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
        have hcases : cap tl = 0 ∨ cap tl = 1 ∨ cap tl = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · have hm : mod3Bits (cap tl) = [0, 1, 0] := by simp [mod3Bits, h0]
          rw [hm]
          exact ReachesPlus.trans (step_L_L2 tl w) (ih tl ([0, 1, 0] +> w) hlen h0)
        · have hm : mod3Bits (cap tl) = [1, 1, 0] := by simp [mod3Bits, h1]
          rw [hm]
          have hdec1_cap : cap (dec tl) = 0 := by have := cap_dec tl (by omega); omega
          have hdec1_len : (dec tl).length ≤ n := by rw [length_dec]; exact hlen
          have h_ih := ih (dec tl) ([1, 1, 0] +> w) hdec1_len hdec1_cap
          rw [drain_dec tl (by omega)] at h_ih
          exact ReachesPlus.trans (step_L_L2 tl w)
            (ReachesPlus.trans (runHL_dec tl ((0 : Fin 2) >> 1 >> 0 >> w) (by omega))
              (ReachesPlus.trans (step_R_0 (dec tl) ((1 : Fin 2) >> 0 >> w)) h_ih))
        · have hm : mod3Bits (cap tl) = [1, 0, 0] := by simp [mod3Bits, h2]
          rw [hm]
          have hdec1_cap : cap (dec tl) = 1 := by have := cap_dec tl (by omega); omega
          have hdec2_cap : cap (dec (dec tl)) = 0 := by
            have := cap_dec (dec tl) (by omega); omega
          have hdec1_len : (dec tl).length ≤ n := by rw [length_dec]; exact hlen
          have hdec2_len : (dec (dec tl)).length ≤ n := by rw [length_dec]; exact hdec1_len
          have h_ih := ih (dec (dec tl)) ([1, 0, 0] +> w) hdec2_len hdec2_cap
          rw [drain_dec (dec tl) (by omega), drain_dec tl (by omega)] at h_ih
          exact ReachesPlus.trans (step_L_L2 tl w)
            (ReachesPlus.trans (runHL_dec tl ((0 : Fin 2) >> 1 >> 0 >> w) (by omega))
              (ReachesPlus.trans (step_R_0 (dec tl) ((1 : Fin 2) >> 0 >> w))
                (ReachesPlus.trans (runHL_dec (dec tl) ((1 : Fin 2) >> 1 >> 0 >> w) (by omega))
                  (ReachesPlus.trans (step_R_11 (dec (dec tl)) ((0 : Fin 2) >> w)) h_ih))))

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

/-! ### Shield Resolution (`10110` Excursion) -/

private inductive ShieldTok where
  | T0
  | T1
  | T2
  | T3
  | T4
  | T5
deriving DecidableEq, Repr

@[simp]
private def shieldWord : ShieldTok → List (Fin 2)
  | .T0 => [0, 0, 1, 0]
  | .T1 => [1, 0, 1, 0]
  | .T2 => [1, 1, 0]
  | .T3 => [1, 1, 1, 0]
  | .T4 => [0, 0, 1, 1, 0]
  | .T5 => [1, 0, 1, 1, 0]

@[simp]
private def encShield : List ShieldTok → List OdomTok → ListBlank (Fin 2)
  | [], stk => encOdom (.L0 :: stk)
  | t :: u, stk => shieldWord t +> encShield u stk

private inductive ShieldMode where
  | L
  | R
  | A
deriving DecidableEq, Repr

@[simp]
private def evalShield (stk : List OdomTok) : ShieldMode → List ShieldTok → ListBlank (Fin 2) →
  Cfg (Fin 2) (Fin 6)
  | .L, u, w => (encShield u stk) <{{0}} ([1, 0] +> w)
  | .R, u, w => ([1, 0] +> encShield u stk) {{2}}> w
  | .A, u, w => ([1, 1, 0] +> encShield u stk) {{0}}> w

private def ShieldDone (stk : List OdomTok) (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧
    ((∃ t w', cfg' = cfg_R (t :: stk) w') ∨ (step target_tm cfg').isNone)

private theorem ShieldDone.step_plus {stk : List OdomTok} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : (c₁ [target_tm]⊢⁺ c₂)) (h₂ : ShieldDone stk c₂) : ShieldDone stk c₁ := by
  rcases h₂ with ⟨cfg', h₂, hout⟩
  exact ⟨cfg', ReachesPlus.trans h₁ h₂, hout⟩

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

private theorem step_R_10110_enter (stk : List OdomTok) (w : ListBlank (Fin 2)) :
    (cfg_R stk ((1 : Fin 2) >> 0 >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .A [] w := by
  simp only [cfg_R, state_R, evalOdomR, evalShield, encShield, encOdom, odomWord, ListBlank.append]
  bb_steps

private theorem step_R_10111_halt (stk : List OdomTok) (w : ListBlank (Fin 2)) :
    ∃ cfg', ((cfg_R stk ((1 : Fin 2) >> 0 >> 1 >> 1 >> 1 >> w)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨([1, 0, 0, 0, 1, 0] +> encOdom stk) {{5}}> ((1 : Fin 2) >> w), ?_, isNone_state5_one _ _⟩
  simp only [cfg_R, state_R, evalOdomR, ListBlank.append]; bb_steps

private theorem step_LS_nil (stk : List OdomTok) (w : ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk .L [] w) := by
  refine ⟨cfg_R (.L1 :: stk) w, ?_, Or.inl ⟨.L1, w, rfl⟩⟩
  simp only [evalShield, encShield, cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append]
  bb_steps

private theorem step_RS_10111 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk .R u ((1 : Fin 2) >> 0 >> 1 >> 1 >> 1 >> w)) := by
  refine ⟨([1, 0, 0, 0, 1, 0] +> encShield u stk) {{5}}> ((1 : Fin 2) >> w), ?_,
    Or.inr (isNone_state5_one _ _)⟩
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_AS_0111 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk .A u ((0 : Fin 2) >> 1 >> 1 >> 1 >> w)) := by
  refine ⟨([1, 0, 1, 1, 1, 0] +> encShield u stk) {{5}}> ((1 : Fin 2) >> w), ?_,
    Or.inr (isNone_state5_one _ _)⟩
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_AS_00111 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk .A u ((0 : Fin 2) >> 0 >> 1 >> 1 >> 1 >> w)) := by
  refine ⟨([1, 0, 0, 0, 1, 1, 0] +> encShield u stk) {{5}}> ((1 : Fin 2) >> w), ?_,
    Or.inr (isNone_state5_one _ _)⟩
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
      evalShield stk .L u ([0, 1, 0] +> w) := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_LS_T3 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T3 :: u) w) [target_tm]⊢⁺
      evalShield stk .L u ([0, 0, 1, 0] +> w) := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_LS_T4 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T4 :: u) w) [target_tm]⊢⁺ evalShield stk .R (.T5 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_LS_T5 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .L (.T5 :: u) w) [target_tm]⊢⁺
      evalShield stk .L u ([0, 1, 0, 1, 0] +> w) := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_RS_0 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((0 : Fin 2) >> w)) [target_tm]⊢⁺
      evalShield stk .L u ((1 : Fin 2) >> w) := by
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_RS_11 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 1 >> w)) [target_tm]⊢⁺
      evalShield stk .L u ((1 : Fin 2) >> 0 >> w) := by
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_RS_100 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 0 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T2 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_RS_1010 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 0 >> 1 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T0 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_RS_10110 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .R u ((1 : Fin 2) >> 0 >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .A (.T0 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_1 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((1 : Fin 2) >> w)) [target_tm]⊢⁺
      evalShield stk .L u ((0 : Fin 2) >> 0 >> w) := by
  simp only [evalShield, ListBlank.append]; bb_steps

private theorem step_AS_000 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((0 : Fin 2) >> 0 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T3 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_010 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((0 : Fin 2) >> 1 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T3 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_0010 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((0 : Fin 2) >> 0 >> 1 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .R (.T4 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_0110 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((0 : Fin 2) >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .A (.T3 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

private theorem step_AS_00110 (stk : List OdomTok) (u : List ShieldTok) (w : ListBlank (Fin 2)) :
    (evalShield stk .A u ((0 : Fin 2) >> 0 >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺
      evalShield stk .A (.T4 :: u) w := by
  simp only [evalShield, encShield, shieldWord, ListBlank.append]; bb_steps

/-! ### Finite-Buffer Scanner & Base-1/2 Lyapunov Termination -/

private inductive S12 where
  | R_nil | R_1 | R_10 | R_101 | R_1011
  | A_nil | A_0 | A_00 | A_01 | A_001 | A_011 | A_0011
deriving DecidableEq, Repr

@[simp]
private def S12.isA : S12 → Bool
  | .R_nil | .R_1 | .R_10 | .R_101 | .R_1011 => false
  | _ => true

@[simp]
private def S12.mode (s : S12) : ShieldMode := if s.isA then .A else .R

@[simp]
private def S12.buf : S12 → List (Fin 2)
  | .R_nil => []
  | .R_1 => [1]
  | .R_10 => [1, 0]
  | .R_101 => [1, 0, 1]
  | .R_1011 => [1, 0, 1, 1]
  | .A_nil => []
  | .A_0 => [0]
  | .A_00 => [0, 0]
  | .A_01 => [0, 1]
  | .A_001 => [0, 0, 1]
  | .A_011 => [0, 1, 1]
  | .A_0011 => [0, 0, 1, 1]

private def cred2 : S12 → Nat
  | .R_nil => 0
  | .A_00 | .A_001 | .A_0011 => 2
  | _ => 1

@[simp] private theorem cred2_R_nil : cred2 .R_nil = 0 := rfl
@[simp] private theorem cred2_R_1 : cred2 .R_1 = 1 := rfl
@[simp] private theorem cred2_R_10 : cred2 .R_10 = 1 := rfl
@[simp] private theorem cred2_R_101 : cred2 .R_101 = 1 := rfl
@[simp] private theorem cred2_R_1011 : cred2 .R_1011 = 1 := rfl
@[simp] private theorem cred2_A_nil : cred2 .A_nil = 1 := rfl
@[simp] private theorem cred2_A_0 : cred2 .A_0 = 1 := rfl
@[simp] private theorem cred2_A_00 : cred2 .A_00 = 2 := rfl
@[simp] private theorem cred2_A_01 : cred2 .A_01 = 1 := rfl
@[simp] private theorem cred2_A_001 : cred2 .A_001 = 2 := rfl
@[simp] private theorem cred2_A_011 : cred2 .A_011 = 1 := rfl
@[simp] private theorem cred2_A_0011 : cred2 .A_0011 = 2 := rfl

private inductive StepBufOut where
  | exit (rem : List (Fin 2))
  | halt
  | need (s : S12) (u : List ShieldTok)
  | step (m : ShieldMode) (u : List ShieldTok) (buf : List (Fin 2))
deriving DecidableEq, Repr

private def stepBuf : ShieldMode → List ShieldTok → List (Fin 2) → StepBufOut
  | .L, [], buf => .exit buf
  | .L, .T0 :: tl, buf => .step .R (.T1 :: tl) buf
  | .L, .T1 :: tl, buf => .step .L tl ([1, 0, 1, 0] ++ buf)
  | .L, .T2 :: tl, buf => .step .L tl ([0, 1, 0] ++ buf)
  | .L, .T3 :: tl, buf => .step .L tl ([0, 0, 1, 0] ++ buf)
  | .L, .T4 :: tl, buf => .step .R (.T5 :: tl) buf
  | .L, .T5 :: tl, buf => .step .L tl ([0, 1, 0, 1, 0] ++ buf)
  | .R, u, [] => .need .R_nil u
  | .R, u, b0 :: r0 =>
    if b0 = 0 then .step .L u (1 :: r0)
    else match r0 with
      | [] => .need .R_1 u
      | b1 :: r1 =>
        if b1 = 1 then .step .L u (1 :: 0 :: r1)
        else match r1 with
          | [] => .need .R_10 u
          | b2 :: r2 =>
            if b2 = 0 then .step .R (.T2 :: u) r2
            else match r2 with
              | [] => .need .R_101 u
              | b3 :: r3 =>
                if b3 = 0 then .step .R (.T0 :: u) r3
                else match r3 with
                  | [] => .need .R_1011 u
                  | b4 :: r4 =>
                    if b4 = 0 then .step .A (.T0 :: u) r4
                    else .halt
  | .A, u, [] => .need .A_nil u
  | .A, u, b0 :: r0 =>
    if b0 = 1 then .step .L u (0 :: 0 :: r0)
    else match r0 with
      | [] => .need .A_0 u
      | b1 :: r1 =>
        if b1 = 0 then
          match r1 with
          | [] => .need .A_00 u
          | b2 :: r2 =>
            if b2 = 0 then .step .R (.T3 :: u) r2
            else match r2 with
              | [] => .need .A_001 u
              | b3 :: r3 =>
                if b3 = 0 then .step .R (.T4 :: u) r3
                else match r3 with
                  | [] => .need .A_0011 u
                  | b4 :: r4 =>
                    if b4 = 0 then .step .A (.T4 :: u) r4
                    else .halt
        else
          match r1 with
          | [] => .need .A_01 u
          | b2 :: r2 =>
            if b2 = 0 then .step .R (.T3 :: u) r2
            else match r2 with
              | [] => .need .A_011 u
              | b3 :: r3 =>
                if b3 = 0 then .step .A (.T3 :: u) r3
                else .halt

private inductive BufDone where
  | exit (rem : List (Fin 2))
  | halt
  | need (s : S12) (u : List ShieldTok)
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
    {s' : S12} {u' : List ShieldTok} (h : stepBuf m u buf = .need s' u') :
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
        have hb1' := fin2_eq_zero_of_ne_one hb1; subst hb1'
        rcases r1 with _ | ⟨b2, r2⟩
        · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
        · dsimp at h
          split_ifs at h with hb2
          have hb2' := fin2_eq_one_of_ne_zero hb2; subst hb2'
          rcases r2 with _ | ⟨b3, r3⟩
          · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
          · dsimp at h
            split_ifs at h with hb3
            have hb3' := fin2_eq_one_of_ne_zero hb3; subst hb3'
            rcases r3 with _ | ⟨b4, r4⟩
            · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
            · dsimp at h; split_ifs at h
  | A =>
    rcases buf with _ | ⟨b0, r0⟩
    · simp only [stepBuf] at h; rcases h with ⟨rfl, rfl⟩; simp
    · dsimp [stepBuf] at h
      split_ifs at h with hb0
      have hb0' := fin2_eq_zero_of_ne_one hb0; subst hb0'
      rcases r0 with _ | ⟨b1, r1⟩
      · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
      · dsimp at h
        split_ifs at h with hb1
        · subst hb1
          rcases r1 with _ | ⟨b2, r2⟩
          · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
          · dsimp at h
            split_ifs at h with hb2
            have hb2' := fin2_eq_one_of_ne_zero hb2; subst hb2'
            rcases r2 with _ | ⟨b3, r3⟩
            · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
            · dsimp at h
              split_ifs at h with hb3
              have hb3' := fin2_eq_one_of_ne_zero hb3; subst hb3'
              rcases r3 with _ | ⟨b4, r4⟩
              · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
              · dsimp at h; split_ifs at h
        · have hb1' := fin2_eq_one_of_ne_zero hb1; subst hb1'
          rcases r1 with _ | ⟨b2, r2⟩
          · simp only [] at h; rcases h with ⟨rfl, rfl⟩; simp
          · dsimp at h
            split_ifs at h with hb2
            have hb2' := fin2_eq_one_of_ne_zero hb2; subst hb2'
            rcases r2 with _ | ⟨b3, r3⟩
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
      rcases buf with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, r4⟩⟩⟩⟩⟩ <;>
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
      have := fin2_eq_zero_of_ne_one hb1; subst this
      rcases r1 with _ | ⟨b2, r2⟩; · simp at h
      dsimp at h; split_ifs at h with hb2
      have := fin2_eq_one_of_ne_zero hb2; subst this
      rcases r2 with _ | ⟨b3, r3⟩; · simp at h
      dsimp at h; split_ifs at h with hb3
      have := fin2_eq_one_of_ne_zero hb3; subst this
      rcases r3 with _ | ⟨b4, r4⟩; · simp at h
      dsimp at h; split_ifs at h with hb4
      have := fin2_eq_one_of_ne_zero hb4; subst this
      exact step_RS_10111 stk u (r4 +> w)
    | A =>
      rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at h
      dsimp [stepBuf] at h; split_ifs at h with hb0
      have := fin2_eq_zero_of_ne_one hb0; subst this
      rcases r0 with _ | ⟨b1, r1⟩; · simp at h
      dsimp at h; split_ifs at h with hb1
      · subst hb1
        rcases r1 with _ | ⟨b2, r2⟩; · simp at h
        dsimp at h; split_ifs at h with hb2
        have := fin2_eq_one_of_ne_zero hb2; subst this
        rcases r2 with _ | ⟨b3, r3⟩; · simp at h
        dsimp at h; split_ifs at h with hb3
        have := fin2_eq_one_of_ne_zero hb3; subst this
        rcases r3 with _ | ⟨b4, r4⟩; · simp at h
        dsimp at h; split_ifs at h with hb4
        have := fin2_eq_one_of_ne_zero hb4; subst this
        exact step_AS_00111 stk u (r4 +> w)
      · have := fin2_eq_one_of_ne_zero hb1; subst this
        rcases r1 with _ | ⟨b2, r2⟩; · simp at h
        dsimp at h; split_ifs at h with hb2
        have := fin2_eq_one_of_ne_zero hb2; subst this
        rcases r2 with _ | ⟨b3, r3⟩; · simp at h
        dsimp at h; split_ifs at h with hb3
        have := fin2_eq_one_of_ne_zero hb3; subst this
        exact step_AS_0111 stk u (r3 +> w)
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
        · exact step_LS_T1 stk tl (buf +> w)
        · exact step_LS_T2 stk tl (buf +> w)
        · exact step_LS_T3 stk tl (buf +> w)
        · exact step_LS_T4 stk tl (buf +> w)
        · exact step_LS_T5 stk tl (buf +> w)
    | R =>
      rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at h
      dsimp [stepBuf] at h; split_ifs at h with hb0
      · subst hb0; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_RS_0 stk u (r0 +> w)
      · have := fin2_eq_one_of_ne_zero hb0; subst this
        rcases r0 with _ | ⟨b1, r1⟩; · simp at h
        dsimp at h; split_ifs at h with hb1
        · subst hb1; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact step_RS_11 stk u (r1 +> w)
        · have := fin2_eq_zero_of_ne_one hb1; subst this
          rcases r1 with _ | ⟨b2, r2⟩; · simp at h
          dsimp at h; split_ifs at h with hb2
          · subst hb2; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
            exact step_RS_100 stk u (r2 +> w)
          · have := fin2_eq_one_of_ne_zero hb2; subst this
            rcases r2 with _ | ⟨b3, r3⟩; · simp at h
            dsimp at h; split_ifs at h with hb3
            · subst hb3; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              exact step_RS_1010 stk u (r3 +> w)
            · have := fin2_eq_one_of_ne_zero hb3; subst this
              rcases r3 with _ | ⟨b4, r4⟩; · simp at h
              dsimp at h; split_ifs at h with hb4
              · subst hb4; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                exact step_RS_10110 stk u (r4 +> w)
    | A =>
      rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at h
      dsimp [stepBuf] at h; split_ifs at h with hb0
      · subst hb0; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact step_AS_1 stk u (r0 +> w)
      · have := fin2_eq_zero_of_ne_one hb0; subst this
        rcases r0 with _ | ⟨b1, r1⟩; · simp at h
        dsimp at h; split_ifs at h with hb1
        · subst hb1
          rcases r1 with _ | ⟨b2, r2⟩; · simp at h
          dsimp at h; split_ifs at h with hb2
          · subst hb2; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
            exact step_AS_000 stk u (r2 +> w)
          · have := fin2_eq_one_of_ne_zero hb2; subst this
            rcases r2 with _ | ⟨b3, r3⟩; · simp at h
            dsimp at h; split_ifs at h with hb3
            · subst hb3; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              exact step_AS_0010 stk u (r3 +> w)
            · have := fin2_eq_one_of_ne_zero hb3; subst this
              rcases r3 with _ | ⟨b4, r4⟩; · simp at h
              dsimp at h; split_ifs at h with hb4
              · subst hb4; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                exact step_AS_00110 stk u (r4 +> w)
        · have := fin2_eq_one_of_ne_zero hb1; subst this
          rcases r1 with _ | ⟨b2, r2⟩; · simp at h
          dsimp at h; split_ifs at h with hb2
          · subst hb2; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
            exact step_AS_010 stk u (r2 +> w)
          · have := fin2_eq_one_of_ne_zero hb2; subst this
            rcases r2 with _ | ⟨b3, r3⟩; · simp at h
            dsimp at h; split_ifs at h with hb3
            · subst hb3; simp only [StepBufOut.step.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              exact step_AS_0110 stk u (r3 +> w)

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
    dsimp; split_ifs with hx1
    · rcases r1 with _ | ⟨x2, r2⟩; · trivial
      dsimp; split_ifs with hx2; · rfl
      rcases r2 with _ | ⟨x3, r3⟩; · trivial
      dsimp; split_ifs with hx3; · rfl
      rcases r3 with _ | ⟨x4, r4⟩; · trivial
      dsimp; split_ifs <;> rfl
    · rcases r1 with _ | ⟨x2, r2⟩; · trivial
      dsimp; split_ifs with hx2; · rfl
      rcases r2 with _ | ⟨x3, r3⟩; · trivial
      dsimp; split_ifs <;> rfl

private theorem runSteps_split {n : Nat} {m : ShieldMode} {u : List ShieldTok} {b1 b2 : List (Fin
  2)}
    {s' : S12} {u' : List ShieldTok}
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
  | .T0 | .T1 | .T3 => 4
  | .T2 => 3
  | .T4 | .T5 => 5

@[simp]
private def cells : List ShieldTok → Nat
  | [] => 0
  | t :: tl => lenT t + cells tl

@[simp]
private def offM : ShieldMode → Nat
  | .L | .R => 2
  | .A => 3

@[simp]
private def wT : ShieldTok → Nat
  | .T0 => 294
  | .T1 => 226
  | .T2 => 248
  | .T3 => 180
  | .T4 => 203
  | .T5 => 141

@[simp]
private def wM : ShieldMode → Nat
  | .L => 0
  | .R => 192
  | .A => 248

@[simp]
private def phiU (N : Nat) : List ShieldTok → Nat
  | [] => 0
  | t :: tl => wT t * 2 ^ (N - cells tl) + phiU N tl

@[simp]
private def phiR (pos N : Nat) : List (Fin 2) → Nat
  | [] => 0
  | b :: tl => (if b = 1 then 544 * 2 ^ (N - pos) else 0) + phiR (pos + 1) N tl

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
        have hK : cells tl + 6 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 6)) := Nat.one_le_two_pow
        simp only [phiN, phiU, wT, wM, cells, lenT, offM]
        rw [pow_N_at hK (x := cells tl) (m := 6) (by omega),
            pow_N_at hK (x := 4 + cells tl) (m := 2) (by omega)]; omega
      · refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells tl + 6 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 6)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := 4 + cells tl + 2) (by omega),
            pow_N_at hK (x := cells tl) (m := 6) (by omega),
            pow_N_at hK (x := cells tl + 2) (m := 4) (by omega),
            pow_N_at hK (x := cells tl + 2 + 1 + 1) (m := 2) (by omega),
            pow_N_at hK (x := 4 + cells tl) (m := 2) (by omega)]; omega
      · refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells tl + 5 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 5)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := 3 + cells tl + 2) (by omega),
            pow_N_at hK (x := cells tl) (m := 5) (by omega),
            pow_N_at hK (x := cells tl + 2 + 1) (m := 2) (by omega),
            pow_N_at hK (x := 3 + cells tl) (m := 2) (by omega)]; omega
      · refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells tl + 6 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 6)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := 4 + cells tl + 2) (by omega),
            pow_N_at hK (x := cells tl) (m := 6) (by omega),
            pow_N_at hK (x := cells tl + 2 + 1 + 1) (m := 2) (by omega),
            pow_N_at hK (x := 4 + cells tl) (m := 2) (by omega)]; omega
      · refine ⟨rfl, ?_⟩
        have hK : cells tl + 7 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 7)) := Nat.one_le_two_pow
        simp only [phiN, phiU, wT, wM, cells, lenT, offM]
        rw [pow_N_at hK (x := cells tl) (m := 7) (by omega),
            pow_N_at hK (x := 5 + cells tl) (m := 2) (by omega)]; omega
      · refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
        have hK : cells tl + 7 ≤ N := by simp [cells, lenT, offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells tl + 7)) := Nat.one_le_two_pow
        simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM,
          ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [phiR_pos_congr (p2 := 5 + cells tl + 2) (by omega),
            pow_N_at hK (x := cells tl) (m := 7) (by omega),
            pow_N_at hK (x := cells tl + 2 + 1) (m := 4) (by omega),
            pow_N_at hK (x := cells tl + 2 + 1 + 1 + 1) (m := 2) (by omega),
            pow_N_at hK (x := 5 + cells tl) (m := 2) (by omega)]; omega
  | R =>
    rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at hstep
    dsimp [stepBuf] at hstep; split_ifs at hstep with hb0
    · subst hb0; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      have hK : cells u + 3 ≤ N := by simp [offM] at hN; omega
      have hd : 1 ≤ 2 ^ (N - (cells u + 3)) := Nat.one_le_two_pow
      simp only [phiN, phiR, wM, offM, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
      rw [pow_N_at hK (x := cells u) (m := 3) (by omega),
          pow_N_at hK (x := cells u + 2) (m := 1) (by omega)]; omega
    · have := fin2_eq_one_of_ne_zero hb0; subst this
      rcases r0 with _ | ⟨b1, r1⟩; · simp at hstep
      dsimp at hstep; split_ifs at hstep with hb1
      · subst hb1; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        have hK : cells u + 4 ≤ N := by simp [offM] at hN; omega
        have hd : 1 ≤ 2 ^ (N - (cells u + 4)) := Nat.one_le_two_pow
        simp only [phiN, phiR, wM, offM, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
        rw [pow_N_at hK (x := cells u) (m := 4) (by omega),
            pow_N_at hK (x := cells u + 2) (m := 2) (by omega),
            pow_N_at hK (x := cells u + 2 + 1) (m := 1) (by omega)]; omega
      · have := fin2_eq_zero_of_ne_one hb1; subst this
        rcases r1 with _ | ⟨b2, r2⟩; · simp at hstep
        dsimp at hstep; split_ifs at hstep with hb2
        · subst hb2; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
          have hK : cells u + 5 ≤ N := by simp [offM] at hN; omega
          have hd : 1 ≤ 2 ^ (N - (cells u + 5)) := Nat.one_le_two_pow
          simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
            (by decide : (0 : Fin 2) ≠ 1)]
          rw [phiR_pos_congr (p2 := cells u + 2 + 1 + 1 + 1) (by omega),
              pow_N_at hK (x := cells u) (m := 5) (by omega),
              pow_N_at hK (x := 3 + cells u) (m := 2) (by omega),
              pow_N_at hK (x := cells u + 2) (m := 3) (by omega)]; omega
        · have := fin2_eq_one_of_ne_zero hb2; subst this
          rcases r2 with _ | ⟨b3, r3⟩; · simp at hstep
          dsimp at hstep; split_ifs at hstep with hb3
          · subst hb3; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
            have hK : cells u + 6 ≤ N := by simp [offM] at hN; omega
            have hd : 1 ≤ 2 ^ (N - (cells u + 6)) := Nat.one_le_two_pow
            simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
              (by decide : (0 : Fin 2) ≠ 1)]
            rw [phiR_pos_congr (p2 := cells u + 2 + 1 + 1 + 1 + 1) (by omega),
                pow_N_at hK (x := cells u) (m := 6) (by omega),
                pow_N_at hK (x := 4 + cells u) (m := 2) (by omega),
                pow_N_at hK (x := cells u + 2) (m := 4) (by omega),
                pow_N_at hK (x := cells u + 2 + 1 + 1) (m := 2) (by omega)]; omega
          · have := fin2_eq_one_of_ne_zero hb3; subst this
            rcases r3 with _ | ⟨b4, r4⟩; · simp at hstep
            dsimp at hstep; split_ifs at hstep with hb4
            · subst hb4; simp only [StepBufOut.step.injEq] at hstep;
              rcases hstep with ⟨rfl, rfl, rfl⟩
              refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
              have hK : cells u + 7 ≤ N := by simp [offM] at hN; omega
              have hd : 1 ≤ 2 ^ (N - (cells u + 7)) := Nat.one_le_two_pow
              simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
                (by decide : (0 : Fin 2) ≠ 1)]
              rw [phiR_pos_congr (p2 := cells u + 2 + 1 + 1 + 1 + 1 + 1) (by omega),
                  pow_N_at hK (x := cells u) (m := 7) (by omega),
                  pow_N_at hK (x := 4 + cells u) (m := 3) (by omega),
                  pow_N_at hK (x := cells u + 2) (m := 5) (by omega),
                  pow_N_at hK (x := cells u + 2 + 1 + 1) (m := 3) (by omega),
                  pow_N_at hK (x := cells u + 2 + 1 + 1 + 1) (m := 2) (by omega)]; omega
  | A =>
    rcases buf with _ | ⟨b0, r0⟩; · simp [stepBuf] at hstep
    dsimp [stepBuf] at hstep; split_ifs at hstep with hb0
    · subst hb0; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
      refine ⟨by simp [offM]; omega, ?_⟩
      have hK : cells u + 4 ≤ N := by simp [offM] at hN; omega
      have hd : 1 ≤ 2 ^ (N - (cells u + 4)) := Nat.one_le_two_pow
      simp only [phiN, phiR, wM, offM, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1)]
      rw [phiR_pos_congr (p2 := cells u + 3 + 1) (by omega),
          pow_N_at hK (x := cells u) (m := 4) (by omega),
          pow_N_at hK (x := cells u + 3) (m := 1) (by omega)]; omega
    · have := fin2_eq_zero_of_ne_one hb0; subst this
      rcases r0 with _ | ⟨b1, r1⟩; · simp at hstep
      dsimp at hstep; split_ifs at hstep with hb1
      · subst hb1
        rcases r1 with _ | ⟨b2, r2⟩; · simp at hstep
        dsimp at hstep; split_ifs at hstep with hb2
        · subst hb2; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
          have hK : cells u + 6 ≤ N := by simp [offM] at hN; omega
          have hd : 1 ≤ 2 ^ (N - (cells u + 6)) := Nat.one_le_two_pow
          simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM,
            (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte]
          rw [phiR_pos_congr (p2 := cells u + 3 + 1 + 1 + 1) (by omega),
              pow_N_at hK (x := cells u) (m := 6) (by omega),
              pow_N_at hK (x := 4 + cells u) (m := 2) (by omega)]; omega
        · have := fin2_eq_one_of_ne_zero hb2; subst this
          rcases r2 with _ | ⟨b3, r3⟩; · simp at hstep
          dsimp at hstep; split_ifs at hstep with hb3
          · subst hb3; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
            have hK : cells u + 7 ≤ N := by simp [offM] at hN; omega
            have hd : 1 ≤ 2 ^ (N - (cells u + 7)) := Nat.one_le_two_pow
            simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
              (by decide : (0 : Fin 2) ≠ 1)]
            rw [phiR_pos_congr (p2 := cells u + 3 + 1 + 1 + 1 + 1) (by omega),
                pow_N_at hK (x := cells u) (m := 7) (by omega),
                pow_N_at hK (x := 5 + cells u) (m := 2) (by omega),
                pow_N_at hK (x := cells u + 3 + 1 + 1) (m := 2) (by omega)]; omega
          · have := fin2_eq_one_of_ne_zero hb3; subst this
            rcases r3 with _ | ⟨b4, r4⟩; · simp at hstep
            dsimp at hstep; split_ifs at hstep with hb4
            · subst hb4; simp only [StepBufOut.step.injEq] at hstep;
              rcases hstep with ⟨rfl, rfl, rfl⟩
              refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
              have hK : cells u + 8 ≤ N := by simp [offM] at hN; omega
              have hd : 1 ≤ 2 ^ (N - (cells u + 8)) := Nat.one_le_two_pow
              simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
                (by decide : (0 : Fin 2) ≠ 1)]
              rw [phiR_pos_congr (p2 := cells u + 3 + 1 + 1 + 1 + 1 + 1) (by omega),
                  pow_N_at hK (x := cells u) (m := 8) (by omega),
                  pow_N_at hK (x := 5 + cells u) (m := 3) (by omega),
                  pow_N_at hK (x := cells u + 3 + 1 + 1) (m := 3) (by omega),
                  pow_N_at hK (x := cells u + 3 + 1 + 1 + 1) (m := 2) (by omega)]; omega
      · have := fin2_eq_one_of_ne_zero hb1; subst this
        rcases r1 with _ | ⟨b2, r2⟩; · simp at hstep
        dsimp at hstep; split_ifs at hstep with hb2
        · subst hb2; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
          have hK : cells u + 6 ≤ N := by simp [offM] at hN; omega
          have hd : 1 ≤ 2 ^ (N - (cells u + 6)) := Nat.one_le_two_pow
          simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
            (by decide : (0 : Fin 2) ≠ 1)]
          rw [phiR_pos_congr (p2 := cells u + 3 + 1 + 1 + 1) (by omega),
              pow_N_at hK (x := cells u) (m := 6) (by omega),
              pow_N_at hK (x := 4 + cells u) (m := 2) (by omega),
              pow_N_at hK (x := cells u + 3 + 1) (m := 2) (by omega)]; omega
        · have := fin2_eq_one_of_ne_zero hb2; subst this
          rcases r2 with _ | ⟨b3, r3⟩; · simp at hstep
          dsimp at hstep; split_ifs at hstep with hb3
          · subst hb3; simp only [StepBufOut.step.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨by simp [cells, lenT, offM]; omega, ?_⟩
            have hK : cells u + 7 ≤ N := by simp [offM] at hN; omega
            have hd : 1 ≤ 2 ^ (N - (cells u + 7)) := Nat.one_le_two_pow
            simp only [phiN, phiU, phiR, wT, wM, cells, lenT, offM, ↓reduceIte,
              (by decide : (0 : Fin 2) ≠ 1)]
            rw [phiR_pos_congr (p2 := cells u + 3 + 1 + 1 + 1 + 1) (by omega),
                pow_N_at hK (x := cells u) (m := 7) (by omega),
                pow_N_at hK (x := 4 + cells u) (m := 3) (by omega),
                pow_N_at hK (x := cells u + 3 + 1) (m := 3) (by omega),
                pow_N_at hK (x := cells u + 3 + 1 + 1) (m := 2) (by omega)]; omega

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

/-! ### Deterministic R/A Block Stepper & Remainder Cost Closure -/

@[simp]
private def is45 : ShieldTok → Bool
  | .T4 | .T5 => true
  | _ => false

@[simp]
private def count45 : List ShieldTok → Nat
  | [] => 0
  | t :: tl => (if is45 t then 1 else 0) + count45 tl

private theorem count45_append (xs ys : List ShieldTok) :
    count45 (xs ++ ys) = count45 xs + count45 ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private inductive RAOut where
  | halt
  | need (s : S12) (pushed : List ShieldTok)
  | hitL (pushed : List ShieldTok) (rem : List (Fin 2))
deriving DecidableEq, Repr

private def evalRA_go : Bool → List ShieldTok → List (Fin 2) → RAOut
  | false, p, [] => .need .R_nil p
  | false, p, b0 :: r0 =>
    if b0 = 0 then .hitL p (1 :: r0)
    else match r0 with
      | [] => .need .R_1 p
      | b1 :: r1 =>
        if b1 = 1 then .hitL p (1 :: 0 :: r1)
        else match r1 with
          | [] => .need .R_10 p
          | b2 :: r2 =>
            if b2 = 0 then evalRA_go false (.T2 :: p) r2
            else match r2 with
              | [] => .need .R_101 p
              | b3 :: r3 =>
                if b3 = 0 then evalRA_go false (.T0 :: p) r3
                else match r3 with
                  | [] => .need .R_1011 p
                  | b4 :: r4 =>
                    if b4 = 0 then evalRA_go true (.T0 :: p) r4
                    else .halt
  | true, p, [] => .need .A_nil p
  | true, p, b0 :: r0 =>
    if b0 = 1 then .hitL p (0 :: 0 :: r0)
    else match r0 with
      | [] => .need .A_0 p
      | b1 :: r1 =>
        if b1 = 0 then
          match r1 with
          | [] => .need .A_00 p
          | b2 :: r2 =>
            if b2 = 0 then evalRA_go false (.T3 :: p) r2
            else match r2 with
              | [] => .need .A_001 p
              | b3 :: r3 =>
                if b3 = 0 then evalRA_go false (.T4 :: p) r3
                else match r3 with
                  | [] => .need .A_0011 p
                  | b4 :: r4 =>
                    if b4 = 0 then evalRA_go true (.T4 :: p) r4
                    else .halt
        else
          match r1 with
          | [] => .need .A_01 p
          | b2 :: r2 =>
            if b2 = 0 then evalRA_go false (.T3 :: p) r2
            else match r2 with
              | [] => .need .A_011 p
              | b3 :: r3 =>
                if b3 = 0 then evalRA_go true (.T3 :: p) r3
                else .halt

private def evalRA (isA : Bool) (buf : List (Fin 2)) : RAOut := evalRA_go isA [] buf

private theorem evalRA_go_sound (len : Nat) :
    ∀ (isA : Bool) (p u : List ShieldTok) (buf : List (Fin 2)) (n : Nat) (s' : S12) (u' : List
      ShieldTok),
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
              exact ⟨_, Nat.lt_succ_self _, hr⟩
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
                    · subst hb3;
                      cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, reduceCtorEq,
                      Bool.false_eq_true, ↓reduceIte] at hr;
                      rename_i n1
                      have hsub := ih false (.T0 :: p) u r3 n1 s' u' (by simp at hlen; omega) hr
                      cases he : evalRA_go false (.T0 :: p) r3 with
                      | halt => rw [he] at hsub; exact hsub
                      | need s1 p1 => rw [he] at hsub; exact hsub
                      | hitL p1 rem =>
                        rw [he] at hsub; dsimp only at hsub
                        rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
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
                          have hsub := ih true (.T0 :: p) u r4 n1 s' u' (by simp at hlen; omega) hr
                          cases he : evalRA_go true (.T0 :: p) r4 with
                          | halt => rw [he] at hsub; exact hsub
                          | need s1 p1 => rw [he] at hsub; exact hsub
                          | hitL p1 rem =>
                            rw [he] at hsub; dsimp only at hsub
                            rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                        · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, hb3, hb4,
                          reduceCtorEq,
                          Bool.false_eq_true,
                            ↓reduceIte] at hr; split_ifs at hr; simp only [Option.some.injEq,
                            reduceCtorEq] at hr
    | true =>
      rcases buf with _ | ⟨b0, r0⟩
      · cases n <;> simp only [evalRA_go, runSteps, stepBuf, Option.some.injEq,
        BufDone.need.injEq, reduceCtorEq, ↓reduceIte] at hr ⊢
        exact ⟨hr.1.symm, hr.2.symm⟩
      · rw [evalRA_go.eq_def]; dsimp only
        split_ifs with hb0
        · subst hb0; cases n <;> simp only [runSteps, stepBuf, reduceCtorEq, ↓reduceIte] at hr;
          exact ⟨_, Nat.lt_succ_self _, hr⟩
        · rcases r0 with _ | ⟨b1, r1⟩
          · cases n <;> simp only [runSteps, stepBuf, hb0, Option.some.injEq, BufDone.need.injEq,
            reduceCtorEq, ↓reduceIte] at hr
            exact ⟨hr.1.symm, hr.2.symm⟩
          · dsimp only; split_ifs with hb1
            · subst hb1
              rcases r1 with _ | ⟨b2, r2⟩
              · cases n <;> simp only [runSteps, stepBuf, hb0, Option.some.injEq,
                BufDone.need.injEq, reduceCtorEq, ↓reduceIte] at hr
                exact ⟨hr.1.symm, hr.2.symm⟩
              · dsimp only; split_ifs with hb2
                · subst hb2;
                  cases n <;> simp only [runSteps, stepBuf, hb0, reduceCtorEq, ↓reduceIte] at hr;
                  rename_i n1
                  have hsub := ih false (.T3 :: p) u r2 n1 s' u' (by simp at hlen; omega) hr
                  cases he : evalRA_go false (.T3 :: p) r2 with
                  | halt => rw [he] at hsub; exact hsub
                  | need s1 p1 => rw [he] at hsub; exact hsub
                  | hitL p1 rem =>
                    rw [he] at hsub; dsimp only at hsub
                    rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                · rcases r2 with _ | ⟨b3, r3⟩
                  · cases n <;> simp only [runSteps, stepBuf, hb0, hb2, Option.some.injEq,
                    BufDone.need.injEq, reduceCtorEq, ↓reduceIte] at hr
                    exact ⟨hr.1.symm, hr.2.symm⟩
                  · dsimp only; split_ifs with hb3
                    · subst hb3;
                      cases n <;> simp only [runSteps, stepBuf, hb0, hb2, reduceCtorEq,
                      ↓reduceIte] at hr
                      rename_i n1
                      have hsub := ih false (.T4 :: p) u r3 n1 s' u' (by simp at hlen; omega) hr
                      cases he : evalRA_go false (.T4 :: p) r3 with
                      | halt => rw [he] at hsub; exact hsub
                      | need s1 p1 => rw [he] at hsub; exact hsub
                      | hitL p1 rem =>
                        rw [he] at hsub; dsimp only at hsub
                        rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                    · rcases r3 with _ | ⟨b4, r4⟩
                      · cases n <;> simp only [runSteps, stepBuf, hb0, hb2, hb3,
                        Option.some.injEq, BufDone.need.injEq, reduceCtorEq, ↓reduceIte] at hr
                        exact ⟨hr.1.symm, hr.2.symm⟩
                      · dsimp only; split_ifs with hb4
                        · subst hb4;
                          cases n <;> simp only [runSteps, stepBuf, hb0, hb2, hb3, reduceCtorEq,
                          ↓reduceIte] at hr;
                          rename_i n1
                          have hsub := ih true (.T4 :: p) u r4 n1 s' u' (by simp at hlen; omega) hr
                          cases he : evalRA_go true (.T4 :: p) r4 with
                          | halt => rw [he] at hsub; exact hsub
                          | need s1 p1 => rw [he] at hsub; exact hsub
                          | hitL p1 rem =>
                            rw [he] at hsub; dsimp only at hsub
                            rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                        · cases n <;> simp only [runSteps, stepBuf, hb0, hb2, hb3, hb4,
                          reduceCtorEq,
                          ↓reduceIte] at hr; split_ifs at hr; simp only [Option.some.injEq,
                            reduceCtorEq] at hr
            · rcases r1 with _ | ⟨b2, r2⟩
              · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, Option.some.injEq,
                BufDone.need.injEq, reduceCtorEq, ↓reduceIte] at hr
                exact ⟨hr.1.symm, hr.2.symm⟩
              · dsimp only; split_ifs with hb2
                · subst hb2;
                  cases n <;> simp only [runSteps, stepBuf, hb0, hb1, reduceCtorEq,
                  ↓reduceIte] at hr
                  rename_i n1
                  have hsub := ih false (.T3 :: p) u r2 n1 s' u' (by simp at hlen; omega) hr
                  cases he : evalRA_go false (.T3 :: p) r2 with
                  | halt => rw [he] at hsub; exact hsub
                  | need s1 p1 => rw [he] at hsub; exact hsub
                  | hitL p1 rem =>
                    rw [he] at hsub; dsimp only at hsub
                    rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                · rcases r2 with _ | ⟨b3, r3⟩
                  · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, Option.some.injEq,
                    BufDone.need.injEq, reduceCtorEq, ↓reduceIte] at hr
                    exact ⟨hr.1.symm, hr.2.symm⟩
                  · dsimp only; split_ifs with hb3
                    · subst hb3;
                      cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, reduceCtorEq,
                      ↓reduceIte] at hr
                      rename_i n1
                      have hsub := ih true (.T3 :: p) u r3 n1 s' u' (by simp at hlen; omega) hr
                      cases he : evalRA_go true (.T3 :: p) r3 with
                      | halt => rw [he] at hsub; exact hsub
                      | need s1 p1 => rw [he] at hsub; exact hsub
                      | hitL p1 rem =>
                        rw [he] at hsub; dsimp only at hsub
                        rcases hsub with ⟨nr, hlt, hrun⟩; exact ⟨nr, by omega, hrun⟩
                    · cases n <;> simp only [runSteps, stepBuf, hb0, hb1, hb2, hb3, reduceCtorEq,
                      ↓reduceIte] at hr; split_ifs at hr; simp only [Option.some.injEq,
                        reduceCtorEq] at hr

private theorem evalRA_sound (s : S12) (u : List ShieldTok) (buf : List (Fin 2))
    (n : Nat) (s' : S12) (u' : List ShieldTok)
    (hr : runSteps n s.mode u buf = some (.need s' u')) :
    match evalRA s.isA buf with
    | .halt => False
    | .need s1 p1 => s' = s1 ∧ u' = p1 ++ u
    | .hitL p1 rem => ∃ n_rem < n, runSteps n_rem .L (p1 ++ u) rem = some (.need s' u') :=
  evalRA_go_sound buf.length s.isA [] u buf n s' u' (Nat.le_refl _) hr

private theorem evalRA_go_append_not_need (len : Nat) :
    ∀ (isA : Bool) (p : List ShieldTok) (b1 b2 : List (Fin 2)),
      b1.length ≤ len →
      match evalRA_go isA p b1 with
      | .halt => evalRA_go isA p (b1 ++ b2) = .halt
      | .need _ _ => True
      | .hitL p1 rem => evalRA_go isA p (b1 ++ b2) = .hitL p1 (rem ++ b2) := by
  induction len with
  | zero =>
    intro isA p b1 b2 hlen
    cases b1 with
    | nil => cases isA <;> (rw [evalRA_go.eq_def]; simp)
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro isA p b1 b2 hlen
    cases isA with
    | false =>
      rcases b1 with _ | ⟨x0, r0⟩; · (rw [evalRA_go.eq_def]; simp)
      have h1 := evalRA_go.eq_def false p (x0 :: r0)
      have h2 := evalRA_go.eq_def false p (x0 :: (r0 ++ b2))
      dsimp only at h1 h2
      dsimp only [List.cons_append]; rw [h1, h2]; split_ifs with hx0; · rfl
      rcases r0 with _ | ⟨x1, r1⟩; · simp
      dsimp only [List.cons_append]; split_ifs with hx1; · rfl
      rcases r1 with _ | ⟨x2, r2⟩; · simp
      dsimp only [List.cons_append]; split_ifs with hx2
      · exact ih false (.T2 :: p) r2 b2 (by simp at hlen; omega)
      · rcases r2 with _ | ⟨x3, r3⟩; · simp
        dsimp only [List.cons_append]; split_ifs with hx3
        · exact ih false (.T0 :: p) r3 b2 (by simp at hlen; omega)
        · rcases r3 with _ | ⟨x4, r4⟩; · simp
          dsimp only [List.cons_append]; split_ifs with hx4
          · exact ih true (.T0 :: p) r4 b2 (by simp at hlen; omega)
          · rfl
    | true =>
      rcases b1 with _ | ⟨x0, r0⟩; · (rw [evalRA_go.eq_def]; simp)
      have h1 := evalRA_go.eq_def true p (x0 :: r0)
      have h2 := evalRA_go.eq_def true p (x0 :: (r0 ++ b2))
      dsimp only at h1 h2
      dsimp only [List.cons_append]; rw [h1, h2]; split_ifs with hx0; · rfl
      rcases r0 with _ | ⟨x1, r1⟩; · simp
      dsimp only [List.cons_append]; split_ifs with hx1
      · rcases r1 with _ | ⟨x2, r2⟩; · simp
        dsimp only [List.cons_append]; split_ifs with hx2
        · exact ih false (.T3 :: p) r2 b2 (by simp at hlen; omega)
        · rcases r2 with _ | ⟨x3, r3⟩; · simp
          dsimp only [List.cons_append]; split_ifs with hx3
          · exact ih false (.T4 :: p) r3 b2 (by simp at hlen; omega)
          · rcases r3 with _ | ⟨x4, r4⟩; · simp
            dsimp only [List.cons_append]; split_ifs with hx4
            · exact ih true (.T4 :: p) r4 b2 (by simp at hlen; omega)
            · rfl
      · rcases r1 with _ | ⟨x2, r2⟩; · simp
        dsimp only [List.cons_append]; split_ifs with hx2
        · exact ih false (.T3 :: p) r2 b2 (by simp at hlen; omega)
        · rcases r2 with _ | ⟨x3, r3⟩; · simp
          dsimp only [List.cons_append]; split_ifs with hx3
          · exact ih true (.T3 :: p) r3 b2 (by simp at hlen; omega)
          · rfl

private theorem evalRA_append_not_need (isA : Bool) (b1 b2 : List (Fin 2)) :
    match evalRA isA b1 with
    | .halt => evalRA isA (b1 ++ b2) = .halt
    | .need _ _ => True
    | .hitL p1 rem => evalRA isA (b1 ++ b2) = .hitL p1 (rem ++ b2) :=
  evalRA_go_append_not_need b1.length isA [] b1 b2 (Nat.le_refl _)

private inductive ZSuffix where
  | empty
  | b10
  | b1010
deriving DecidableEq, Repr

@[simp]
private def sfxBits : ZSuffix → List (Fin 2)
  | .empty => []
  | .b10 => [1, 0]
  | .b1010 => [1, 0, 1, 0]

private inductive RemShape where
  | f010
  | f110
  | f01010
  | f11010
  | zrun (lead1 : Bool) (k : Nat) (sfx : ZSuffix)
deriving DecidableEq, Repr

@[simp]
private def remBits : RemShape → List (Fin 2)
  | .f010 => [0, 1, 0]
  | .f110 => [1, 1, 0]
  | .f01010 => [0, 1, 0, 1, 0]
  | .f11010 => [1, 1, 0, 1, 0]
  | .zrun lead1 k sfx =>
      (if lead1 then [1] else []) ++ List.replicate k 0 ++ sfxBits sfx

@[simp]
private def zrunCost (lead1 : Bool) (k : Nat) (sfx : ZSuffix) : Nat :=
  if lead1 then
    match sfx with
    | .b10 => if (k + 1) % 3 = 0 then 1 else 0
    | _ => if (k + 1) % 3 = 0 then 0 else 1
  else
    match sfx with
    | .b10 => if k % 3 = 0 then 1 else 0
    | _ => if k = 0 ∨ (6 ≤ k ∧ k % 3 = 0) then 0 else 1

@[simp]
private def remCost : RemShape → Nat
  | .f010 | .f110 => 0
  | .f01010 | .f11010 => 1
  | .zrun lead1 k sfx => zrunCost lead1 k sfx

private def countZeros : List (Fin 2) → Nat × List (Fin 2)
  | [] => (0, [])
  | b :: tl =>
    if b = 0 then
      let (k, rest) := countZeros tl
      (k + 1, rest)
    else (0, b :: tl)

private def parseRem (xs : List (Fin 2)) : Option RemShape :=
  if xs = [0, 1, 0] then some .f010
  else if xs = [1, 1, 0] then some .f110
  else if xs = [0, 1, 0, 1, 0] then some .f01010
  else if xs = [1, 1, 0, 1, 0] then some .f11010
  else
    let (lead1, body) := match xs with
      | b :: tl => if b = 1 then (true, tl) else (false, xs)
      | [] => (false, [])
    let (k, sfx) := countZeros body
    if sfx = [] then some (.zrun lead1 k .empty)
    else if sfx = [1, 0] then some (.zrun lead1 k .b10)
    else if sfx = [1, 0, 1, 0] then some (.zrun lead1 k .b1010)
    else none

private def finRems : List RemShape :=
  [.f010, .f110, .f01010, .f11010] ++
  ([false, true].flatMap fun l1 =>
    ([0, 1, 2, 3, 4].flatMap fun k =>
      [.empty, .b10, .b1010].map fun sfx => .zrun l1 k sfx))

private def allS12 : List S12 :=
  [.R_nil, .R_1, .R_10, .R_101, .R_1011,
   .A_nil, .A_0, .A_00, .A_01, .A_001, .A_011, .A_0011]

private theorem mem_allS12 (s : S12) : s ∈ allS12 := by cases s <;> decide

private def checkFinPair (s : S12) (r : RemShape) : Bool :=
  if remBits r = [] then true
  else
    match evalRA s.isA (s.buf ++ remBits r) with
    | .halt => true
    | .need s1 p1 => decide (count45 p1 + cred2 s1 ≤ cred2 s + remCost r)
    | .hitL p1 rem =>
      match parseRem rem with
      | none => false
      | some r2 => decide (remBits r2 = rem ∧ remBits r2 ≠ [] ∧
        count45 p1 + remCost r2 ≤ cred2 s + remCost r)

private theorem checkFinPair_all :
    ∀ s ∈ allS12, ∀ r ∈ finRems, checkFinPair s r = true := by decide

private theorem replicate_add_zero (a b : Nat) :
    List.replicate (a + b) (0 : Fin 2) = List.replicate a 0 ++ List.replicate b 0 :=
  List.replicate_add a b 0

private theorem rem_and_runL_bound (n : Nat) :
    (∀ u s' u', runSteps n .L u [] = some (.need s' u') →
      count45 u' + cred2 s' ≤ count45 u) ∧
    (∀ s u r s' u', remBits r ≠ [] →
      runSteps n s.mode u (s.buf ++ remBits r) = some (.need s' u') →
      count45 u' + cred2 s' ≤ count45 u + cred2 s + remCost r) := by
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
          | T4 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩; simp
          | T1 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (.zrun false 0 .b1010)) =
              some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := (ih n1 (by omega)).1 tl s1 u1 h1
            have b2 := (ih n2 (by omega)).2 s1 u1 (.zrun false 0 .b1010) s' u' (by decide) h2
            simp [count45, remCost, zrunCost] at b2 ⊢; omega
          | T2 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits .f010) = some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := (ih n1 (by omega)).1 tl s1 u1 h1
            have b2 := (ih n2 (by omega)).2 s1 u1 .f010 s' u' (by decide) h2
            simp [count45, remCost] at b2 ⊢; omega
          | T3 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (.zrun false 2 .b10)) =
              some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := (ih n1 (by omega)).1 tl s1 u1 h1
            have b2 := (ih n2 (by omega)).2 s1 u1 (.zrun false 2 .b10) s' u' (by decide) h2
            simp [count45, remCost, zrunCost] at b2 ⊢; omega
          | T5 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits .f01010) = some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := (ih n1 (by omega)).1 tl s1 u1 h1
            have b2 := (ih n2 (by omega)).2 s1 u1 .f01010 s' u' (by decide) h2
            simp [count45, remCost] at b2 ⊢; omega
    · intro s u r s' u' hne hr
      have handle_fin : r ∈ finRems → count45 u' + cred2 s' ≤ count45 u + cred2 s + remCost r := by
        intro hmem
        have hchk := checkFinPair_all s (mem_allS12 s) r hmem
        unfold checkFinPair at hchk
        rw [ite_eq_right hne] at hchk
        have hsnd := evalRA_sound s u (s.buf ++ remBits r) n s' u' hr
        cases he : evalRA s.isA (s.buf ++ remBits r) with
        | halt =>
          rw [he] at hsnd; exact False.elim hsnd
        | need s1 p1 =>
          rw [he] at hchk hsnd; dsimp only at hchk hsnd
          rcases hsnd with ⟨rfl, rfl⟩
          simp only [decide_eq_true_eq] at hchk
          rw [count45_append]; omega
        | hitL p1 rem =>
          rw [he] at hchk hsnd; dsimp only at hchk hsnd
          cases hp : parseRem rem with
          | none => rw [hp] at hchk; simp at hchk
          | some r2 =>
            rw [hp] at hchk; dsimp only at hchk
            simp only [decide_eq_true_eq] at hchk
            rcases hchk with ⟨hbits, hr2_ne, hcost⟩
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            rw [← hbits] at hrun
            have hrun' : runSteps n_rem .L (p1 ++ u) ([] ++ remBits r2) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 (p1 ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um r2 s' u' hr2_ne h2
            rw [count45_append] at b1; omega
      cases r with
      | f010 => exact handle_fin (by decide)
      | f110 => exact handle_fin (by decide)
      | f01010 => exact handle_fin (by decide)
      | f11010 => exact handle_fin (by decide)
      | zrun lead1 k sfx =>
        by_cases hk : k < 5
        · have hmem : RemShape.zrun lead1 k sfx ∈ finRems := by
            have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
            rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> cases lead1 <;> cases sfx <;> decide
          exact handle_fin hmem
        · obtain ⟨k0, rfl⟩ : ∃ k0, k = 5 + k0 := ⟨k - 5, by omega⟩
          let front := s.buf ++ (if lead1 then [1] else []) ++ List.replicate 5 (0 : Fin 2)
          let tail := List.replicate k0 (0 : Fin 2) ++ sfxBits sfx
          have hbuf_eq : s.buf ++ remBits (.zrun lead1 (5 + k0) sfx) = front ++ tail := by
            simp only [front, tail, remBits, replicate_add_zero, List.append_assoc]
          have hsnd := evalRA_sound s u (s.buf ++ remBits (.zrun lead1 (5 + k0) sfx)) n s' u' hr
          rw [hbuf_eq] at hsnd
          have hap := evalRA_append_not_need s.isA front tail
          cases lead1 <;> cases s
          · have hfront : evalRA S12.R_nil.isA front = .hitL [] [1, 0, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (4 + k0) sfx) = ([1, 0, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (4 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [] + remCost (.zrun true (4 + k0) sfx) ≤
                cred2 .R_nil + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, cred2_R_nil,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([] ++ u) ([] ++ remBits (.zrun true (4 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (4 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_1.isA front = .hitL [.T2] [1, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (2 + k0) sfx) = ([1, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (2 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T2] + remCost (.zrun true (2 + k0) sfx) ≤
                cred2 .R_1 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_R_1,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T2] ++ u) ([] ++ remBits (.zrun true (2 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T2] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (2 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_10.isA front = .hitL [.T2] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T2] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .R_10 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_R_10,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T2] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T2] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_101.isA front = .hitL [.T0] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T0] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .R_101 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_R_101,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T0] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T0] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_1011.isA front = .hitL [.T3, .T0] [1] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (0 + k0) sfx) = ([1] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (0 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits]
            have hr2_cost : count45 [.T3, .T0] + remCost (.zrun true (0 + k0) sfx) ≤
                cred2 .R_1011 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_R_1011,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3,
              .T0] ++ u) ([] ++ remBits (.zrun true (0 + k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3, .T0] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (0 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_nil.isA front = .hitL [.T3] [1, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (1 + k0) sfx) = ([1,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (1 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T3] + remCost (.zrun true (1 + k0) sfx) ≤
                cred2 .A_nil + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_nil,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3] ++ u) ([] ++ remBits (.zrun true (1 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (1 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_0.isA front = .hitL [.T3] [1, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (2 + k0) sfx) = ([1, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (2 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T3] + remCost (.zrun true (2 + k0) sfx) ≤
                cred2 .A_0 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_0,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3] ++ u) ([] ++ remBits (.zrun true (2 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (2 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_00.isA front = .hitL [.T3] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T3] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .A_00 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_00,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_01.isA front = .hitL [.T3] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T3] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .A_01 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_01,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_001.isA front = .hitL [.T4] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T4] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .A_001 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_001,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T4] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T4] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_011.isA front = .hitL [.T3, .T3] [1] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (0 + k0) sfx) = ([1] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (0 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits]
            have hr2_cost : count45 [.T3, .T3] + remCost (.zrun true (0 + k0) sfx) ≤
                cred2 .A_011 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_011,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3,
              .T3] ++ u) ([] ++ remBits (.zrun true (0 + k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3, .T3] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (0 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_0011.isA front = .hitL [.T3, .T4] [1] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (0 + k0) sfx) = ([1] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (0 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits]
            have hr2_cost : count45 [.T3, .T4] + remCost (.zrun true (0 + k0) sfx) ≤
                cred2 .A_0011 + remCost (.zrun false (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_0011,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3,
              .T4] ++ u) ([] ++ remBits (.zrun true (0 + k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3, .T4] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (0 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_nil.isA front = .hitL [.T2] [1, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (2 + k0) sfx) = ([1, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (2 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T2] + remCost (.zrun true (2 + k0) sfx) ≤
                cred2 .R_nil + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_R_nil,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T2] ++ u) ([] ++ remBits (.zrun true (2 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T2] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (2 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_1.isA front = .hitL [] [1, 0, 0, 0, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (6 + k0) sfx) = ([1, 0, 0, 0, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (6 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [] + remCost (.zrun true (6 + k0) sfx) ≤
                cred2 .R_1 + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, cred2_R_1,
                ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([] ++ u) ([] ++ remBits (.zrun true (6 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (6 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_10.isA front = .hitL [.T0] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T0] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .R_10 + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_R_10,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T0] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T0] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_101.isA front = .hitL [.T3, .T0] [1] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (0 + k0) sfx) = ([1] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (0 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits]
            have hr2_cost : count45 [.T3, .T0] + remCost (.zrun true (0 + k0) sfx) ≤
                cred2 .R_101 + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_R_101,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3,
              .T0] ++ u) ([] ++ remBits (.zrun true (0 + k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3, .T0] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (0 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.R_1011.isA front = .halt := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; exact False.elim hsnd
          · have hfront : evalRA S12.A_nil.isA front = .hitL [] [0, 0, 0, 0, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun false (7 + k0) sfx) = ([0, 0, 0, 0, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                Bool.false_eq_true, List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun false (7 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [] + remCost (.zrun false (7 + k0) sfx) ≤
                cred2 .A_nil + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, cred2_A_nil,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([] ++ u) ([] ++ remBits (.zrun false (7 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun false (7 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_0.isA front = .hitL [.T3] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T3] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .A_0 + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_0,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_00.isA front = .hitL [.T4] [1, 0, 0, 0] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (3 + k0) sfx) = ([1, 0, 0,
              0] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (3 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits, replicate_add_zero, List.replicate]
            have hr2_cost : count45 [.T4] + remCost (.zrun true (3 + k0) sfx) ≤
                cred2 .A_00 + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_00,
                ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T4] ++ u) ([] ++ remBits (.zrun true (3 +
              k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T4] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (3 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_01.isA front = .hitL [.T3, .T3] [1] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (0 + k0) sfx) = ([1] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (0 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits]
            have hr2_cost : count45 [.T3, .T3] + remCost (.zrun true (0 + k0) sfx) ≤
                cred2 .A_01 + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_01,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3,
              .T3] ++ u) ([] ++ remBits (.zrun true (0 + k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3, .T3] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (0 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_001.isA front = .hitL [.T3, .T4] [1] := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; dsimp only at hsnd
            rcases hsnd with ⟨n_rem, hlt, hrun⟩
            have hr2_bits : remBits (.zrun true (0 + k0) sfx) = ([1] : List (Fin 2)) ++ tail := by
              simp only [tail, remBits, replicate_add_zero, List.replicate, ↓reduceIte,
                List.cons_append, List.nil_append]
            rw [← hr2_bits] at hrun
            have hr2_ne : remBits (.zrun true (0 + k0) sfx) ≠ [] := by
              cases sfx <;> simp [remBits]
            have hr2_cost : count45 [.T3, .T4] + remCost (.zrun true (0 + k0) sfx) ≤
                cred2 .A_001 + remCost (.zrun true (5 + k0) sfx) := by
              cases sfx <;> (simp only [remCost, zrunCost, count45, is45, cred2_A_001,
                Bool.false_eq_true, ↓reduceIte]; split_ifs; all_goals omega)
            have hrun' : runSteps n_rem .L ([.T3,
              .T4] ++ u) ([] ++ remBits (.zrun true (0 + k0) sfx)) = some (.need s' u') := hrun
            obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
            have b1 := (ih n1 (by omega)).1 ([.T3, .T4] ++ u) sm um h1
            have b2 := (ih n2 (by omega)).2 sm um (.zrun true (0 + k0) sfx) s' u' hr2_ne h2
            rw [count45_append] at b1; omega
          · have hfront : evalRA S12.A_011.isA front = .halt := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; exact False.elim hsnd
          · have hfront : evalRA S12.A_0011.isA front = .halt := by decide
            rw [hfront] at hap; dsimp only at hap
            rw [hap] at hsnd; exact False.elim hsnd

private theorem runL_bound {n : Nat} {u : List ShieldTok} {s' : S12} {u' : List ShieldTok}
    (h : runSteps n .L u [] = some (.need s' u')) :
    count45 u' + cred2 s' ≤ count45 u :=
  (rem_and_runL_bound n).1 u s' u' h

private theorem rem_bound {n : Nat} {s : S12} {u : List ShieldTok} {r : RemShape}
    {s' : S12} {u' : List ShieldTok} (hne : remBits r ≠ [])
    (h : runSteps n s.mode u (s.buf ++ remBits r) = some (.need s' u')) :
    count45 u' + cred2 s' ≤ count45 u + cred2 s + remCost r :=
  (rem_and_runL_bound n).2 s u r s' u' hne h

/-! ### Zero-Drop Top-Segment Measure (`tvFull`) & Strict Decrease -/

@[simp]
private def potTop : List ShieldTok → Nat
  | [] => 1
  | .T0 :: tl => 2 * potTop tl + 1
  | .T1 :: tl => 2 * potTop tl
  | .T2 :: tl => potTop tl
  | .T3 :: tl => 2 * potTop tl
  | .T4 :: _ => 1
  | .T5 :: _ => 1

@[simp]
private def multTop : List ShieldTok → Nat
  | [] => 1
  | .T4 :: _ => 4
  | .T5 :: _ => 2
  | _ :: tl => multTop tl

private def tvFull (u : List ShieldTok) : Nat :=
  if multTop u = 1 then potTop u else multTop u * (potTop u + 1)

private theorem potTop_pos (u : List ShieldTok) : 1 ≤ potTop u := by
  induction u with
  | nil => decide
  | cons t tl ih => cases t <;> simp [potTop] <;> omega

private theorem multTop_cases (u : List ShieldTok) :
    multTop u = 1 ∧ count45 u = 0 ∨
    (multTop u = 2 ∨ multTop u = 4) ∧ 1 ≤ count45 u := by
  induction u with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons t tl ih =>
    cases t with
    | T4 => right; simp [multTop, count45, is45]
    | T5 => right; simp [multTop, count45, is45]
    | T0 | T1 | T2 | T3 =>
      simp only [multTop, count45, is45, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih

@[simp] private theorem tvFull_T2 (tl : List ShieldTok) : tvFull (.T2 :: tl) = tvFull tl := rfl
@[simp] private theorem tvFull_T4 (tl : List ShieldTok) : tvFull (.T4 :: tl) = 8 := rfl
@[simp] private theorem tvFull_T5 (tl : List ShieldTok) : tvFull (.T5 :: tl) = 4 := rfl

private def StepOk (u u' : List ShieldTok) : Prop :=
  tvFull u' < tvFull u ∧ (multTop u = 4 ∧ multTop u' = 2 → tvFull u' + 4 ≤ tvFull u)

private theorem stepOk_T0 (tl : List ShieldTok) : StepOk (.T0 :: tl) (.T1 :: tl) := by
  have hp := potTop_pos tl
  rcases multTop_cases tl with ⟨hm, _⟩ | ⟨hm | hm, _⟩
  · simp [StepOk, tvFull, potTop, multTop, hm]
  · simp [StepOk, tvFull, potTop, multTop, hm]
  · simp [StepOk, tvFull, potTop, multTop, hm]

private theorem stepOk_T4 (tl : List ShieldTok) : StepOk (.T4 :: tl) (.T5 :: tl) := by
  simp [StepOk, tvFull, multTop]

private theorem stepOk_T1 {tl u1 : List ShieldTok}
    (hc : count45 u1 = count45 tl) (h1 : StepOk tl u1) :
    StepOk (.T1 :: tl) (.T0 :: u1) := by
  have hp0 := potTop_pos tl
  have hp1 := potTop_pos u1
  rcases multTop_cases tl with ⟨hm0, hc0⟩ | ⟨hm0, hc0⟩
  · rcases multTop_cases u1 with ⟨hm1, _⟩ | ⟨_, hc1⟩
    · simp [StepOk, tvFull, potTop, multTop, hm0, hm1] at h1 ⊢; omega
    · omega
  · rcases multTop_cases u1 with ⟨_, hc1⟩ | ⟨hm1, _⟩
    · omega
    · rcases hm0 with hm0 | hm0 <;> rcases hm1 with hm1 | hm1 <;>
        simp [StepOk, tvFull, potTop, multTop, hm0, hm1] at h1 ⊢ <;> omega

private theorem stepOk_T3_R {tl u1 u2 : List ShieldTok}
    (hc1 : count45 u1 = count45 tl) (hc2 : count45 u2 = count45 u1)
    (h1 : StepOk tl u1) (h2 : StepOk u1 u2) :
    StepOk (.T3 :: tl) (.T0 :: u2) := by
  have hp0 := potTop_pos tl
  have hp1 := potTop_pos u1
  have hp2 := potTop_pos u2
  rcases multTop_cases tl with ⟨hm0, hc0⟩ | ⟨hm0, hc0⟩
  · rcases multTop_cases u1 with ⟨hm1, _⟩ | ⟨_, hbad1⟩; · (
      rcases multTop_cases u2 with ⟨hm2, _⟩ | ⟨_, hbad2⟩
      · simp [StepOk, tvFull, potTop, multTop, hm0, hm1, hm2] at h1 h2 ⊢; omega
      · omega)
    · omega
  · rcases multTop_cases u1 with ⟨_, hbad1⟩ | ⟨hm1, _⟩; · omega
    rcases multTop_cases u2 with ⟨_, hbad2⟩ | ⟨hm2, _⟩; · omega
    rcases hm0 with hm0 | hm0 <;> rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2 <;>
      simp [StepOk, tvFull, potTop, multTop, hm0, hm1, hm2] at h1 h2 ⊢ <;> omega

private theorem stepOk_T3_A {tl u1 : List ShieldTok}
    (hc0 : 1 ≤ count45 tl) (htv : 6 ≤ tvFull tl) :
    StepOk (.T3 :: tl) (.T4 :: u1) := by
  have hp0 := potTop_pos tl
  rcases multTop_cases tl with ⟨_, hz⟩ | ⟨hm0 | hm0, _⟩
  · omega
  · simp [StepOk, tvFull, potTop, multTop, hm0] at htv ⊢; omega
  · simp [StepOk, tvFull, potTop, multTop, hm0] at htv ⊢; omega

private theorem stepOk_trans {u0 u1 u2 : List ShieldTok}
    (hc1 : count45 u1 = count45 u0) (hc2 : count45 u2 = count45 u1)
    (h1 : StepOk u0 u1) (h2 : StepOk u1 u2) :
    StepOk u0 u2 := by
  rcases multTop_cases u0 with ⟨hm0, hz0⟩ | ⟨hm0, hp0⟩
  · rcases multTop_cases u1 with ⟨hm1, _⟩ | ⟨_, b1⟩
    · rcases multTop_cases u2 with ⟨hm2, _⟩ | ⟨_, b2⟩
      · simp [StepOk, hm0, hm2] at h1 h2 ⊢; omega
      · omega
    · omega
  · have p0 := potTop_pos u0; have p1 := potTop_pos u1; have p2 := potTop_pos u2
    rcases multTop_cases u1 with ⟨_, b1⟩ | ⟨hm1, _⟩; · omega
    rcases multTop_cases u2 with ⟨_, b2⟩ | ⟨hm2, _⟩; · omega
    rcases hm0 with hm0 | hm0 <;> rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2 <;>
      simp [StepOk, tvFull, hm0, hm1, hm2] at h1 h2 ⊢ <;> omega

private theorem tvFull_ge_six_of_stepOk_pos {tl u1 : List ShieldTok}
    (hc1 : 1 ≤ count45 u1) (hc : count45 u1 = count45 tl) (h1 : StepOk tl u1) :
    6 ≤ tvFull tl := by
  have p0 := potTop_pos tl; have p1 := potTop_pos u1
  rcases multTop_cases tl with ⟨_, hz⟩ | ⟨hm0 | hm0, _⟩; · omega
  all_goals (
    rcases multTop_cases u1 with ⟨_, hz1⟩ | ⟨hm1 | hm1, _⟩; · omega
    all_goals (simp [StepOk, tvFull, hm0, hm1] at h1 ⊢; omega)
  )

private def isS4 (s : S12) : Prop := s = .R_nil ∨ s = .R_1 ∨ s = .R_10 ∨ s = .A_nil

private def PostZL (u : List ShieldTok) (s' : S12) (u' : List ShieldTok) : Prop :=
  isS4 s' ∧ (s' = .R_nil → StepOk u u') ∧ (s' = .A_nil → 6 ≤ tvFull u)

private theorem postZL_R_nil {u u' : List ShieldTok} (h : StepOk u u') : PostZL u .R_nil u' :=
  ⟨Or.inl rfl, (fun _ => h), (fun h0 => nomatch h0)⟩

private theorem postZL_R_1 (u u' : List ShieldTok) : PostZL u .R_1 u' :=
  ⟨Or.inr (Or.inl rfl), (fun h0 => nomatch h0), (fun h0 => nomatch h0)⟩

private theorem postZL_R_10 (u u' : List ShieldTok) : PostZL u .R_10 u' :=
  ⟨Or.inr (Or.inr (Or.inl rfl)), (fun h0 => nomatch h0), (fun h0 => nomatch h0)⟩

private theorem postZL_A_nil {u u' : List ShieldTok} (h : 6 ≤ tvFull u) : PostZL u .A_nil u' :=
  ⟨Or.inr (Or.inr (Or.inr rfl)), (fun h0 => nomatch h0), (fun _ => h)⟩

private inductive ZRem12 where
  | r1 | r0000 | r1000 | r11010 | r01010 | r00010 | r10010
  | r1010 | r100 | r110 | r010 | r0010
deriving DecidableEq, Repr

@[simp]
private def zremShape : ZRem12 → RemShape
  | .r1 => .zrun true 0 .empty
  | .r0000 => .zrun false 4 .empty
  | .r1000 => .zrun true 3 .empty
  | .r11010 => .f11010
  | .r01010 => .f01010
  | .r00010 => .zrun false 3 .b10
  | .r10010 => .zrun true 2 .b10
  | .r1010 => .zrun false 0 .b1010
  | .r100 => .zrun true 2 .empty
  | .r110 => .f110
  | .r010 => .f010
  | .r0010 => .zrun false 2 .b10

private def PostZRem : ZRem12 → S12 → List ShieldTok → S12 → List ShieldTok → Prop
  | .r1, _, _, s', _ => s' = .R_1
  | .r0000, _, _, s', _ => s' = .R_1
  | .r1000, _, _, s', _ => s' = .R_1
  | .r11010, _, _, s', _ => s' = .R_10
  | .r01010, _, _, s', _ => s' = .R_10
  | .r00010, _, _, s', _ => s' = .R_10
  | .r10010, _, _, s', _ => s' = .R_10
  | .r1010, s, u, s', u' => (s = .R_nil ∧ s' = .R_nil ∧ u' = .T0 :: u) ∨ s' = .R_10
  | .r100, s, u, s', u' => (s = .R_nil ∧ s' = .R_nil ∧ u' = .T2 :: u) ∨ s' = .R_1
  | .r110, s, u, s', u' =>
      (s = .R_nil ∧ s' = .R_nil ∧ StepOk u u') ∨ s' = .R_1 ∨ (s = .R_10 ∧ s' = .A_nil)
  | .r010, s, u, s', u' =>
      (s = .R_nil ∧ s' = .R_nil ∧ StepOk u u') ∨
      s' = .R_1 ∨ s' = .R_10 ∨ (s = .R_nil ∧ s' = .A_nil ∧ 1 ≤ count45 u)
  | .r0010, s, u, s', u' =>
      (s = .R_nil ∧ s' = .R_nil ∧ ∃ u2, u' = .T0 :: u2 ∧ count45 u2 = count45 u ∧ StepOk u u2) ∨
      s' = .R_10 ∨ (s = .A_nil ∧ s' = .R_nil ∧ ∃ u2, u' = .T4 :: u2)

private theorem zrem_strict_drop_false {n : Nat} {s s' : S12} {u u' p1 : List ShieldTok}
    {z : ZRem12} {r2 : RemShape}
    (heval : evalRA s.isA (s.buf ++ remBits (zremShape z)) = .hitL p1 (remBits r2))
    (hne : remBits r2 ≠ [])
    (hstrict : count45 p1 + remCost r2 < cred2 s + remCost (zremShape z))
    (hr : runSteps n s.mode u (s.buf ++ remBits (zremShape z)) = some (.need s' u'))
    (heq : count45 u' + cred2 s' = count45 u + cred2 s + remCost (zremShape z)) : False := by
  have hsnd := evalRA_sound s u (s.buf ++ remBits (zremShape z)) n s' u' hr
  rw [heval] at hsnd; dsimp only at hsnd
  rcases hsnd with ⟨nr, _, hrun⟩
  have hrun' : runSteps nr .L (p1 ++ u) ([] ++ remBits r2) = some (.need s' u') := hrun
  obtain ⟨n1, n2, sm, um, _, h1, h2⟩ := runSteps_split hrun'
  have b1 := runL_bound h1
  have b2 := rem_bound hne h2
  rw [count45_append] at b1
  omega

private theorem zrem_need_strict_false {n : Nat} {s s1 s' : S12} {u u' p1 : List ShieldTok}
    {z : ZRem12}
    (heval : evalRA s.isA (s.buf ++ remBits (zremShape z)) = .need s1 p1)
    (hstrict : count45 p1 + cred2 s1 < cred2 s + remCost (zremShape z))
    (hr : runSteps n s.mode u (s.buf ++ remBits (zremShape z)) = some (.need s' u'))
    (heq : count45 u' + cred2 s' = count45 u + cred2 s + remCost (zremShape z)) : False := by
  have hsnd := evalRA_sound s u (s.buf ++ remBits (zremShape z)) n s' u' hr
  rw [heval] at hsnd; dsimp only at hsnd
  rcases hsnd with ⟨rfl, rfl⟩
  rw [count45_append] at heq
  omega

private theorem zdrop_mutual (n : Nat) :
    (∀ u s' u', runSteps n .L u [] = some (.need s' u') →
      count45 u' + cred2 s' = count45 u → PostZL u s' u') ∧
    (∀ z s u s' u', isS4 s →
      runSteps n s.mode u (s.buf ++ remBits (zremShape z)) = some (.need s' u') →
      count45 u' + cred2 s' = count45 u + cred2 s + remCost (zremShape z) →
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
            exact postZL_R_nil (stepOk_T0 tl)
          | T4 =>
            cases n' <;> simp only [runSteps, stepBuf, Option.some.injEq, BufDone.need.injEq,
              reduceCtorEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            exact postZL_R_nil (stepOk_T4 tl)
          | T1 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (zremShape .r1010)) =
              some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := runL_bound h1
            have b2 := rem_bound (r := zremShape .r1010) (by decide) h2
            simp [zremShape, remCost, zrunCost, count45, is45] at b2 heq
            have hz1 : count45 u1 + cred2 s1 = count45 tl := by omega
            have hz2 : count45 u' + cred2 s' = count45 u1 + cred2 s1 +
              remCost (zremShape .r1010) := by
              simp [zremShape, remCost, zrunCost]; omega
            obtain ⟨hs1, hok1, _⟩ := (ih n1 (by omega)).1 tl s1 u1 h1 hz1
            have hpz := (ih n2 (by omega)).2 .r1010 s1 u1 s' u' hs1 h2 hz2
            rcases hpz with ⟨rfl, rfl, rfl⟩ | rfl
            · simp only [cred2] at hz1
              exact postZL_R_nil (stepOk_T1 hz1 (hok1 rfl))
            · exact postZL_R_10 _ _
          | T2 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (zremShape .r010)) =
              some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := runL_bound h1
            have b2 := rem_bound (r := zremShape .r010) (by decide) h2
            simp [zremShape, remCost, count45, is45] at b2 heq
            have hz1 : count45 u1 + cred2 s1 = count45 tl := by omega
            have hz2 : count45 u' + cred2 s' = count45 u1 + cred2 s1 +
              remCost (zremShape .r010) := by
              simp [zremShape, remCost]; omega
            obtain ⟨hs1, hok1, _⟩ := (ih n1 (by omega)).1 tl s1 u1 h1 hz1
            have hpz := (ih n2 (by omega)).2 .r010 s1 u1 s' u' hs1 h2 hz2
            rcases hpz with ⟨rfl, rfl, hok2⟩ | rfl | rfl | ⟨rfl, rfl, hc1⟩
            · simp only [cred2] at hz1 heq
              refine postZL_R_nil ?_
              have htr := stepOk_trans hz1 (by omega) (hok1 rfl) hok2
              simpa [StepOk, tvFull_T2, multTop] using htr
            · exact postZL_R_1 _ _
            · exact postZL_R_10 _ _
            · simp only [cred2] at hz1
              exact postZL_A_nil (tvFull_ge_six_of_stepOk_pos (tl := tl) hc1 hz1 (hok1 rfl))
          | T3 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (zremShape .r0010)) =
              some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := runL_bound h1
            have b2 := rem_bound (r := zremShape .r0010) (by decide) h2
            simp [zremShape, remCost, zrunCost, count45, is45] at b2 heq
            have hz1 : count45 u1 + cred2 s1 = count45 tl := by omega
            have hz2 : count45 u' + cred2 s' = count45 u1 + cred2 s1 +
              remCost (zremShape .r0010) := by
              simp [zremShape, remCost, zrunCost]; omega
            obtain ⟨hs1, hok1, ha1⟩ := (ih n1 (by omega)).1 tl s1 u1 h1 hz1
            have hpz := (ih n2 (by omega)).2 .r0010 s1 u1 s' u' hs1 h2 hz2
            rcases hpz with ⟨rfl, rfl, u2, rfl, hc2, hok2⟩ | rfl | ⟨rfl, rfl, u2, rfl⟩
            · simp only [cred2] at hz1
              exact postZL_R_nil (stepOk_T3_R hz1 hc2 (hok1 rfl) hok2)
            · exact postZL_R_10 _ _
            · simp only [cred2] at hz1
              exact postZL_R_nil (stepOk_T3_A (by omega) (ha1 rfl))
          | T5 =>
            dsimp only [runSteps, stepBuf, Option.some.injEq, Option.bind_none, Option.bind_some,
              BufDone.need.injEq, RAOut.need.injEq, RAOut.hitL.injEq, List.append_assoc,
              List.cons_append, List.nil_append, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hr
            have hr' : runSteps n' .L tl ([] ++ remBits (zremShape .r01010)) =
              some (.need s' u') := hr
            obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr'
            have b1 := runL_bound h1
            have b2 := rem_bound (r := zremShape .r01010) (by decide) h2
            simp [zremShape, remCost, count45, is45] at b2 heq
            have hz1 : count45 u1 + cred2 s1 = count45 tl := by omega
            have hz2 : count45 u' + cred2 s' = count45 u1 + cred2 s1 +
              remCost (zremShape .r01010) := by
              simp [zremShape, remCost]; omega
            obtain ⟨hs1, _, _⟩ := (ih n1 (by omega)).1 tl s1 u1 h1 hz1
            have hpz := (ih n2 (by omega)).2 .r01010 s1 u1 s' u' hs1 h2 hz2
            dsimp [PostZRem] at hpz; subst hpz
            exact postZL_R_10 _ _
    · intro z s u s' u' hs4 hr heq
      have chain_zrem : ∀ {p1 : List ShieldTok} {z2 : ZRem12},
          evalRA s.isA (s.buf ++ remBits (zremShape z)) = .hitL p1 (remBits (zremShape z2)) →
          count45 p1 + remCost (zremShape z2) = cred2 s + remCost (zremShape z) →
          ∃ sm um, isS4 sm ∧
            count45 um + cred2 sm = count45 (p1 ++ u) ∧
            PostZL (p1 ++ u) sm um ∧
            PostZRem z2 sm um s' u' := by
        intro p1 z2 heval hce
        have hsnd := evalRA_sound s u (s.buf ++ remBits (zremShape z)) n s' u' hr
        rw [heval] at hsnd; dsimp only at hsnd
        rcases hsnd with ⟨nr, hlt, hrun⟩
        have hrun' : runSteps nr .L (p1 ++ u) ([] ++ remBits (zremShape z2)) =
          some (.need s' u') := hrun
        obtain ⟨n1, n2, sm, um, hsum, h1, h2⟩ := runSteps_split hrun'
        have hne2 : remBits (zremShape z2) ≠ [] := by cases z2 <;> decide
        have b1 := runL_bound h1
        have b2 := rem_bound hne2 h2
        rw [count45_append] at b1
        have hz1 : count45 um + cred2 sm = count45 (p1 ++ u) := by rw [count45_append]; omega
        have hz2 : count45 u' + cred2 s' = count45 um + cred2 sm + remCost (zremShape z2) := by
          rw [count45_append] at hz1; omega
        obtain ⟨hsm, hok1, ha1⟩ := (ih n1 (by omega)).1 (p1 ++ u) sm um h1 hz1
        have hpz := (ih n2 (by omega)).2 z2 sm um s' u' hsm h2 hz2
        exact ⟨sm, um, hsm, hz1, ⟨hsm, hok1, ha1⟩, hpz⟩
      cases z with
      | r1 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA (.R_nil : S12).isA ((.R_nil : S12).buf ++ remBits (zremShape .r1)) =
          .need .R_1 [] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun true 1 .empty)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_need_strict_false (s1 := .R_101) (p1 := []) (by decide) (by
          decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun false 2 .empty)) (by
          decide) (by decide) (by decide) hr heq)
      | r0000 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r1000) (by decide) (by decide);
          simpa [PostZRem] using hpz
        · exact False.elim (zrem_strict_drop_false (p1 := [.T2]) (r2 := (.zrun true 1 .empty)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := [.T2]) (r2 := (.zrun true 2 .empty)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := [.T3]) (r2 := (.zrun true 0 .empty)) (by
          decide) (by decide) (by decide) hr heq)
      | r1000 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := [.T2]) (z2 := .r1) (by decide) (by decide);
          simpa [PostZRem] using hpz
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun true 4 .empty)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := [.T0]) (r2 := (.zrun true 1 .empty)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun false 5 .empty)) (by
          decide) (by decide) (by decide) hr heq)
      | r11010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r10010) (by decide) (by decide);
          simpa [PostZRem] using hpz
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun true 1 .b1010)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := [.T0]) (r2 := (.zrun false 3 .empty)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun false 2 .b1010)) (by
          decide) (by decide) (by decide) hr heq)
      | r01010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r11010) (by decide) (by decide);
          simpa [PostZRem] using hpz
        · exact False.elim (zrem_need_strict_false (s1 := .R_10) (p1 := [.T0]) (by decide) (by
          decide) hr heq)
        · exact False.elim (zrem_need_strict_false (s1 := .R_nil) (p1 := [.T0,
          .T2]) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_need_strict_false (s1 := .R_10) (p1 := [.T3]) (by decide) (by
          decide) hr heq)
      | r00010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r10010) (by decide) (by decide);
          simpa [PostZRem] using hpz
        · exact False.elim (zrem_strict_drop_false (p1 := [.T2]) (r2 := .f110) (by decide) (by
          decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := [.T2]) (r2 := (.zrun true 1 .b10)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_need_strict_false (s1 := .R_10) (p1 := [.T3]) (by decide) (by
          decide) hr heq)
      | r10010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA (.R_nil : S12).isA ((.R_nil : S12).buf ++ remBits (zremShape .r10010))
          = .need .R_10 [.T2] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun true 3 .b10)) (by
          decide) (by decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := [.T0]) (r2 := .f110) (by decide) (by
          decide) (by decide) hr heq)
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun false 4 .b10)) (by
          decide) (by decide) (by decide) hr heq)
      | r1010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA (.R_nil : S12).isA ((.R_nil : S12).buf ++ remBits (zremShape .r1010)) =
          .need .R_nil [.T0] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r10010) (by decide) (by decide);
          dsimp [PostZRem] at hpz ⊢; exact Or.inr hpz
        · have hev : evalRA (.R_10 : S12).isA ((.R_10 : S12).buf ++ remBits (zremShape .r1010)) =
          .need .R_10 [.T0] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r00010) (by decide) (by decide);
          dsimp [PostZRem] at hpz ⊢; exact Or.inr hpz
      | r100 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · have hev : evalRA (.R_nil : S12).isA ((.R_nil : S12).buf ++ remBits (zremShape .r100)) =
          .need .R_nil [.T2] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r1000) (by decide) (by decide);
          dsimp [PostZRem] at hpz ⊢; exact Or.inr hpz
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := [.T0]) (z2 := .r1) (by decide) (by decide);
          dsimp [PostZRem] at hpz ⊢; exact Or.inr hpz
        · obtain ⟨_, _, _, _, _,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r0000) (by decide) (by decide);
          dsimp [PostZRem] at hpz ⊢; exact Or.inr hpz
      | r110 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨sm, um, _, _, ⟨_, hok1, _⟩,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r100) (by decide) (by decide)
          rcases hpz with ⟨rfl, rfl, rfl⟩ | rfl
          · exact Or.inl ⟨rfl, rfl, hok1 rfl⟩
          · exact Or.inr (Or.inl rfl)
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun true 1 .b10)) (by
          decide) (by decide) (by decide) hr heq)
        · have hev : evalRA (.R_10 : S12).isA ((.R_10 : S12).buf ++ remBits (zremShape .r110)) =
          .need .A_nil [.T0] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · exact False.elim (zrem_strict_drop_false (p1 := []) (r2 := (.zrun false 2 .b10)) (by
          decide) (by decide) (by decide) hr heq)
      | r010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨sm, um, _, hz1, ⟨_, hok1, _⟩,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r110) (by decide) (by decide)
          rcases hpz with ⟨rfl, rfl, hok2⟩ | rfl | ⟨rfl, rfl⟩
          · simp only [zremShape, remCost, cred2, List.nil_append] at hz1 heq
            exact Or.inl ⟨rfl, rfl, stepOk_trans hz1 (by omega) (hok1 rfl) hok2⟩
          · exact Or.inr (Or.inl rfl)
          · simp only [zremShape, remCost, cred2, List.nil_append] at hz1 heq
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))
        · exact False.elim (zrem_need_strict_false (s1 := .R_nil) (p1 := [.T0]) (by decide) (by
          decide) hr heq)
        · have hev : evalRA (.R_10 : S12).isA ((.R_10 : S12).buf ++ remBits (zremShape .r010)) =
          .need .R_10 [.T2] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · exact False.elim (zrem_need_strict_false (s1 := .R_nil) (p1 := [.T3]) (by decide) (by
          decide) hr heq)
      | r0010 =>
        rcases hs4 with rfl | rfl | rfl | rfl
        · obtain ⟨sm, um, _, hz1, ⟨_, hok1, _⟩,
          hpz⟩ := chain_zrem (p1 := []) (z2 := .r1010) (by decide) (by decide)
          rcases hpz with ⟨rfl, rfl, rfl⟩ | rfl
          · simp only [List.nil_append] at hz1
            exact Or.inl ⟨rfl, rfl, um, rfl, hz1, hok1 rfl⟩
          · exact Or.inr (Or.inl rfl)
        · have hev : evalRA (.R_1 : S12).isA ((.R_1 : S12).buf ++ remBits (zremShape .r0010)) =
          .need .R_10 [.T2] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]
        · exact False.elim (zrem_strict_drop_false (p1 := [.T2]) (r2 := .f110) (by decide) (by
          decide) (by decide) hr heq)
        · have hev : evalRA (.A_nil : S12).isA ((.A_nil : S12).buf ++ remBits (zremShape .r0010)) =
          .need .R_nil [.T4] := by decide
          have hsnd := evalRA_sound _ u _ n s' u' hr
          rw [hev] at hsnd; dsimp only at hsnd
          rcases hsnd with ⟨rfl, rfl⟩; simp [PostZRem]

/-! ### Checkpoint Reachability & Blank-Tape Shield Termination -/

private theorem listBlank_mk_eq (xs : List (Fin 2)) : ListBlank.mk xs = xs +> default := by
  induction xs with
  | nil => exact ListBlank.mk_nil
  | cons a xs ih => rw [← ListBlank.cons_mk, ih]; rfl

private theorem exists_list_rep (w : ListBlank (Fin 2)) : ∃ xs : List (Fin 2), w = xs +> default :=
  ListBlank.induction_on w (fun xs => ⟨xs, listBlank_mk_eq xs⟩)

private theorem s12_on_default (stk : List OdomTok) (s : S12) (u : List ShieldTok) :
    ∃ u_end : List ShieldTok,
      (evalShield stk s.mode u (s.buf +> default) = evalShield stk .R u_end default ∨
        (evalShield stk s.mode u (s.buf +> default)) [target_tm]⊢⁺ evalShield stk .R u_end default)
          ∧
      (s = .R_nil → u_end = u) ∧
      (s ≠ .R_nil → count45 u_end < count45 u + cred2 s) := by
  cases s with
  | R_nil =>
    exact ⟨u, Or.inl rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩
  | R_1 =>
    refine ⟨.T2 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_R_1, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_RS_100 stk u default;
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default] at h; exact h
  | R_10 =>
    refine ⟨.T2 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_R_10, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_RS_100 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | R_101 =>
    refine ⟨.T0 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_R_101, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_RS_1010 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | R_1011 =>
    refine ⟨.T3 :: .T0 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_R_1011, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h1 := step_RS_10110 stk u default; rw [ListBlank.cons_zero_default] at h1
    have h2 := step_AS_000 stk (.T0 :: u) default;
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default,
      ListBlank.cons_zero_default] at h2
    exact ReachesPlus.trans h1 h2
  | A_nil =>
    refine ⟨.T3 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_A_nil, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_AS_000 stk u default;
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default,
      ListBlank.cons_zero_default] at h; exact h
  | A_0 =>
    refine ⟨.T3 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_A_0, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_AS_000 stk u default;
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default] at h; exact h
  | A_00 =>
    refine ⟨.T3 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_A_00, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_AS_000 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | A_01 =>
    refine ⟨.T3 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_A_01, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h := step_AS_010 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | A_001 =>
    refine ⟨.T4 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_A_001, ↓reduceIte]; omega)⟩
    have h := step_AS_0010 stk u default; rw [ListBlank.cons_zero_default] at h; exact h
  | A_011 =>
    refine ⟨.T3 :: .T3 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_A_011, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h1 := step_AS_0110 stk u default; rw [ListBlank.cons_zero_default] at h1
    have h2 := step_AS_000 stk (.T3 :: u) default;
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default,
      ListBlank.cons_zero_default] at h2
    exact ReachesPlus.trans h1 h2
  | A_0011 =>
    refine ⟨.T3 :: .T4 :: u, Or.inr ?_, (fun h => nomatch h), (fun _ => by
      simp only [count45, is45, cred2_A_0011, Bool.false_eq_true, ↓reduceIte]; omega)⟩
    have h1 := step_AS_00110 stk u default; rw [ListBlank.cons_zero_default] at h1
    have h2 := step_AS_000 stk (.T4 :: u) default;
      rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default,
      ListBlank.cons_zero_default] at h2
    exact ReachesPlus.trans h1 h2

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
    obtain ⟨u_end, hdef, _, _⟩ := s12_on_default stk s' u'
    exact Or.inr ⟨u_end, eq_or_plus_trans hsnd hdef⟩

private theorem blank_RS_done_tv (stk : List OdomTok) (C : Nat)
    (ihC : ∀ c < C, ∀ u, count45 u = c → ShieldDone stk (evalShield stk .R u default))
    (V : Nat) :
    ∀ u, count45 u = C → tvFull u ≤ V → ShieldDone stk (evalShield stk .R u default) := by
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
      obtain ⟨n1, n2, s1, u1, hsum, h1, h2⟩ := runSteps_split hr
      have b1 := runL_bound h1
      have b2 := rem_bound (r := zremShape .r100) (by decide) h2
      simp [zremShape, remCost, zrunCost] at b2
      obtain ⟨u_end, hdef, hnil, hne⟩ := s12_on_default stk s2 u2
      have hreach : (evalShield stk .R u default) [target_tm]⊢⁺ evalShield stk .R u_end default :=
        by
        have h12 := eq_or_plus_trans hsnd hdef
        rcases h12 with heq | hp
        · rwa [heq] at hstep0
        · exact ReachesPlus.trans hstep0 hp
      by_cases hs2 : s2 = .R_nil
      · subst hs2
        rw [hnil rfl] at hreach
        simp at b2
        by_cases hltC : count45 u2 < C
        · exact (ihC (count45 u2) hltC u2 rfl).step_plus hreach
        · have heqC : count45 u2 = C := by omega
          have hz1 : count45 u1 + cred2 s1 = count45 u := by omega
          have hz2 : count45 u2 + cred2 S12.R_nil =
              count45 u1 + cred2 s1 + remCost (zremShape .r100) := by
            simp [zremShape, remCost, zrunCost]; omega
          obtain ⟨hs1, hok1, _⟩ := (zdrop_mutual n1).1 u s1 u1 h1 hz1
          have hpz := (zdrop_mutual n2).2 .r100 s1 u1 .R_nil u2 hs1 h2 hz2
          rcases hpz with ⟨rfl, _, rfl⟩ | hbad
          · have htv : tvFull (.T2 :: u1) < tvFull u := by
              rw [tvFull_T2]; exact (hok1 rfl).1
            exact (ihV (tvFull (.T2 :: u1)) (by omega) (.T2 :: u1) heqC (Nat.le_refl _)).step_plus
              hreach
          · cases hbad
      · have hltC : count45 u_end < C := by
          have := hne hs2; omega
        exact (ihC (count45 u_end) hltC u_end rfl).step_plus hreach

private theorem blank_RS_done_c (stk : List OdomTok) (C : Nat) :
    ∀ u, count45 u = C → ShieldDone stk (evalShield stk .R u default) := by
  induction C using Nat.strong_induction_on with
  | h C ihC =>
    intro u hC
    exact blank_RS_done_tv stk C ihC (tvFull u) u hC (Nat.le_refl _)

private theorem shield_terminates (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok) (w :
  ListBlank (Fin 2)) :
    ShieldDone stk (evalShield stk m u w) := by
  rcases reach_checkpoint stk m u w with hdone | ⟨u', hreach⟩
  · exact hdone
  · exact (blank_RS_done_c stk (count45 u') u' rfl).step_eq_or_plus hreach

private theorem step_R_10110_shielded (stk : List OdomTok) (w : ListBlank (Fin 2)) :
    ShieldDone stk (cfg_R stk ((1 : Fin 2) >> 0 >> 1 >> 1 >> 0 >> w)) :=
  (shield_terminates stk .A [] w).step_plus (step_R_10110_enter stk w)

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
        · rcases fin2_cases w.tail.tail.tail.tail.head with h10110 | h10111
          · have hw : w = (1 : Fin 2) >> 0 >> 1 >> 1 >> 0 >> w.tail.tail.tail.tail.tail := by
              conv_lhs =>
                rw [← ListBlank.cons_head_tail w, h1,
                    ← ListBlank.cons_head_tail w.tail, h10,
                    ← ListBlank.cons_head_tail w.tail.tail, h101,
                    ← ListBlank.cons_head_tail w.tail.tail.tail, h1011,
                    ← ListBlank.cons_head_tail w.tail.tail.tail.tail, h10110]
            rw [hw]
            rcases step_R_10110_shielded l w.tail.tail.tail.tail.tail with
              ⟨cfg', hreach, ⟨t, w', rfl⟩ | hnone⟩
            · exact Or.inl ⟨t, w', hreach⟩
            · exact Or.inr (Or.inr ⟨cfg', hreach, hnone⟩)
          · have hw : w = (1 : Fin 2) >> 0 >> 1 >> 1 >> 1 >> w.tail.tail.tail.tail.tail := by
              conv_lhs =>
                rw [← ListBlank.cons_head_tail w, h1,
                    ← ListBlank.cons_head_tail w.tail, h10,
                    ← ListBlank.cons_head_tail w.tail.tail, h101,
                    ← ListBlank.cons_head_tail w.tail.tail.tail, h1011,
                    ← ListBlank.cons_head_tail w.tail.tail.tail.tail, h10111]
            rw [hw]
            exact Or.inr (Or.inr (step_R_10111_halt l w.tail.tail.tail.tail.tail))
    · have hw : w = (1 : Fin 2) >> 1 >> w.tail.tail := by
        conv_lhs =>
          rw [← ListBlank.cons_head_tail w, h1,
              ← ListBlank.cons_head_tail w.tail, h11]
      rw [hw]
      exact Or.inr (Or.inl ⟨(1 : Fin 2) >> 0 >> w.tail.tail, step_R_11 l w.tail.tail⟩)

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
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L2, .L0] default := by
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
      cfg_R [] ((1 : Fin 2) >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> 1 >> 0 >> 1 >> default) :=
    run_drain [.L2, .L1] ((1 : Fin 2) >> default) rfl
  have h9 := step_R_1010 [] ((1 : Fin 2) >> 0 >> 0 >> 1 >> 0 >> 1 >> default)
  have h10 := step_R_100 [.L0] ((1 : Fin 2) >> 0 >> 1 >> default)
  have h11 : (cfg_R [.L2, .L0] ((1 : Fin 2) >> 0 >> 1 >> default)) [target_tm]⊢⁺
      cfg_R [.L0, .L2, .L0] default := by
    have h := step_R_1010 [.L2, .L0] default; rwa [ListBlank.cons_zero_default] at h
  exact ReachesPlus.trans h0 (ReachesPlus.trans h1 (ReachesPlus.trans h2 (ReachesPlus.trans h3
    (ReachesPlus.trans h4 (ReachesPlus.trans h5 (ReachesPlus.trans h6
    (ReachesPlus.trans h7 (ReachesPlus.trans h8 (ReachesPlus.trans h9 (ReachesPlus.trans h10
      h11))))))))))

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
  refine ⟨OdomTok, .leftOdom, state_R, 0, [1, 0], [1, 0], [1], odomWord, encOdom, cap, dec,
    (fun _ => []), drain, IsInOdomSystem, ?_, ?_, ?_, rfl, ?_, encOdom_non_surjective, rfl, ?_,
    length_dec, cap_dec, runHL_dec, (fun stk _ => drain_ne_nil stk), run_drain,
    step_R_0, step_R_partition, (fun _ => Iff.rfl),
    ⟨[.L0, .L2, .L0], default, step_init_nontrivial, by decide, by decide⟩, step_R_closed⟩
  · refine ⟨[.L0, .L1, .L2], by decide, by decide, ?_⟩
    intro t; cases t <;> decide
  · decide
  · intro t; cases t <;> decide
  · intro t stk; rfl
  · refine ⟨.L0, .L1, .L2, 3, [1, 0, 1, 0], [1, 0, 0],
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

end BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH
