/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE.SolutionPart0

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE

set_option maxHeartbeats 4000000

namespace Solution

theorem stepDefaultDefWall_terminates
    (hbounce : ∀ (m : ℕ) (Z₀ Z_m : List ℕ),
      BounceChainDefWall m Z₀ Z_m → m ≤ 51 * spanZDefWall Z₀ + 88)
    (isER : Bool) (M Z : List ℕ) :
    ∃ (n : ℕ) (b' : Bool) (M' Z' : List ℕ),
      iterStepDefWall n (isER, M, Z) = some (b', M', Z') ∧
      stepDefaultDefWall (b', M', Z') = none := by
  have iterStep_add : ∀ (m n : ℕ) (s s' : Bool × List ℕ × List ℕ),
      iterStepDefWall m s = some s' → iterStepDefWall (m + n) s = iterStepDefWall n s' := by
    intro m
    induction m with
    | zero =>
      intro n s s' h0
      simp only [iterStepDefWall, Option.some.injEq] at h0
      subst h0; simp only [Nat.zero_add]
    | succ m ih =>
      intro n s s' hm
      simp only [iterStepDefWall] at hm
      cases hs : stepDefaultDefWall s with
      | none => rw [hs] at hm; cases hm
      | some s1 =>
        rw [hs] at hm
        rw [Nat.succ_add]
        simp only [iterStepDefWall, hs]
        exact ih n s1 s' hm
  have iterNonW0_add : ∀ (m n : ℕ) (s : Bool × List ℕ × List ℕ),
      iterNonW0DefWall (m + n) s =
        match iterNonW0DefWall m s with
        | none => none
        | some s' => iterNonW0DefWall n s' := by
    intro m
    induction m with
    | zero => intro n s; simp [iterNonW0DefWall]
    | succ m ih =>
      intro n s
      rw [Nat.succ_add]
      simp only [iterNonW0DefWall]
      cases stepNonW0DefWall s with
      | none => rfl
      | some s1 => exact ih n s1
  have iterNonW0_split_some : ∀ {m n : ℕ} {s s' : Bool × List ℕ × List ℕ},
      iterNonW0DefWall m s = some s' →
      iterNonW0DefWall (m + n) s = iterNonW0DefWall n s' := by
    intro m n s s' hm
    rw [iterNonW0_add m n s, hm]
  have iterNonW0_none_mono : ∀ (m k : ℕ) (s : Bool × List ℕ × List ℕ),
      iterNonW0DefWall m s = none → iterNonW0DefWall (m + k) s = none := by
    intro m k s hm
    rw [iterNonW0_add m k s, hm]
  have spanZ_push0_le : ∀ (Zs : List ℕ), spanZDefWall (push0ZWall Zs) ≤ spanZDefWall Zs + 1 := by
    intro Zs
    cases Zs with
    | nil => simp [push0ZWall, spanZDefWall]
    | cons z Zs' => simp only [push0ZWall, spanZDefWall]; omega
  have false_step_shape : ∀ (M_s Z_s : List ℕ) (b' : Bool) (M_s' Z_s' : List ℕ),
      stepNonW0DefWall (false, M_s, Z_s) = some (b', M_s', Z_s') →
      (b' = true ∧ M_s' = M_s) ∨ (∃ q, M_s' = q :: M_s) := by
    intro M_s Z_s b' M_s' Z_s' hstep
    simp only [stepNonW0DefWall] at hstep
    cases Z_s with
    | nil => cases hstep
    | cons z0 Zs =>
      cases z0 with
      | zero =>
        cases Zs with
        | nil => cases hstep
        | cons z1 Zs' =>
          cases z1 with
          | zero =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
            exact Or.inr ⟨0, hstep.2.1.symm⟩
          | succ z1' =>
            cases z1' with
            | zero =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              exact Or.inr ⟨0, hstep.2.1.symm⟩
            | succ z1'' =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              exact Or.inr ⟨1, hstep.2.1.symm⟩
      | succ z0' =>
        cases z0' with
        | zero =>
          cases Zs with
          | nil => cases hstep
          | cons z1 Zs' =>
            cases z1 with
            | zero =>
              cases Zs' with
              | nil => cases hstep
              | cons z2 Zs'' =>
                cases z2 with
                | zero =>
                  simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                  exact Or.inr ⟨1, hstep.2.1.symm⟩
                | succ _ => cases hstep
            | succ z1' =>
              cases z1' with
              | zero =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                exact Or.inr ⟨2, hstep.2.1.symm⟩
              | succ z1'' =>
                cases z1'' with
                | zero =>
                  simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                  exact Or.inr ⟨2, hstep.2.1.symm⟩
                | succ z1''' =>
                  simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                  exact Or.inr ⟨3, hstep.2.1.symm⟩
        | succ z0'' =>
          simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
          exact Or.inl ⟨hstep.1.symm, hstep.2.1.symm⟩
  have stepNonW0_span_le : ∀ (b b' : Bool) (M₀ Z₀ M₁ Z₁ : List ℕ),
      stepNonW0DefWall (b, M₀, Z₀) = some (b', M₁, Z₁) →
      cellSpanDefWall M₁ Z₁ ≤ cellSpanDefWall M₀ Z₀ := by
    intro b b' M₀ Z₀ M₁ Z₁ hstep
    cases b with
    | true =>
      cases M₀ with
      | nil => cases hstep
      | cons m1 Ms =>
        cases m1 with
        | zero =>
          simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
        | succ m1' =>
          cases m1' with
          | zero =>
            cases Ms with
            | nil =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
            | cons m2 Ms' =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
          | succ m'' =>
            simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
    | false =>
      simp only [stepNonW0DefWall] at hstep
      cases Z₀ with
      | nil => cases hstep
      | cons z0 Zs =>
        cases z0 with
        | zero =>
          cases Zs with
          | nil => cases hstep
          | cons z1 Zs' =>
            cases z1 with
            | zero =>
              simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
            | succ z1' =>
              cases z1' with
              | zero =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl, rfl⟩
                simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
              | succ z1'' =>
                simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl, rfl⟩
                simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
        | succ z0' =>
          cases z0' with
          | zero =>
            cases Zs with
            | nil => cases hstep
            | cons z1 Zs' =>
              cases z1 with
              | zero =>
                cases Zs' with
                | nil => cases hstep
                | cons z2 Zs'' =>
                  cases z2 with
                  | zero =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl⟩
                    have hp := spanZ_push0_le Zs''
                    simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
                  | succ _ => cases hstep
              | succ z1' =>
                cases z1' with
                | zero =>
                  simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl⟩
                  simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
                | succ z1'' =>
                  cases z1'' with
                  | zero =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl⟩
                    simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
                  | succ z1''' =>
                    simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl⟩
                    simp only [cellSpanDefWall, spanMDefWall, spanZDefWall]; omega
          | succ z0'' =>
            simp only [stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            simp only [cellSpanDefWall, spanZDefWall]; omega
  have iterNonW0_span_le : ∀ (n : ℕ) (b b' : Bool) (M₀ Z₀ M₁ Z₁ : List ℕ),
      iterNonW0DefWall n (b, M₀, Z₀) = some (b', M₁, Z₁) →
      cellSpanDefWall M₁ Z₁ ≤ cellSpanDefWall M₀ Z₀ := by
    intro n
    induction n with
    | zero =>
      intro b b' M₀ Z₀ M₁ Z₁ h0
      simp only [iterNonW0DefWall, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl, rfl⟩; exact Nat.le_refl _
    | succ n ih =>
      intro b b' M₀ Z₀ M₁ Z₁ hn
      simp only [iterNonW0DefWall] at hn
      cases hs : stepNonW0DefWall (b, M₀, Z₀) with
      | none => rw [hs] at hn; cases hn
      | some s_mid =>
        rw [hs] at hn
        rcases s_mid with ⟨bm, Mm, Zm⟩
        have h1 := stepNonW0_span_le b bm M₀ Z₀ Mm Zm hs
        have h2 := ih bm b' Mm Zm M₁ Z₁ hn
        omega
  let mu : Bool × List ℕ × List ℕ → ℕ := fun s => 2 * s.2.1.length + (if s.1 then 0 else 1)
  have step_false_mu_lt : ∀ (s_a : Bool × List ℕ × List ℕ) (M' Z' : List ℕ),
      stepNonW0DefWall s_a = some (false, M', Z') → mu s_a < mu (false, M', Z') := by
    rintro ⟨b_a, M_a, Z_a⟩ M' Z' hstep
    cases b_a with
    | false =>
      rcases false_step_shape M_a Z_a false M' Z' hstep with ⟨hb, _⟩ | ⟨q, rfl⟩
      · nomatch hb
      · dsimp only [mu]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    | true =>
      cases M_a with
      | nil => cases hstep
      | cons m1 ms =>
        cases m1 with
        | zero =>
          simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
          nomatch hstep.1
        | succ m1' =>
          cases m1' with
          | zero =>
            cases ms with
            | nil =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              nomatch hstep.1
            | cons m2 ms' =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              nomatch hstep.1
          | succ m'' =>
            simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨_, rfl, _⟩
            dsimp only [mu]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
  let Good : ℕ → List ℕ → Bool × List ℕ × List ℕ → Prop := fun K B s =>
    (∃ P x, s.2.1 = P ++ (x :: B) ∧ x < K) ∨
    (∃ x Z₀, s.1 = true ∧ s.2.1 = (x + 1) :: B ∧ s.2.2 = 1 :: Z₀ ∧ x < K)
  have good_step : ∀ (K : ℕ) (B : List ℕ) (s s' : Bool × List ℕ × List ℕ),
      Good K B s → stepNonW0DefWall s = some s' → B.length + 1 ≤ s'.2.1.length → Good K B s' := by
    rintro K B ⟨b, M_s, Z_s⟩ ⟨b', M_s', Z_s'⟩ hgood hstep hlen
    dsimp only at hlen
    rcases hgood with ⟨P, x, hM, hx⟩ | ⟨x, Z₀, hb, hM, hZ, hx⟩
    · dsimp only at hM
      subst hM
      cases b with
      | false =>
        rcases false_step_shape (P ++ (x :: B)) Z_s b' M_s' Z_s' hstep with ⟨_, rfl⟩ | ⟨q, rfl⟩
        · exact Or.inl ⟨P, x, rfl, hx⟩
        · exact Or.inl ⟨q :: P, x, rfl, hx⟩
      | true =>
        cases P with
        | nil =>
          simp only [List.nil_append] at hstep
          cases x with
          | zero =>
            simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨_, rfl, _⟩
            omega
          | succ x1 =>
            cases x1 with
            | zero =>
              cases B with
              | nil =>
                simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨_, rfl, _⟩
                simp at hlen
              | cons b1 B' =>
                simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨_, rfl, _⟩
                simp only [List.length_cons] at hlen
                omega
            | succ d =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              exact Or.inl ⟨[], d + 1, rfl, by omega⟩
        | cons p1 Ps =>
          simp only [List.cons_append] at hstep
          cases p1 with
          | zero =>
            simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            exact Or.inl ⟨Ps, x, rfl, hx⟩
          | succ p1' =>
            cases p1' with
            | zero =>
              cases Ps with
              | nil =>
                simp only [List.nil_append, stepNonW0DefWall, stepDefaultDefWall,
                  Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl, rfl⟩
                exact Or.inr ⟨x, Z_s, rfl, rfl, rfl, hx⟩
              | cons p2 Ps' =>
                simp only [List.cons_append, stepNonW0DefWall, stepDefaultDefWall,
                  Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl, rfl⟩
                exact Or.inl ⟨(p2 + 1) :: Ps', x, rfl, hx⟩
            | succ p' =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              exact Or.inl ⟨(p' + 1) :: Ps, x, rfl, hx⟩
    · dsimp only at hb hM hZ
      subst hb hM hZ
      cases x with
      | zero =>
        cases B with
        | nil =>
          simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          simp at hlen
        | cons b1 B' =>
          simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          simp only [List.length_cons] at hlen
          omega
      | succ d =>
        simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        exact Or.inl ⟨[], d + 1, rfl, hx⟩
  have append_cons_self_eq : ∀ (P : List ℕ) (m x : ℕ) (B : List ℕ),
      m :: B = P ++ (x :: B) → P = [] ∧ m = x := by
    intro P m x B h
    have hlen : (m :: B).length = (P ++ (x :: B)).length := congrArg List.length h
    simp only [List.length_cons, List.length_append] at hlen
    cases P with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1⟩
    | cons _ _ =>
      simp only [List.length_cons] at hlen
      omega
  have nat_argmin : ∀ (m : ℕ) (g : ℕ → ℕ), ∃ j₀ ≤ m, ∀ j ≤ m, g j₀ ≤ g j := by
    intro m
    induction m with
    | zero =>
      intro g
      refine ⟨0, Nat.le_refl 0, ?_⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact Nat.le_refl _
    | succ m' ih =>
      intro g
      rcases ih g with ⟨j₀, hj₀, hmin⟩
      if hlt : g (m' + 1) < g j₀ then
        refine ⟨m' + 1, Nat.le_refl _, ?_⟩
        intro j hj
        if hjm : j = m' + 1 then
          subst hjm; exact Nat.le_refl _
        else
          have := hmin j (by omega)
          omega
      else
        refine ⟨j₀, by omega, ?_⟩
        intro j hj
        if hjm : j = m' + 1 then
          subst hjm; omega
        else
          exact hmin j (by omega)
  have no_nonw0_cycle : ∀ (k : ℕ) (s₀ : Bool × List ℕ × List ℕ),
      1 ≤ k → iterNonW0DefWall k s₀ = some s₀ → False := by
    intro k s₀ hk hcyc
    cases k with
    | zero => omega
    | succ k' =>
      let k := k' + 1
      change iterNonW0DefWall k s₀ = some s₀ at hcyc
      have step_of_le : ∀ j ≤ k, ∃ s_j, iterNonW0DefWall j s₀ = some s_j ∧
          iterNonW0DefWall (k - j) s_j = some s₀ := by
        intro j hj
        have hk_eq : k = j + (k - j) := by omega
        have h1 := hcyc
        rw [hk_eq, iterNonW0_add] at h1
        cases hj_eq : iterNonW0DefWall j s₀ with
        | none => rw [hj_eq] at h1; nomatch h1
        | some s_j =>
          rw [hj_eq] at h1
          exact ⟨s_j, rfl, h1⟩
      let g : ℕ → ℕ := fun j =>
        match iterNonW0DefWall j s₀ with
        | some s => mu s
        | none => 0
      rcases nat_argmin k' g with ⟨j₀, hj₀_le, hj₀_min⟩
      rcases step_of_le j₀ (by omega) with ⟨s_min, hs_min, hrem_min⟩
      have hcyc_min : iterNonW0DefWall k s_min = some s_min := by
        have hk_eq : k = (k - j₀) + j₀ := by omega
        rw [hk_eq, iterNonW0_split_some hrem_min]
        exact hs_min
      have hmin_lt_k : ∀ r < k, ∃ s_r, iterNonW0DefWall r s_min = some s_r ∧ mu s_min ≤ mu s_r := by
        intro r hr
        if hjr : j₀ + r < k then
          rcases step_of_le (j₀ + r) (by omega) with ⟨s_r, hs_jr, _⟩
          have h_add : iterNonW0DefWall (j₀ + r) s₀ = iterNonW0DefWall r s_min :=
            iterNonW0_split_some hs_min
          rw [hs_jr] at h_add
          refine ⟨s_r, h_add.symm, ?_⟩
          have hle := hj₀_min (j₀ + r) (by omega)
          dsimp only [g] at hle
          rw [hs_min, hs_jr] at hle
          exact hle
        else
          let r' := j₀ + r - k
          have hr'_lt : r' < k := by omega
          rcases step_of_le r' (by omega) with ⟨s_r, hs_r', _⟩
          have h_eq1 : j₀ + r = k + r' := by omega
          have h_lhs : iterNonW0DefWall (j₀ + r) s₀ = some s_r := by
            rw [h_eq1, iterNonW0_split_some hcyc]
            exact hs_r'
          rw [iterNonW0_split_some hs_min] at h_lhs
          refine ⟨s_r, h_lhs, ?_⟩
          have hle := hj₀_min r' (by omega)
          dsimp only [g] at hle
          rw [hs_min, hs_r'] at hle
          exact hle
      have hmin_all : ∀ t : ℕ, ∃ s_t, iterNonW0DefWall t s_min = some s_t ∧ mu s_min ≤ mu s_t := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          if ht : t < k then
            exact hmin_lt_k t ht
          else
            have ht_eq : t = k + (t - k) := by omega
            rw [ht_eq, iterNonW0_split_some hcyc_min]
            exact ih (t - k) (by omega)
      have hcyc_mul : ∀ c : ℕ, iterNonW0DefWall (c * k) s_min = some s_min := by
        intro c
        induction c with
        | zero => simp only [Nat.zero_mul, iterNonW0DefWall]
        | succ c' ih =>
          rw [Nat.succ_mul, iterNonW0_split_some ih]
          exact hcyc_min
      rcases hmin_all k' with ⟨s_prev, hs_prev, hmu_prev⟩
      have hstep_prev : stepNonW0DefWall s_prev = some s_min := by
        have h : iterNonW0DefWall (k' + 1) s_min = some s_min := hcyc_min
        rw [iterNonW0_split_some hs_prev] at h
        cases hsp : stepNonW0DefWall s_prev with
        | none => simp only [iterNonW0DefWall, hsp] at h; nomatch h
        | some s' =>
          simp only [iterNonW0DefWall, hsp] at h
          exact h
      rcases hmin_all 1 with ⟨s_1, hs_1, _⟩
      have hstep_min : stepNonW0DefWall s_min = some s_1 := by
        cases hsm : stepNonW0DefWall s_min with
        | none => simp only [iterNonW0DefWall, hsm] at hs_1; nomatch hs_1
        | some s' =>
          simp only [iterNonW0DefWall, hsm] at hs_1
          exact hs_1
      rcases s_min with ⟨b_min, M_min, Z_min⟩
      have hb_min : b_min = true := by
        cases b_min with
        | true => rfl
        | false =>
          have hlt := step_false_mu_lt s_prev M_min Z_min hstep_prev
          omega
      subst hb_min
      cases M_min with
      | nil => cases hstep_min
      | cons m₀ B =>
        have hlen_all : ∀ t : ℕ, ∃ s_t, iterNonW0DefWall t (true, m₀ :: B, Z_min) = some s_t ∧
            B.length + 1 ≤ s_t.2.1.length := by
          intro t
          rcases hmin_all t with ⟨⟨b_t, M_t, Z_t⟩, ht_step, hmu_t⟩
          refine ⟨(b_t, M_t, Z_t), ht_step, ?_⟩
          dsimp only [mu] at hmu_t ⊢
          simp only [↓reduceIte, List.length_cons] at hmu_t
          cases b_t <;> simp only [↓reduceIte, Bool.false_eq_true] at hmu_t <;> omega
        have good_iter : ∀ (n t₀ K : ℕ) (s_start s_end : Bool × List ℕ × List ℕ),
            iterNonW0DefWall t₀ (true, m₀ :: B, Z_min) = some s_start →
            Good K B s_start →
            iterNonW0DefWall n s_start = some s_end →
            Good K B s_end := by
          intro n
          induction n with
          | zero =>
            intro _ _ _ _ _ hg he
            simp only [iterNonW0DefWall, Option.some.injEq] at he
            subst he
            exact hg
          | succ n' ih =>
            intro t₀ K s_start s_end ht₀ hg he
            simp only [iterNonW0DefWall] at he
            cases hs1 : stepNonW0DefWall s_start with
            | none => rw [hs1] at he; nomatch he
            | some s_mid =>
              rw [hs1] at he
              have ht₁ : iterNonW0DefWall (t₀ + 1) (true, m₀ :: B, Z_min) = some s_mid := by
                rw [iterNonW0_split_some ht₀]
                simp only [iterNonW0DefWall, hs1]
              rcases hlen_all (t₀ + 1) with ⟨s_t1, ht1_eq, hlen1⟩
              rw [ht₁] at ht1_eq
              injection ht1_eq with ht1_eq
              subst ht1_eq
              exact ih (t₀ + 1) K s_mid s_end ht₁ (good_step K B s_start s_mid hg hs1 hlen1) he
        rcases hlen_all 1 with ⟨_, h1_eq, hlen_1⟩
        rw [hs_1] at h1_eq
        injection h1_eq with h1_eq
        subst h1_eq
        cases m₀ with
        | zero =>
          simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq] at hstep_min
          subst hstep_min
          dsimp only at hlen_1
          omega
        | succ m₀' =>
          cases m₀' with
          | zero =>
            cases B with
            | nil =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq] at hstep_min
              subst hstep_min
              simp at hlen_1
            | cons b1 B' =>
              simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq] at hstep_min
              subst hstep_min
              dsimp only at hlen_1
              simp only [List.length_cons] at hlen_1
              omega
          | succ d₀ =>
            simp only [stepNonW0DefWall, stepDefaultDefWall, Option.some.injEq] at hstep_min
            subst hstep_min
            have h_z1_check : (∃ Z₀, Z_min = 1 :: Z₀) ∨ (∀ Z₀, Z_min ≠ 1 :: Z₀) := by
              cases Z_min with
              | nil => exact Or.inr (fun _ h => nomatch h)
              | cons z0 zs =>
                cases z0 with
                | zero => exact Or.inr (fun _ h => nomatch h)
                | succ z0' =>
                  cases z0' with
                  | zero => exact Or.inl ⟨zs, rfl⟩
                  | succ _ => exact Or.inr (fun _ h => nomatch h)
            rcases h_z1_check with ⟨Z₀, rfl⟩ | hz_not1
            · rcases hlen_all 4 with ⟨s_4, hs_4, hlen_4⟩
              have hs_3 : iterNonW0DefWall 3 (true, (d₀ + 2) :: B, 1 :: Z₀) =
                  some (true, (d₀ + 1) :: B, 0 :: 0 :: 0 :: Z₀) := rfl
              have hs_4' := hs_4
              rw [show (4 : ℕ) = 3 + 1 from rfl, iterNonW0_split_some hs_3] at hs_4'
              cases d₀ with
              | zero =>
                cases B with
                | nil =>
                  simp only [iterNonW0DefWall, stepNonW0DefWall, stepDefaultDefWall,
                    Option.some.injEq] at hs_4'
                  subst hs_4'
                  simp at hlen_4
                | cons b1 B' =>
                  simp only [iterNonW0DefWall, stepNonW0DefWall, stepDefaultDefWall,
                    Option.some.injEq] at hs_4'
                  subst hs_4'
                  dsimp only at hlen_4
                  simp only [List.length_cons] at hlen_4
                  omega
              | succ d₁ =>
                simp only [iterNonW0DefWall, stepNonW0DefWall, stepDefaultDefWall,
                  Option.some.injEq] at hs_4'
                subst hs_4'
                have hg4 : Good (d₁ + 2) B (false, (d₁ + 1) :: B, 0 :: 0 :: 0 :: 0 :: Z₀) :=
                  Or.inl ⟨[], d₁ + 1, rfl, by omega⟩
                have h4k : iterNonW0DefWall (4 * (k' + 1)) (true, (d₁ + 3) :: B, 1 :: Z₀) =
                    some (true, (d₁ + 3) :: B, 1 :: Z₀) := hcyc_mul 4
                have h4k_split : 4 * (k' + 1) = 4 + 4 * k' := by ring
                rw [h4k_split, iterNonW0_split_some hs_4] at h4k
                have hg_end := good_iter (4 * k') 4 (d₁ + 2) _ _ hs_4 hg4 h4k
                rcases hg_end with ⟨P, x, hM_eq, hx⟩ | ⟨x, _, _, hM_eq, _, hx⟩
                · rcases append_cons_self_eq P (d₁ + 3) x B hM_eq with ⟨_, rfl⟩
                  omega
                · simp only [List.cons.injEq] at hM_eq
                  omega
            · have hg1 : Good (d₀ + 2) B (false, (d₀ + 1) :: B, 0 :: Z_min) :=
                Or.inl ⟨[], d₀ + 1, rfl, by omega⟩
              have hk_split : k' + 1 = 1 + k' := Nat.add_comm k' 1
              have hk_rem : iterNonW0DefWall (k' + 1) (true, (d₀ + 2) :: B, Z_min) =
                  some (true, (d₀ + 2) :: B, Z_min) := hcyc_min
              rw [hk_split, iterNonW0_split_some hs_1] at hk_rem
              have hg_end := good_iter k' 1 (d₀ + 2) _ _ hs_1 hg1 hk_rem
              rcases hg_end with ⟨P, x, hM_eq, hx⟩ | ⟨x, Z₀, _, _, hZ_eq, _⟩
              · rcases append_cons_self_eq P (d₀ + 2) x B hM_eq with ⟨_, rfl⟩
                omega
              · exact hz_not1 Z₀ hZ_eq
  have spanZ_bounds : ∀ (L : List ℕ), L.length ≤ spanZDefWall L ∧ (∀ x ∈ L, x < spanZDefWall L) := by
    intro L
    induction L with
    | nil => exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
    | cons x Ls ih =>
      simp only [List.length_cons, spanZDefWall, List.mem_cons, forall_eq_or_imp]
      refine ⟨by omega, by omega, fun y hy => ?_⟩
      have := ih.2 y hy; omega
  have spanZ_le_spanM : ∀ (L : List ℕ), spanZDefWall L ≤ spanMDefWall L := by
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons m Ls ih => simp only [spanZDefWall, spanMDefWall]; omega
  let listsOfLen (vals : List ℕ) : ℕ → List (List ℕ) :=
    Nat.rec [[]] (fun _ acc => vals.flatMap (fun x => acc.map (fun xs => x :: xs)))
  have mem_listsOfLen : ∀ (vals : List ℕ) (xs : List ℕ),
      (∀ x ∈ xs, x ∈ vals) → xs ∈ listsOfLen vals xs.length := by
    intro vals xs
    induction xs with
    | nil => intro _; simp [listsOfLen]
    | cons x xs' ih =>
      intro hx
      simp only [List.mem_cons, forall_eq_or_imp] at hx
      change (x :: xs') ∈ vals.flatMap (fun y => (listsOfLen vals xs'.length).map (fun ys => y :: ys))
      rw [List.mem_flatMap]
      refine ⟨x, hx.1, ?_⟩
      rw [List.mem_map]
      exact ⟨xs', ih hx.2, rfl⟩
  let listsUpTo (B : ℕ) : List (List ℕ) :=
    (List.range (B + 1)).flatMap (fun k => listsOfLen (List.range B) k)
  have mem_listsUpTo : ∀ (B : ℕ) (xs : List ℕ),
      spanZDefWall xs ≤ B → xs ∈ listsUpTo B := by
    intro B xs hB
    have hb := spanZ_bounds xs
    simp only [listsUpTo, List.mem_flatMap]
    refine ⟨xs.length, List.mem_range.mpr (by omega), ?_⟩
    apply mem_listsOfLen
    intro x hx
    have hlt := hb.2 x hx
    exact List.mem_range.mpr (by omega)
  let statesUpTo (B : ℕ) : List (Bool × List ℕ × List ℕ) :=
    ([true, false] : List Bool).flatMap (fun b =>
      (listsUpTo B).flatMap (fun M' =>
        (listsUpTo B).map (fun Z' => (b, M', Z'))))
  have mem_statesUpTo : ∀ (B : ℕ) (b : Bool) (M' Z' : List ℕ),
      cellSpanDefWall M' Z' ≤ B → (b, M', Z') ∈ statesUpTo B := by
    intro B b M' Z' hB
    have hMZ : spanZDefWall M' ≤ spanMDefWall M' := spanZ_le_spanM M'
    have hM : spanZDefWall M' ≤ B := by simp only [cellSpanDefWall] at hB; omega
    have hZ : spanZDefWall Z' ≤ B := by simp only [cellSpanDefWall] at hB; omega
    simp only [statesUpTo, List.mem_flatMap, List.mem_map]
    refine ⟨b, by cases b <;> simp, M', mem_listsUpTo B M' hM, Z', mem_listsUpTo B Z' hZ, rfl⟩
  have dec_search : ∀ (P : ℕ → Prop) [DecidablePred P] (n : ℕ),
      (∃ k ≤ n, P k) ∨ (∀ k ≤ n, ¬ P k) := by
    intro P _ n
    induction n with
    | zero =>
      if h0 : P 0 then
        exact Or.inl ⟨0, Nat.le_refl 0, h0⟩
      else
        refine Or.inr (fun k hk => ?_)
        have : k = 0 := by omega
        subst this; exact h0
    | succ n ih =>
      rcases ih with ⟨k, hk, hPk⟩ | hall
      · exact Or.inl ⟨k, by omega, hPk⟩
      · if hn1 : P (n + 1) then
          exact Or.inl ⟨n + 1, Nat.le_refl _, hn1⟩
        else
          refine Or.inr (fun k hk => ?_)
          if hkn : k ≤ n then
            exact hall k hkn
          else
            have : k = n + 1 := by omega
            subst this; exact hn1
  have fn_pigeonhole : ∀ (U : List (Bool × List ℕ × List ℕ))
      (f : ℕ → Bool × List ℕ × List ℕ),
      (∀ i ≤ U.length, f i ∈ U) →
      ∃ i j, i < j ∧ j ≤ U.length ∧ f i = f j := by
    intro U
    induction U with
    | nil =>
      intro f hf
      cases hf 0 (Nat.le_refl 0)
    | cons u U' ih =>
      intro f hf
      simp only [List.length_cons] at hf ⊢
      rcases dec_search (fun k => f k = u) (U'.length + 1) with ⟨k, hk, hfk⟩ | hno_u
      · rcases dec_search (fun m => m ≠ k ∧ f m = u) (U'.length + 1) with ⟨m, hm, hmk, hfm⟩ | huniq
        · if hlt : m < k then
            exact ⟨m, k, hlt, hk, hfm.trans hfk.symm⟩
          else
            exact ⟨k, m, by omega, hm, hfk.trans hfm.symm⟩
        · let g : ℕ → Bool × List ℕ × List ℕ := fun i => if i < k then f i else f (i + 1)
          have hg : ∀ i ≤ U'.length, g i ∈ U' := by
            intro i hi
            if hik : i < k then
              simp only [g, hik, ↓reduceIte]
              have hmem := hf i (by omega)
              simp only [List.mem_cons] at hmem
              rcases hmem with heq | hmem'
              · exfalso; exact huniq i (by omega) ⟨by omega, heq⟩
              · exact hmem'
            else
              simp only [g, hik, ↓reduceIte]
              have hmem := hf (i + 1) (by omega)
              simp only [List.mem_cons] at hmem
              rcases hmem with heq | hmem'
              · exfalso; exact huniq (i + 1) (by omega) ⟨by omega, heq⟩
              · exact hmem'
          rcases ih g hg with ⟨i, j, hij, hj, hgij⟩
          refine ⟨if i < k then i else i + 1, if j < k then j else j + 1, ?_, ?_, ?_⟩
          · split <;> split <;> omega
          · split <;> omega
          · dsimp only [g] at hgij
            by_cases hik : i < k <;> by_cases hjk : j < k <;>
              simpa only [hik, hjk, ↓reduceIte, Bool.false_eq_true] using hgij
      · have hf' : ∀ i ≤ U'.length, f i ∈ U' := by
          intro i hi
          have hmem := hf i (by omega)
          simp only [List.mem_cons] at hmem
          rcases hmem with heq | hmem'
          · exfalso; exact hno_u i (by omega) heq
          · exact hmem'
        rcases ih f hf' with ⟨i, j, hij, hj, hfij⟩
        exact ⟨i, j, hij, by omega, hfij⟩
  have nonw0_eventually_none : ∀ (b₀ : Bool) (M₀ Z₀ : List ℕ),
      ∃ N, iterNonW0DefWall N (b₀, M₀, Z₀) = none := by
    intro b₀ M₀ Z₀
    let B := cellSpanDefWall M₀ Z₀
    let U := statesUpTo B
    refine ⟨U.length, ?_⟩
    cases hUN : iterNonW0DefWall U.length (b₀, M₀, Z₀) with
    | none => rfl
    | some _ =>
      exfalso
      have hall_some : ∀ i ≤ U.length, ∃ s, iterNonW0DefWall i (b₀, M₀, Z₀) = some s := by
        intro i hi
        cases hi_eq : iterNonW0DefWall i (b₀, M₀, Z₀) with
        | some s => exact ⟨s, rfl⟩
        | none =>
          have hnoneN := iterNonW0_none_mono i (U.length - i) (b₀, M₀, Z₀) hi_eq
          have heq_len : i + (U.length - i) = U.length := by omega
          rw [heq_len, hUN] at hnoneN
          cases hnoneN
      let f : ℕ → Bool × List ℕ × List ℕ :=
        fun i => (iterNonW0DefWall i (b₀, M₀, Z₀)).getD (false, [], [])
      have hf_eq : ∀ i ≤ U.length, iterNonW0DefWall i (b₀, M₀, Z₀) = some (f i) := by
        intro i hi
        rcases hall_some i hi with ⟨s, hs⟩
        simp only [f, hs, Option.getD_some]
      have hf_mem : ∀ i ≤ U.length, f i ∈ U := by
        intro i hi
        have hs := hf_eq i hi
        rcases hfi : f i with ⟨b', M', Z'⟩
        rw [hfi] at hs
        exact mem_statesUpTo B b' M' Z' (iterNonW0_span_le i b₀ b' M₀ Z₀ M' Z' hs)
      rcases fn_pigeonhole U f hf_mem with ⟨i, j, hij, hj, hfij⟩
      have hsi := hf_eq i (by omega)
      have hsj := hf_eq j hj
      have hadd := iterNonW0_split_some (n := j - i) hsi
      have hij_eq : i + (j - i) = j := by omega
      rw [hij_eq, hsj, ← hfij] at hadd
      exact no_nonw0_cycle (j - i) (f i) (by omega) hadd.symm
  have stepNonW0_eq_of_not_w0 : ∀ (b : Bool) (M₀ Z₀ : List ℕ),
      ¬(b = true ∧ M₀ = []) →
      stepNonW0DefWall (b, M₀, Z₀) = stepDefaultDefWall (b, M₀, Z₀) := by
    intro b M₀ Z₀ hnot
    cases b with
    | false => rfl
    | true =>
      cases M₀ with
      | nil => exact False.elim (hnot ⟨rfl, rfl⟩)
      | cons _ _ => rfl
  have nonw0_exit : ∀ (N : ℕ) (b₀ : Bool) (M₀ Z₀ : List ℕ),
      iterNonW0DefWall N (b₀, M₀, Z₀) = none →
      (∃ (k : ℕ) (b' : Bool) (M' Z' : List ℕ),
        iterStepDefWall k (b₀, M₀, Z₀) = some (b', M', Z') ∧
        stepDefaultDefWall (b', M', Z') = none) ∨
      (∃ (k : ℕ) (Z' : List ℕ),
        iterStepDefWall k (b₀, M₀, Z₀) = some (true, [], Z') ∧
        ∀ j < k, ∀ bj Mj Zj,
          iterStepDefWall j (b₀, M₀, Z₀) = some (bj, Mj, Zj) → ¬(bj = true ∧ Mj = [])) := by
    intro N
    induction N with
    | zero => intro _ _ _ h0; cases h0
    | succ N ih =>
      intro b₀ M₀ Z₀ hN
      by_cases hw0 : b₀ = true ∧ M₀ = []
      · rcases hw0 with ⟨rfl, rfl⟩
        exact Or.inr ⟨0, Z₀, rfl, fun _ hj => by omega⟩
      · simp only [iterNonW0DefWall, stepNonW0_eq_of_not_w0 b₀ M₀ Z₀ hw0] at hN
        cases hs : stepDefaultDefWall (b₀, M₀, Z₀) with
        | none => exact Or.inl ⟨0, b₀, M₀, Z₀, rfl, hs⟩
        | some s1 =>
          rw [hs] at hN
          rcases s1 with ⟨b₁, M₁, Z₁⟩
          rcases ih b₁ M₁ Z₁ hN with ⟨k, b', M', Z', hk, hnone⟩ | ⟨k, Z', hk, hmin⟩
          · refine Or.inl ⟨k + 1, b', M', Z', ?_, hnone⟩
            simp only [iterStepDefWall, hs]
            exact hk
          · refine Or.inr ⟨k + 1, Z', ?_, ?_⟩
            · simp only [iterStepDefWall, hs]
              exact hk
            · intro j hj bj Mj Zj hmj
              cases j with
              | zero =>
                simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at hmj
                rcases hmj with ⟨rfl, rfl, rfl⟩
                exact hw0
              | succ j' =>
                simp only [iterStepDefWall, hs] at hmj
                exact hmin j' (by omega) bj Mj Zj hmj
  have w0_one_bounce : ∀ (Z_cur : List ℕ),
      (∃ (n : ℕ) (b' : Bool) (M' Z' : List ℕ),
        iterStepDefWall n (true, [], Z_cur) = some (b', M', Z') ∧
        stepDefaultDefWall (b', M', Z') = none) ∨
      (∃ (n : ℕ) (Z_next : List ℕ),
        iterStepDefWall n (true, [], Z_cur) = some (true, [], Z_next) ∧
        BounceStepDefWall Z_cur Z_next) := by
    intro Z_cur
    rcases nonw0_eventually_none false [] (0 :: Z_cur) with ⟨N, hN⟩
    rcases nonw0_exit N false [] (0 :: Z_cur) hN with
      ⟨k, b', M', Z', hk, hnone⟩ | ⟨k, Z_next, hk, hmin⟩
    · refine Or.inl ⟨k + 1, b', M', Z', ?_, hnone⟩
      simp only [iterStepDefWall, stepDefaultDefWall]
      exact hk
    · have hn : iterStepDefWall (k + 1) (true, [], Z_cur) = some (true, [], Z_next) := by
        simp only [iterStepDefWall, stepDefaultDefWall]
        exact hk
      refine Or.inr ⟨k + 1, Z_next, hn, ⟨k + 1, by omega, hn, ?_⟩⟩
      intro j hj0 hjk bj Mj Zj hmj
      cases j with
      | zero => omega
      | succ j' =>
        simp only [iterStepDefWall, stepDefaultDefWall] at hmj
        exact hmin j' (by omega) bj Mj Zj hmj
  have bounceChain_snoc : ∀ (m : ℕ) (Z_a Z_b Z_c : List ℕ),
      BounceChainDefWall m Z_a Z_b → BounceStepDefWall Z_b Z_c →
      BounceChainDefWall (m + 1) Z_a Z_c := by
    intro m
    induction m with
    | zero =>
      intro Z_a Z_b Z_c h0 hstep
      simp only [BounceChainDefWall] at h0
      subst h0
      exact ⟨Z_c, hstep, rfl⟩
    | succ m ih =>
      intro Z_a Z_b Z_c ⟨Z_mid, h1, hrest⟩ hstep
      exact ⟨Z_mid, h1, ih Z_mid Z_b Z_c hrest hstep⟩
  have terminates_from_w0 : ∀ (Z₀ : List ℕ),
      ∃ (n : ℕ) (b' : Bool) (M' Z' : List ℕ),
        iterStepDefWall n (true, [], Z₀) = some (b', M', Z') ∧
        stepDefaultDefWall (b', M', Z') = none := by
    intro Z₀
    let Bmax := 51 * spanZDefWall Z₀ + 88
    have go : ∀ (rem m : ℕ) (Z_m : List ℕ),
        m + rem = Bmax + 1 →
        BounceChainDefWall m Z₀ Z_m →
        ∃ (n : ℕ) (b' : Bool) (M' Z' : List ℕ),
          iterStepDefWall n (true, [], Z_m) = some (b', M', Z') ∧
          stepDefaultDefWall (b', M', Z') = none := by
      intro rem
      induction rem with
      | zero =>
        intro m Z_m hsum hch
        have hle : m ≤ Bmax := hbounce m Z₀ Z_m hch
        omega
      | succ rem' ih =>
        intro m Z_m hsum hch
        rcases w0_one_bounce Z_m with ⟨n1, b', M', Z', hn1, hnone⟩ | ⟨n1, Z_next, hn1, hbstep⟩
        · exact ⟨n1, b', M', Z', hn1, hnone⟩
        · have hch' := bounceChain_snoc m Z₀ Z_m Z_next hch hbstep
          rcases ih (m + 1) Z_next (by omega) hch' with ⟨n2, b', M', Z', hn2, hnone⟩
          refine ⟨n1 + n2, b', M', Z', ?_, hnone⟩
          rw [iterStep_add n1 n2 _ _ hn1]
          exact hn2
    exact go (Bmax + 1) 0 Z₀ (by omega) rfl
  rcases nonw0_eventually_none isER M Z with ⟨N, hN⟩
  rcases nonw0_exit N isER M Z hN with ⟨k, b', M', Z', hk, hnone⟩ | ⟨k, Z₀, hk, _⟩
  · exact ⟨k, b', M', Z', hk, hnone⟩
  · rcases terminates_from_w0 Z₀ with ⟨n2, b', M', Z', hn2, hnone⟩
    refine ⟨k + n2, b', M', Z', ?_, hnone⟩
    rw [iterStep_add k n2 _ _ hk]
    exact hn2

end Solution

end BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE
