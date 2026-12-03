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
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.Part0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Shared Proof Module `Part1` for `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver
open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH


-- ============================================================================
-- 8. Monotonicity in Fuel (`ok*_mono`)
-- ============================================================================

private abbrev Lex5 :=
  Prod.Lex (· < · : ℕ → ℕ → Prop)
    (Prod.Lex (· < · : ℕ → ℕ → Prop)
      (Prod.Lex (· < · : ℕ → ℕ → Prop)
        (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop))))

private theorem lex5_1 {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℕ} (h : a₁ < a₂) :
    Lex5 (a₁, b₁, c₁, d₁, e₁) (a₂, b₂, c₂, d₂, e₂) :=
  Prod.Lex.left _ _ h

private theorem lex5_2 {a b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℕ} (h : b₁ < b₂) :
    Lex5 (a, b₁, c₁, d₁, e₁) (a, b₂, c₂, d₂, e₂) :=
  Prod.Lex.right _ (Prod.Lex.left _ _ h)

private theorem lex5_3 {a b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℕ} (hb : b₁ ≤ b₂) (hc : c₁ < c₂) :
    Lex5 (a, b₁, c₁, d₁, e₁) (a, b₂, c₂, d₂, e₂) := by
  rcases Nat.eq_or_lt_of_le hb with rfl | hlt
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hc))
  · exact lex5_2 hlt

private theorem lex5_4 {a b₁ b₂ c d₁ d₂ e₁ e₂ : ℕ} (hb : b₁ ≤ b₂) (hd : d₁ < d₂) :
    Lex5 (a, b₁, c, d₁, e₁) (a, b₂, c, d₂, e₂) := by
  rcases Nat.eq_or_lt_of_le hb with rfl | hlt
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hd)))
  · exact lex5_2 hlt

private theorem lex5_5 {a b c d e₁ e₂ : ℕ} (he : e₁ < e₂) :
    Lex5 (a, b, c, d, e₁) (a, b, c, d, e₂) :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ he)))

private theorem lex5_5_eq {a b₁ b₂ c d₁ d₂ e₁ e₂ : ℕ}
    (hb : b₁ = b₂) (hd : d₁ = d₂) (he : e₁ < e₂) :
    Lex5 (a, b₁, c, d₁, e₁) (a, b₂, c, d₂, e₂) := by
  subst hb; subst hd
  exact lex5_5 he

mutual

theorem okBrNormal_mono (c b : ℕ) (R : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okBrNormal c b R f₁ = true) : okBrNormal c b R f₂ = true := by
  match R with
  | [] => unfold okBrNormal at h ⊢; exact h
  | f :: rs =>
      unfold okBrNormal at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split_ifs at h ⊢
      · exact okEr_mono _ _ _ _ f₁ f₂ hf h.2
      · exact okBrNormal_mono _ _ _ f₁ f₂ hf h.2
termination_by (f₁, rMeasure R, 0, 0, 1)
decreasing_by
  all_goals
    simp_wf
    exact lex5_2 (by simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))

theorem okBrEp_mono (j c_sub b_sub : ℕ) (R : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okBrEp j c_sub b_sub R f₁ = true) : okBrEp j c_sub b_sub R f₂ = true := by
  match R with
  | [] =>
      unfold okBrEp at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okBrNormal_mono _ _ _ f₁ f₂ hf h.2⟩
  | f :: rs =>
      unfold okBrEp at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split_ifs at h ⊢
      · exact okBrNormal_mono _ _ _ f₁ f₂ hf h.2
      · exact okEr_mono _ _ _ _ f₁ f₂ hf h.2
termination_by (f₁, rMeasure R, 0, 0, 2)
decreasing_by
  · exact lex5_5 (show 1 < 2 by decide)
  · exact lex5_2 (rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))
  · simp_wf; exact lex5_2 (by simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))

theorem okClEp_mono (j c_sub b_sub : ℕ) (R : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okClEp j c_sub b_sub R f₁ = true) : okClEp j c_sub b_sub R f₂ = true := by
  unfold okClEp at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, okEr_mono _ _ _ _ f₁ f₂ hf h.2⟩
termination_by (f₁, rMeasure R + 1, 0, 0, 0)
decreasing_by
  simp_wf; exact lex5_2 (by omega)

theorem okErEp_mono (j c_sub b_sub : ℕ) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okErEp j c_sub b_sub f₁ = true) : okErEp j c_sub b_sub f₂ = true := by
  unfold okErEp at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases f₁ with
  | zero => nomatch h.2
  | succ f₁' =>
      cases f₂ with
      | zero => omega
      | succ f₂' => exact okClEp_mono j c_sub b_sub _ f₁' f₂' (by omega) h.2
termination_by (f₁, 0, 0, 0, 0)
decreasing_by
  exact lex5_1 (by omega)

theorem okErO1_mono (d0 dR c b : ℕ) (rest : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okErO1 d0 dR c b rest f₁ = true) : okErO1 d0 dR c b rest f₂ = true := by
  unfold okErO1 at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  split_ifs at h ⊢
  · exact okBrNormal_mono _ _ _ f₁ f₂ hf h.2
  · exact okEr_mono _ _ _ _ f₁ f₂ hf h.2
  · exact okBrNormal_mono _ _ _ f₁ f₂ hf h.2
  · exact okEr_mono _ _ _ _ f₁ f₂ hf h.2
  · exact okBrEp_mono _ _ _ _ f₁ f₂ hf h.2
  · cases rest with
    | nil => exact okErEp_mono _ _ _ f₁ f₂ hf h.2
    | cons _ _ => exact h.2
  · exact h.2
termination_by (f₁, d0 + dR + 1 + rMeasure rest, c, dR + 1 + onesR rest, 4)
decreasing_by
  all_goals
    simp_wf
    exact lex5_2 (by omega)

theorem okBrO1_mono (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okBrO1 d0 c b R f₁ = true) : okBrO1 d0 c b R f₂ = true := by
  match R with
  | [] => unfold okBrO1 at h ⊢; exact h
  | g :: gs =>
      unfold okBrO1 at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split_ifs at h ⊢ with hco h13 h5 h2
      · cases f₁ with
        | zero => nomatch h.2
        | succ f₁' =>
            cases f₂ with
            | zero => omega
            | succ f₂' => exact okClXs_mono c b _ f₁' f₂' (by omega) h.2
      · exact okEr_mono 0 (c - 4) b _ f₁ f₂ hf h.2
      · exact h.2
      · exact h.2
      · exact h.2
termination_by (f₁, d0 + rMeasure R, c, onesR R + 1, 3)
decreasing_by
  · exact lex5_1 (by omega)
  · simp_wf
    have hpush := rMeasure_pushZerosR_le (d0 - 1) (pushW01Ones (peelZeroR (g :: gs)).1
      (peelZeroR (g :: gs)).2)
    have hpw := rMeasure_pushW01Ones_peelZeroR_le g gs
    exact lex5_3 (by omega) (by omega)

theorem okFr_mono (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okFr d0 c b R f₁ = true) : okFr d0 c b R f₂ = true := by
  match R with
  | [] => unfold okFr at h ⊢; exact h
  | (.O1, _) :: _ => unfold okFr at h ⊢; exact h
  | (.Z00, _) :: rest =>
      unfold okFr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okBrO1_mono (d0 + 2) c b rest f₁ f₂ hf h.2⟩
  | (.W001, d) :: rest =>
      unfold okFr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okEr_mono (d0 + 3) c b (peelW001 d rest) f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.O1, _) :: _ => unfold okFr at h ⊢; exact h
  | (.W01, _) :: [] =>
      unfold okFr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b [] f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.W001, d2) :: rest =>
      unfold okFr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b ((.W001, d2) :: rest) f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.Z00, d2) :: rest =>
      unfold okFr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b ((.Z00, d2) :: rest) f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.W01, d2) :: rest =>
      unfold okFr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b ((.W01, d2) :: rest) f₁ f₂ hf h.2⟩
termination_by (f₁, d0 + rMeasure R, c, onesR R + 1, 4)
decreasing_by
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · simp only [rMeasure, onesR, rMeasure_peelW001, onesR_peelW001]
    exact lex5_4 (by omega) (by omega)
  all_goals
    simp only [rMeasure, onesR]
    exact lex5_4 (by omega) (by omega)

theorem okEr_mono (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okEr d0 c b R f₁ = true) : okEr d0 c b R f₂ = true := by
  match R with
  | [] => unfold okEr at h ⊢; exact h
  | (.W001, d) :: rest =>
      unfold okEr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okEr_mono (d0 + 3 * d + 3) c b rest f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.O1, _) :: _ => unfold okEr at h ⊢; exact h
  | (.W01, _) :: [] =>
      unfold okEr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b [] f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.W001, d2) :: rest =>
      unfold okEr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b ((.W001, d2) :: rest) f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.Z00, d2) :: rest =>
      unfold okEr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b ((.Z00, d2) :: rest) f₁ f₂ hf h.2⟩
  | (.W01, _) :: (.W01, d2) :: rest =>
      unfold okEr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono (d0 + 2) c b ((.W01, d2) :: rest) f₁ f₂ hf h.2⟩
  | (.O1, dR) :: rest =>
      unfold okEr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okErO1_mono d0 dR c b rest f₁ f₂ hf h.2⟩
  | (.Z00, _) :: [] => unfold okEr at h ⊢; exact h
  | (.Z00, dz) :: g :: gs =>
      unfold okEr at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      by_cases hg : g.1 = .O1
      · rw [ite_eq_left hg] at h2 ⊢; exact h2
      · rw [ite_eq_right hg] at h2 ⊢
        by_cases hco : okPeelEr d0 c (g :: gs) (peelZeroR (g :: gs)).1 = true ∧
            decide (countO1 (pushZerosR (d0 + 2)
            (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2)) ≤ 2) = true
        · rw [ite_eq_left hco] at h2 ⊢
          by_cases h13 : (c = 1 || c = 3) = true
          · rw [ite_eq_left h13] at h2 ⊢
            cases f₁ with
            | zero => nomatch h2
            | succ f₁' =>
                cases f₂ with
                | zero => omega
                | succ f₂' => exact okClXs_mono c b _ f₁' f₂' (by omega) h2
          · rw [ite_eq_right h13] at h2 ⊢
            by_cases h5 : 5 ≤ c
            · rw [dite_eq_left h5] at h2 ⊢
              exact okEr_mono 0 (c - 4) b _ f₁ f₂ hf h2
            · rw [dite_eq_right h5] at h2 ⊢; exact h2
        · rw [ite_eq_right hco] at h2 ⊢; exact h2
termination_by (f₁, d0 + rMeasure R, c, onesR R, 5)
decreasing_by
  · simp only [rMeasure, onesR]; exact lex5_4 (by omega) (by omega)
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · exact lex5_1 (by omega)
  · simp_wf
    have hpush := rMeasure_pushZerosR_le (d0 + 1) (pushW01Ones (peelZeroR (g :: gs)).1
      (peelZeroR (g :: gs)).2)
    have hpw := rMeasure_pushW01Ones_peelZeroR_le g gs
    have hrg : rMeasure ((.Z00, dz) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)

theorem okClXs_mono (c b : ℕ) (R : List (OldTokR × ℕ)) (f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (h : okClXs c b R f₁ = true) : okClXs c b R f₂ = true := by
  match R with
  | [] => unfold okClXs at h ⊢; exact h
  | f :: rs =>
      unfold okClXs at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      split_ifs at h ⊢
      · exact h.2
      · exact okEr_mono 0 _ b (f :: rs) f₁ f₂ hf h.2
      · exact okBrNormal_mono _ (b + 2) _ f₁ f₂ hf h.2
      · exact okEr_mono 0 (c - 4) b _ f₁ f₂ hf h.2
      · exact h.2
termination_by (f₁, rMeasure R + 1, 0, 0, 0)
decreasing_by
  all_goals
    simp_wf
    have hle := rMeasure_peelZeroR_le (f :: rs)
    exact lex5_2 (by omega)

end

-- ============================================================================
-- 9. `okEr` Drain Identities & Base Lemmas
-- ============================================================================

theorem okEr_pushW001_zero (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) :
    okEr d0 c b (pushW001 0 R) fuel = okEr (d0 + 3) c b R fuel := by
  cases R with
  | nil =>
      change okEr d0 c b [(.W001, 0)] fuel = okEr (d0 + 3) c b [] fuel
      conv_lhs => unfold okEr
      simp only [countO1, Nat.zero_le, decide_true, Bool.true_and, Nat.mul_zero, Nat.add_zero]
      conv_lhs => unfold okEr
      conv_rhs => unfold okEr
      simp only [countO1, Nat.zero_le, decide_true, Bool.true_and]
      cases decide (7 ≤ b) <;> cases decide (1 ≤ c) <;> rfl
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | W001 =>
          change okEr d0 c b ((.W001, df + 1) :: rs) fuel = okEr (d0 + 3) c b
            ((.W001, df) :: rs) fuel
          conv_lhs => unfold okEr
          conv_rhs => unfold okEr
          dsimp only
          have hd : d0 + 3 * (df + 1) + 3 = d0 + 3 + 3 * df + 3 := by omega
          rw [show countO1 ((.W001, df + 1) :: rs) = countO1 ((.W001, df) :: rs) from rfl, hd]
      | Z00 | W01 | O1 =>
          have hcons (t : OldTokR) :
              okEr d0 c b ((.W001, 0) :: (t, df) :: rs) fuel =
              okEr (d0 + 3) c b ((t, df) :: rs) fuel := by
            conv_lhs => unfold okEr
            simp only [Nat.mul_zero, Nat.add_zero]
            change (decide (countO1 ((t, df) :: rs) ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c) &&
              okEr (d0 + 3) c b ((t, df) :: rs) fuel) = okEr (d0 + 3) c b ((t, df) :: rs) fuel
            by_cases hguard : (decide (countO1 ((t, df) :: rs) ≤ 2) && decide (7 ≤ b)
              && decide (1 ≤ c)) = true
            · rw [hguard, Bool.true_and]
            · have hf : (decide (countO1 ((t, df) :: rs) ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c))
                = false := by
                cases h : (decide (countO1 ((t, df) :: rs) ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c))
                · rfl
                · exact absurd h hguard
              conv_rhs => unfold okEr
              rw [hf, Bool.false_and, Bool.false_and]
          exact hcons _

theorem okEr_drain_3k :
    ∀ (k c b : ℕ) {R : List (OldTokR × ℕ)} (fuel : ℕ),
      MrgR R → AncR R →
      notHeadO1 R = true → noZ00BeforeO1 R = true →
      R ≠ [] → countO1 R ≤ 2 → 7 ≤ b → 4 * 2 ^ k - 3 ≤ c →
      okEr 0 c b (pushZerosR (3 * k) R) fuel =
        okEr (3 * k) (c - 4 * (2 ^ k - 1)) b R fuel
  | 0, c, b, _, _, _, _, _, _, _, _, _, _ => by
      simp [pushZerosR, prependZ00]
  | k + 1, c, b, R, fuel, hm, ha, hno1, hnz, hne, hco, hb, hc => by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hsplit1 : pushZerosR (3 * (k + 1)) R = pushZerosR (3 * k) (pushZerosR 3 R) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by omega,
          pushZerosR_add (3 * k) 3 hm ha hno1 hnz hne]
      rw [hsplit1]
      have hck : 4 * 2 ^ k - 3 ≤ c := by rw [Nat.pow_succ] at hc; omega
      rw [okEr_drain_3k k c b fuel
        (mrgR_pushZerosR 3 hm) (ancR_pushZerosR 3 hne ha)
        (notHeadO1_pushZerosR 3 hno1) (noZ00_pushZerosR 3 hno1 hnz)
        (pushZerosR_ne_nil 3 hne) (by rw [countO1_pushZerosR]; exact hco) hb hck]
      have hp3 : pushZerosR 3 R = (.Z00, 0) :: bumpZeroR R := rfl
      rw [hp3]
      have hbnne : bumpZeroR R ≠ [] := bumpZeroR_ne_nil hne
      rcases List.exists_cons_of_ne_nil hbnne with ⟨g, gs, hbg⟩
      have hgno1 : g.1 ≠ .O1 := by
        have h := notHeadO1_bumpZeroR hno1
        rw [hbg] at h
        rcases g with ⟨tg, dg⟩
        cases tg with
        | O1 => nomatch h
        | Z00 | W01 | W001 => intro hc; nomatch hc
      have hpb : peelZeroR (g :: gs) = (0, R) := by
        rw [← hbg]; exact peelZeroR_bumpZeroR hm ha hno1 hnz hne
      have hpw : pushW01Ones 0 R = (.W01, 0) :: R := rfl
      set c₁ := c - 4 * (2 ^ k - 1)
      have hc₁_ge : 4 * 2 ^ k + 1 ≤ c₁ := by dsimp [c₁]; rw [Nat.pow_succ] at hc; omega
      have hc₁_5 : 5 ≤ c₁ := by omega
      have hc₁_1 : 1 ≤ c₁ := by omega
      have hnot13 : (decide (c₁ = 1) || decide (c₁ = 3)) = false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
      have hco_lhs : countO1 ((.Z00, 0) :: g :: gs) ≤ 2 := by
        rw [← hbg]; simp [countO1, countO1_bumpZeroR, hco]
      have hco_cl : countO1 (pushZerosR (3 * k + 2)
          (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2)) ≤ 2 := by
        rw [hpb]; simp [countO1_pushZerosR, pushW01Ones, countO1, hco]
      rw [hbg]
      have hok_p : okPeelEr (3 * k) c₁ (g :: gs) (peelZeroR (g :: gs)).1 = true := by
        rw [hpb]; rfl
      conv_lhs => unfold okEr
      rw [decide_eq_true hco_lhs, decide_eq_true hb, decide_eq_true hc₁_1]
      simp only [Bool.true_and, ite_eq_right hgno1, hok_p, decide_eq_true hco_cl, ↓reduceIte]
      rw [show (c₁ = 1 || c₁ = 3) = false from hnot13]
      simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc₁_5, hpb, hpw]
      have hsplit2 : pushZerosR (3 * k + 1) ((.W01, 0) :: R) =
          pushZerosR (3 * k) (pushW001 0 R) := by
        rw [← hpw, pushZerosR_add (3 * k) 1 (mrgR_pushW01Ones 0 hm hno1) (ancR_pushW01Ones 0 ha)
          (notHeadO1_pushW01Ones 0 R) (noZ00_pushW01Ones 0 hnz) (pushW01Ones_ne_nil 0 R)]
        rfl
      rw [hsplit2]
      have hno1_w : notHeadO1 (pushW001 0 R) = true := by
        cases R with
        | nil => rfl
        | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> rfl
      rw [okEr_drain_3k k (c₁ - 4) b fuel
        (mrgR_pushW001 0 hm) (ancR_pushW001 0 ha)
        hno1_w (noZ00_pushW001 0 hnz)
        (pushRun_ne_nil .W001 0 R) (by rw [countO1_pushW001]; exact hco) hb (by omega)]
      rw [okEr_pushW001_zero]
      have hc_eq : c₁ - 4 - 4 * (2 ^ k - 1) = c - 4 * (2 ^ (k + 1) - 1) := by
        dsimp [c₁]; rw [Nat.pow_succ]; omega
      rw [hc_eq, show 3 * k + 3 = 3 * (k + 1) by omega]

theorem okErO1_nil {d0 c b : ℕ} (hc : 1 ≤ c) (hb : 7 ≤ b) :
    okErO1 d0 0 c b [] 0 = true := by
  unfold okErO1
  simp only [countO1, Nat.zero_le, decide_true, decide_eq_true hb, decide_eq_true hc,
    notHeadO1, Bool.true_and]
  by_cases hd0 : d0 = 0
  · rw [ite_eq_left hd0]
    simp only [Nat.zero_div, ↓reduceIte, Nat.zero_add, Nat.pow_one]
    unfold okBrNormal okBase
    simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
      decide_eq_true (show 3 ≤ 2 * (c + 1) - 1 by omega),
      decide_eq_true (show 7 ≤ b + 2 by omega),
      Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
      decide_eq_true (show 3 ≤ b + 2 by omega)]
  · rw [ite_eq_right hd0]
    by_cases hev : d0 % 2 = 0
    · rw [ite_eq_left hev]
      simp only [Nat.zero_div, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
      have hp : 2 ≤ 2 ^ (d0 / 2 + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_pow (d0 / 2) 2 (by omega); omega
      have hmul : 2 ≤ 2 ^ (d0 / 2 + 1) * c := Nat.le_trans hp (Nat.le_mul_of_pos_right _ hc)
      unfold okBrNormal okBase
      simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
        decide_eq_true (show 3 ≤ 2 ^ (d0 / 2 + 1) * c + 1 + 1 - 1 by omega),
        decide_eq_true (show 7 ≤ b + d0 + 2 by omega),
        Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
        decide_eq_true (show 3 ≤ b + d0 + 2 by omega)]
    · rw [ite_eq_right hev]; simp only [↓reduceIte]
      unfold okBrEp okBrNormal okBase
      have hp : 4 ≤ 2 ^ ((d0 - 1) / 2 + 2) := by
        have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 2 ≤ (d0 - 1) / 2 + 2 by omega)
        simpa using h
      have hmul : 4 ≤ 2 ^ ((d0 - 1) / 2 + 2) * c := Nat.le_trans hp (Nat.le_mul_of_pos_right _ hc)
      simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
        decide_eq_true hb, decide_eq_true hc,
        decide_eq_true (show 3 ≤ 2 ^ ((d0 - 1) / 2 + 2) * c - 1 by omega),
        decide_eq_true (show 7 ≤ b + 2 * ((d0 - 1) / 2) + 4 by omega),
        Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
        decide_eq_true (show 3 ≤ b + 2 * ((d0 - 1) / 2) + 4 by omega)]

theorem okClEp_sound_f0 {j cs bs : ℕ} (hbs : 7 ≤ bs) (hcs : 1 ≤ cs)
    (h5 : 5 ≤ (2 ^ (j + 1)) * cs - 1) :
    okClEp j cs bs [(.Z00, 0), (.W01, 0)] 0 = true := by
  set c0 := (2 ^ (j + 1)) * cs - 1
  set b0 := bs + 2 * j + 2
  unfold okClEp
  simp only [countO1, Nat.zero_le, decide_true, decide_eq_true hbs, decide_eq_true hcs,
    notHeadO1, Bool.true_and]
  change okEr 0 c0 b0 [(.Z00, 0), (.W01, 0)] 0 = true
  unfold okEr
  have hnot13 : (decide (c0 = 1) || decide (c0 = 3)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
  simp only [countO1, Nat.zero_le, decide_true, decide_eq_true (show 7 ≤ b0 by omega),
    decide_eq_true (show 1 ≤ c0 by omega), Bool.true_and, reduceCtorEq, ↓reduceIte,
    peelZeroR, okPeelEr, pushW01Ones, pushZerosR, prependZ00, bumpZeroR, pushW001, pushRun,
    show (1 : ℕ) ≤ 2 by decide]
  rw [show (c0 = 1 || c0 = 3) = false from hnot13]
  simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left h5]
  change okEr 0 (c0 - 4) b0 [(.W001, 0), (.O1, 0)] 0 = true
  unfold okEr
  simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
    decide_eq_true (show 7 ≤ b0 by omega), decide_eq_true (show 1 ≤ c0 - 4 by omega),
    Bool.true_and, Nat.mul_zero, Nat.zero_add]
  unfold okEr
  simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
    decide_eq_true (show 7 ≤ b0 by omega), decide_eq_true (show 1 ≤ c0 - 4 by omega),
    Bool.true_and]
  exact okErO1_nil (by omega) (by omega)

theorem okErO1_one_nil {d0 c b : ℕ} (hd0 : 1 ≤ d0) (hc : 3 ≤ c) (hb : 7 ≤ b) :
    okErO1 d0 1 c b [] 1 = true := by
  unfold okErO1
  simp only [countO1, Nat.zero_le, decide_true, decide_eq_true hb,
    decide_eq_true (show 1 ≤ c by omega), notHeadO1, Bool.true_and,
    ite_eq_right (show d0 ≠ 0 by omega)]
  by_cases hev : d0 % 2 = 0
  · rw [ite_eq_left hev]
    simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide,
      Nat.pow_zero, Nat.one_mul]
    unfold okEr okBase
    have hp : 2 ≤ 2 ^ (d0 / 2 + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_pow (d0 / 2) 2 (by omega); omega
    have hmul : 6 ≤ 2 ^ (d0 / 2 + 1) * c := Nat.mul_le_mul hp hc
    simp only [countO1, Nat.zero_le, decide_true,
      decide_eq_true (show 7 ≤ b + d0 + 2 by omega),
      decide_eq_true (show 1 ≤ 2 ^ (d0 / 2 + 1) * c + 1 + 1 - 1 by omega),
      Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
      decide_eq_true (show 3 ≤ b + d0 + 2 by omega), Bool.true_and]
  · rw [ite_eq_right hev]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    unfold okErEp
    simp only [decide_eq_true hb, decide_eq_true (show 1 ≤ c by omega), Bool.true_and]
    apply okClEp_sound_f0 hb (by omega)
    have h2 : 2 ≤ 2 ^ ((d0 - 1) / 2 + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_pow ((d0 - 1) / 2) 2 (by omega); omega
    have hmul : 6 ≤ 2 ^ ((d0 - 1) / 2 + 1) * c := Nat.mul_le_mul h2 hc
    omega

theorem ok_M_minus_3_o1_sound {M : ℕ} (hM : 4 ≤ M) :
    okClXs 1 (2 * M + 1)
      (pushZerosR (3 * (M - 3) + 2) [(.W01, 0), (.W01, 0), (.O1, 0)]) 0 = true := by
  set k := M - 3
  have hk1 : 1 ≤ k := by omega
  have hM_eq : M = k + 3 := by omega
  set R0 : List (OldTokR × ℕ) := [(.W01, 0), (.W01, 0), (.O1, 0)]
  have hm0 : MrgR R0 := by
    refine ⟨fun _ => rfl, fun h => by simp [oldStride] at h,
      ⟨fun _ => rfl, fun h => by simp [oldStride] at h, fun h => by simp [oldStride] at h⟩⟩
  have ha0 : AncR R0 :=
    ancR_nz (by decide) 0 (ancR_nz (by decide) 0 (ancR_nz (by decide) 0 trivial))
  have hno1_0 : notHeadO1 R0 = true := rfl
  have hnz_0 : noZ00BeforeO1 R0 = true := rfl
  have hne_0 : R0 ≠ [] := fun h => nomatch h
  have hp_r0 : peelZeroR (pushZerosR (3 * k + 2) R0) = (0, pushZerosR (3 * k + 1) R0) :=
    peelZeroR_pushZerosR_succ (3 * k + 1) hm0 ha0 hno1_0 hnz_0 hne_0
  have hne_push : pushZerosR (3 * k + 2) R0 ≠ [] := pushZerosR_ne_nil (3 * k + 2) hne_0
  rcases List.exists_cons_of_ne_nil hne_push with ⟨f, rs, hfrs⟩
  unfold okClXs
  rw [countO1_pushZerosR, decide_eq_true (by decide : countO1 R0 ≤ 2),
    decide_eq_true (by omega : 7 ≤ 2 * M + 1), notHeadO1_pushZerosR (3 * k + 2) hno1_0, hfrs]
  simp only [Bool.true_and]
  rw [← hfrs, hp_r0]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hj_eq : (2 * M + 1 - 3) / 2 + 1 = M := by omega
  rw [hj_eq]
  have hsplit1 : pushZerosR (3 * k + 2) R0 = pushZerosR (3 * k) ((.Z00, 0) :: R0) := by
    rw [pushZerosR_add (3 * k) 2 hm0 ha0 hno1_0 hnz_0 hne_0]; rfl
  rw [hsplit1]
  have hmZ : MrgR ((.Z00, 0) :: R0) := mrgR_cons_fixed rfl hm0
  have haZ : AncR ((.Z00, 0) :: R0) :=
    ancR_cons_of_ne_nil (OldTokR.Z00, 0) hne_0 ha0
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h2M : 2 ^ M = 8 * 2 ^ k := by rw [hM_eq, Nat.pow_add]; ring
  rw [okEr_drain_3k k (2 ^ M - 1) (2 * M + 1) 0 hmZ haZ rfl hnz_0 (fun h => nomatch h)
    (by decide) (by omega) (by omega)]
  set c1 := 2 ^ M - 1 - 4 * (2 ^ k - 1)
  have hc1_eq : c1 = 4 * 2 ^ k + 3 := by dsimp [c1]; omega
  have hc1_5 : 5 ≤ c1 := by omega
  have hnot13 : (decide (c1 = 1) || decide (c1 = 3)) = false := by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
  unfold okEr
  dsimp only [R0]
  simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
    decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true (show 1 ≤ c1 by omega),
    Bool.true_and, reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, pushW01Ones,
    countO1_pushZerosR]
  rw [show (c1 = 1 || c1 = 3) = false from hnot13]
  simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc1_5]
  set R1 : List (OldTokR × ℕ) := [(.W01, 0), (.O1, 0), (.W01, 0), (.O1, 0)]
  have hm1 : MrgR R1 := by
    refine ⟨fun _ => rfl, fun h => by simp [oldStride] at h,
      ⟨fun h => by simp [oldStride] at h, fun _ => by decide,
        ⟨fun _ => rfl, fun h => by simp [oldStride] at h, fun h => by simp [oldStride] at h⟩⟩⟩
  have ha1 : AncR R1 :=
    ancR_nz (by decide) 0 (ancR_nz (by decide) 0 (ancR_nz (by decide) 0 (ancR_nz (by
      decide) 0 trivial)))
  have hsplit2 : pushZerosR (3 * k + 1) R1 =
      pushZerosR (3 * k) [(.W001, 0), (.O1, 0), (.W01, 0), (.O1, 0)] := by
    rw [pushZerosR_add (3 * k) 1 hm1 ha1 rfl rfl (fun h => nomatch h)]; rfl
  rw [hsplit2]
  set R2 : List (OldTokR × ℕ) := [(.W001, 0), (.O1, 0), (.W01, 0), (.O1, 0)]
  have hm2 : MrgR R2 :=
    mrgR_pushW001 0 (mrgR_tail hm1)
  have ha2 : AncR R2 :=
    ancR_pushW001 0 (ancR_tail ha1)
  rw [okEr_drain_3k k (c1 - 4) (2 * M + 1) 0 hm2 ha2 rfl rfl (fun h => nomatch h)
    (by decide) (by omega) (by omega)]
  have hc2_eq : c1 - 4 - 4 * (2 ^ k - 1) = 3 := by omega
  rw [hc2_eq]
  unfold okEr
  dsimp only [R2]
  simp only [countO1, show (2 : ℕ) ≤ 2 by decide, decide_true,
    decide_eq_true (show 7 ≤ 2 * M + 1 by omega), show (1 : ℕ) ≤ 3 by decide,
    Bool.true_and, Nat.mul_zero, Nat.add_zero]
  unfold okEr
  simp only [countO1, show (2 : ℕ) ≤ 2 by decide, decide_true,
    decide_eq_true (show 7 ≤ 2 * M + 1 by omega), show (1 : ℕ) ≤ 3 by decide,
    Bool.true_and]
  -- Now `okErO1 (3 * k + 3) 0 3 (2 * M + 1) [(.W01, 0), (.O1, 0)] 0 = true`!
  unfold okErO1
  simp only [countO1, show (1 : ℕ) ≤ 1 by decide, decide_true,
    decide_eq_true (show 7 ≤ 2 * M + 1 by omega), show (1 : ℕ) ≤ 3 by decide,
    notHeadO1, Bool.true_and, show 3 * k + 3 ≠ 0 by omega, ↓reduceIte]
  by_cases hev : (3 * k + 3) % 2 = 0
  · rw [ite_eq_left hev]
    simp only [Nat.zero_div, Nat.pow_zero, Nat.one_mul]
    set nc := (2 ^ ((3 * k + 3) / 2 + 1)) * 3 + 1 + 1 - 1
    set nb := 2 * M + 1 + (3 * k + 3) + 2
    have hnc : 3 ≤ nc := by
      dsimp [nc]; have := Nat.one_le_pow ((3 * k + 3) / 2 + 1) 2 (by omega); omega
    unfold okBrNormal
    simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
      decide_eq_true hnc, decide_eq_true (show 7 ≤ nb by omega), notHeadO1, Bool.true_and,
      peelZeroR, show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte, show (2 : ℕ) / 2 = 1 by decide,
      Nat.pow_one]
    unfold okEr okBase
    simp only [countO1, Nat.zero_le, decide_true,
      decide_eq_true (show 7 ≤ nb + 2 by omega),
      decide_eq_true (show 1 ≤ 2 * (nc - 1) - 1 by omega),
      Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
      decide_eq_true (show 3 ≤ nb + 2 by omega), Bool.true_and]
  · rw [ite_eq_right hev]
    unfold okBrEp
    simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
      decide_eq_true (show 7 ≤ 2 * M + 1 by omega), show (1 : ℕ) ≤ 3 by decide,
      notHeadO1, Bool.true_and, peelZeroR, show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte,
      show (2 : ℕ) / 2 = 1 by decide]
    set j := (3 * k + 3 - 1) / 2
    have hcg : 3 ≤ 2 ^ (j + 2 + 1) * 3 - 1 := by
      have := Nat.one_le_pow (j + 2 + 1) 2 (by omega); omega
    unfold okBrNormal okBase
    simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
      decide_eq_true hcg, decide_eq_true (show 7 ≤ 2 * M + 1 + 2 * j + 4 + 2 * 1 by omega),
      Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
      decide_eq_true (show 3 ≤ 2 * M + 1 + 2 * j + 4 + 2 * 1 by omega)]


-- ============================================================================
-- 10. Unified `all2U` Family, Growth (`all2U_grow_ok`), Hit & Descent
-- ============================================================================

def all2U : List (OldTokR × ℕ) → Bool
  | [] => true
  | [(.O1, 0)] => true
  | [(.W01, 0)] => true
  | (.W001, _) :: rest => all2U rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then true
      else match rest with
      | [] => false
      | g :: gs =>
          if g.1 = .O1 then false
          else
            let p := peelZeroR (g :: gs)
            decide (p.1 = 0) && all2U p.2
  | _ => false
termination_by R => rMeasure R
decreasing_by
  · simp [rMeasure]
  · have hlt := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
    simp [rMeasure]; omega

def endsZW : List (OldTokR × ℕ) → Bool
  | [] => false
  | [(.O1, 0)] => false
  | [(.W01, 0)] => false
  | (.W001, _) :: rest => endsZW rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then true
      else match rest with
      | [] => false
      | g :: gs => endsZW (peelZeroR (g :: gs)).2
  | _ => false
termination_by R => rMeasure R
decreasing_by
  · simp [rMeasure]
  · have hlt := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
    simp [rMeasure]; omega

def keU (k : ℕ) : List (OldTokR × ℕ) → ℕ
  | [] => k
  | [(.O1, 0)] => k
  | [(.W01, 0)] => k + 1
  | (.W001, d) :: rest => keU (k + d + 1) rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then k + 1
      else match rest with
      | [] => k
      | g :: gs => keU (k + 1) (peelZeroR (g :: gs)).2
  | _ => k
termination_by R => rMeasure R
decreasing_by
  · simp [rMeasure]
  · have hlt := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
    simp [rMeasure]; omega

def dropU (k : ℕ) : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | [(.O1, 0)] => 0
  | [(.W01, 0)] => 0
  | (.W001, d) :: rest => dropU (k + d + 1) rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then 0
      else match rest with
      | [] => 0
      | g :: gs => 4 * 2 ^ k + dropU (k + 1) (peelZeroR (g :: gs)).2
  | _ => 0
termination_by R => rMeasure R
decreasing_by
  · simp [rMeasure]
  · have hlt := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
    simp [rMeasure]; omega

theorem all2U_z00_cons (g : OldTokR × ℕ) (gs : List (OldTokR × ℕ)) (hne : g :: gs ≠ [(.W01, 0)]) :
    all2U ((.Z00, 0) :: g :: gs) =
      if g.1 = .O1 then false
      else decide ((peelZeroR (g :: gs)).1 = 0) && all2U (peelZeroR (g :: gs)).2 := by
  rw [all2U]; simp only [ite_eq_right hne]

theorem endsZW_z00_cons (g : OldTokR × ℕ) (gs : List (OldTokR × ℕ)) (hne : g :: gs ≠ [(.W01, 0)]) :
    endsZW ((.Z00, 0) :: g :: gs) = endsZW (peelZeroR (g :: gs)).2 := by
  rw [endsZW]; simp only [ite_eq_right hne]

theorem keU_z00_cons (k : ℕ) (g : OldTokR × ℕ) (gs : List (OldTokR × ℕ))
    (hne : g :: gs ≠ [(.W01, 0)]) :
    keU k ((.Z00, 0) :: g :: gs) = keU (k + 1) (peelZeroR (g :: gs)).2 := by
  rw [keU]; simp only [ite_eq_right hne]

theorem dropU_z00_cons (k : ℕ) (g : OldTokR × ℕ) (gs : List (OldTokR × ℕ))
    (hne : g :: gs ≠ [(.W01, 0)]) :
    dropU k ((.Z00, 0) :: g :: gs) = 4 * 2 ^ k + dropU (k + 1) (peelZeroR (g :: gs)).2 := by
  rw [dropU]; simp only [ite_eq_right hne]

theorem bumpZeroR_ne_w01 (R : List (OldTokR × ℕ)) : bumpZeroR R ≠ [(.W01, 0)] := by
  cases R with
  | nil => intro h; nomatch h
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | Z00 => intro h; nomatch h
      | W001 => intro h; nomatch h
      | O1 => intro h; nomatch h
      | W01 =>
          cases rs with
          | nil => intro h; nomatch h
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> (intro h; nomatch h)

theorem peelZeroR_eq_zero_imp :
    ∀ {R : List (OldTokR × ℕ)}, MrgR R → AncR R →
      notHeadO1 R = true → noZ00BeforeO1 R = true → R ≠ [] →
      (peelZeroR R).1 = 0 →
      (peelZeroR R).2 ≠ [] ∧ notHeadO1 (peelZeroR R).2 = true ∧
      R = bumpZeroR (peelZeroR R).2
  | [], _, _, _, _, hne, _ => absurd rfl hne
  | (.O1, _) :: _, _, _, hno1, _, _, _ => nomatch hno1
  | (.W01, _) :: [], _, _, _, _, _, hp => by simp [peelZeroR] at hp
  | (.W01, _) :: (.O1, _) :: _, _, _, _, _, _, hp => by simp [peelZeroR] at hp
  | (.W01, _) :: (.W001, _) :: _, _, _, _, _, _, hp => by simp [peelZeroR] at hp
  | (.W01, _) :: (.Z00, _) :: _, _, _, _, _, _, hp => by simp [peelZeroR] at hp
  | (.W01, _) :: (.W01, _) :: _, _, _, _, _, _, hp => by simp [peelZeroR] at hp
  | (.W001, d) :: rest, hm, _, _, _, _, _ => by
      refine ⟨(fun h => nomatch h), rfl, ?_⟩
      change (.W001, d) :: rest = pushW001 0 (peelW001 d rest)
      exact (pushW001_zero_peelW001 d hm).symm
  | (.Z00, d) :: rest, hm, ha, _, hnz, _, _ => by
      have hne_r : rest ≠ [] := by
        intro hr; subst hr; exact z00_not_last ha
      have hd0 : d = 0 := by
        cases rest with
        | nil => exact absurd rfl hne_r
        | cons _ _ => exact hm.1 rfl
      subst hd0
      have hno1_r : notHeadO1 rest = true := by
        cases rest with
        | nil => exact absurd rfl hne_r
        | cons g _ =>
            rcases g with ⟨tg, _⟩; cases tg with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      have hnz_r : noZ00BeforeO1 rest = true := noZ00_tail hnz
      refine ⟨bumpZeroR_ne_nil hne_r, notHeadO1_bumpZeroR hno1_r, ?_⟩
      change (.Z00, 0) :: rest = bumpZeroR (bumpZeroR rest)
      exact (bumpZeroR_bumpZeroR (mrgR_tail hm) (ancR_tail ha) hno1_r hnz_r hne_r).symm

theorem all2U_props :
    ∀ n (R : List (OldTokR × ℕ)), rMeasure R ≤ n →
      all2U R = true →
      countO1 R ≤ 1 ∧
      (R ≠ [(.O1, 0)] → notHeadO1 R = true) ∧
      (R ≠ [] → R ≠ [(.O1, 0)] → 1 ≤ keU 0 R) ∧
      (∀ k, keU k R = k + keU 0 R) ∧
      (∀ k d, dropU (k + d) R = 2 ^ d * dropU k R) := by
  intro n
  induction n with
  | zero =>
      intro R hr hall
      cases R with
      | nil =>
          refine ⟨by decide, fun _ => rfl, fun h => absurd rfl h, fun k => by simp [keU],
            fun k d => by simp [dropU]⟩
      | cons f _ =>
          rcases f with ⟨tf, df⟩
          cases tf <;> (simp [rMeasure] at hr)
  | succ n ih =>
      intro R hr hall
      match R with
      | [] =>
          refine ⟨by decide, fun _ => rfl, fun h => absurd rfl h, fun k => by simp [keU],
            fun k d => by simp [dropU]⟩
      | [(.O1, 0)] =>
          refine ⟨by decide, fun h => absurd rfl h, fun _ h => absurd rfl h, fun k => by simp [keU],
            fun k d => by simp [dropU]⟩
      | [(.W01, 0)] =>
          refine ⟨by decide, fun _ => rfl, fun _ _ => by simp [keU], fun k => by simp [keU],
            fun k d => by simp [dropU]⟩
      | (.W001, d) :: rest =>
          simp only [all2U] at hall
          have hr' : rMeasure rest ≤ n := by simp [rMeasure] at hr; omega
          rcases ih rest hr' hall with ⟨hco, _, _, hke_sh, hdrop_sh⟩
          refine ⟨hco, fun _ => rfl, ?_, ?_, ?_⟩
          · intro _ _
            simp only [keU]
            rw [hke_sh (0 + d + 1)]; omega
          · intro k
            simp only [keU]
            rw [hke_sh (k + d + 1), hke_sh (0 + d + 1)]; omega
          · intro k dd
            simp only [dropU]
            rw [show k + dd + d + 1 = (k + d + 1) + dd by omega]
            exact hdrop_sh (k + d + 1) dd
      | (.Z00, 0) :: rest =>
          by_cases hzw : rest = [(.W01, 0)]
          · subst hzw
            refine ⟨by decide, fun _ => rfl, fun _ _ => by simp [keU], fun k => by simp [keU],
              fun k d => by simp [dropU]⟩
          · cases rest with
            | nil => simp [all2U] at hall
            | cons g gs =>
                rw [all2U_z00_cons _ _ hzw] at hall
                by_cases hg : g.1 = .O1
                · rw [ite_eq_left hg] at hall; nomatch hall
                · rw [ite_eq_right hg] at hall
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
                  have hlt := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
                  have hr' : rMeasure (peelZeroR (g :: gs)).2 ≤ n := by
                    have hrm : rMeasure ((.Z00, 0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
                    omega
                  rcases ih (peelZeroR (g :: gs)).2 hr' hall.2 with ⟨hco, _, _, hke_sh, hdrop_sh⟩
                  have hco_g : countO1 (g :: gs) ≤ 1 := by
                    -- Since (peelZeroR (g :: gs)).1 = 0, countO1 is preserved!
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | O1 => exact absurd rfl hg
                    | Z00 => simpa [peelZeroR, countO1, countO1_bumpZeroR] using hco
                    | W001 => simpa [peelZeroR, countO1, countO1_peelW001] using hco
                    | W01 =>
                        cases gs with
                        | nil => simp [peelZeroR] at hall
                        | cons h _ => rcases h with ⟨th, _⟩; cases th <;> simp [peelZeroR] at hall
                  refine ⟨hco_g, fun _ => rfl, ?_, ?_, ?_⟩
                  · intro _ _
                    rw [keU_z00_cons _ _ _ hzw, hke_sh 1]; omega
                  · intro k
                    rw [keU_z00_cons _ _ _ hzw, keU_z00_cons _ _ _ hzw, hke_sh (k + 1), hke_sh 1];
                    omega
                  · intro k dd
                    rw [dropU_z00_cons _ _ _ hzw, dropU_z00_cons _ _ _ hzw,
                      show k + dd + 1 = (k + 1) + dd by omega, hdrop_sh (k + 1) dd,
                      Nat.pow_add, Nat.mul_add]
                    ring
      | (.O1, 0) :: _ :: _ => simp [all2U] at hall
      | (.O1, _ + 1) :: _ => simp [all2U] at hall
      | (.W01, 0) :: _ :: _ => simp [all2U] at hall
      | (.W01, _ + 1) :: _ => simp [all2U] at hall
      | (.Z00, _ + 1) :: _ => simp [all2U] at hall

theorem all2U_countO1_le {R : List (OldTokR × ℕ)} (h : all2U R = true) : countO1 R ≤ 1 :=
  (all2U_props (rMeasure R) R (Nat.le_refl _) h).1

theorem all2U_notHeadO1 {R : List (OldTokR × ℕ)} (h : all2U R = true) (hne : R ≠ [(.O1, 0)]) :
    notHeadO1 R = true :=
  (all2U_props (rMeasure R) R (Nat.le_refl _) h).2.1 hne

theorem all2U_keU_pos {R : List (OldTokR × ℕ)} (h : all2U R = true)
    (hne0 : R ≠ []) (hne1 : R ≠ [(.O1, 0)]) : 1 ≤ keU 0 R :=
  (all2U_props (rMeasure R) R (Nat.le_refl _) h).2.2.1 hne0 hne1

theorem keU_shift {R : List (OldTokR × ℕ)} (h : all2U R = true) (k : ℕ) :
    keU k R = k + keU 0 R :=
  (all2U_props (rMeasure R) R (Nat.le_refl _) h).2.2.2.1 k

theorem dropU_shift {R : List (OldTokR × ℕ)} (h : all2U R = true) (k d : ℕ) :
    dropU (k + d) R = 2 ^ d * dropU k R :=
  (all2U_props (rMeasure R) R (Nat.le_refl _) h).2.2.2.2 k d

theorem all2U_peelW001 (d : ℕ) {rest : List (OldTokR × ℕ)} (h : all2U rest = true) :
    all2U (peelW001 d rest) = true ∧
    endsZW (peelW001 d rest) = endsZW rest ∧
    keU 0 (peelW001 d rest) = d + keU 0 rest ∧
    rMeasure (peelW001 d rest) < rMeasure ((.W001, d) :: rest) := by
  cases d with
  | zero =>
      refine ⟨h, rfl, by simp [peelW001], by simp [peelW001, rMeasure]⟩
  | succ d' =>
      refine ⟨by simpa [peelW001, all2U] using h, by simp [peelW001, endsZW], ?_, ?_⟩
      · simp only [peelW001, keU]; rw [keU_shift h (0 + d' + 1)]; omega
      · simp [peelW001, rMeasure]

theorem all2U_pushW001_zero {R : List (OldTokR × ℕ)} (h : all2U R = true) :
    all2U (pushW001 0 R) = true ∧
    endsZW (pushW001 0 R) = endsZW R ∧
    (∀ k, keU k (pushW001 0 R) = keU (k + 1) R) ∧
    (∀ k, dropU k (pushW001 0 R) = dropU (k + 1) R) := by
  cases R with
  | nil =>
      refine ⟨by simp [pushW001, pushRun, all2U], by simp [pushW001, pushRun, endsZW],
        fun k => by simp [pushW001, pushRun, keU],
        fun k => by simp [pushW001, pushRun, dropU]⟩
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | W001 =>
          refine ⟨by simpa [pushW001, pushRun, all2U] using h,
            by simp [pushW001, pushRun, endsZW],
            fun k => by
              simp [pushW001, pushRun, keU, show k + (df + 1) + 1 = k + 1 + df + 1 by omega],
            fun k => by
              simp [pushW001, pushRun, dropU, show k + (df + 1) + 1 = k + 1 + df + 1 by omega]⟩
      | Z00 | W01 | O1 =>
          refine ⟨by simpa [pushW001, pushRun, all2U] using h,
            by simp [pushW001, pushRun, endsZW],
            fun k => by simp [pushW001, pushRun, keU],
            fun k => by simp [pushW001, pushRun, dropU]⟩

theorem all2U_pushZerosR_three {R : List (OldTokR × ℕ)}
    (hm : MrgR R) (ha : AncR R)
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true)
    (hne : R ≠ []) (h : all2U R = true) :
    all2U (pushZerosR 3 R) = true ∧
    endsZW (pushZerosR 3 R) = endsZW R ∧
    (∀ k, keU k (pushZerosR 3 R) = keU (k + 1) R) ∧
    (∀ k, dropU k (pushZerosR 3 R) = 4 * 2 ^ k + dropU (k + 1) R) := by
  have hp3 : pushZerosR 3 R = (.Z00, 0) :: bumpZeroR R := rfl
  rw [hp3]
  have hbnne : bumpZeroR R ≠ [] := bumpZeroR_ne_nil hne
  rcases List.exists_cons_of_ne_nil hbnne with ⟨g, gs, hbg⟩
  have hne_w01 : g :: gs ≠ [(.W01, 0)] := by rw [← hbg]; exact bumpZeroR_ne_w01 R
  have hgno1 : g.1 ≠ .O1 := by
    have h1 := notHeadO1_bumpZeroR hno1
    rw [hbg] at h1
    rcases g with ⟨tg, dg⟩
    cases tg with | O1 => nomatch h1 | Z00 | W01 | W001 => simp
  have hpb : peelZeroR (g :: gs) = (0, R) := by
    rw [← hbg]; exact peelZeroR_bumpZeroR hm ha hno1 hnz hne
  rw [hbg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [all2U_z00_cons _ _ hne_w01, ite_eq_right hgno1, hpb]; simpa using h
  · rw [endsZW_z00_cons _ _ hne_w01, hpb]
  · intro k; rw [keU_z00_cons _ _ _ hne_w01, hpb]
  · intro k; rw [dropU_z00_cons _ _ _ hne_w01, hpb]

theorem all2U_pushZerosR_3k :
    ∀ (k : ℕ) {R : List (OldTokR × ℕ)},
      MrgR R → AncR R →
      notHeadO1 R = true → noZ00BeforeO1 R = true →
      R ≠ [] → all2U R = true →
      all2U (pushZerosR (3 * k) R) = true ∧
      endsZW (pushZerosR (3 * k) R) = endsZW R ∧
      keU 0 (pushZerosR (3 * k) R) = k + keU 0 R ∧
      dropU 0 (pushZerosR (3 * k) R) = 4 * (2 ^ k - 1) + dropU k R
  | 0, R, _, _, _, _, _, h => by
      refine ⟨by simpa [pushZerosR, prependZ00] using h, by simp [pushZerosR, prependZ00],
        by simp [pushZerosR, prependZ00], by simp [pushZerosR, prependZ00]⟩
  | k + 1, R, hm, ha, hno1, hnz, hne, h => by
      have hsplit : pushZerosR (3 * (k + 1)) R = pushZerosR 3 (pushZerosR (3 * k) R) := by
        rw [show 3 * (k + 1) = 3 + 3 * k by omega,
          pushZerosR_add 3 (3 * k) hm ha hno1 hnz hne]
      rw [hsplit]
      rcases all2U_pushZerosR_3k k hm ha hno1 hnz hne h with ⟨hallk, hezwk, hkek, hdropk⟩
      rcases all2U_pushZerosR_three
        (mrgR_pushZerosR (3 * k) hm) (ancR_pushZerosR (3 * k) hne ha)
        (notHeadO1_pushZerosR (3 * k) hno1) (noZ00_pushZerosR (3 * k) hno1 hnz)
        (pushZerosR_ne_nil (3 * k) hne) hallk with ⟨hall3, hezw3, hke3, hdrop3⟩
      refine ⟨hall3, by rw [hezw3, hezwk], ?_, ?_⟩
      · rw [hke3 0, keU_shift hallk 1, hkek]; omega
      · rw [hdrop3 0, show (1 : ℕ) = 0 + 1 by rfl, dropU_shift hallk 0 1, hdropk]
        have hsh := dropU_shift h k 1
        simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.mul_one] at hsh ⊢
        rw [Nat.pow_succ]
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega

theorem all2U_pushZerosR_3k_p1 (k : ℕ) {Rs : List (OldTokR × ℕ)}
    (hm : MrgR Rs) (ha : AncR Rs)
    (hno1 : notHeadO1 Rs = true) (hnz : noZ00BeforeO1 Rs = true)
    (h : all2U Rs = true) :
    all2U (pushZerosR (3 * k + 1) ((.W01, 0) :: Rs)) = true ∧
    endsZW (pushZerosR (3 * k + 1) ((.W01, 0) :: Rs)) = endsZW Rs ∧
    keU 0 (pushZerosR (3 * k + 1) ((.W01, 0) :: Rs)) = k + 1 + keU 0 Rs ∧
    dropU 0 (pushZerosR (3 * k + 1) ((.W01, 0) :: Rs)) = 4 * (2 ^ k - 1) + dropU (k + 1) Rs := by
  have hsplit : pushZerosR (3 * k + 1) ((.W01, 0) :: Rs) = pushZerosR (3 * k) (pushW001 0 Rs) := by
    rw [pushZerosR_add (3 * k) 1 (mrgR_cons_fixed rfl hm)
      (ancR_nz (t := .W01) (by decide) 0 ha)
      rfl (by exact hnz : noZ00BeforeO1 ((.W01, 0) :: Rs) = true) (fun h => nomatch h)]
    rfl
  rw [hsplit]
  rcases all2U_pushW001_zero h with ⟨hallw, hezww, hkew, hdropw⟩
  have hno1w : notHeadO1 (pushW001 0 Rs) = true := by
    cases Rs with | nil => rfl | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> rfl
  rcases all2U_pushZerosR_3k k (mrgR_pushW001 0 hm) (ancR_pushW001 0 ha)
    hno1w (noZ00_pushW001 0 hnz) (pushRun_ne_nil .W001 0 Rs) hallw with
    ⟨hall, hezw, hke, hdrop⟩
  refine ⟨hall, by rw [hezw, hezww], ?_, ?_⟩
  · rw [hke, hkew 0, keU_shift h 1]; omega
  · rw [hdrop, hdropw k]

private theorem hm_w01_o1_0 : MrgR [(.W01, 0), (.O1, 0)] :=
  mrgR_pushW01Ones 1 (Rs := []) trivial rfl

private theorem ha_w01_o1_0 : AncR [(.W01, 0), (.O1, 0)] :=
  ancR_pushW01Ones 1 (Rs := []) trivial

private theorem hm_w01_o1_1 : MrgR [(.W01, 0), (.O1, 1)] :=
  mrgR_pushW01Ones 2 (Rs := []) trivial rfl

private theorem ha_w01_o1_1 : AncR [(.W01, 0), (.O1, 1)] :=
  ancR_pushW01Ones 2 (Rs := []) trivial

private theorem all2U_mk_hC {sub : List (OldTokR × ℕ)}
    (hm : MrgR sub) (ha : AncR sub)
    (hnz : noZ00BeforeO1 sub = true) (hall : all2U sub = true) :
    let ke := keU 0 sub
    let e := if endsZW sub then 1 else 0
    let fm := if endsZW sub then 2 else 1
    (∀ M c, 3 ≤ M → sub ≠ [(.O1, 0)] → ke + 1 + e ≤ M →
      3 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ ke - 1 ≤ c →
      okBrNormal c (2 * M + 1) sub 0 = true) →
    (∀ M k c, 3 ≤ M → sub ≠ [(.O1, 0)] → 1 ≤ k → k + ke + e ≤ M →
      1 ≤ c → c % 2 = 1 → fm * 2 ^ ke ≤ 2 * c →
      okErO1 (3 * k) 0 c (2 * M + 1) sub 1 = true) →
    (∀ M m c, 3 ≤ M → m + ke + 1 + e ≤ M →
      3 ≤ c → c % 2 = 1 → 8 * fm * 2 ^ (m + ke) - 1 ≤ c →
      okBrNormal c (2 * M + 1) (pushZerosR (3 * m) ((.W01, 0) :: sub)) 1 = true) := by
  intro ke e fm hA hB M m c hM hmM hc hcodd hcb
  have hco_sub : countO1 sub ≤ 1 := all2U_countO1_le hall
  have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
  have h2ke : 1 ≤ 2 ^ ke := Nat.one_le_pow ke 2 (by omega)
  cases m with
  | zero =>
      change okBrNormal c (2 * M + 1) ((.W01, 0) :: sub) 1 = true
      by_cases ho1 : sub = [(.O1, 0)]
      · subst ho1
        unfold okBrNormal
        simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
          decide_eq_true hc, decide_eq_true (show 7 ≤ 2 * M + 1 by omega), notHeadO1,
          Bool.true_and, peelZeroR, show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte,
          show (2 : ℕ) / 2 = 1 by decide, Nat.pow_one]
        unfold okEr okBase
        simp only [countO1, Nat.zero_le, decide_true,
          decide_eq_true (show 7 ≤ 2 * M + 1 + 2 by omega),
          decide_eq_true (show 1 ≤ 2 * (c - 1) - 1 by omega),
          Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
          decide_eq_true (show 3 ≤ 2 * M + 1 + 2 by omega), Bool.true_and]
      · have hno1_s : notHeadO1 sub = true := all2U_notHeadO1 hall ho1
        have hpeel : peelZeroR ((.W01, 0) :: sub) = (1, sub) := by
          cases sub with
          | nil => rfl
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | O1 => nomatch hno1_s
              | W001 | Z00 | W01 => rfl
        unfold okBrNormal
        rw [show countO1 ((.W01, 0) :: sub) = countO1 sub from rfl,
          decide_eq_true (by omega : countO1 sub ≤ 2),
          decide_eq_true hc, decide_eq_true (by omega : 7 ≤ 2 * M + 1)]
        simp only [notHeadO1, Bool.true_and, hpeel, show (1 : ℕ) % 2 ≠ 0 by decide,
          ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide]
        have hcb0 : 8 * fm * 2 ^ ke - 1 ≤ c := by simpa using hcb
        have hmul : 1 ≤ fm * 2 ^ ke := Nat.mul_le_mul hfm1 h2ke
        have h8eq : 8 * fm * 2 ^ ke = 2 * (4 * fm * 2 ^ ke) := by ring
        exact okBrNormal_mono _ _ sub 0 1 (by decide)
          (hA (M + 1) (2 * (c - 1) - 1) (by omega) ho1 (by omega) (by omega) (by omega) (by omega))
  | succ m' =>
      have hmW1 : MrgR ((.W01, 0) :: sub) := mrgR_cons_fixed rfl hm
      have haW1 : AncR ((.W01, 0) :: sub) := ancR_nz (t := .W01) (by decide) 0 ha
      have hp := peelZeroR_pushZerosR_succ (3 * m' + 2) hmW1 haW1 rfl hnz (fun h => nomatch h)
      have hne_p : pushZerosR (3 * (m' + 1)) ((.W01, 0) :: sub) ≠ [] :=
        pushZerosR_ne_nil (3 * (m' + 1)) (fun h => nomatch h)
      rcases List.exists_cons_of_ne_nil hne_p with ⟨f, rs, hfrs⟩
      unfold okBrNormal
      rw [countO1_pushZerosR, show countO1 ((.W01, 0) :: sub) = countO1 sub from rfl,
        decide_eq_true (by omega : countO1 sub ≤ 2), decide_eq_true hc,
        decide_eq_true (by omega : 7 ≤ 2 * M + 1),
        notHeadO1_pushZerosR (3 * (m' + 1)) rfl, hfrs]
      simp only [Bool.true_and]
      rw [← hfrs, show 3 * (m' + 1) = (3 * m' + 2) + 1 by omega, hp]
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
      have hsplit1 : pushZerosR (3 * m' + 2) ((.W01, 0) :: sub) =
          pushZerosR (3 * m') ((.Z00, 0) :: (.W01, 0) :: sub) := by
        rw [pushZerosR_add (3 * m') 2 hmW1 haW1 rfl hnz (fun h => nomatch h)]; rfl
      rw [hsplit1]
      have hmZ : MrgR ((.Z00, 0) :: (.W01, 0) :: sub) :=
        mrgR_cons_fixed rfl hmW1
      have haZ : AncR ((.Z00, 0) :: (.W01, 0) :: sub) :=
        ancR_cons_of_ne_nil (OldTokR.Z00, 0) (fun h => nomatch h) haW1
      have h2m' : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by omega)
      have h2pow : 2 ^ (m' + 1 + ke) = 2 * 2 ^ m' * 2 ^ ke := by
        rw [show m' + 1 + ke = (m' + ke) + 1 by omega, Nat.pow_succ, Nat.pow_add]; ring
      have hmul_ke : 2 ^ m' ≤ fm * 2 ^ m' * 2 ^ ke := by
        have h1 : 1 ≤ fm * 2 ^ ke := Nat.mul_le_mul hfm1 h2ke
        calc 2 ^ m' = 2 ^ m' * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ m' * (fm * 2 ^ ke) := Nat.mul_le_mul_left _ h1
          _ = fm * 2 ^ m' * 2 ^ ke := by ring
      set P := fm * 2 ^ m' * 2 ^ ke
      have hc_ge : 16 * P - 1 ≤ c := by
        have h8 : 8 * fm * 2 ^ (m' + 1 + ke) = 16 * P := by
          dsimp [P]; rw [h2pow]; ring
        omega
      rw [okEr_drain_3k m' (c - 1 - 1) (2 * M + 1) 1 hmZ haZ rfl hnz (fun h => nomatch h)
        (by simp [countO1]; omega) (by omega) (by omega)]
      set c1 := c - 1 - 1 - 4 * (2 ^ m' - 1)
      have hc1_ge : 16 * P - 4 * 2 ^ m' + 1 ≤ c1 := by dsimp [c1]; omega
      have hc1_5 : 5 ≤ c1 := by omega
      have hnot13 : (decide (c1 = 1) || decide (c1 = 3)) = false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
      by_cases ho1 : sub = [(.O1, 0)]
      · subst ho1
        have hok_p : okPeelEr (3 * m') c1 [(.W01, 0), (.O1, 0)] 2 = true := by
          simp only [okPeelEr, show (3 * m') % 3 = 0 by omega, show (3 * m') / 3 = m' by omega,
            decide_true, decide_eq_true (show 4 * (2 ^ m' - 1) + 7 ≤ c1 by omega), Bool.true_and]
        unfold okEr
        simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
          decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
          decide_eq_true (show 1 ≤ c1 by omega), Bool.true_and, reduceCtorEq, ↓reduceIte,
          peelZeroR, hok_p, pushW01Ones, countO1_pushZerosR]
        rw [show (c1 = 1 || c1 = 3) = false from hnot13]
        simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc1_5]
        have hsplit2 : pushZerosR (3 * m' + 1) [(.W01, 0), (.O1, 1)] =
            pushZerosR (3 * m') [(.W001, 0), (.O1, 1)] := by
          rw [pushZerosR_add (3 * m') 1 hm_w01_o1_1 ha_w01_o1_1 rfl rfl (fun h => nomatch h)]; rfl
        rw [hsplit2]
        have hmW : MrgR [(.W001, 0), (.O1, 1)] :=
          mrgR_pushW001 0 (R := [(.O1, 1)]) (fun h => by simp [oldStride] at h)
        have haW : AncR [(.W001, 0), (.O1, 1)] :=
          ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 1 trivial)
        rw [okEr_drain_3k m' (c1 - 4) (2 * M + 1) 1 hmW haW rfl rfl
          (fun h => nomatch h) (by decide) (by omega) (by omega)]
        set c2 := c1 - 4 - 4 * (2 ^ m' - 1)
        have hc2_3 : 3 ≤ c2 := by dsimp [c2]; omega
        unfold okEr
        simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
          decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
          decide_eq_true (show 1 ≤ c2 by omega), Bool.true_and, Nat.mul_zero, Nat.add_zero]
        unfold okEr
        simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
          decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
          decide_eq_true (show 1 ≤ c2 by omega), Bool.true_and]
        exact okErO1_one_nil (by omega) hc2_3 (by omega)
      · have hno1_s : notHeadO1 sub = true := all2U_notHeadO1 hall ho1
        have hpeel : peelZeroR ((.W01, 0) :: sub) = (1, sub) := by
          cases sub with
          | nil => rfl
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | O1 => nomatch hno1_s
              | W001 | Z00 | W01 => rfl
        have hco_cl : countO1 (pushZerosR (3 * m' + 2)
            (pushW01Ones (peelZeroR ((.W01, 0) :: sub)).1 (peelZeroR ((.W01, 0) :: sub)).2))
              ≤ 2 := by
          rw [hpeel]; simp [countO1_pushZerosR, pushW01Ones, countO1]; omega
        have hok_p : okPeelEr (3 * m') c1 ((.W01, 0) :: sub) (peelZeroR ((.W01, 0) :: sub)).1
          = true := by
          rw [hpeel]; rfl
        unfold okEr
        rw [show countO1 ((.Z00, 0) :: (.W01, 0) :: sub) = countO1 sub from rfl,
          decide_eq_true (by omega : countO1 sub ≤ 2),
          decide_eq_true (by omega : 7 ≤ 2 * M + 1),
          decide_eq_true (by omega : 1 ≤ c1)]
        simp only [Bool.true_and, reduceCtorEq, ↓reduceIte, hok_p, decide_eq_true hco_cl]
        rw [show (c1 = 1 || c1 = 3) = false from hnot13]
        simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc1_5, hpeel]
        change okEr 0 (c1 - 4) (2 * M + 1)
          (pushZerosR (3 * m' + 1) ((.W01, 0) :: (.O1, 0) :: sub)) 1 = true
        have hmWO : MrgR ((.W01, 0) :: (.O1, 0) :: sub) :=
          mrgR_pushW01Ones 1 hm hno1_s
        have haWO : AncR ((.W01, 0) :: (.O1, 0) :: sub) :=
          ancR_pushW01Ones 1 ha
        have hsplit2 : pushZerosR (3 * m' + 1) ((.W01, 0) :: (.O1, 0) :: sub) =
            pushZerosR (3 * m') ((.W001, 0) :: (.O1, 0) :: sub) := by
          rw [pushZerosR_add (3 * m') 1 hmWO haWO rfl (noZ00_pushW01Ones 1 hnz)
            (fun h => nomatch h)]; rfl
        rw [hsplit2]
        have hmW : MrgR ((.W001, 0) :: (.O1, 0) :: sub) :=
          mrgR_pushW001 0 (mrgR_tail hmWO)
        have haW : AncR ((.W001, 0) :: (.O1, 0) :: sub) :=
          ancR_pushW001 0 (ancR_tail haWO)
        rw [okEr_drain_3k m' (c1 - 4) (2 * M + 1) 1 hmW haW rfl hnz (fun h => nomatch h)
          (by simp [countO1]; omega) (by omega) (by omega)]
        set c2 := c1 - 4 - 4 * (2 ^ m' - 1)
        have hc2_ge : 8 * P + 1 ≤ c2 := by dsimp [c2]; omega
        have hc2_odd : c2 % 2 = 1 := by dsimp [c2, c1]; omega
        have hfm_le : fm * 2 ^ ke ≤ 2 * c2 := by
          have h1 : fm * 2 ^ ke ≤ P := by
            dsimp [P]
            calc fm * 2 ^ ke = fm * 1 * 2 ^ ke := by ring
              _ ≤ fm * 2 ^ m' * 2 ^ ke :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2m')
          omega
        unfold okEr
        rw [show countO1 ((.W001, 0) :: (.O1, 0) :: sub) = countO1 sub + 1 by simp [countO1]; omega,
          decide_eq_true (by omega : countO1 sub + 1 ≤ 2),
          decide_eq_true (by omega : 7 ≤ 2 * M + 1),
          decide_eq_true (by omega : 1 ≤ c2)]
        simp only [Bool.true_and, Nat.mul_zero, Nat.add_zero]
        unfold okEr
        rw [show countO1 ((.O1, 0) :: sub) = countO1 sub + 1 by simp [countO1]; omega,
          decide_eq_true (by omega : countO1 sub + 1 ≤ 2),
          decide_eq_true (by omega : 7 ≤ 2 * M + 1),
          decide_eq_true (by omega : 1 ≤ c2)]
        simp only [Bool.true_and]
        rw [show 3 * m' + 3 = 3 * (m' + 1) by omega]
        exact hB M (m' + 1) c2 hM ho1 (by omega) (by omega) (by omega) hc2_odd hfm_le

set_option maxHeartbeats 800000 in
-- Large 36-case macro-step decidability proof exceeds the default 200k heartbeats.
theorem all2U_grow_ok :
    ∀ n (sub : List (OldTokR × ℕ)), rMeasure sub ≤ n →
      MrgR sub → AncR sub →
      noZ00BeforeO1 sub = true → all2U sub = true →
      let ke := keU 0 sub
      let e := if endsZW sub then 1 else 0
      let fm := if endsZW sub then 2 else 1
      -- (1) hF
      (∀ M m c, 3 ≤ M → sub ≠ [(.O1, 0)] → m + ke + 2 + e ≤ M →
        1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 8 * 2 ^ m →
        okFr (3 * m + 2) c (2 * M + 1) sub 0 = true) ∧
      -- (2) hE2
      (∀ M m c, 3 ≤ M → m + ke + 2 + e ≤ M →
        1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 8 * 2 ^ m →
        okEr (3 * m + 2) c (2 * M + 1) sub 0 = true) ∧
      -- (3) hEZ
      (∀ M m c, 3 ≤ M → sub ≠ [] → sub ≠ [(.O1, 0)] → m + ke + 2 + e ≤ M →
        1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 4 * 2 ^ m →
        okEr (3 * m) c (2 * M + 1) ((.Z00, 0) :: sub) 0 = true) ∧
      -- (4) hA
      (∀ M c, 3 ≤ M → sub ≠ [(.O1, 0)] → ke + 1 + e ≤ M →
        3 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ ke - 1 ≤ c →
        okBrNormal c (2 * M + 1) sub 0 = true) ∧
      -- (5) hE1
      (∀ M m c, 3 ≤ M → sub ≠ [] → sub ≠ [(.O1, 0)] → m + ke + 1 + e ≤ M →
        1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 3 ≤ c + 4 * 2 ^ m →
        okEr (3 * m) c (2 * M + 1) (bumpZeroR sub) 1 = true) ∧
      -- (6) hB
      (∀ M k c, 3 ≤ M → sub ≠ [(.O1, 0)] → 1 ≤ k → k + ke + e ≤ M →
        1 ≤ c → c % 2 = 1 → fm * 2 ^ ke ≤ 2 * c →
        okErO1 (3 * k) 0 c (2 * M + 1) sub 1 = true) ∧
      -- (7) hC
      (∀ M m c, 3 ≤ M → m + ke + 1 + e ≤ M →
        3 ≤ c → c % 2 = 1 → 8 * fm * 2 ^ (m + ke) - 1 ≤ c →
        okBrNormal c (2 * M + 1) (pushZerosR (3 * m) ((.W01, 0) :: sub)) 1 = true) := by
  intro n
  induction n with
  | zero =>
      intro sub hr hm ha hnz hall
      cases sub with
      | cons f _ => rcases f with ⟨tf, df⟩; cases tf <;> (simp [rMeasure] at hr)
      | nil =>
          simp only [keU, endsZW, Bool.false_eq_true, ↓reduceIte]
          have hF : ∀ M m c, 3 ≤ M → ([] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 0 + 2 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 1 ≤ c + 8 * 2 ^ m →
              okFr (3 * m + 2) c (2 * M + 1) [] 0 = true := by
            intro M m c hM _ hmM hc _ _
            unfold okFr okBase
            simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc,
              show (3 * m + 2) % 3 ≠ 0 by omega, ↓reduceIte,
              show (3 * m + 2) / 3 = m by omega,
              decide_eq_true (show 2 * m + 5 ≤ 2 * M + 1 by omega)]
          have hE2 : ∀ M m c, 3 ≤ M → m + 0 + 2 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 1 ≤ c + 8 * 2 ^ m →
              okEr (3 * m + 2) c (2 * M + 1) [] 0 = true := by
            intro M m c hM hmM hc _ _
            unfold okEr okBase
            simp only [countO1, Nat.zero_le, decide_true, Bool.true_and,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc,
              show (3 * m + 2) % 3 ≠ 0 by omega, ↓reduceIte,
              show (3 * m + 2) / 3 = m by omega,
              decide_eq_true (show 2 * m + 5 ≤ 2 * M + 1 by omega)]
          have hEZ : ∀ M m c, 3 ≤ M → ([] : List (OldTokR × ℕ)) ≠ [] → ([] : List (OldTokR × ℕ))
            ≠ [(.O1, 0)] →
              m + 0 + 2 + 0 ≤ M → 1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 1 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) [(.Z00, 0)] 0 = true := fun _ _ _ _ h => absurd rfl h
          have hA : ∀ M c, 3 ≤ M → ([] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → 0 + 1 + 0 ≤ M →
              3 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ 0 - 1 ≤ c →
              okBrNormal c (2 * M + 1) [] 0 = true := by
            intro M c hM _ _ hc _ _
            unfold okBrNormal okBase
            simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
              decide_eq_true hc, decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
              Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
              decide_eq_true (show 3 ≤ 2 * M + 1 by omega)]
          have hE1 : ∀ M m c, 3 ≤ M → ([] : List (OldTokR × ℕ)) ≠ [] → ([] : List (OldTokR × ℕ))
            ≠ [(.O1, 0)] →
              m + 0 + 1 + 0 ≤ M → 1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 3 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) (bumpZeroR []) 1 = true := fun _ _ _ _ h => absurd rfl h
          have hB : ∀ M k c, 3 ≤ M → ([] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → 1 ≤ k → k + 0 + 0 ≤ M
            →
              1 ≤ c → c % 2 = 1 → 1 * 2 ^ 0 ≤ 2 * c →
              okErO1 (3 * k) 0 c (2 * M + 1) [] 1 = true := by
            intro M k c hM _ _ _ hc _ _
            exact okErO1_mono _ 0 c (2 * M + 1) [] 0 1 (by decide) (okErO1_nil hc (by omega))
          have hC : ∀ M m c, 3 ≤ M → m + 0 + 1 + 0 ≤ M →
              3 ≤ c → c % 2 = 1 → 8 * 1 * 2 ^ (m + 0) - 1 ≤ c →
              okBrNormal c (2 * M + 1) (pushZerosR (3 * m) [(.W01, 0)]) 1 = true := by
            intro M m c hM hmM hc _ hcb
            cases m with
            | zero =>
                unfold okBrNormal
                simp only [pushZerosR, prependZ00,
                  decide_eq_true hc, decide_eq_true (show 7 ≤ 2 * M + 1 by omega), notHeadO1,
                  peelZeroR,
                  show (1 : ℕ) / 2 = 0 by decide]
                exact okBrNormal_mono _ _ [] 0 1 (by decide)
                  (hA (M + 1) (2 * (c - 1) - 1) (by omega) (fun h => nomatch h) (by omega)
                    (by omega) (by omega) (by omega))
            | succ m' =>
                have hp := peelZeroR_pushZerosR_succ (3 * m' + 2)
                  (R := [(.W01, 0)]) (fun _ => rfl) (ancR_nz (by decide) 0 trivial) rfl rfl
                    (fun h => nomatch h)
                have hne_p : pushZerosR (3 * (m' + 1)) [(.W01, 0)] ≠ [] :=
                  pushZerosR_ne_nil (3 * (m' + 1)) (fun h => nomatch h)
                rcases List.exists_cons_of_ne_nil hne_p with ⟨f, rs, hfrs⟩
                unfold okBrNormal
                rw [countO1_pushZerosR, decide_eq_true (by decide : countO1 [(.W01, 0)] ≤ 2),
                  decide_eq_true hc, decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                  notHeadO1_pushZerosR (3 * (m' + 1)) rfl, hfrs]
                simp only [Bool.true_and]
                rw [← hfrs, show 3 * (m' + 1) = (3 * m' + 2) + 1 by omega, hp]
                simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul,
                  Nat.add_zero]
                have hsplit1 : pushZerosR (3 * m' + 2) [(.W01, 0)] =
                    pushZerosR (3 * m') [(.Z00, 0), (.W01, 0)] := by
                  rw [pushZerosR_add (3 * m') 2 (R := [(.W01, 0)]) (fun _ => rfl)
                    (ancR_nz (by decide) 0 trivial) rfl rfl (fun h => nomatch h)]; rfl
                rw [hsplit1]
                have hmZ : MrgR [(.Z00, 0), (.W01, 0)] :=
                  mrgR_cons_fixed rfl (fun _ => rfl)
                have haZ : AncR [(.Z00, 0), (.W01, 0)] :=
                  ancR_cons_of_ne_nil (OldTokR.Z00, 0) (fun h => nomatch h) (ancR_nz (by
                    decide) 0 trivial)
                have h2m' : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by omega)
                have hc_ge : 16 * 2 ^ m' - 1 ≤ c := by
                  rw [Nat.add_zero, Nat.pow_succ] at hcb; omega
                rw [okEr_drain_3k m' (c - 1 - 1) (2 * M + 1) 1 hmZ haZ rfl rfl
                  (fun h => nomatch h) (by decide) (by omega) (by omega)]
                set c1 := c - 1 - 1 - 4 * (2 ^ m' - 1)
                have hc1_ge : 12 * 2 ^ m' + 1 ≤ c1 := by dsimp [c1]; omega
                have hnot13 : (decide (c1 = 1) || decide (c1 = 3)) = false := by
                  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
                unfold okEr
                simp only [countO1, show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide,
                  decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                  decide_eq_true (show 1 ≤ c1 by omega), Bool.true_and, reduceCtorEq, ↓reduceIte,
                  peelZeroR, okPeelEr, pushW01Ones, countO1_pushZerosR]
                rw [show (c1 = 1 || c1 = 3) = false from hnot13]
                simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c1 by omega)]
                have hsplit2 : pushZerosR (3 * m' + 1) [(.W01, 0), (.O1, 0)] =
                    pushZerosR (3 * m') [(.W001, 0), (.O1, 0)] := by
                  rw [pushZerosR_add (3 * m') 1 hm_w01_o1_0 ha_w01_o1_0
                    rfl rfl (fun h => nomatch h)]; rfl
                rw [hsplit2]
                have hmW : MrgR [(.W001, 0), (.O1, 0)] :=
                  mrgR_pushW001 0 (R := [(.O1, 0)]) (fun h => by simp [oldStride] at h)
                have haW : AncR [(.W001, 0), (.O1, 0)] :=
                  ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 0 trivial)
                rw [okEr_drain_3k m' (c1 - 4) (2 * M + 1) 1 hmW haW rfl rfl
                  (fun h => nomatch h) (by decide) (by omega) (by omega)]
                unfold okEr
                simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                  decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                  decide_eq_true (show 1 ≤ c1 - 4 - 4 * (2 ^ m' - 1) by omega),
                  Bool.true_and, Nat.mul_zero, Nat.add_zero]
                unfold okEr
                simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                  decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                  decide_eq_true (show 1 ≤ c1 - 4 - 4 * (2 ^ m' - 1) by omega),
                  Bool.true_and]
                exact okErO1_mono _ 0 _ (2 * M + 1) [] 0 1 (by decide)
                  (okErO1_nil (by omega) (by omega))
          exact ⟨hF, hE2, hEZ, hA, hE1, hB, hC⟩
  | succ n ih =>
      intro sub hr hm ha hnz hall
      match sub with
      | [] =>
          exact ih [] (by simp [rMeasure]) hm ha hnz hall
      | [(.O1, 0)] =>
          simp only [keU, endsZW, Bool.false_eq_true, ↓reduceIte]
          have hF : ∀ M m c, 3 ≤ M → ([(.O1, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 0 + 2 + 0
            ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 1 ≤ c + 8 * 2 ^ m →
              okFr (3 * m + 2) c (2 * M + 1) [(.O1, 0)] 0 = true := fun _ _ _ _ h => absurd rfl h
          have hE2 : ∀ M m c, 3 ≤ M → m + 0 + 2 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 1 ≤ c + 8 * 2 ^ m →
              okEr (3 * m + 2) c (2 * M + 1) [(.O1, 0)] 0 = true := by
            intro M m c hM _ hc _ _
            unfold okEr
            simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, Bool.true_and]
            exact okErO1_nil hc (by omega)
          have hEZ : ∀ M m c, 3 ≤ M → ([(.O1, 0)] : List (OldTokR × ℕ)) ≠ [] →
              ([(.O1, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 0 + 2 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 1 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) [(.Z00, 0), (.O1, 0)] 0 = true := fun _ _ _ _ _ h =>
                absurd rfl h
          have hA : ∀ M c, 3 ≤ M → ([(.O1, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → 0 + 1 + 0 ≤ M →
              3 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ 0 - 1 ≤ c →
              okBrNormal c (2 * M + 1) [(.O1, 0)] 0 = true := fun _ _ _ h => absurd rfl h
          have hE1 : ∀ M m c, 3 ≤ M → ([(.O1, 0)] : List (OldTokR × ℕ)) ≠ [] →
              ([(.O1, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 0 + 1 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 0) + 3 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) (bumpZeroR [(.O1, 0)]) 1 = true := fun _ _ _ _ _ h =>
                absurd rfl h
          have hB : ∀ M k c, 3 ≤ M → ([(.O1, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → 1 ≤ k →
              k + 0 + 0 ≤ M → 1 ≤ c → c % 2 = 1 → 1 * 2 ^ 0 ≤ 2 * c →
              okErO1 (3 * k) 0 c (2 * M + 1) [(.O1, 0)] 1 = true := fun _ _ _ _ h => absurd rfl h
          have hC := all2U_mk_hC hm ha hnz hall
            (fun _ _ _ h => absurd rfl h) (fun _ _ _ _ h => absurd rfl h)
          exact ⟨hF, hE2, hEZ, hA, hE1, hB, by simpa [keU, endsZW] using hC⟩
      | [(.W01, 0)] =>
          simp only [keU, endsZW, Bool.false_eq_true, ↓reduceIte]
          have hF : ∀ M m c, 3 ≤ M → ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 1 + 2 + 0
            ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 1) + 1 ≤ c + 8 * 2 ^ m →
              okFr (3 * m + 2) c (2 * M + 1) [(.W01, 0)] 0 = true := by
            intro M m c hM _ hmM hc _ _
            unfold okFr
            simp only [countO1, Nat.zero_le, decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by
              omega),
              decide_eq_true hc, notHeadO1, Bool.true_and]
            unfold okFr okBase
            simp only [countO1, Nat.zero_le, decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by
              omega),
              decide_eq_true hc, notHeadO1, Bool.true_and,
              show (3 * m + 2 + 2) % 3 ≠ 0 by omega, ↓reduceIte,
              show (3 * m + 2 + 2) / 3 = m + 1 by omega,
              decide_eq_true (show 2 * (m + 1) + 5 ≤ 2 * M + 1 by omega)]
          have hE2 : ∀ M m c, 3 ≤ M → m + 1 + 2 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 1) + 1 ≤ c + 8 * 2 ^ m →
              okEr (3 * m + 2) c (2 * M + 1) [(.W01, 0)] 0 = true := by
            intro M m c hM hmM hc _ _
            unfold okEr
            simp only [countO1, Nat.zero_le, decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by
              omega),
              decide_eq_true hc, Bool.true_and]
            unfold okFr okBase
            simp only [countO1, Nat.zero_le, decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by
              omega),
              decide_eq_true hc, notHeadO1, Bool.true_and,
              show (3 * m + 2 + 2) % 3 ≠ 0 by omega, ↓reduceIte,
              show (3 * m + 2 + 2) / 3 = m + 1 by omega,
              decide_eq_true (show 2 * (m + 1) + 5 ≤ 2 * M + 1 by omega)]
          have hEZ : ∀ M m c, 3 ≤ M → ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [] →
              ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 1 + 2 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 1) + 1 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) [(.Z00, 0), (.W01, 0)] 0 = true := by
            intro M m c hM _ _ _ hc _ hcb
            have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            have hc_ge : 4 * 2 ^ m + 1 ≤ c := by rw [Nat.pow_succ] at hcb; omega
            have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
              rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            unfold okEr
            simp only [countO1, show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide, decide_true,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, Bool.true_and,
              reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, pushW01Ones, countO1_pushZerosR]
            rw [show (c = 1 || c = 3) = false from hnot13]
            simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega)]
            have hsplit : pushZerosR (3 * m + 1) [(.W01, 0), (.O1, 0)] =
                pushZerosR (3 * m) [(.W001, 0), (.O1, 0)] := by
              rw [pushZerosR_add (3 * m) 1 hm_w01_o1_0 ha_w01_o1_0
                rfl rfl (fun h => nomatch h)]; rfl
            rw [hsplit]
            have hmW : MrgR [(.W001, 0), (.O1, 0)] :=
              mrgR_pushW001 0 (R := [(.O1, 0)]) (fun h => by simp [oldStride] at h)
            have haW : AncR [(.W001, 0), (.O1, 0)] :=
              ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 0 trivial)
            rw [okEr_drain_3k m (c - 4) (2 * M + 1) 0 hmW haW rfl rfl (fun h => nomatch h)
              (by decide) (by omega) (by omega)]
            unfold okEr
            simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
              decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ m - 1) by omega),
              Bool.true_and, Nat.mul_zero, Nat.add_zero]
            unfold okEr
            simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
              decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ m - 1) by omega), Bool.true_and]
            exact okErO1_nil (by omega) (by omega)
          have hA : ∀ M c, 3 ≤ M → ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → 1 + 1 + 0 ≤ M →
              3 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ 1 - 1 ≤ c →
              okBrNormal c (2 * M + 1) [(.W01, 0)] 0 = true := by
            intro M c hM _ _ hc _ _
            unfold okBrNormal
            simp only [countO1, Nat.zero_le, decide_true, decide_eq_true hc,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega), notHeadO1, Bool.true_and,
              peelZeroR, show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide,
              Nat.zero_add, Nat.pow_one]
            unfold okBrNormal okBase
            simp only [countO1, Nat.zero_le, decide_true,
              decide_eq_true (show 3 ≤ 2 * (c - 1) - 1 by omega),
              decide_eq_true (show 7 ≤ 2 * M + 1 + 1 + 1 by omega), notHeadO1, Bool.true_and,
              Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
              decide_eq_true (show 3 ≤ 2 * M + 1 + 1 + 1 by omega)]
          have hE1 : ∀ M m c, 3 ≤ M → ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [] →
              ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 1 + 1 + 0 ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * 1 * 2 ^ (m + 1) + 3 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) (bumpZeroR [(.W01, 0)]) 1 = true := by
            intro M m c hM _ _ hmM hc _ _
            change okEr (3 * m) c (2 * M + 1) [(.W001, 0)] 1 = true
            unfold okEr
            simp only [countO1, Nat.zero_le, decide_true,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc,
              Bool.true_and, Nat.mul_zero, Nat.add_zero]
            unfold okEr okBase
            simp only [countO1, Nat.zero_le, decide_true,
              decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, Bool.true_and,
              show (3 * m + 3) % 3 = 0 by omega, ↓reduceIte, show (3 * m + 3) / 3 = m + 1 by omega,
              decide_eq_true (show 2 * (m + 1) + 3 ≤ 2 * M + 1 by omega)]
          have hB : ∀ M k c, 3 ≤ M → ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → 1 ≤ k →
              k + 1 + 0 ≤ M → 1 ≤ c → c % 2 = 1 → 1 * 2 ^ 1 ≤ 2 * c →
              okErO1 (3 * k) 0 c (2 * M + 1) [(.W01, 0)] 1 = true := by
            intro M k c hM _ hk _ hc _ _
            unfold okErO1
            simp only [countO1, Nat.zero_le, decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by
              omega),
              decide_eq_true hc, notHeadO1, Bool.true_and, ite_eq_right (show 3 * k ≠ 0 by omega)]
            by_cases hev : (3 * k) % 2 = 0
            · rw [ite_eq_left hev]
              simp only [Nat.zero_div, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
              have hk2 : 2 ≤ k := by omega
              have h2p : 16 ≤ 2 ^ (3 * k / 2 + 1) := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ 3 * k / 2 + 1 by omega)
                simpa using this
              have hmul : 16 ≤ 2 ^ (3 * k / 2 + 1) * c := Nat.le_trans h2p
                (Nat.le_mul_of_pos_right _ hc)
              have hev2 : 2 ^ (3 * k / 2 + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
              have hmul_ev : (2 ^ (3 * k / 2 + 1) * c) % 2 = 0 := by
                rw [Nat.mul_mod, hev2]; simp
              have hnb : 2 * M + 1 + 3 * k + 2 = 2 * (M + 3 * k / 2 + 1) + 1 := by omega
              rw [hnb]
              exact okBrNormal_mono _ _ _ 0 1 (by decide)
                (hA (M + 3 * k / 2 + 1) _ (by omega) (fun h => nomatch h) (by omega)
                  (by omega) (by omega) (by omega))
            · rw [ite_eq_right hev]; simp only [↓reduceIte]
              unfold okBrEp
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, notHeadO1,
                Bool.true_and, peelZeroR, show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte,
                show (1 : ℕ) / 2 = 0 by decide, Nat.add_zero]
              unfold okEr okBase
              have h4 : 4 ≤ 2 ^ ((3 * k - 1) / 2 + 2) := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 2 ≤ (3 * k - 1) / 2 + 2 by
                  omega)
                simpa using this
              have hmul : 4 ≤ 2 ^ ((3 * k - 1) / 2 + 2) * c := Nat.le_trans h4
                (Nat.le_mul_of_pos_right _ hc)
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 + 2 * ((3 * k - 1) / 2) + 4 by omega),
                decide_eq_true (show 1 ≤ 2 ^ ((3 * k - 1) / 2 + 2) * c - 1 by omega),
                Bool.true_and, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
                decide_eq_true (show 3 ≤ 2 * M + 1 + 2 * ((3 * k - 1) / 2) + 4 by omega)]
          have hC := all2U_mk_hC hm ha hnz hall
            (by simpa [keU, endsZW] using hA) (by simpa [keU, endsZW] using hB)
          exact ⟨hF, hE2, hEZ, hA, hE1, hB, by simpa [keU, endsZW] using hC⟩
      | (.W001, d) :: rest =>
          have hco_sub : countO1 ((.W001, d) :: rest) ≤ 1 := all2U_countO1_le hall
          set ke := keU 0 ((.W001, d) :: rest)
          set e := if endsZW ((.W001, d) :: rest) then 1 else 0
          set fm := if endsZW ((.W001, d) :: rest) then 2 else 1
          simp only [all2U] at hall
          have hm_r : MrgR rest := mrgR_tail hm
          have ha_r : AncR rest := ancR_tail ha
          have hnz_r : noZ00BeforeO1 rest = true := noZ00_tail hnz
          have hr_r : rMeasure rest ≤ n := by simp [rMeasure] at hr; omega
          rcases ih rest hr_r hm_r ha_r hnz_r hall with
            ⟨hF_r, hE2_r, hEZ_r, hA_r, hE1_r, hB_r, hC_r⟩
          rcases all2U_peelW001 d hall with ⟨hall_p, hezw_p, hke_p, hr_p⟩
          rcases ih (peelW001 d rest) (by omega)
            (mrgR_peelW001 d hm) (ancR_peelW001 d ha) (noZ00_peelW001 d hnz) hall_p with
            ⟨hF_p, hE2_p, hEZ_p, hA_p, hE1_p, hB_p, hC_p⟩
          have hke_eq : ke = d + 1 + keU 0 rest := by
            dsimp [ke]; rw [keU]; rw [keU_shift hall (0 + d + 1)]; omega
          have hezw_eq : endsZW ((.W001, d) :: rest) = endsZW rest := by simp [endsZW]
          have he_eq : e = if endsZW rest then 1 else 0 := by dsimp [e]; rw [hezw_eq]
          have hfm_eq : fm = if endsZW rest then 2 else 1 := by dsimp [fm]; rw [hezw_eq]
          have hF : ∀ M m c, 3 ≤ M → ((.W001, d) :: rest) ≠ [(.O1, 0)] → m + ke + 2 + e ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 8 * 2 ^ m →
              okFr (3 * m + 2) c (2 * M + 1) ((.W001, d) :: rest) 0 = true := by
            intro M m c hM _ hmM hc hcodd hcb
            unfold okFr
            rw [decide_eq_true (by omega : countO1 ((.W001, d) :: rest) ≤ 2),
              decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
            simp only [notHeadO1, Bool.true_and]
            have hpow_le : 2 ^ m ≤ 2 ^ (m + d + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hexp : m + ke = (m + d + 1) + keU 0 rest := by omega
            cases d with
            | zero =>
                change okEr (3 * (m + 1) + 2) c (2 * M + 1) rest 0 = true
                exact hE2_r M (m + 1) c hM (by omega) hc hcodd (by rw [← hfm_eq, ← hexp]; omega)
            | succ d' =>
                change okEr (3 * m + 5) c (2 * M + 1) ((.W001, d') :: rest) 0 = true
                unfold okEr
                rw [show countO1 ((.W001, d') :: rest) = countO1 rest from rfl,
                  decide_eq_true (by simp [countO1] at hco_sub; omega),
                  decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
                simp only [Bool.true_and]
                rw [show 3 * m + 5 + 3 * d' + 3 = 3 * (m + (d' + 1) + 1) + 2 by omega]
                exact hE2_r M (m + (d' + 1) + 1) c hM (by omega) hc hcodd (by
                  rw [← hfm_eq, ← hexp]; omega)
          have hE2 : ∀ M m c, 3 ≤ M → m + ke + 2 + e ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 8 * 2 ^ m →
              okEr (3 * m + 2) c (2 * M + 1) ((.W001, d) :: rest) 0 = true := by
            intro M m c hM hmM hc hcodd hcb
            unfold okEr
            rw [decide_eq_true (by omega : countO1 ((.W001, d) :: rest) ≤ 2),
              decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
            simp only [Bool.true_and]
            have hpow_le : 2 ^ m ≤ 2 ^ (m + d + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hexp : m + ke = (m + d + 1) + keU 0 rest := by omega
            rw [show 3 * m + 2 + 3 * d + 3 = 3 * (m + d + 1) + 2 by omega]
            exact hE2_r M (m + d + 1) c hM (by omega) hc hcodd (by rw [← hfm_eq, ← hexp]; omega)
          have hEZ : ∀ M m c, 3 ≤ M → ((.W001, d) :: rest) ≠ [] →
              ((.W001, d) :: rest) ≠ [(.O1, 0)] → m + ke + 2 + e ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) ((.Z00, 0) :: (.W001, d) :: rest) 0 = true := by
            intro M m c hM _ _ hmM hc hcodd hcb
            have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            have h2ge : 2 * 2 ^ m ≤ fm * 2 ^ (m + ke) := by
              have h1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
              have h2 : 2 * 2 ^ m ≤ 2 ^ (m + ke) := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show m + 1 ≤ m + ke by omega)
                rw [Nat.pow_succ] at this; omega
              calc 2 * 2 ^ m ≤ 1 * 2 ^ (m + ke) := by omega
                _ ≤ fm * 2 ^ (m + ke) := Nat.mul_le_mul_right _ h1
            have h4fm : 4 * fm * 2 ^ (m + ke) = 4 * (fm * 2 ^ (m + ke)) := by ring
            have hc_ge : 4 * 2 ^ m + 1 ≤ c := by omega
            have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
              rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            have hco_cl : countO1 (pushZerosR (3 * m + 2)
                (pushW01Ones (peelZeroR ((.W001, d) :: rest)).1 (peelZeroR ((.W001, d) :: rest)).2))
                  ≤ 2 := by
              simp [peelZeroR, pushW01Ones, countO1_pushZerosR, countO1, countO1_peelW001]
              simp [countO1] at hco_sub; omega
            unfold okEr
            rw [show countO1 ((.Z00, 0) :: (.W001, d) :: rest) = countO1
              ((.W001, d) :: rest) from rfl,
              decide_eq_true (by omega : countO1 ((.W001, d) :: rest) ≤ 2),
              decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
            simp only [Bool.true_and, reduceCtorEq, ↓reduceIte, decide_eq_true hco_cl]
            rw [show (c = 1 || c = 3) = false from hnot13]
            simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega),
              peelZeroR, okPeelEr, pushW01Ones]
            set P := peelW001 d rest
            have hmWW : MrgR ((.W01, 0) :: (.W01, 0) :: P) :=
              mrgR_cons_fixed rfl (mrgR_cons_fixed rfl (mrgR_peelW001 d hm))
            have haWW : AncR ((.W01, 0) :: (.W01, 0) :: P) :=
              ancR_nz (t := .W01) (by decide) 0 (ancR_nz (t := .W01) (by
                decide) 0 (ancR_peelW001 d ha))
            have hnzWW : noZ00BeforeO1 ((.W01, 0) :: (.W01, 0) :: P) = true := noZ00_peelW001 d hnz
            have hsplit : pushZerosR (3 * m + 1) ((.W01, 0) :: (.W01, 0) :: P) =
                pushZerosR (3 * m) ((.W001, 0) :: (.W01, 0) :: P) := by
              rw [pushZerosR_add (3 * m) 1 hmWW haWW rfl hnzWW (fun h => nomatch h)]; rfl
            rw [hsplit]
            have hmW : MrgR ((.W001, 0) :: (.W01, 0) :: P) :=
              mrgR_pushW001 0 (mrgR_tail hmWW)
            have haW : AncR ((.W001, 0) :: (.W01, 0) :: P) :=
              ancR_pushW001 0 (ancR_tail haWW)
            have hcoW : countO1 ((.W001, 0) :: (.W01, 0) :: P) ≤ 2 := by
              simp [countO1, P, countO1_peelW001]; simp [countO1] at hco_sub; omega
            rw [okEr_drain_3k m (c - 4) (2 * M + 1) 0 hmW haW rfl hnzWW (fun h => nomatch h)
              hcoW (by omega) (by omega)]
            set c1 := c - 4 - 4 * (2 ^ m - 1)
            have hc1_eq : c1 = c - 4 * 2 ^ m := by dsimp [c1]; omega
            have hc1_1 : 1 ≤ c1 := by omega
            have hc1_odd : c1 % 2 = 1 := by rw [hc1_eq]; omega
            unfold okEr
            rw [decide_eq_true hcoW, decide_eq_true (by omega : 7 ≤ 2 * M + 1),
              decide_eq_true hc1_1]
            simp only [Bool.true_and, Nat.mul_zero, Nat.add_zero]
            by_cases hpo1 : P = [(.O1, 0)]
            · rw [hpo1]
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc1_1, Bool.true_and,
                ↓reduceIte]
            · have hno1_p : notHeadO1 P = true := all2U_notHeadO1 hall_p hpo1
              have hco_w01p : countO1 ((.W01, 0) :: P) ≤ 2 := by
                simp [countO1, P, countO1_peelW001]; simp [countO1] at hco_sub; omega
              have hstep_w01 : okEr (3 * m + 3) c1 (2 * M + 1) ((.W01, 0) :: P) 0 =
                  okFr (3 * (m + 1) + 2) c1 (2 * M + 1) P 0 := by
                cases hP : P with
                | nil =>
                    unfold okEr
                    simp only [countO1, Nat.zero_le, decide_true,
                      decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc1_1,
                      Bool.true_and]
                    rfl
                | cons g gs =>
                    rcases g with ⟨tg, dg⟩
                    rw [hP] at hno1_p hco_w01p
                    cases tg with
                    | O1 => nomatch hno1_p
                    | W001 | Z00 | W01 =>
                        unfold okEr
                        rw [decide_eq_true hco_w01p, decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                          decide_eq_true hc1_1]
                        simp only [Bool.true_and]
                        rfl
              rw [hstep_w01]
              have hexp : m + 1 + keU 0 P = m + ke := by omega
              have h8 : 8 * 2 ^ m ≤ 8 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
              exact hF_p M (m + 1) c1 hM hpo1 (by rw [hezw_p]; omega) hc1_1 hc1_odd
                (by rw [hezw_p, ← hfm_eq, hexp]; omega)
          have hA : ∀ M c, 3 ≤ M → ((.W001, d) :: rest) ≠ [(.O1, 0)] → ke + 1 + e ≤ M →
              3 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ ke - 1 ≤ c →
              okBrNormal c (2 * M + 1) ((.W001, d) :: rest) 0 = true := by
            intro M c hM _ hmM hc hcodd hcb
            unfold okBrNormal
            rw [decide_eq_true (by omega : countO1 ((.W001, d) :: rest) ≤ 2),
              decide_eq_true hc, decide_eq_true (by omega : 7 ≤ 2 * M + 1)]
            simp only [notHeadO1, Bool.true_and, peelZeroR, Nat.zero_mod, ↓reduceIte,
              Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
            set P := peelW001 d rest
            by_cases hpo1 : P = [(.O1, 0)]
            · rw [hpo1]
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 1 - 1 by omega), Bool.true_and]
            · have hno1_p : notHeadO1 P = true := all2U_notHeadO1 hall_p hpo1
              have hco_w01p : countO1 ((.W01, 0) :: P) ≤ 2 := by
                simp [countO1, P, countO1_peelW001]; simp [countO1] at hco_sub; omega
              have hstep_w01 : okEr 0 (c - 1 - 1) (2 * M + 1) ((.W01, 0) :: P) 0 =
                  okFr 2 (c - 1 - 1) (2 * M + 1) P 0 := by
                cases hP : P with
                | nil =>
                    unfold okEr
                    simp only [countO1, Nat.zero_le, decide_true,
                      decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                      decide_eq_true (show 1 ≤ c - 1 - 1 by omega), Bool.true_and]
                | cons g gs =>
                    rcases g with ⟨tg, dg⟩
                    rw [hP] at hno1_p hco_w01p
                    cases tg with
                    | O1 => nomatch hno1_p
                    | W001 | Z00 | W01 =>
                        unfold okEr
                        rw [decide_eq_true hco_w01p, decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                          decide_eq_true (show 1 ≤ c - 1 - 1 by omega)]
                        simp only [Bool.true_and]
              rw [hstep_w01]
              have hpow : 2 ^ ke = 2 * 2 ^ (keU 0 P) := by
                rw [show ke = keU 0 P + 1 by omega, Nat.pow_succ]; ring
              have h24 : 4 * fm * (2 * 2 ^ (keU 0 P)) = 2 * (4 * fm * 2 ^ (keU 0 P)) := by ring
              have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
              have h2ke : 1 ≤ 2 ^ (keU 0 P) := Nat.one_le_pow _ 2 (by omega)
              have h4ge : 4 ≤ 4 * fm * 2 ^ (keU 0 P) := by
                have h1 : 1 ≤ fm * 2 ^ (keU 0 P) := Nat.mul_le_mul hfm1 h2ke
                have : 4 * fm * 2 ^ (keU 0 P) = 4 * (fm * 2 ^ (keU 0 P)) := by ring
                omega
              exact hF_p M 0 (c - 1 - 1) hM hpo1 (by rw [hezw_p]; omega) (by omega) (by omega)
                (by
                  rw [hezw_p, ← hfm_eq]; simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one];
                  rw [hpow] at hcb; omega)
          have hE1 : ∀ M m c, 3 ≤ M → ((.W001, d) :: rest) ≠ [] →
              ((.W001, d) :: rest) ≠ [(.O1, 0)] → m + ke + 1 + e ≤ M →
              1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 3 ≤ c + 4 * 2 ^ m →
              okEr (3 * m) c (2 * M + 1) (bumpZeroR ((.W001, d) :: rest)) 1 = true := by
            intro M m c hM _ _ hmM hc hcodd hcb
            set P := peelW001 d rest
            change okEr (3 * m) c (2 * M + 1) ((.Z00, 0) :: (.W01, 0) :: P) 1 = true
            have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
            have h2ke_p : 1 ≤ 2 ^ (keU 0 P) := Nat.one_le_pow _ 2 (by omega)
            have hpow_mke : 2 ^ (m + ke) = 2 * 2 ^ m * 2 ^ (keU 0 P) := by
              rw [show m + ke = (m + keU 0 P) + 1 by omega, Nat.pow_succ, Nat.pow_add]; ring
            have hmul_ge : 2 ^ m ≤ fm * 2 ^ m * 2 ^ (keU 0 P) := by
              have h1 : 1 ≤ fm * 2 ^ (keU 0 P) := Nat.mul_le_mul hfm1 h2ke_p
              calc 2 ^ m = 2 ^ m * 1 := (Nat.mul_one _).symm
                _ ≤ 2 ^ m * (fm * 2 ^ (keU 0 P)) := Nat.mul_le_mul_left _ h1
                _ = fm * 2 ^ m * 2 ^ (keU 0 P) := by ring
            have h8mul : 8 * fm * 2 ^ m * 2 ^ (keU 0 P) = 8 * (fm * 2 ^ m * 2 ^ (keU 0 P)) := by
              ring
            have hc_ge : 8 * fm * 2 ^ m * 2 ^ (keU 0 P) + 3 ≤ c + 4 * 2 ^ m := by
              have : 4 * fm * 2 ^ (m + ke) = 8 * fm * 2 ^ m * 2 ^ (keU 0 P) := by
                rw [hpow_mke]; ring
              omega
            have hc_5 : 5 ≤ c := by omega
            have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
              rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            by_cases hpo1 : P = [(.O1, 0)]
            · rw [hpo1]
              have hok_p : okPeelEr (3 * m) c [(.W01, 0), (.O1, 0)] 2 = true := by
                simp only [okPeelEr, show (3 * m) % 3 = 0 by omega, show (3 * m) / 3 = m by omega,
                  decide_true, decide_eq_true (show 4 * (2 ^ m - 1) + 7 ≤ c by omega),
                    Bool.true_and]
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, Bool.true_and,
                reduceCtorEq, ↓reduceIte, peelZeroR, hok_p, pushW01Ones, countO1_pushZerosR]
              rw [show (c = 1 || c = 3) = false from hnot13]
              simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc_5]
              have hsplit : pushZerosR (3 * m + 1) [(.W01, 0), (.O1, 1)] =
                  pushZerosR (3 * m) [(.W001, 0), (.O1, 1)] := by
                rw [pushZerosR_add (3 * m) 1 hm_w01_o1_1 ha_w01_o1_1
                  rfl rfl (fun h => nomatch h)]; rfl
              rw [hsplit]
              have hmW : MrgR [(.W001, 0), (.O1, 1)] :=
                mrgR_pushW001 0 (R := [(.O1, 1)]) (fun h => by simp [oldStride] at h)
              have haW : AncR [(.W001, 0), (.O1, 1)] :=
                ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 1 trivial)
              rw [okEr_drain_3k m (c - 4) (2 * M + 1) 1 hmW haW rfl rfl (fun h => nomatch h)
                (by decide) (by omega) (by omega)]
              set c1 := c - 4 - 4 * (2 ^ m - 1)
              have hc1_3 : 3 ≤ c1 := by dsimp [c1]; omega
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c1 by omega), Bool.true_and, Nat.mul_zero, Nat.add_zero]
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c1 by omega), Bool.true_and]
              exact okErO1_one_nil (by omega) hc1_3 (by omega)
            · have hno1_p : notHeadO1 P = true := all2U_notHeadO1 hall_p hpo1
              have hpeel : peelZeroR ((.W01, 0) :: P) = (1, P) := by
                cases hP : P with
                | nil => rfl
                | cons g _ =>
                    rcases g with ⟨tg, _⟩; rw [hP] at hno1_p
                    cases tg with | O1 => nomatch hno1_p | W001 | Z00 | W01 => rfl
              have hco_p : countO1 P ≤ 1 := all2U_countO1_le hall_p
              have hco_cl : countO1 (pushZerosR (3 * m + 2)
                  (pushW01Ones (peelZeroR ((.W01, 0) :: P)).1 (peelZeroR ((.W01, 0) :: P)).2))
                    ≤ 2 := by
                rw [hpeel]; simp [countO1_pushZerosR, pushW01Ones, countO1]; omega
              have hok_p : okPeelEr (3 * m) c ((.W01, 0) :: P) (peelZeroR ((.W01, 0) :: P)).1
                = true := by
                rw [hpeel]; rfl
              unfold okEr
              rw [show countO1 ((.Z00, 0) :: (.W01, 0) :: P) = countO1 P from rfl,
                decide_eq_true (by omega : countO1 P ≤ 2),
                decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
              simp only [Bool.true_and, reduceCtorEq, ↓reduceIte, hok_p, decide_eq_true hco_cl]
              rw [show (c = 1 || c = 3) = false from hnot13]
              simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc_5, hpeel]
              change okEr 0 (c - 4) (2 * M + 1)
                (pushZerosR (3 * m + 1) ((.W01, 0) :: (.O1, 0) :: P)) 1 = true
              have hmWO : MrgR ((.W01, 0) :: (.O1, 0) :: P) :=
                mrgR_pushW01Ones 1 (mrgR_peelW001 d hm) hno1_p
              have haWO : AncR ((.W01, 0) :: (.O1, 0) :: P) :=
                ancR_pushW01Ones 1 (ancR_peelW001 d ha)
              have hnzP : noZ00BeforeO1 P = true := noZ00_peelW001 d hnz
              have hsplit : pushZerosR (3 * m + 1) ((.W01, 0) :: (.O1, 0) :: P) =
                  pushZerosR (3 * m) ((.W001, 0) :: (.O1, 0) :: P) := by
                rw [pushZerosR_add (3 * m) 1 hmWO haWO rfl (noZ00_pushW01Ones 1 hnzP)
                  (fun h => nomatch h)]; rfl
              rw [hsplit]
              have hmW : MrgR ((.W001, 0) :: (.O1, 0) :: P) :=
                mrgR_pushW001 0 (mrgR_tail hmWO)
              have haW : AncR ((.W001, 0) :: (.O1, 0) :: P) :=
                ancR_pushW001 0 (ancR_tail haWO)
              rw [okEr_drain_3k m (c - 4) (2 * M + 1) 1 hmW haW rfl hnzP (fun h => nomatch h)
                (by simp [countO1]; omega) (by omega) (by omega)]
              set c1 := c - 4 - 4 * (2 ^ m - 1)
              have hc1_eq : c1 = c - 4 * 2 ^ m := by dsimp [c1]; omega
              have hc1_ge : 8 * fm * 2 ^ m * 2 ^ (keU 0 P) + 3 - 8 * 2 ^ m ≤ c1 := by omega
              have hc1_3 : 3 ≤ c1 := by omega
              have hc1_odd : c1 % 2 = 1 := by rw [hc1_eq]; omega
              have hfm_le : fm * 2 ^ (keU 0 P) ≤ 2 * c1 := by
                by_cases h1 : fm * 2 ^ (keU 0 P) = 1
                · omega
                · have h2 : 2 ≤ fm * 2 ^ (keU 0 P) := by
                    have : 1 ≤ fm * 2 ^ (keU 0 P) := Nat.mul_le_mul hfm1 h2ke_p
                    omega
                  have h3 : 4 * 2 ^ m * (fm * 2 ^ (keU 0 P)) ≤ 8 * 2 ^ m * (fm * 2 ^
                    (keU 0 P)) - 8 * 2 ^ m := by
                    have h84 : 8 * 2 ^ m * (fm * 2 ^ (keU 0 P)) = 2
                      * (4 * 2 ^ m * (fm * 2 ^ (keU 0 P))) := by ring
                    have : 8 * 2 ^ m ≤ 4 * 2 ^ m * (fm * 2 ^ (keU 0 P)) := by
                      calc 8 * 2 ^ m = 4 * 2 ^ m * 2 := by ring
                        _ ≤ 4 * 2 ^ m * (fm * 2 ^ (keU 0 P)) := Nat.mul_le_mul_left _ h2
                    omega
                  have h4 : fm * 2 ^ (keU 0 P) ≤ 4 * 2 ^ m * (fm * 2 ^ (keU 0 P)) := by
                    calc fm * 2 ^ (keU 0 P) = 1 * (fm * 2 ^ (keU 0 P)) := (Nat.one_mul _).symm
                      _ ≤ (4 * 2 ^ m) * (fm * 2 ^ (keU 0 P)) := Nat.mul_le_mul_right _ (by omega)
                  have h5 : 8 * 2 ^ m * (fm * 2 ^ (keU 0 P)) = 8 * fm * 2 ^ m * 2 ^ (keU 0 P) := by
                    ring
                  omega
              unfold okEr
              rw [show countO1 ((.W001, 0) :: (.O1, 0) :: P) = countO1 P + 1 by
                simp [countO1]; omega,
                decide_eq_true (by omega : countO1 P + 1 ≤ 2),
                decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                decide_eq_true (by omega : 1 ≤ c1)]
              simp only [Bool.true_and, Nat.mul_zero, Nat.add_zero]
              unfold okEr
              rw [show countO1 ((.O1, 0) :: P) = countO1 P + 1 by simp [countO1]; omega,
                decide_eq_true (by omega : countO1 P + 1 ≤ 2),
                decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                decide_eq_true (by omega : 1 ≤ c1)]
              simp only [Bool.true_and]
              rw [show 3 * m + 3 = 3 * (m + 1) by omega]
              exact hB_p M (m + 1) c1 hM hpo1 (by omega) (by rw [hezw_p]; omega)
                (by omega) hc1_odd (by rw [hezw_p, ← hfm_eq]; exact hfm_le)
          have hB : ∀ M k c, 3 ≤ M → ((.W001, d) :: rest) ≠ [(.O1, 0)] → 1 ≤ k → k + ke + e ≤ M →
              1 ≤ c → c % 2 = 1 → fm * 2 ^ ke ≤ 2 * c →
              okErO1 (3 * k) 0 c (2 * M + 1) ((.W001, d) :: rest) 1 = true := by
            intro M k c hM _ hk hkM hc hcodd hfm_c
            unfold okErO1
            rw [decide_eq_true hco_sub, decide_eq_true (by omega : 7 ≤ 2 * M + 1),
              decide_eq_true hc]
            simp only [notHeadO1, Bool.true_and, ite_eq_right (show 3 * k ≠ 0 by omega)]
            by_cases hev : (3 * k) % 2 = 0
            · rw [ite_eq_left hev]
              simp only [Nat.zero_div, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
              have hk2 : 2 ≤ k := by omega
              have h16 : 16 ≤ 2 ^ (3 * k / 2 + 1) := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ 3 * k / 2 + 1 by omega)
                simpa using this
              have hmul : 16 * c ≤ 2 ^ (3 * k / 2 + 1) * c := Nat.mul_le_mul_right c h16
              have hev2 : 2 ^ (3 * k / 2 + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
              have hmul_ev : (2 ^ (3 * k / 2 + 1) * c) % 2 = 0 := by rw [Nat.mul_mod, hev2]; simp
              have h4fm : 4 * fm * 2 ^ ke = 4 * (fm * 2 ^ ke) := by ring
              have hnb : 2 * M + 1 + 3 * k + 2 = 2 * (M + 3 * k / 2 + 1) + 1 := by omega
              rw [hnb]
              exact okBrNormal_mono _ _ _ 0 1 (by decide)
                (hA (M + 3 * k / 2 + 1) _ (by omega) (fun h => nomatch h) (by omega)
                  (by omega) (by omega) (by omega))
            · rw [ite_eq_right hev]; simp only [↓reduceIte]
              set j := (3 * k - 1) / 2
              have hj1 : 1 ≤ j := by omega
              have h8 : 8 ≤ 2 ^ (j + 2) := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 3 ≤ j + 2 by omega)
                simpa using this
              have hmul : 8 * c ≤ 2 ^ (j + 2) * c := Nat.mul_le_mul_right c h8
              have hev2 : 2 ^ (j + 2) % 2 = 0 := by rw [Nat.pow_succ]; omega
              have hmul_ev : (2 ^ (j + 2) * c) % 2 = 0 := by rw [Nat.mul_mod, hev2]; simp
              unfold okBrEp
              rw [decide_eq_true (by omega : countO1 ((.W001, d) :: rest) ≤ 2),
                decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
              simp only [notHeadO1, Bool.true_and, peelZeroR, Nat.zero_mod, ↓reduceIte,
                Nat.zero_div, Nat.add_zero, Nat.mul_zero]
              have hnb : 2 * M + 1 + 2 * j + 4 = 2 * (M + j + 2) + 1 := by omega
              rw [hnb]
              have hpow : 2 ^ ke = 2 * 2 ^ (keU 0 (peelW001 d rest)) := by
                rw [show ke = keU 0 (peelW001 d rest) + 1 by omega, Nat.pow_succ]; ring
              have h8fm : 8 * fm * 2 ^ (keU 0 (peelW001 d rest)) =
                  4 * (fm * (2 * 2 ^ (keU 0 (peelW001 d rest)))) := by ring
              exact hC_p (M + j + 2) 0 (2 ^ (j + 2) * c - 1) (by omega)
                (by rw [hezw_p]; omega) (by omega) (by omega)
                (by rw [hezw_p, ← hfm_eq]; simp only [Nat.zero_add]; rw [hpow] at hfm_c; omega)
          exact ⟨hF, hE2, hEZ, hA, hE1, hB, all2U_mk_hC hm ha hnz (by
            simpa [all2U] using hall) hA hB⟩
      | (.Z00, 0) :: rest =>
          by_cases hzw : rest = [(.W01, 0)]
          · subst hzw
            simp only [keU, endsZW, ↓reduceIte]
            have hF : ∀ M m c, 3 ≤ M → ([(.Z00, 0), (.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] →
                m + 1 + 2 + 1 ≤ M → 1 ≤ c → c % 2 = 1 → 4 * 2 * 2 ^ (m + 1) + 1 ≤ c + 8 * 2 ^ m →
                okFr (3 * m + 2) c (2 * M + 1) [(.Z00, 0), (.W01, 0)] 0 = true := by
              intro M m c hM _ _ hc _ hcb
              have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
              have hc_ge : 8 * 2 ^ m + 1 ≤ c := by rw [Nat.pow_succ] at hcb; omega
              have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
              unfold okFr
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc,
                notHeadO1, Bool.true_and]
              unfold okBrO1
              simp only [countO1, show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide,
                decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc,
                decide_eq_true (show 2 ≤ 3 * m + 2 + 2 by omega), notHeadO1, Bool.true_and,
                peelZeroR, okPeelBr, pushW01Ones, Nat.one_ne_zero, countO1_pushZerosR, ↓reduceIte]
              rw [show (c = 1 || c = 3) = false from hnot13]
              simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega),
                dite_eq_left (show 2 ≤ 3 * m + 2 + 2 by omega)]
              rw [show 3 * m + 2 + 2 - 1 = 3 * (m + 1) by omega]
              rw [okEr_drain_3k (m + 1) (c - 4) (2 * M + 1) 0
                hm_w01_o1_0 ha_w01_o1_0 rfl rfl
                (fun h => nomatch h) (by decide) (by omega) (by rw [Nat.pow_succ]; omega)]
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ (m + 1) - 1) by rw [Nat.pow_succ]; omega),
                Bool.true_and]
            have hE2 : ∀ M m c, 3 ≤ M → m + 1 + 2 + 1 ≤ M →
                1 ≤ c → c % 2 = 1 → 4 * 2 * 2 ^ (m + 1) + 1 ≤ c + 8 * 2 ^ m →
                okEr (3 * m + 2) c (2 * M + 1) [(.Z00, 0), (.W01, 0)] 0 = true := by
              intro M m c hM _ hc _ hcb
              have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
              have hc_ge : 8 * 2 ^ m + 1 ≤ c := by rw [Nat.pow_succ] at hcb; omega
              have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
              unfold okEr
              simp only [countO1, show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide,
                decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc,
                Bool.true_and, reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, pushW01Ones,
                  Nat.one_ne_zero,
                countO1_pushZerosR]
              rw [show (c = 1 || c = 3) = false from hnot13]
              simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega)]
              rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega]
              rw [okEr_drain_3k (m + 1) (c - 4) (2 * M + 1) 0
                hm_w01_o1_0 ha_w01_o1_0 rfl rfl
                (fun h => nomatch h) (by decide) (by omega) (by rw [Nat.pow_succ]; omega)]
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ (m + 1) - 1) by rw [Nat.pow_succ]; omega),
                Bool.true_and]
            have hEZ : ∀ M m c, 3 ≤ M → ([(.Z00, 0), (.W01, 0)] : List (OldTokR × ℕ)) ≠ [] →
                ([(.Z00, 0), (.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 1 + 2 + 1 ≤ M →
                1 ≤ c → c % 2 = 1 → 4 * 2 * 2 ^ (m + 1) + 1 ≤ c + 4 * 2 ^ m →
                okEr (3 * m) c (2 * M + 1) [(.Z00, 0), (.Z00, 0), (.W01, 0)] 0 = true := by
              intro M m c hM _ _ hmM hc _ hcb
              have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
              have hc_ge : 12 * 2 ^ m + 1 ≤ c := by rw [Nat.pow_succ] at hcb; omega
              have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
              unfold okEr
              simp only [countO1, show (0 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, Bool.true_and,
                reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, bumpZeroR, pushW001, pushRun,
                  pushW01Ones,
                countO1_pushZerosR]
              rw [show (c = 1 || c = 3) = false from hnot13]
              simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega)]
              have hmWW : MrgR [(.W01, 0), (.W001, 0)] :=
                mrgR_cons_fixed rfl (fun h => by simp [oldStride] at h)
              have haWW : AncR [(.W01, 0), (.W001, 0)] :=
                ancR_nz (by decide) 0 (ancR_nz (by decide) 0 trivial)
              have hsplit : pushZerosR (3 * m + 1) [(.W01, 0), (.W001, 0)] =
                  pushZerosR (3 * m) [(.W001, 1)] := by
                rw [pushZerosR_add (3 * m) 1 hmWW haWW rfl rfl (fun h => nomatch h)]; rfl
              rw [hsplit]
              rw [okEr_drain_3k m (c - 4) (2 * M + 1) 0 (R := [(.W001, 1)]) (fun h => by
                simp [oldStride] at h)
                (ancR_nz (t := .W001) (R := []) (by decide) 1 trivial) rfl rfl (fun h => nomatch h)
                  (by decide)
                (by omega) (by omega)]
              unfold okEr
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ m - 1) by omega), Bool.true_and]
              unfold okEr okBase
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ m - 1) by omega), Bool.true_and,
                show (3 * m + 3 * 1 + 3) % 3 = 0 by omega, ↓reduceIte,
                show (3 * m + 3 * 1 + 3) / 3 = m + 2 by omega,
                decide_eq_true (show 2 * (m + 2) + 3 ≤ 2 * M + 1 by omega)]
            have hA : ∀ M c, 3 ≤ M → ([(.Z00, 0), (.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] →
                1 + 1 + 1 ≤ M → 3 ≤ c → c % 2 = 1 → 4 * 2 * 2 ^ 1 - 1 ≤ c →
                okBrNormal c (2 * M + 1) [(.Z00, 0), (.W01, 0)] 0 = true := by
              intro M c hM _ _ hc _ _
              unfold okBrNormal
              simp only [countO1, Nat.zero_le, decide_true, decide_eq_true hc,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), notHeadO1, Bool.true_and,
                peelZeroR, bumpZeroR, pushW001, pushRun, Nat.zero_mod, ↓reduceIte,
                Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
              unfold okEr
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 1 - 1 by omega), Bool.true_and, Nat.mul_zero,
                  Nat.add_zero]
              unfold okEr okBase
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 1 - 1 by omega), Bool.true_and,
                show (3 : ℕ) % 3 = 0 by decide, ↓reduceIte, show (3 : ℕ) / 3 = 1 by decide,
                decide_eq_true (show 2 * 1 + 3 ≤ 2 * M + 1 by omega)]
            have hE1 : ∀ M m c, 3 ≤ M → ([(.Z00, 0), (.W01, 0)] : List (OldTokR × ℕ)) ≠ [] →
                ([(.Z00, 0), (.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] → m + 1 + 1 + 1 ≤ M →
                1 ≤ c → c % 2 = 1 → 4 * 2 * 2 ^ (m + 1) + 3 ≤ c + 4 * 2 ^ m →
                okEr (3 * m) c (2 * M + 1) (bumpZeroR [(.Z00, 0), (.W01, 0)]) 1 = true := by
              intro M m c hM _ _ hmM hc _ hcb
              change okEr (3 * m) c (2 * M + 1) [(.Z00, 0), (.W001, 0)] 1 = true
              have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
              have hc_ge : 12 * 2 ^ m + 3 ≤ c := by rw [Nat.pow_succ] at hcb; omega
              have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
              unfold okEr
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, Bool.true_and,
                reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, peelW001, pushW01Ones,
                  countO1_pushZerosR]
              rw [show (c = 1 || c = 3) = false from hnot13]
              simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega)]
              have hmWW : MrgR [(.W01, 0), (.W01, 0)] :=
                mrgR_cons_fixed rfl (fun _ => rfl)
              have haWW : AncR [(.W01, 0), (.W01, 0)] :=
                ancR_nz (by decide) 0 (ancR_nz (by decide) 0 trivial)
              have hsplit : pushZerosR (3 * m + 1) [(.W01, 0), (.W01, 0)] =
                  pushZerosR (3 * m) [(.W001, 0), (.W01, 0)] := by
                rw [pushZerosR_add (3 * m) 1 hmWW haWW rfl rfl (fun h => nomatch h)]; rfl
              rw [hsplit]
              have hmW : MrgR [(.W001, 0), (.W01, 0)] :=
                mrgR_pushW001 0 (R := [(.W01, 0)]) (fun _ => rfl)
              have haW : AncR [(.W001, 0), (.W01, 0)] :=
                ancR_pushW001 0 (ancR_nz (t := .W01) (R := []) (by decide) 0 trivial)
              rw [okEr_drain_3k m (c - 4) (2 * M + 1) 1 hmW haW rfl rfl (fun h => nomatch h)
                (by decide) (by omega) (by omega)]
              unfold okEr
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ m - 1) by omega),
                Bool.true_and, Nat.mul_zero, Nat.add_zero]
              unfold okEr
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ m - 1) by omega), Bool.true_and]
              unfold okFr okBase
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                decide_eq_true (show 1 ≤ c - 4 - 4 * (2 ^ m - 1) by omega), notHeadO1,
                  Bool.true_and,
                show (3 * m + 3 + 2) % 3 ≠ 0 by omega, ↓reduceIte,
                show (3 * m + 3 + 2) / 3 = m + 1 by omega,
                decide_eq_true (show 2 * (m + 1) + 5 ≤ 2 * M + 1 by omega)]
            have hB : ∀ M k c, 3 ≤ M → ([(.Z00, 0), (.W01, 0)] : List (OldTokR × ℕ)) ≠ [(.O1, 0)] →
                1 ≤ k → k + 1 + 1 ≤ M → 1 ≤ c → c % 2 = 1 → 2 * 2 ^ 1 ≤ 2 * c →
                okErO1 (3 * k) 0 c (2 * M + 1) [(.Z00, 0), (.W01, 0)] 1 = true := by
              intro M k c hM _ hk hkM hc _ hfm_c
              unfold okErO1
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, notHeadO1,
                Bool.true_and, ite_eq_right (show 3 * k ≠ 0 by omega)]
              by_cases hev : (3 * k) % 2 = 0
              · rw [ite_eq_left hev]
                simp only [Nat.zero_div, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
                have hk2 : 2 ≤ k := by omega
                have h16 : 16 ≤ 2 ^ (3 * k / 2 + 1) := by
                  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ 3 * k / 2 + 1 by omega)
                  simpa using this
                have hmul : 16 * c ≤ 2 ^ (3 * k / 2 + 1) * c := Nat.mul_le_mul_right c h16
                have hev2 : 2 ^ (3 * k / 2 + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
                have hmul_ev : (2 ^ (3 * k / 2 + 1) * c) % 2 = 0 := by rw [Nat.mul_mod, hev2]; simp
                have hnb : 2 * M + 1 + 3 * k + 2 = 2 * (M + 3 * k / 2 + 1) + 1 := by omega
                rw [hnb]
                exact okBrNormal_mono _ _ _ 0 1 (by decide)
                  (hA (M + 3 * k / 2 + 1) _ (by omega) (fun h => nomatch h) (by omega)
                    (by omega) (by omega) (by omega))
              · rw [ite_eq_right hev]; simp only [↓reduceIte]
                set j := (3 * k - 1) / 2
                have hj1 : 1 ≤ j := by omega
                have h8 : 8 ≤ 2 ^ (j + 2) := by
                  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 3 ≤ j + 2 by omega)
                  simpa using this
                have hmul : 8 * c ≤ 2 ^ (j + 2) * c := Nat.mul_le_mul_right c h8
                unfold okBrEp
                simp only [countO1, Nat.zero_le, decide_true,
                  decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc, notHeadO1,
                  Bool.true_and, peelZeroR, bumpZeroR, pushW001, pushRun, Nat.zero_mod,
                  ↓reduceIte, Nat.zero_div, Nat.add_zero, Nat.mul_zero]
                unfold okBrNormal
                simp only [countO1, Nat.zero_le, decide_true,
                  decide_eq_true (show 3 ≤ 2 ^ (j + 2) * c - 1 by omega),
                  decide_eq_true (show 7 ≤ 2 * M + 1 + 2 * j + 4 by omega), notHeadO1,
                  Bool.true_and, peelZeroR, peelW001, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
                  Nat.pow_zero, Nat.one_mul, Nat.add_zero]
                unfold okEr
                simp only [countO1, Nat.zero_le, decide_true,
                  decide_eq_true (show 7 ≤ 2 * M + 1 + 2 * j + 4 by omega),
                  decide_eq_true (show 1 ≤ 2 ^ (j + 2) * c - 1 - 1 - 1 by omega), Bool.true_and]
                unfold okFr okBase
                simp only [countO1, Nat.zero_le, decide_true,
                  decide_eq_true (show 7 ≤ 2 * M + 1 + 2 * j + 4 by omega),
                  decide_eq_true (show 1 ≤ 2 ^ (j + 2) * c - 1 - 1 - 1 by omega), notHeadO1,
                  Bool.true_and, show (2 : ℕ) % 3 ≠ 0 by decide, ↓reduceIte,
                  show (2 : ℕ) / 3 = 0 by decide, Nat.mul_zero, Nat.zero_add,
                  decide_eq_true (show 5 ≤ 2 * M + 1 + 2 * j + 4 by omega)]
            have hC := all2U_mk_hC hm ha hnz hall
              (by simpa [keU, endsZW] using hA) (by simpa [keU, endsZW] using hB)
            exact ⟨hF, hE2, hEZ, hA, hE1, hB, by simpa [keU, endsZW] using hC⟩
          · -- `sub = (.Z00, 0) :: g :: gs ≠ [(.Z00, 0), (.W01, 0)]`
            cases rest with
            | nil => simp [all2U] at hall
            | cons g gs =>
                have hco_sub : countO1 ((.Z00, 0) :: g :: gs) ≤ 1 := all2U_countO1_le hall
                set ke := keU 0 ((.Z00, 0) :: g :: gs)
                set e := if endsZW ((.Z00, 0) :: g :: gs) then 1 else 0
                set fm := if endsZW ((.Z00, 0) :: g :: gs) then 2 else 1
                have hall_orig : all2U ((.Z00, 0) :: g :: gs) = true := hall
                rw [all2U_z00_cons _ _ hzw] at hall
                have hg : g.1 ≠ .O1 := by
                  intro h; rw [ite_eq_left h] at hall; nomatch hall
                rw [ite_eq_right hg] at hall
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
                rcases hall with ⟨hp0, hall_Rs⟩
                set Rs := (peelZeroR (g :: gs)).2
                have hm_g : MrgR (g :: gs) := mrgR_tail hm
                have ha_g : AncR (g :: gs) := ancR_tail ha
                have hno1_g : notHeadO1 (g :: gs) = true := by
                  rcases g with ⟨tg, _⟩; cases tg with
                    | O1 => exact absurd rfl hg | Z00 | W01 | W001 => rfl
                have hnz_g : noZ00BeforeO1 (g :: gs) = true := noZ00_tail hnz
                rcases peelZeroR_eq_zero_imp hm_g ha_g hno1_g hnz_g (fun h => nomatch h) hp0 with
                  ⟨hRs_ne, hno1_Rs, hg_eq_bump⟩
                change Rs ≠ [] at hRs_ne
                change notHeadO1 Rs = true at hno1_Rs
                have hRs_neo1 : Rs ≠ [(.O1, 0)] := by intro h; rw [h] at hno1_Rs; nomatch hno1_Rs
                have hm_Rs : MrgR Rs := mrgR_peelZeroR hm_g
                have ha_Rs : AncR Rs := ancR_peelZeroR ha_g
                have hnz_Rs : noZ00BeforeO1 Rs = true := noZ00_peelZeroR hno1_g hnz_g
                have hlt_Rs := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
                have hr_Rs : rMeasure Rs ≤ n := by
                  dsimp [Rs]
                  have : rMeasure ((.Z00, 0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl; omega
                rcases ih Rs hr_Rs hm_Rs ha_Rs hnz_Rs hall_Rs with
                  ⟨hF_Rs, hE2_Rs, hEZ_Rs, hA_Rs, hE1_Rs, hB_Rs, hC_Rs⟩
                have hke_Rs_pos : 1 ≤ keU 0 Rs := all2U_keU_pos hall_Rs hRs_ne hRs_neo1
                have hke_eq : ke = 1 + keU 0 Rs := by
                  dsimp [ke]; rw [keU_z00_cons _ _ _ hzw, keU_shift hall_Rs 1]
                have hezw_eq : endsZW ((.Z00, 0) :: g :: gs) = endsZW Rs := by
                  rw [endsZW_z00_cons _ _ hzw]
                have he_eq : e = if endsZW Rs then 1 else 0 := by dsimp [e]; rw [hezw_eq]
                have hfm_eq : fm = if endsZW Rs then 2 else 1 := by dsimp [fm]; rw [hezw_eq]
                have hco_Rs : countO1 Rs ≤ 1 := all2U_countO1_le hall_Rs
                have hbump_g : bumpZeroR (g :: gs) = (.Z00, 0) :: Rs := by
                  rw [hg_eq_bump]
                  exact bumpZeroR_bumpZeroR hm_Rs ha_Rs hno1_Rs hnz_Rs hRs_ne
                have hF : ∀ M m c, 3 ≤ M → ((.Z00, 0) :: g :: gs) ≠ [(.O1, 0)] → m + ke + 2 + e ≤ M
                  →
                    1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 8 * 2 ^ m →
                    okFr (3 * m + 2) c (2 * M + 1) ((.Z00, 0) :: g :: gs) 0 = true := by
                  intro M m c hM _ hmM hc hcodd hcb
                  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
                  have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
                  have h16 : 4 * 2 ^ m ≤ fm * 2 ^ (m + ke) := by
                    have h2 : 4 * 2 ^ m ≤ 2 ^ (m + ke) := by
                      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show m + 2 ≤ m + ke by omega)
                      rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ,
                        Nat.pow_succ] at this; omega
                    calc 4 * 2 ^ m = 1 * (4 * 2 ^ m) := (Nat.one_mul _).symm
                      _ ≤ fm * 2 ^ (m + ke) := Nat.mul_le_mul hfm1 h2
                  have h4fm : 4 * fm * 2 ^ (m + ke) = 4 * (fm * 2 ^ (m + ke)) := by ring
                  have hc_ge : 8 * 2 ^ m + 1 ≤ c := by omega
                  have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not];
                    omega
                  have hpeel_g : peelZeroR (g :: gs) = (0, Rs) := Prod.ext hp0 rfl
                  have hco_cl : countO1 (pushZerosR (3 * m + 2 + 2)
                      (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2)) ≤ 2 := by
                    rw [hpeel_g]; simp [countO1_pushZerosR, pushW01Ones, countO1]; omega
                  unfold okFr
                  rw [decide_eq_true (by omega : countO1 ((.Z00, 0) :: g :: gs) ≤ 2),
                    decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
                  simp only [notHeadO1, Bool.true_and]
                  unfold okBrO1
                  rw [show countO1 (g :: gs) = countO1 ((.Z00, 0) :: g :: gs) from rfl,
                    decide_eq_true (by omega : countO1 ((.Z00, 0) :: g :: gs) ≤ 2),
                    decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc,
                    decide_eq_true (by omega : 2 ≤ 3 * m + 2 + 2), hno1_g]
                  simp only [Bool.true_and, decide_eq_true hco_cl]
                  rw [show (c = 1 || c = 3) = false from hnot13]
                  simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega),
                    dite_eq_left (show 2 ≤ 3 * m + 2 + 2 by omega), hpeel_g, pushW01Ones]
                  rw [show 3 * m + 2 + 2 - 1 = 3 * (m + 1) by omega]
                  rw [okEr_drain_3k (m + 1) (c - 4) (2 * M + 1) 0
                    (mrgR_cons_fixed rfl hm_Rs) (ancR_nz (t := .W01) (by decide) 0 ha_Rs)
                    rfl (by exact hnz_Rs : noZ00BeforeO1 ((.W01, 0) :: Rs) = true)
                    (fun h => nomatch h) (by simp [countO1]; omega) (by omega) (by
                      rw [Nat.pow_succ]; omega)]
                  set c1 := c - 4 - 4 * (2 ^ (m + 1) - 1)
                  have hc1_eq : c1 = c - 8 * 2 ^ m := by dsimp [c1]; rw [Nat.pow_succ]; omega
                  have hstep_w01 : okEr (3 * (m + 1)) c1 (2 * M + 1) ((.W01, 0) :: Rs) 0 =
                      okFr (3 * (m + 1) + 2) c1 (2 * M + 1) Rs 0 := by
                    cases hR : Rs with
                    | nil => exact absurd hR hRs_ne
                    | cons h hs =>
                        rcases h with ⟨th, dh⟩; rw [hR] at hno1_Rs
                        cases th with
                        | O1 => nomatch hno1_Rs
                        | W001 | Z00 | W01 =>
                            unfold okEr
                            rw [show countO1 ((.W01, 0) :: (_, dh) :: hs) = countO1 Rs by
                              rw [← hR]; rfl,
                              decide_eq_true (by omega : countO1 Rs ≤ 2),
                              decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                              decide_eq_true (by omega : 1 ≤ c1)]
                            simp only [Bool.true_and]
                  rw [hstep_w01]
                  have hexp : m + 1 + keU 0 Rs = m + ke := by omega
                  exact hF_Rs M (m + 1) c1 hM hRs_neo1 (by omega) (by omega)
                    (by rw [hc1_eq]; omega)
                    (by rw [← hfm_eq, hexp, Nat.pow_succ]; omega)
                have hE2 : ∀ M m c, 3 ≤ M → m + ke + 2 + e ≤ M →
                    1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 8 * 2 ^ m →
                    okEr (3 * m + 2) c (2 * M + 1) ((.Z00, 0) :: g :: gs) 0 = true := by
                  intro M m c hM hmM hc hcodd hcb
                  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
                  have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
                  have h16 : 4 * 2 ^ m ≤ fm * 2 ^ (m + ke) := by
                    have h2 : 4 * 2 ^ m ≤ 2 ^ (m + ke) := by
                      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show m + 2 ≤ m + ke by omega)
                      rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ,
                        Nat.pow_succ] at this; omega
                    calc 4 * 2 ^ m = 1 * (4 * 2 ^ m) := (Nat.one_mul _).symm
                      _ ≤ fm * 2 ^ (m + ke) := Nat.mul_le_mul hfm1 h2
                  have h4fm : 4 * fm * 2 ^ (m + ke) = 4 * (fm * 2 ^ (m + ke)) := by ring
                  have hc_ge : 8 * 2 ^ m + 1 ≤ c := by omega
                  have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not];
                    omega
                  have hpeel_g : peelZeroR (g :: gs) = (0, Rs) := Prod.ext hp0 rfl
                  have hco_cl : countO1 (pushZerosR (3 * m + 2 + 2)
                      (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2)) ≤ 2 := by
                    rw [hpeel_g]; simp [countO1_pushZerosR, pushW01Ones, countO1]; omega
                  unfold okEr
                  rw [decide_eq_true (by omega : countO1 ((.Z00, 0) :: g :: gs) ≤ 2),
                    decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
                  simp only [Bool.true_and, ite_eq_right hg, decide_eq_true hco_cl]
                  rw [show (c = 1 || c = 3) = false from hnot13]
                  simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega),
                    hpeel_g, pushW01Ones]
                  rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega]
                  rw [okEr_drain_3k (m + 1) (c - 4) (2 * M + 1) 0
                    (mrgR_cons_fixed rfl hm_Rs) (ancR_nz (t := .W01) (by decide) 0 ha_Rs)
                    rfl (by exact hnz_Rs : noZ00BeforeO1 ((.W01, 0) :: Rs) = true)
                    (fun h => nomatch h) (by simp [countO1]; omega) (by omega) (by
                      rw [Nat.pow_succ]; omega)]
                  set c1 := c - 4 - 4 * (2 ^ (m + 1) - 1)
                  have hc1_eq : c1 = c - 8 * 2 ^ m := by dsimp [c1]; rw [Nat.pow_succ]; omega
                  have hstep_w01 : okEr (3 * (m + 1)) c1 (2 * M + 1) ((.W01, 0) :: Rs) 0 =
                      okFr (3 * (m + 1) + 2) c1 (2 * M + 1) Rs 0 := by
                    cases hR : Rs with
                    | nil => exact absurd hR hRs_ne
                    | cons h hs =>
                        rcases h with ⟨th, dh⟩; rw [hR] at hno1_Rs
                        cases th with
                        | O1 => nomatch hno1_Rs
                        | W001 | Z00 | W01 =>
                            unfold okEr
                            rw [show countO1 ((.W01, 0) :: (_, dh) :: hs) = countO1 Rs by
                              rw [← hR]; rfl,
                              decide_eq_true (by omega : countO1 Rs ≤ 2),
                              decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                              decide_eq_true (by omega : 1 ≤ c1)]
                            simp only [Bool.true_and]
                  rw [hstep_w01]
                  have hexp : m + 1 + keU 0 Rs = m + ke := by omega
                  exact hF_Rs M (m + 1) c1 hM hRs_neo1 (by omega) (by omega)
                    (by rw [hc1_eq]; omega)
                    (by rw [← hfm_eq, hexp, Nat.pow_succ]; omega)
                have hEZ : ∀ M m c, 3 ≤ M → ((.Z00, 0) :: g :: gs) ≠ [] →
                    ((.Z00, 0) :: g :: gs) ≠ [(.O1, 0)] → m + ke + 2 + e ≤ M →
                    1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 1 ≤ c + 4 * 2 ^ m →
                    okEr (3 * m) c (2 * M + 1) ((.Z00, 0) :: (.Z00, 0) :: g :: gs) 0 = true := by
                  intro M m c hM _ _ hmM hc hcodd hcb
                  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
                  have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
                  have h16 : 4 * 2 ^ m ≤ fm * 2 ^ (m + ke) := by
                    have h2 : 4 * 2 ^ m ≤ 2 ^ (m + ke) := by
                      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show m + 2 ≤ m + ke by omega)
                      rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ,
                        Nat.pow_succ] at this; omega
                    calc 4 * 2 ^ m = 1 * (4 * 2 ^ m) := (Nat.one_mul _).symm
                      _ ≤ fm * 2 ^ (m + ke) := Nat.mul_le_mul hfm1 h2
                  have h4fm : 4 * fm * 2 ^ (m + ke) = 4 * (fm * 2 ^ (m + ke)) := by ring
                  have hc_ge : 12 * 2 ^ m + 1 ≤ c := by omega
                  have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not];
                    omega
                  have hpeel_sub : peelZeroR ((.Z00, 0) :: g :: gs) = (0, (.Z00, 0) :: Rs) := by
                    change (0, bumpZeroR (g :: gs)) = (0, (.Z00, 0) :: Rs); rw [hbump_g]
                  have hco_cl : countO1 (pushZerosR (3 * m + 2)
                      (pushW01Ones (peelZeroR ((.Z00, 0) :: g :: gs)).1
                        (peelZeroR ((.Z00, 0) :: g :: gs)).2)) ≤ 2 := by
                    rw [hpeel_sub]; simp [countO1_pushZerosR, pushW01Ones, countO1]; omega
                  unfold okEr
                  rw [show countO1 ((.Z00, 0) :: (.Z00, 0) :: g :: gs)
                    = countO1 ((.Z00, 0) :: g :: gs) from rfl,
                    decide_eq_true (by omega : countO1 ((.Z00, 0) :: g :: gs) ≤ 2),
                    decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
                  simp only [Bool.true_and, reduceCtorEq, ↓reduceIte, decide_eq_true hco_cl]
                  rw [show (c = 1 || c = 3) = false from hnot13]
                  simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega),
                    hpeel_sub, pushW01Ones]
                  have hmWZ : MrgR ((.W01, 0) :: (.Z00, 0) :: Rs) :=
                    mrgR_cons_fixed rfl (mrgR_cons_fixed rfl hm_Rs)
                  have haWZ : AncR ((.W01, 0) :: (.Z00, 0) :: Rs) :=
                    ancR_nz (by decide) 0 (ancR_cons_of_ne_nil (OldTokR.Z00, 0) hRs_ne ha_Rs)
                  have hnzZ : noZ00BeforeO1 ((.Z00, 0) :: Rs) = true := by
                    cases hR : Rs with
                    | nil => exact absurd hR hRs_ne
                    | cons h _ =>
                        rcases h with ⟨th, _⟩; rw [hR] at hno1_Rs hnz_Rs
                        cases th with | O1 => nomatch hno1_Rs | Z00 | W01 | W001 => exact hnz_Rs
                  have hsplit : pushZerosR (3 * m + 1) ((.W01, 0) :: (.Z00, 0) :: Rs) =
                      pushZerosR (3 * m) ((.W001, 0) :: (.Z00, 0) :: Rs) := by
                    rw [pushZerosR_add (3 * m) 1 hmWZ haWZ rfl hnzZ (fun h => nomatch h)]; rfl
                  rw [hsplit]
                  have hmW : MrgR ((.W001, 0) :: (.Z00, 0) :: Rs) :=
                    mrgR_pushW001 0 (mrgR_tail hmWZ)
                  have haW : AncR ((.W001, 0) :: (.Z00, 0) :: Rs) :=
                    ancR_pushW001 0 (ancR_tail haWZ)
                  rw [okEr_drain_3k m (c - 4) (2 * M + 1) 0 hmW haW rfl hnzZ (fun h => nomatch h)
                    (by simp [countO1]; omega) (by omega) (by omega)]
                  set c1 := c - 4 - 4 * (2 ^ m - 1)
                  have hc1_eq : c1 = c - 4 * 2 ^ m := by dsimp [c1]; omega
                  unfold okEr
                  rw [show countO1 ((.W001, 0) :: (.Z00, 0) :: Rs) = countO1 Rs from rfl,
                    decide_eq_true (by omega : countO1 Rs ≤ 2),
                    decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                    decide_eq_true (by omega : 1 ≤ c1)]
                  simp only [Bool.true_and, Nat.mul_zero, Nat.add_zero]
                  rw [show 3 * m + 3 = 3 * (m + 1) by omega]
                  have hexp : m + 1 + keU 0 Rs = m + ke := by omega
                  exact hEZ_Rs M (m + 1) c1 hM hRs_ne hRs_neo1 (by omega) (by omega)
                    (by rw [hc1_eq]; omega)
                    (by rw [← hfm_eq, hexp, Nat.pow_succ]; omega)
                have hA : ∀ M c, 3 ≤ M → ((.Z00, 0) :: g :: gs) ≠ [(.O1, 0)] → ke + 1 + e ≤ M →
                    3 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ ke - 1 ≤ c →
                    okBrNormal c (2 * M + 1) ((.Z00, 0) :: g :: gs) 0 = true := by
                  intro M c hM _ hmM hc hcodd hcb
                  have hpeel_sub : peelZeroR ((.Z00, 0) :: g :: gs) = (0, (.Z00, 0) :: Rs) := by
                    change (0, bumpZeroR (g :: gs)) = (0, (.Z00, 0) :: Rs); rw [hbump_g]
                  unfold okBrNormal
                  rw [decide_eq_true (by omega : countO1 ((.Z00, 0) :: g :: gs) ≤ 2),
                    decide_eq_true hc, decide_eq_true (by omega : 7 ≤ 2 * M + 1)]
                  simp only [notHeadO1, Bool.true_and, hpeel_sub, Nat.zero_mod, ↓reduceIte,
                    Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
                  have hpow : 2 ^ ke = 2 * 2 ^ (keU 0 Rs) := by
                    rw [hke_eq, Nat.add_comm, Nat.pow_succ]; ring
                  have h24 : 4 * fm * (2 * 2 ^ (keU 0 Rs)) = 2 * (4 * fm * 2 ^ (keU 0 Rs)) := by
                    ring
                  have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
                  have h2ke : 1 ≤ 2 ^ (keU 0 Rs) := Nat.one_le_pow _ 2 (by omega)
                  have h4ge : 4 ≤ 4 * fm * 2 ^ (keU 0 Rs) := by
                    have := Nat.mul_le_mul hfm1 h2ke; nlinarith
                  exact hEZ_Rs M 0 (c - 1 - 1) hM hRs_ne hRs_neo1 (by omega) (by omega) (by omega)
                    (by
                      rw [← hfm_eq]; simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one];
                      rw [hpow] at hcb; omega)
                have hE1 : ∀ M m c, 3 ≤ M → ((.Z00, 0) :: g :: gs) ≠ [] →
                    ((.Z00, 0) :: g :: gs) ≠ [(.O1, 0)] → m + ke + 1 + e ≤ M →
                    1 ≤ c → c % 2 = 1 → 4 * fm * 2 ^ (m + ke) + 3 ≤ c + 4 * 2 ^ m →
                    okEr (3 * m) c (2 * M + 1) (bumpZeroR ((.Z00, 0) :: g :: gs)) 1 = true := by
                  intro M m c hM _ _ hmM hc hcodd hcb
                  have hbz_eq : bumpZeroR ((.Z00, 0) :: g :: gs) = (.Z00, 0) :: (.Z00, 0)
                    :: Rs := by
                    change (.Z00, 0) :: bumpZeroR (g :: gs) = _; rw [hbump_g]
                  rw [hbz_eq]
                  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
                  have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
                  have h16 : 4 * 2 ^ m ≤ fm * 2 ^ (m + ke) := by
                    have h2 : 4 * 2 ^ m ≤ 2 ^ (m + ke) := by
                      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show m + 2 ≤ m + ke by omega)
                      rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ,
                        Nat.pow_succ] at this; omega
                    calc 4 * 2 ^ m = 1 * (4 * 2 ^ m) := (Nat.one_mul _).symm
                      _ ≤ fm * 2 ^ (m + ke) := Nat.mul_le_mul hfm1 h2
                  have h4fm : 4 * fm * 2 ^ (m + ke) = 4 * (fm * 2 ^ (m + ke)) := by ring
                  have hc_ge : 12 * 2 ^ m + 3 ≤ c := by omega
                  have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not];
                    omega
                  have hco_cl : countO1 (pushZerosR (3 * m + 2)
                      (pushW01Ones (peelZeroR ((.Z00, 0) :: Rs)).1 (peelZeroR ((.Z00, 0) :: Rs)).2))
                        ≤ 2 := by
                    simp [peelZeroR, pushW01Ones, countO1_pushZerosR, countO1, countO1_bumpZeroR];
                    omega
                  unfold okEr
                  rw [show countO1 ((.Z00, 0) :: (.Z00, 0) :: Rs) = countO1 Rs from rfl,
                    decide_eq_true (by omega : countO1 Rs ≤ 2),
                    decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
                  simp only [Bool.true_and, reduceCtorEq, ↓reduceIte, decide_eq_true hco_cl]
                  rw [show (c = 1 || c = 3) = false from hnot13]
                  simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ c by omega),
                    peelZeroR, okPeelEr, pushW01Ones]
                  have hmWB : MrgR ((.W01, 0) :: bumpZeroR Rs) :=
                    mrgR_cons_fixed rfl (mrgR_bumpZeroR hm_Rs)
                  have haWB : AncR ((.W01, 0) :: bumpZeroR Rs) :=
                    ancR_nz (by decide) 0 (ancR_bumpZeroR ha_Rs)
                  have hnzB : noZ00BeforeO1 (bumpZeroR Rs) = true := noZ00_bumpZeroR hno1_Rs hnz_Rs
                  have hsplit : pushZerosR (3 * m + 1) ((.W01, 0) :: bumpZeroR Rs) =
                      pushZerosR (3 * m) (pushW001 0 (bumpZeroR Rs)) := by
                    rw [pushZerosR_add (3 * m) 1 hmWB haWB rfl hnzB (fun h => nomatch h)]; rfl
                  rw [hsplit]
                  have hmW : MrgR (pushW001 0 (bumpZeroR Rs)) :=
                    mrgR_pushW001 0 (mrgR_bumpZeroR hm_Rs)
                  have haW : AncR (pushW001 0 (bumpZeroR Rs)) :=
                    ancR_pushW001 0 (ancR_bumpZeroR ha_Rs)
                  have hno1W : notHeadO1 (pushW001 0 (bumpZeroR Rs)) = true := by
                    cases bumpZeroR Rs with
                      | nil => rfl | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> rfl
                  rw [okEr_drain_3k m (c - 4) (2 * M + 1) 1 hmW haW hno1W (noZ00_pushW001 0 hnzB)
                    (pushRun_ne_nil OldTokR.W001 0 _) (by
                      rw [countO1_pushW001, countO1_bumpZeroR]; omega)
                    (by omega) (by omega)]
                  rw [okEr_pushW001_zero]
                  set c1 := c - 4 - 4 * (2 ^ m - 1)
                  have hc1_eq : c1 = c - 4 * 2 ^ m := by dsimp [c1]; omega
                  rw [show 3 * m + 3 = 3 * (m + 1) by omega]
                  have hexp : m + 1 + keU 0 Rs = m + ke := by omega
                  exact hE1_Rs M (m + 1) c1 hM hRs_ne hRs_neo1 (by omega) (by omega)
                    (by rw [hc1_eq]; omega)
                    (by rw [← hfm_eq, hexp, Nat.pow_succ]; omega)
                have hB : ∀ M k c, 3 ≤ M → ((.Z00, 0) :: g :: gs) ≠ [(.O1, 0)] → 1 ≤ k →
                    k + ke + e ≤ M → 1 ≤ c → c % 2 = 1 → fm * 2 ^ ke ≤ 2 * c →
                    okErO1 (3 * k) 0 c (2 * M + 1) ((.Z00, 0) :: g :: gs) 1 = true := by
                  intro M k c hM _ hk hkM hc hcodd hfm_c
                  unfold okErO1
                  rw [decide_eq_true hco_sub, decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                    decide_eq_true hc]
                  simp only [notHeadO1, Bool.true_and, ite_eq_right (show 3 * k ≠ 0 by omega)]
                  by_cases hev : (3 * k) % 2 = 0
                  · rw [ite_eq_left hev]
                    simp only [Nat.zero_div, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
                    have hk2 : 2 ≤ k := by omega
                    have h16 : 16 ≤ 2 ^ (3 * k / 2 + 1) := by
                      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ 3 * k / 2 + 1 by
                        omega)
                      simpa using this
                    have hmul : 16 * c ≤ 2 ^ (3 * k / 2 + 1) * c := Nat.mul_le_mul_right c h16
                    have hev2 : 2 ^ (3 * k / 2 + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
                    have hmul_ev : (2 ^ (3 * k / 2 + 1) * c) % 2 = 0 := by
                      rw [Nat.mul_mod, hev2]; simp
                    have h4fm : 4 * fm * 2 ^ ke = 4 * (fm * 2 ^ ke) := by ring
                    have hnb : 2 * M + 1 + 3 * k + 2 = 2 * (M + 3 * k / 2 + 1) + 1 := by omega
                    rw [hnb]
                    exact okBrNormal_mono _ _ _ 0 1 (by decide)
                      (hA (M + 3 * k / 2 + 1) _ (by omega) (fun h => nomatch h) (by omega)
                        (by omega) (by omega) (by omega))
                  · rw [ite_eq_right hev]; simp only [↓reduceIte]
                    set j := (3 * k - 1) / 2
                    have hj1 : 1 ≤ j := by omega
                    have h8 : 8 ≤ 2 ^ (j + 2) := by
                      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 3 ≤ j + 2 by omega)
                      simpa using this
                    have hmul : 8 * c ≤ 2 ^ (j + 2) * c := Nat.mul_le_mul_right c h8
                    have hev2 : 2 ^ (j + 2) % 2 = 0 := by rw [Nat.pow_succ]; omega
                    have hmul_ev : (2 ^ (j + 2) * c) % 2 = 0 := by rw [Nat.mul_mod, hev2]; simp
                    have hpeel_sub : peelZeroR ((.Z00, 0) :: g :: gs) = (0, (.Z00, 0) :: Rs) := by
                      change (0, bumpZeroR (g :: gs)) = (0, (.Z00, 0) :: Rs); rw [hbump_g]
                    unfold okBrEp
                    rw [decide_eq_true (by omega : countO1 ((.Z00, 0) :: g :: gs) ≤ 2),
                      decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc]
                    simp only [notHeadO1, Bool.true_and, hpeel_sub, Nat.zero_mod, ↓reduceIte,
                      Nat.zero_div, Nat.add_zero, Nat.mul_zero]
                    unfold okBrNormal
                    rw [show countO1 ((.Z00, 0) :: Rs) = countO1 Rs from rfl,
                      decide_eq_true (by omega : countO1 Rs ≤ 2),
                      decide_eq_true (by omega : 3 ≤ 2 ^ (j + 2) * c - 1),
                      decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2 * j + 4)]
                    simp only [notHeadO1, Bool.true_and, peelZeroR, Nat.zero_mod, ↓reduceIte,
                      Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
                    have hnb : 2 * M + 1 + 2 * j + 4 = 2 * (M + j + 2) + 1 := by omega
                    rw [hnb]
                    have hpow : 2 ^ ke = 2 * 2 ^ (keU 0 Rs) := by
                      rw [hke_eq, Nat.add_comm, Nat.pow_succ]; ring
                    have hfm1 : 1 ≤ fm := by dsimp [fm]; split_ifs <;> omega
                    have h2ke_Rs : 2 ≤ 2 ^ (keU 0 Rs) := by
                      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hke_Rs_pos
                      simpa using this
                    have hfm_ge2 : 2 ≤ fm * 2 ^ (keU 0 Rs) :=
                      Nat.le_trans h2ke_Rs (Nat.le_mul_of_pos_left _ hfm1)
                    have h4fm_Rs : 4 * fm * 2 ^ (keU 0 Rs) = 2 * (fm * (2 * 2 ^ (keU 0 Rs))) := by
                      ring
                    exact hE1_Rs (M + j + 2) 0 (2 ^ (j + 2) * c - 1 - 1 - 1) (by omega)
                      hRs_ne hRs_neo1 (by omega) (by omega) (by omega)
                      (by
                        rw [← hfm_eq]; simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one];
                        rw [hpow] at hfm_c; omega)
                exact ⟨hF, hE2, hEZ, hA, hE1, hB, all2U_mk_hC hm ha hnz hall_orig hA hB⟩
      | (.O1, 0) :: _ :: _ => simp [all2U] at hall
      | (.O1, _ + 1) :: _ => simp [all2U] at hall
      | (.W01, 0) :: _ :: _ => simp [all2U] at hall
      | (.W01, _ + 1) :: _ => simp [all2U] at hall
      | (.Z00, _ + 1) :: _ => simp [all2U] at hall


theorem all2U_hit_ok {M k c : ℕ} {sub : List (OldTokR × ℕ)}
    (hM : 3 ≤ M) (hne : sub ≠ []) (hneo1 : sub ≠ [(.O1, 0)])
    (hm : MrgR sub) (ha : AncR sub)
    (hnz : noZ00BeforeO1 sub = true) (hall : all2U sub = true)
    (hkM : k + 1 + keU 0 sub + (if endsZW sub then 1 else 0) ≤ M)
    (hc : c = 1 ∨ c = 3) :
    okClXs c (2 * M + 1) (pushZerosR (3 * k + 2) ((.W01, 0) :: sub)) 1 = true := by
  have hco_sub : countO1 sub ≤ 1 := all2U_countO1_le hall
  have hno1_sub : notHeadO1 sub = true := all2U_notHeadO1 hall hneo1
  have hke_pos : 1 ≤ keU 0 sub := all2U_keU_pos hall hne hneo1
  set ke := keU 0 sub
  set e := if endsZW sub then 1 else 0
  set fm := if endsZW sub then 2 else 1
  have hfm_pow : fm * 2 ^ ke = 2 ^ (ke + e) := by
    dsimp [fm, e]
    split_ifs <;> simp [Nat.pow_succ, Nat.mul_comm]
  have hmW1 : MrgR ((.W01, 0) :: sub) := mrgR_cons_fixed rfl hm
  have haW1 : AncR ((.W01, 0) :: sub) := ancR_nz (by decide) 0 ha
  have hneW1 : ((.W01, 0) :: sub : List (OldTokR × ℕ)) ≠ [] := fun h => nomatch h
  have hp1 := peelZeroR_pushZerosR_succ (3 * k + 1) hmW1 haW1 rfl hnz hneW1
  have hne_p2 : pushZerosR (3 * k + 2) ((.W01, 0) :: sub) ≠ [] := pushZerosR_ne_nil _ hneW1
  rcases List.exists_cons_of_ne_nil hne_p2 with ⟨f2, rs2, hfrs2⟩
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h4k_le : 4 * 2 ^ k ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show k + 2 ≤ M by omega)
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ] at this; omega
  have h8k_le : 8 * 2 ^ k ≤ 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
  rcases all2U_grow_ok (rMeasure sub) sub (Nat.le_refl _) hm ha hnz hall with
    ⟨hF, _, _, _, _, hB, _⟩
  unfold okClXs
  rw [countO1_pushZerosR, show countO1 ((.W01, 0) :: sub) = countO1 sub from rfl,
    decide_eq_true (by omega : countO1 sub ≤ 2),
    decide_eq_true (by omega : 7 ≤ 2 * M + 1),
    notHeadO1_pushZerosR _ rfl, hfrs2]
  simp only [Bool.true_and]
  rw [← hfrs2, hp1]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rcases hc with rfl | rfl
  · -- `c = 1`
    simp only [↓reduceIte, show (2 * M + 1 - 3) / 2 + 1 = M by omega]
    have hsplit1 : pushZerosR (3 * k + 2) ((.W01, 0) :: sub) =
        pushZerosR (3 * k) ((.Z00, 0) :: (.W01, 0) :: sub) := by
      rw [pushZerosR_add (3 * k) 2 hmW1 haW1 rfl hnz hneW1]; rfl
    rw [hsplit1]
    have hmZ : MrgR ((.Z00, 0) :: (.W01, 0) :: sub) :=
      mrgR_cons_fixed rfl hmW1
    have haZ : AncR ((.Z00, 0) :: (.W01, 0) :: sub) :=
      ancR_cons_of_ne_nil (OldTokR.Z00, 0) hneW1 haW1
    rw [okEr_drain_3k k (2 ^ M - 1) (2 * M + 1) 1 hmZ haZ rfl hnz (fun h => nomatch h)
      (by simp [countO1]; omega) (by omega) (by omega)]
    set c1 := 2 ^ M - 1 - 4 * (2 ^ k - 1)
    have hc1_eq : c1 = 2 ^ M + 3 - 4 * 2 ^ k := by dsimp [c1]; omega
    have hpeel_w1 : peelZeroR ((.W01, 0) :: sub) = (1, sub) := by
      cases sub with
      | nil => exact absurd rfl hne
      | cons g _ =>
          rcases g with ⟨tg, _⟩
          cases tg with | O1 => nomatch hno1_sub | W001 | Z00 | W01 => rfl
    have hco_cl : countO1 (pushZerosR (3 * k + 2)
        (pushW01Ones (peelZeroR ((.W01, 0) :: sub)).1 (peelZeroR ((.W01, 0) :: sub)).2)) ≤ 2 := by
      rw [hpeel_w1]; simp [countO1_pushZerosR, pushW01Ones, countO1]; omega
    unfold okEr
    rw [show countO1 ((.Z00, 0) :: (.W01, 0) :: sub) = countO1 sub from rfl,
      decide_eq_true (by omega : countO1 sub ≤ 2),
      decide_eq_true (by omega : 7 ≤ 2 * M + 1),
      decide_eq_true (by omega : 1 ≤ c1)]
    simp only [Bool.true_and, reduceCtorEq, ↓reduceIte, decide_eq_true hco_cl]
    have hmWO : MrgR ((.W01, 0) :: (.O1, 0) :: sub) :=
      mrgR_pushW01Ones 1 hm hno1_sub
    have haWO : AncR ((.W01, 0) :: (.O1, 0) :: sub) :=
      ancR_pushW01Ones 1 ha
    have hnzWO : noZ00BeforeO1 ((.W01, 0) :: (.O1, 0) :: sub) = true := noZ00_pushW01Ones 1 hnz
    have hneWO : ((.W01, 0) :: (.O1, 0) :: sub : List (OldTokR × ℕ)) ≠ [] := fun h => nomatch h
    by_cases hkM2 : k + 2 = M
    · have hc1_3 : c1 = 3 := by
        have h2eq : 2 ^ M = 4 * 2 ^ k := by
          rw [← hkM2, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
        omega
      rw [hc1_3]
      simp only [reduceCtorEq, ↓reduceIte, hpeel_w1, pushW01Ones]
      change okClXs 3 (2 * M + 1) (pushZerosR (3 * k + 2) ((.W01, 0) :: (.O1, 0) :: sub)) 0 = true
      have hne_wo2 : pushZerosR (3 * k + 2) ((.W01, 0) :: (.O1, 0) :: sub) ≠ [] :=
        pushZerosR_ne_nil _ hneWO
      rcases List.exists_cons_of_ne_nil hne_wo2 with ⟨g2, gs2, hgs2⟩
      have hp_wo2 := peelZeroR_pushZerosR_succ (3 * k + 1) hmWO haWO rfl hnzWO hneWO
      unfold okClXs
      rw [countO1_pushZerosR, show countO1 ((.W01, 0) :: (.O1, 0) :: sub) = countO1 sub + 1 by
        simp [countO1]; omega,
        decide_eq_true (by omega : countO1 sub + 1 ≤ 2),
        decide_eq_true (by omega : 7 ≤ 2 * M + 1),
        notHeadO1_pushZerosR _ rfl, hgs2]
      simp only [Bool.true_and]
      rw [← hgs2, hp_wo2]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide,
        show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
      have hne_wo1 : pushZerosR (3 * k + 1) ((.W01, 0) :: (.O1, 0) :: sub) ≠ [] :=
        pushZerosR_ne_nil _ hneWO
      rcases List.exists_cons_of_ne_nil hne_wo1 with ⟨g1, gs1, hgs1⟩
      have hp_wo1 := peelZeroR_pushZerosR_succ (3 * k) hmWO haWO rfl hnzWO hneWO
      unfold okBrNormal
      rw [countO1_pushZerosR, show countO1 ((.W01, 0) :: (.O1, 0) :: sub) = countO1 sub + 1 by
        simp [countO1]; omega,
        decide_eq_true (by omega : countO1 sub + 1 ≤ 2),
        decide_eq_true (by omega : 3 ≤ 2 ^ (M + 1) - 1),
        decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
        notHeadO1_pushZerosR _ rfl, hgs1]
      simp only [Bool.true_and]
      rw [← hgs1, hp_wo1]
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
      rw [okEr_drain_3k k (2 ^ (M + 1) - 1 - 1 - 1) (2 * M + 1 + 2) 0 hmWO haWO rfl hnzWO hneWO
        (by simp [countO1]; omega) (by omega) (by omega)]
      unfold okEr
      rw [show countO1 ((.W01, 0) :: (.O1, 0) :: sub) = countO1 sub + 1 by simp [countO1]; omega,
        decide_eq_true (by omega : countO1 sub + 1 ≤ 2),
        decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
        decide_eq_true (by omega : 1 ≤ 2 ^ (M + 1) - 1 - 1 - 1 - 4 * (2 ^ k - 1))]
      simp only [Bool.true_and]
    · have hkM3 : k + 3 ≤ M := by omega
      have h8k_M : 8 * 2 ^ k ≤ 2 ^ M := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hkM3
        rw [show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ,
          show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ] at this; omega
      have hc1_5 : 5 ≤ c1 := by omega
      have hnot13 : (decide (c1 = 1) || decide (c1 = 3)) = false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
      rw [show (c1 = 1 || c1 = 3) = false from hnot13]
      simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc1_5, hpeel_w1]
      change okEr 0 (c1 - 4) (2 * M + 1)
        (pushZerosR (3 * k + 1) ((.W01, 0) :: (.O1, 0) :: sub)) 1 = true
      have hsplit2 : pushZerosR (3 * k + 1) ((.W01, 0) :: (.O1, 0) :: sub) =
          pushZerosR (3 * k) ((.W001, 0) :: (.O1, 0) :: sub) := by
        rw [pushZerosR_add (3 * k) 1 hmWO haWO rfl hnzWO hneWO]; rfl
      rw [hsplit2]
      have hmW : MrgR ((.W001, 0) :: (.O1, 0) :: sub) :=
        mrgR_pushW001 0 (mrgR_tail hmWO)
      have haW : AncR ((.W001, 0) :: (.O1, 0) :: sub) :=
        ancR_pushW001 0 (ancR_tail haWO)
      rw [okEr_drain_3k k (c1 - 4) (2 * M + 1) 1 hmW haW rfl hnz (fun h => nomatch h)
        (by simp [countO1]; omega) (by omega) (by omega)]
      set c2 := c1 - 4 - 4 * (2 ^ k - 1)
      have hc2_eq : c2 = 2 ^ M + 3 - 8 * 2 ^ k := by dsimp [c2]; omega
      have h2M_ev : 2 ^ M % 2 = 0 := by
        rw [show M = (M - 1) + 1 by omega, Nat.pow_succ]; omega
      have hc2_odd : c2 % 2 = 1 := by omega
      have hfm_le : fm * 2 ^ ke ≤ 2 * c2 := by
        rw [hfm_pow]
        by_cases hk3 : k + 3 = M
        · have hke_e : ke + e ≤ 2 := by omega
          have h4 : 2 ^ (ke + e) ≤ 4 := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hke_e; simpa using this
          omega
        · have h16 : 16 * 2 ^ k ≤ 2 ^ M := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show k + 4 ≤ M by omega)
            rw [show k + 4 = (k + 3) + 1 by omega, Nat.pow_succ,
              show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ,
              show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ] at this; omega
          have hleM : 2 ^ (ke + e) ≤ 2 ^ M :=
            Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
          omega
      unfold okEr
      rw [show countO1 ((.W001, 0) :: (.O1, 0) :: sub) = countO1 sub + 1 by simp [countO1]; omega,
        decide_eq_true (by omega : countO1 sub + 1 ≤ 2),
        decide_eq_true (by omega : 7 ≤ 2 * M + 1),
        decide_eq_true (by omega : 1 ≤ c2)]
      simp only [Bool.true_and, Nat.mul_zero, Nat.add_zero]
      unfold okEr
      rw [show countO1 ((.O1, 0) :: sub) = countO1 sub + 1 by simp [countO1]; omega,
        decide_eq_true (by omega : countO1 sub + 1 ≤ 2),
        decide_eq_true (by omega : 7 ≤ 2 * M + 1),
        decide_eq_true (by omega : 1 ≤ c2)]
      simp only [Bool.true_and]
      rw [show 3 * k + 3 = 3 * (k + 1) by omega]
      exact hB M (k + 1) c2 hM hneo1 (by omega) (by omega) (by omega) hc2_odd hfm_le
  · -- `c = 3`
    simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
      show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
    have hne_p1 : pushZerosR (3 * k + 1) ((.W01, 0) :: sub) ≠ [] := pushZerosR_ne_nil _ hneW1
    rcases List.exists_cons_of_ne_nil hne_p1 with ⟨f1, rs1, hfrs1⟩
    have hp0 := peelZeroR_pushZerosR_succ (3 * k) hmW1 haW1 rfl hnz hneW1
    unfold okBrNormal
    rw [countO1_pushZerosR, show countO1 ((.W01, 0) :: sub) = countO1 sub from rfl,
      decide_eq_true (by omega : countO1 sub ≤ 2),
      decide_eq_true (by omega : 3 ≤ 2 ^ (M + 1) - 1),
      decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
      notHeadO1_pushZerosR _ rfl, hfrs1]
    simp only [Bool.true_and]
    rw [← hfrs1, hp0]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    rw [okEr_drain_3k k (2 ^ (M + 1) - 1 - 1 - 1) (2 * M + 1 + 2) 1 hmW1 haW1 rfl hnz hneW1
      (by simp [countO1]; omega) (by omega) (by omega)]
    set c1 := 2 ^ (M + 1) - 1 - 1 - 1 - 4 * (2 ^ k - 1)
    have hc1_eq : c1 = 2 ^ (M + 1) + 1 - 4 * 2 ^ k := by dsimp [c1]; omega
    have hstep_w01 : okEr (3 * k) c1 (2 * M + 1 + 2) ((.W01, 0) :: sub) 1 =
        okFr (3 * k + 2) c1 (2 * (M + 1) + 1) sub 1 := by
      cases hsub : sub with
      | nil => exact absurd hsub hne
      | cons g gs =>
          rcases g with ⟨tg, dg⟩; rw [hsub] at hno1_sub
          cases tg with
          | O1 => nomatch hno1_sub
          | W001 | Z00 | W01 =>
              unfold okEr
              rw [show countO1 ((.W01, 0) :: (_, dg) :: gs) = countO1 sub by rw [← hsub]; rfl,
                decide_eq_true (by omega : countO1 sub ≤ 2),
                decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
                decide_eq_true (by omega : 1 ≤ c1)]
              simp only [Bool.true_and, show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]
    rw [hstep_w01]
    have h2M1_ev : 2 ^ (M + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have h4fm : 4 * fm * 2 ^ (k + ke) ≤ 2 ^ (M + 1) := by
      have h1 : 4 * fm * 2 ^ (k + ke) = 2 ^ (k + ke + e + 2) := by
        rw [Nat.pow_add, show k + ke + e + 2 = (k + 2) + (ke + e) by omega, Nat.pow_add, ← hfm_pow,
          show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; ring
      rw [h1]
      exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
    dsimp [fm, ke, e] at h4fm
    exact okFr_mono _ _ _ _ 0 1 (by decide)
      (hF (M + 1) k c1 (by omega) hneo1 (by omega) (by omega) (by omega) (by omega))

theorem all2U_descent_ok :
    ∀ nC c, c ≤ nC →
      ∀ nR (R : List (OldTokR × ℕ)), rMeasure R ≤ nR →
        ∀ M k, 3 ≤ M → 1 ≤ c → c % 2 = 1 →
          MrgR R → AncR R →
          noZ00BeforeO1 R = true → all2U R = true →
          (k + keU 0 R + 1 + (if endsZW R then 1 else 0) ≤ M ∨
            (k + keU 0 R + (if endsZW R then 1 else 0) = M ∧ c ≤ dropU k R)) →
          okEr (3 * k) c (2 * M + 1) R 2 = true := by
  intro nC
  induction nC with
  | zero => intro c hc _ _ _ _ _ _ hc1; omega
  | succ nC ihC =>
      intro c hc nR
      induction nR with
      | zero =>
          intro R hr M k hM hc1 _ _ _ _ _ hbd
          cases R with
          | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> (simp [rMeasure] at hr)
          | nil =>
              simp only [keU, endsZW, dropU, Bool.false_eq_true, ↓reduceIte] at hbd
              have hkM : k + 1 ≤ M := by rcases hbd with h | ⟨_, h⟩ <;> omega
              unfold okEr okBase
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc1,
                Bool.true_and, show (3 * k) % 3 = 0 by omega, ↓reduceIte,
                show (3 * k) / 3 = k by omega,
                decide_eq_true (show 2 * k + 3 ≤ 2 * M + 1 by omega)]
      | succ nR ihR =>
          intro R hr M k hM hc1 hcodd hm ha hnz hall hbd
          match R with
          | [] =>
              exact ihR [] (by simp [rMeasure]) M k hM hc1 hcodd hm ha hnz hall hbd
          | [(.O1, 0)] =>
              unfold okEr
              simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc1, Bool.true_and]
              exact okErO1_mono _ 0 c (2 * M + 1) [] 0 2 (by decide) (okErO1_nil hc1 (by omega))
          | [(.W01, 0)] =>
              simp only [keU, endsZW, dropU, Bool.false_eq_true, ↓reduceIte] at hbd
              have hkM : k + 2 ≤ M := by rcases hbd with h | ⟨_, h⟩ <;> omega
              unfold okEr
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc1, Bool.true_and]
              unfold okFr okBase
              simp only [countO1, Nat.zero_le, decide_true,
                decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc1, notHeadO1,
                Bool.true_and, show (3 * k + 2) % 3 ≠ 0 by omega, ↓reduceIte,
                show (3 * k + 2) / 3 = k by omega,
                decide_eq_true (show 2 * k + 5 ≤ 2 * M + 1 by omega)]
          | (.W001, d) :: rest =>
              simp only [all2U] at hall
              have hco := all2U_countO1_le hall
              have hr' : rMeasure rest ≤ nR := by simp [rMeasure] at hr; omega
              have hke_eq : keU 0 ((.W001, d) :: rest) = d + 1 + keU 0 rest := by
                simp only [keU]; rw [keU_shift hall (0 + d + 1)]; omega
              have hezw_eq : endsZW ((.W001, d) :: rest) = endsZW rest := by simp [endsZW]
              have hdrop_eq : dropU k ((.W001, d) :: rest) = dropU (k + d + 1) rest := by
                simp [dropU]
              rw [hke_eq, hezw_eq, hdrop_eq] at hbd
              unfold okEr
              rw [show countO1 ((.W001, d) :: rest) = countO1 rest from rfl,
                decide_eq_true (by omega : countO1 rest ≤ 2),
                decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc1]
              simp only [Bool.true_and]
              rw [show 3 * k + 3 * d + 3 = 3 * (k + d + 1) by omega]
              exact ihR rest hr' M (k + d + 1) hM hc1 hcodd (mrgR_tail hm)
                (ancR_tail ha) (noZ00_tail hnz) hall
                (by
                  rcases hbd with h | ⟨h1, h2⟩
                  · exact Or.inl (by omega)
                  · exact Or.inr ⟨by omega, h2⟩)
          | (.Z00, 0) :: rest =>
              by_cases hzw : rest = [(.W01, 0)]
              · subst hzw
                simp only [keU, endsZW, dropU, ↓reduceIte] at hbd
                have hkM : k + 3 ≤ M := by rcases hbd with h | ⟨_, h⟩ <;> omega
                have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
                have h8k_M : 8 * 2 ^ k ≤ 2 ^ M := by
                  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hkM
                  rw [show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ,
                    show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ] at this; omega
                have hmWO : MrgR [(.W01, 0), (.O1, 0)] :=
                  mrgR_pushW01Ones 1 trivial rfl
                have haWO : AncR [(.W01, 0), (.O1, 0)] :=
                  ancR_pushW01Ones 1 trivial
                unfold okEr
                simp only [countO1, show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide,
                  decide_true, decide_eq_true (show 7 ≤ 2 * M + 1 by omega), decide_eq_true hc1,
                  Bool.true_and, reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, pushW01Ones,
                  countO1_pushZerosR]
                by_cases hc1eq : c = 1
                · subst hc1eq
                  simp only
                  have hne_wo2 : pushZerosR (3 * k + 2) [(.W01, 0), (.O1, 0)] ≠ [] :=
                    pushZerosR_ne_nil _ (fun h => nomatch h)
                  rcases List.exists_cons_of_ne_nil hne_wo2 with ⟨g2, gs2, hgs2⟩
                  have hp_wo2 := peelZeroR_pushZerosR_succ (3 * k + 1) hmWO haWO rfl rfl (fun h =>
                    nomatch h)
                  unfold okClXs
                  rw [countO1_pushZerosR, show countO1 [(.W01, 0), (.O1, 0)] = 1 from rfl,
                    decide_eq_true (by decide : 1 ≤ 2),
                    decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                    notHeadO1_pushZerosR _ rfl, hgs2]
                  simp only [Bool.true_and]
                  rw [← hgs2, hp_wo2]
                  simp only [ne_eq, not_true_eq_false, ↓reduceIte,
                    show (2 * M + 1 - 3) / 2 + 1 = M by omega]
                  have hsplit1 : pushZerosR (3 * k + 2) [(.W01, 0), (.O1, 0)] =
                      pushZerosR (3 * k) [(.Z00, 0), (.W01, 0), (.O1, 0)] := by
                    rw [pushZerosR_add (3 * k) 2 hmWO haWO rfl rfl (fun h => nomatch h)]; rfl
                  rw [hsplit1]
                  have hmZWO : MrgR [(.Z00, 0), (.W01, 0), (.O1, 0)] :=
                    mrgR_cons_fixed rfl hmWO
                  have haZWO : AncR [(.Z00, 0), (.W01, 0), (.O1, 0)] :=
                    ancR_cons_of_ne_nil (OldTokR.Z00, 0) (fun h => nomatch h) haWO
                  rw [okEr_drain_3k k (2 ^ M - 1) (2 * M + 1) 1 hmZWO haZWO rfl rfl
                    (fun h => nomatch h) (by decide) (by omega) (by omega)]
                  set c1 := 2 ^ M - 1 - 4 * (2 ^ k - 1)
                  have hc1_5 : 5 ≤ c1 := by dsimp [c1]; omega
                  have hnot13 : (decide (c1 = 1) || decide (c1 = 3)) = false := by
                    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not];
                    omega
                  have hok_p : okPeelEr (3 * k) c1 [(.W01, 0), (.O1, 0)] 2 = true := by
                    simp only [okPeelEr, show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by
                      omega,
                      decide_true, decide_eq_true (show 4 * (2 ^ k - 1) + 7 ≤ c1 by
                        dsimp [c1]; omega),
                      Bool.true_and]
                  unfold okEr
                  simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                    decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                    decide_eq_true (show 1 ≤ c1 by omega), Bool.true_and, reduceCtorEq, ↓reduceIte,
                    peelZeroR, hok_p, pushW01Ones, countO1_pushZerosR]
                  rw [show (c1 = 1 || c1 = 3) = false from hnot13]
                  simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc1_5]
                  have hsplit2 : pushZerosR (3 * k + 1) [(.W01, 0), (.O1, 1)] =
                      pushZerosR (3 * k) [(.W001, 0), (.O1, 1)] := by
                    rw [pushZerosR_add (3 * k) 1 hm_w01_o1_1 ha_w01_o1_1
                      rfl rfl (fun h => nomatch h)]; rfl
                  rw [hsplit2]
                  have hmW : MrgR [(.W001, 0), (.O1, 1)] :=
                    mrgR_pushW001 0 (R := [(.O1, 1)]) (fun h => by simp [oldStride] at h)
                  have haW : AncR [(.W001, 0), (.O1, 1)] :=
                    ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 1 trivial)
                  rw [okEr_drain_3k k (c1 - 4) (2 * M + 1) 1 hmW haW rfl rfl
                    (fun h => nomatch h) (by decide) (by omega) (by omega)]
                  set c2 := c1 - 4 - 4 * (2 ^ k - 1)
                  have hc2_3 : 3 ≤ c2 := by dsimp [c2, c1]; omega
                  unfold okEr
                  simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                    decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                    decide_eq_true (show 1 ≤ c2 by omega), Bool.true_and, Nat.mul_zero,
                      Nat.add_zero]
                  unfold okEr
                  simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                    decide_eq_true (show 7 ≤ 2 * M + 1 by omega),
                    decide_eq_true (show 1 ≤ c2 by omega), Bool.true_and]
                  exact okErO1_one_nil (by omega) hc2_3 (by omega)
                · by_cases hc3eq : c = 3
                  · subst hc3eq
                    rw [show (decide ((3 : ℕ) = 1) || decide ((3 : ℕ) = 3)) = true by decide]
                    simp only [↓reduceIte]
                    have hne_wo2 : pushZerosR (3 * k + 2) [(.W01, 0), (.O1, 0)] ≠ [] :=
                      pushZerosR_ne_nil _ (fun h => nomatch h)
                    rcases List.exists_cons_of_ne_nil hne_wo2 with ⟨g2, gs2, hgs2⟩
                    have hp_wo2 := peelZeroR_pushZerosR_succ (3 * k + 1) hmWO haWO rfl rfl (fun h =>
                      nomatch h)
                    unfold okClXs
                    rw [countO1_pushZerosR, show countO1 [(.W01, 0), (.O1, 0)] = 1 from rfl,
                      decide_eq_true (by decide : 1 ≤ 2),
                      decide_eq_true (by omega : 7 ≤ 2 * M + 1),
                      notHeadO1_pushZerosR _ rfl, hgs2]
                    simp only [Bool.true_and]
                    rw [← hgs2, hp_wo2]
                    simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide,
                      show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
                    have hne_wo1 : pushZerosR (3 * k + 1) [(.W01, 0), (.O1, 0)] ≠ [] :=
                      pushZerosR_ne_nil _ (fun h => nomatch h)
                    rcases List.exists_cons_of_ne_nil hne_wo1 with ⟨g1, gs1, hgs1⟩
                    have hp_wo1 := peelZeroR_pushZerosR_succ (3 * k) hmWO haWO rfl rfl (fun h =>
                      nomatch h)
                    unfold okBrNormal
                    rw [countO1_pushZerosR, show countO1 [(.W01, 0), (.O1, 0)] = 1 from rfl,
                      decide_eq_true (by decide : 1 ≤ 2),
                      decide_eq_true (by omega : 3 ≤ 2 ^ (M + 1) - 1),
                      decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
                      notHeadO1_pushZerosR _ rfl, hgs1]
                    simp only [Bool.true_and]
                    rw [← hgs1, hp_wo1]
                    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul,
                      Nat.add_zero]
                    have h16 : 16 * 2 ^ k ≤ 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
                    rw [okEr_drain_3k k (2 ^ (M + 1) - 1 - 1 - 1)
                      (2 * M + 1 + 2) 1 hmWO haWO rfl rfl
                      (fun h => nomatch h) (by decide) (by omega) (by omega)]
                    unfold okEr
                    simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
                      decide_eq_true (show 7 ≤ 2 * M + 1 + 2 by omega),
                      decide_eq_true (show 1 ≤ 2 ^ (M + 1) - 1 - 1 - 1 - 4 * (2 ^ k - 1) by omega),
                      Bool.true_and]
                  · have hc5 : 5 ≤ c := by omega
                    have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not];
                      omega
                    rw [show (c = 1 || c = 3) = false from hnot13]
                    simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc5]
                    have hsplit : pushZerosR (3 * k + 1) [(.W01, 0), (.O1, 0)] =
                        pushZerosR (3 * k) [(.W001, 0), (.O1, 0)] := by
                      rw [pushZerosR_add (3 * k) 1 hmWO haWO rfl rfl (fun h => nomatch h)]; rfl
                    rw [hsplit]
                    have hmW : MrgR [(.W001, 0), (.O1, 0)] :=
                      mrgR_pushW001 0 (R := [(.O1, 0)]) (fun h => by simp [oldStride] at h)
                    have haW : AncR [(.W001, 0), (.O1, 0)] :=
                      ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 0 trivial)
                    rcases all2U_pushZerosR_3k k hmW haW rfl rfl (fun h => nomatch h) (by
                      simp [all2U]) with
                      ⟨hall', hezw', hke', _⟩
                    exact ihC (c - 4) (by omega) _ (pushZerosR (3 * k) [(.W001, 0), (.O1, 0)])
                      (Nat.le_refl _) M 0 hM (by omega) (by omega)
                      (mrgR_pushZerosR _ hmW) (ancR_pushZerosR _ (fun h => nomatch h) haW)
                      (noZ00_pushZerosR _ rfl rfl) hall'
                      (Or.inl (by rw [hke', hezw']; simp [keU, endsZW]; omega))
              · cases rest with
                | nil => simp [all2U] at hall
                | cons g gs =>
                    rw [all2U_z00_cons _ _ hzw] at hall
                    have hg : g.1 ≠ .O1 := by
                      intro h; rw [ite_eq_left h] at hall; nomatch hall
                    rw [ite_eq_right hg] at hall
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
                    rcases hall with ⟨hp0, hall_Rs⟩
                    set Rs := (peelZeroR (g :: gs)).2
                    have hm_g := mrgR_tail hm
                    have ha_g := ancR_tail ha
                    have hno1_g : notHeadO1 (g :: gs) = true := by
                      rcases g with ⟨tg, _⟩
                      cases tg with | O1 => exact absurd rfl hg | Z00 | W01 | W001 => rfl
                    have hnz_g := noZ00_tail hnz
                    rcases peelZeroR_eq_zero_imp hm_g ha_g hno1_g hnz_g (fun h =>
                      nomatch h) hp0 with
                      ⟨hRs_ne, hno1_Rs, _⟩
                    have hRs_neo1 : Rs ≠ [(.O1, 0)] := by
                      intro h; change notHeadO1 Rs = true at hno1_Rs; rw [h] at hno1_Rs;
                      nomatch hno1_Rs
                    have hm_Rs := mrgR_peelZeroR hm_g
                    have ha_Rs := ancR_peelZeroR ha_g
                    have hnz_Rs := noZ00_peelZeroR hno1_g hnz_g
                    have hco_Rs := all2U_countO1_le hall_Rs
                    have hco_g : countO1 ((.Z00, 0) :: g :: gs) ≤ 1 := by
                      have h1 : all2U ((.Z00, 0) :: g :: gs) = true := by
                        rw [all2U_z00_cons _ _ hzw, ite_eq_right hg]
                        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hp0, hall_Rs⟩
                      exact all2U_countO1_le h1
                    have hke_eq : keU 0 ((.Z00, 0) :: g :: gs) = 1 + keU 0 Rs := by
                      rw [keU_z00_cons _ _ _ hzw, keU_shift hall_Rs 1]
                    have hezw_eq : endsZW ((.Z00, 0) :: g :: gs) = endsZW Rs := by
                      rw [endsZW_z00_cons _ _ hzw]
                    have hdrop_eq : dropU k ((.Z00, 0) :: g :: gs) = 4 * 2 ^ k
                      + dropU (k + 1) Rs := by
                      rw [dropU_z00_cons _ _ _ hzw]
                    rw [hke_eq, hezw_eq, hdrop_eq] at hbd
                    have hpeel_g : peelZeroR (g :: gs) = (0, Rs) := Prod.ext hp0 rfl
                    have hco_cl : countO1 (pushZerosR (3 * k + 2)
                        (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2)) ≤ 2 := by
                      rw [hpeel_g]; simp [countO1_pushZerosR, pushW01Ones, countO1]; omega
                    unfold okEr
                    rw [decide_eq_true (by omega : countO1 ((.Z00, 0) :: g :: gs) ≤ 2),
                      decide_eq_true (by omega : 7 ≤ 2 * M + 1), decide_eq_true hc1]
                    simp only [Bool.true_and, ite_eq_right hg, decide_eq_true hco_cl]
                    by_cases hc13 : c = 1 ∨ c = 3
                    · have hor : (decide (c = 1) || decide (c = 3)) = true := by
                        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hc13
                      rw [show (c = 1 || c = 3) = true from hor]
                      simp only [↓reduceIte, hpeel_g, pushW01Ones]
                      have hkM' : k + 1 + keU 0 Rs + (if endsZW Rs then 1 else 0) ≤ M := by
                        rcases hbd with h | ⟨h, _⟩ <;> omega
                      exact all2U_hit_ok hM hRs_ne hRs_neo1 hm_Rs ha_Rs hnz_Rs hall_Rs hkM' hc13
                    · have hc5 : 5 ≤ c := by omega
                      have hnot13 : (decide (c = 1) || decide (c = 3)) = false := by
                        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not];
                        omega
                      rw [show (c = 1 || c = 3) = false from hnot13]
                      simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hc5, hpeel_g,
                        pushW01Ones]
                      rcases all2U_pushZerosR_3k_p1 k hm_Rs ha_Rs hno1_Rs hnz_Rs hall_Rs with
                        ⟨hall', hezw', hke', hdrop'⟩
                      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
                      exact ihC (c - 4) (by omega) _ (pushZerosR (3 * k + 1) ((.W01, 0) :: Rs))
                        (Nat.le_refl _) M 0 hM (by omega) (by omega)
                        (mrgR_pushZerosR _ (mrgR_cons_fixed rfl hm_Rs))
                        (ancR_pushZerosR _ (fun h => nomatch h) (ancR_nz (t := .W01) (by
                          decide) 0 ha_Rs))
                        (noZ00_pushZerosR _ rfl hnz_Rs) hall'
                        (by
                          rw [hke', hezw', hdrop']
                          dsimp only [Rs] at hbd
                          rcases hbd with h | ⟨h1, h2⟩
                          · exact Or.inl (by omega)
                          · exact Or.inr ⟨by omega, by omega⟩)
          | (.O1, 0) :: _ :: _ => simp [all2U] at hall
          | (.O1, _ + 1) :: _ => simp [all2U] at hall
          | (.W01, 0) :: _ :: _ => simp [all2U] at hall
          | (.W01, _ + 1) :: _ => simp [all2U] at hall
          | (.Z00, _ + 1) :: _ => simp [all2U] at hall

theorem okBase_sound {d0 c M : ℕ}
    (hM : 3 ≤ M) (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hcb : c < 2 ^ M)
    (hbase : okBase d0 (2 * M + 1) = true) :
    okClXs c (2 * M + 1) (pushZerosR (d0 + 2) [(.W01, 0)]) 2 = true := by
  unfold okBase at hbase
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
  have hbound := hbase.2
  set k := d0 / 3
  have hmW1 : MrgR [(.W01, 0)] := fun _ => rfl
  have haW1 : AncR [(.W01, 0)] := ancR_nz (by decide) 0 trivial
  have hneW1 : ([(.W01, 0)] : List (OldTokR × ℕ)) ≠ [] := fun h => nomatch h
  have hp_d0 := peelZeroR_pushZerosR_succ (d0 + 1) hmW1 haW1 rfl rfl hneW1
  have hne_p := pushZerosR_ne_nil (d0 + 2) hneW1
  rcases List.exists_cons_of_ne_nil hne_p with ⟨f, rs, hfrs⟩
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h2M_ev : 2 ^ M % 2 = 0 := by rw [show M = (M - 1) + 1 by omega, Nat.pow_succ]; omega
  have h2M1_ev : 2 ^ (M + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  have h2M_ge8 : 8 ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM; simpa using this
  have h2M1_ge16 : 16 ≤ 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
  -- Helper for `c = 3` peeling one more step:
  have hbr_peel : ∀ m,
      okBrNormal (2 ^ (M + 1) - 1) (2 * M + 1 + 2) (pushZerosR (m + 1) [(.W01, 0)]) 2 =
      okEr 0 (2 ^ (M + 1) - 3) (2 * (M + 1) + 1) (pushZerosR m [(.W01, 0)]) 2 := by
    intro m
    have hne_m := pushZerosR_ne_nil (m + 1) hneW1
    rcases List.exists_cons_of_ne_nil hne_m with ⟨g, gs, hgs⟩
    have hp_m := peelZeroR_pushZerosR_succ m hmW1 haW1 rfl rfl hneW1
    unfold okBrNormal
    rw [countO1_pushZerosR, show countO1 [(.W01, 0)] = 0 from rfl,
      decide_eq_true (by decide : 0 ≤ 2),
      decide_eq_true (by omega : 3 ≤ 2 ^ (M + 1) - 1),
      decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
      notHeadO1_pushZerosR _ rfl, hgs]
    simp only [Bool.true_and]
    rw [← hgs, hp_m]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    rw [show 2 ^ (M + 1) - 1 - 1 - 1 = 2 ^ (M + 1) - 3 by omega,
      show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]
  unfold okClXs
  rw [countO1_pushZerosR, show countO1 [(.W01, 0)] = 0 from rfl,
    decide_eq_true (by decide : 0 ≤ 2),
    decide_eq_true (by omega : 7 ≤ 2 * M + 1),
    notHeadO1_pushZerosR _ rfl, hfrs]
  simp only [Bool.true_and]
  rw [← hfrs, hp_d0]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  -- Useful `pushZerosR` rewrites on `[(.W01, 0)]`
  have hp_3m_p1 : ∀ m, pushZerosR (3 * m + 1) [(.W01, 0)] = pushZerosR (3 * m) [(.W001, 0)] := by
    intro m; rw [pushZerosR_add (3 * m) 1 hmW1 haW1 rfl rfl hneW1]; rfl
  have hp_3m_p2 : ∀ m, pushZerosR (3 * m + 2) [(.W01, 0)] = pushZerosR (3 * m) [(.Z00, 0),
    (.W01, 0)] := by
    intro m; rw [pushZerosR_add (3 * m) 2 hmW1 haW1 rfl rfl hneW1]; rfl
  have hmW001 : MrgR [(.W001, 0)] := fun h => by simp [oldStride] at h
  have haW001 : AncR [(.W001, 0)] := ancR_nz (by decide) 0 trivial
  have hmZW : MrgR [(.Z00, 0), (.W01, 0)] := mrgR_cons_fixed rfl hmW1
  have haZW : AncR [(.Z00, 0), (.W01, 0)] :=
    ancR_cons_of_ne_nil (OldTokR.Z00, 0) hneW1 haW1
  by_cases hrem0 : d0 % 3 = 0
  · rw [ite_eq_left hrem0] at hbound
    have hd0_eq : d0 = 3 * k := by omega
    have hkM : k + 1 ≤ M := by omega
    by_cases hc1eq : c = 1
    · subst hc1eq
      simp only [↓reduceIte, show (2 * M + 1 - 3) / 2 + 1 = M by omega]
      rw [hd0_eq]
      by_cases hk3 : k + 3 ≤ M
      · rw [hp_3m_p2 k]
        rcases all2U_pushZerosR_3k k hmZW haZW rfl rfl (fun h => nomatch h) (by simp [all2U]) with
          ⟨hall', hezw', hke', _⟩
        exact all2U_descent_ok _ (2 ^ M - 1) (Nat.le_refl _) _ _ (Nat.le_refl _) M 0 hM
          (by omega) (by omega)
          (mrgR_pushZerosR _ hmZW) (ancR_pushZerosR _ (fun h => nomatch h) haZW)
          (noZ00_pushZerosR _ rfl rfl) hall'
          (Or.inl (by rw [hke', hezw']; simp [keU, endsZW]; omega))
      · by_cases hk2 : k + 2 = M
        · have h2eq : 2 ^ M = 4 * 2 ^ k := by
            rw [← hk2, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
          rw [hp_3m_p2 k]
          rw [okEr_drain_3k k (2 ^ M - 1) (2 * M + 1) 2 hmZW haZW rfl rfl (fun h => nomatch h)
            (by decide) (by omega) (by omega)]
          have hc1_3 : 2 ^ M - 1 - 4 * (2 ^ k - 1) = 3 := by omega
          rw [hc1_3]
          unfold okEr
          rw [show (decide ((3 : ℕ) = 1) || decide ((3 : ℕ) = 3)) = true by decide]
          simp only [countO1, show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide, decide_true,
            decide_eq_true (show 7 ≤ 2 * M + 1 by omega), show (1 : ℕ) ≤ 3 by decide, Bool.true_and,
            reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, pushW01Ones, countO1_pushZerosR]
          have hmWO : MrgR [(.W01, 0), (.O1, 0)] := mrgR_pushW01Ones 1 trivial rfl
          have haWO : AncR [(.W01, 0), (.O1, 0)] := ancR_pushW01Ones 1 trivial
          have hne_wo2 := pushZerosR_ne_nil (3 * k + 2) (R := [(.W01, 0), (.O1, 0)]) (fun h =>
            nomatch h)
          rcases List.exists_cons_of_ne_nil hne_wo2 with ⟨g2, gs2, hgs2⟩
          have hp_wo2 := peelZeroR_pushZerosR_succ (3 * k + 1) hmWO haWO rfl rfl (fun h =>
            nomatch h)
          unfold okClXs
          rw [countO1_pushZerosR, show countO1 [(.W01, 0), (.O1, 0)] = 1 from rfl,
            decide_eq_true (by decide : 1 ≤ 2), decide_eq_true (by omega : 7 ≤ 2 * M + 1),
            notHeadO1_pushZerosR _ rfl, hgs2]
          simp only [Bool.true_and]
          rw [← hgs2, hp_wo2]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide,
            show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
          have hne_wo1 := pushZerosR_ne_nil (3 * k + 1) (R := [(.W01, 0), (.O1, 0)]) (fun h =>
            nomatch h)
          rcases List.exists_cons_of_ne_nil hne_wo1 with ⟨g1, gs1, hgs1⟩
          have hp_wo1 := peelZeroR_pushZerosR_succ (3 * k) hmWO haWO rfl rfl (fun h => nomatch h)
          unfold okBrNormal
          rw [countO1_pushZerosR, show countO1 [(.W01, 0), (.O1, 0)] = 1 from rfl,
            decide_eq_true (by decide : 1 ≤ 2),
            decide_eq_true (by omega : 3 ≤ 2 ^ (M + 1) - 1),
            decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
            notHeadO1_pushZerosR _ rfl, hgs1]
          simp only [Bool.true_and]
          rw [← hgs1, hp_wo1]
          simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul,
            Nat.add_zero]
          have h8k : 8 * 2 ^ k = 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
          rw [okEr_drain_3k k (2 ^ (M + 1) - 1 - 1 - 1) (2 * M + 1 + 2) 1 hmWO haWO rfl rfl
            (fun h => nomatch h) (by decide) (by omega) (by omega)]
          unfold okEr
          simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
            decide_eq_true (show 7 ≤ 2 * M + 1 + 2 by omega),
            decide_eq_true (show 1 ≤ 2 ^ (M + 1) - 1 - 1 - 1 - 4 * (2 ^ k - 1) by omega),
            Bool.true_and]
        · -- `k + 1 = M`, so `k = k' + 1` with `k' + 2 = M`, `1 ≤ k'`
          set k' := k - 1
          have hk_eq : k = k' + 1 := by omega
          have hk'M : k' + 2 = M := by omega
          have h2k' : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by omega)
          have h2eq : 2 ^ M = 4 * 2 ^ k' := by
            rw [← hk'M, show k' + 2 = (k' + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
          have h2M1_eq : 2 ^ (M + 1) = 8 * 2 ^ k' := by rw [Nat.pow_succ]; omega
          have hsplit5 : pushZerosR (3 * k + 2) [(.W01, 0)] =
              pushZerosR (3 * k') [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
            rw [show 3 * k + 2 = 3 * k' + 5 by omega,
              pushZerosR_add (3 * k') 5 hmW1 haW1 rfl rfl hneW1]; rfl
          rw [hsplit5]
          have hmZZW : MrgR [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
            mrgR_cons_fixed rfl (mrgR_cons_fixed rfl hmW001)
          have haZZW : AncR [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
            ancR_cons_of_ne_nil (OldTokR.Z00, 0) (fun h => nomatch h)
              (ancR_cons_of_ne_nil (OldTokR.Z00, 0) (fun h => nomatch h) haW001)
          rw [okEr_drain_3k k' (2 ^ M - 1) (2 * M + 1) 2 hmZZW haZZW rfl rfl (fun h => nomatch h)
            (by decide) (by omega) (by omega)]
          have hc1_3 : 2 ^ M - 1 - 4 * (2 ^ k' - 1) = 3 := by omega
          rw [hc1_3]
          unfold okEr
          rw [show (decide ((3 : ℕ) = 1) || decide ((3 : ℕ) = 3)) = true by decide]
          simp only [countO1, show (0 : ℕ) ≤ 2 by decide, decide_true,
            decide_eq_true (show 7 ≤ 2 * M + 1 by omega), show (1 : ℕ) ≤ 3 by decide, Bool.true_and,
            reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, bumpZeroR, peelW001, pushW01Ones,
            countO1_pushZerosR]
          set U : List (OldTokR × ℕ) := [(.W01, 0), (.Z00, 0), (.W01, 0)]
          have hmU : MrgR U := mrgR_cons_fixed rfl hmZW
          have haU : AncR U := ancR_nz (by decide) 0 haZW
          have hne_u2 := pushZerosR_ne_nil (3 * k' + 2) (R := U) (fun h => nomatch h)
          rcases List.exists_cons_of_ne_nil hne_u2 with ⟨u2, us2, hus2⟩
          have hp_u2 := peelZeroR_pushZerosR_succ (3 * k' + 1) hmU haU rfl rfl (fun h => nomatch h)
          unfold okClXs
          rw [countO1_pushZerosR, show countO1 U = 0 from rfl,
            decide_eq_true (by decide : 0 ≤ 2), decide_eq_true (by omega : 7 ≤ 2 * M + 1),
            notHeadO1_pushZerosR _ rfl, hus2]
          simp only [Bool.true_and]
          rw [← hus2, hp_u2]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide,
            show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
          have hne_u1 := pushZerosR_ne_nil (3 * k' + 1) (R := U) (fun h => nomatch h)
          rcases List.exists_cons_of_ne_nil hne_u1 with ⟨u1, us1, hus1⟩
          have hp_u1 := peelZeroR_pushZerosR_succ (3 * k') hmU haU rfl rfl (fun h => nomatch h)
          unfold okBrNormal
          rw [countO1_pushZerosR, show countO1 U = 0 from rfl,
            decide_eq_true (by decide : 0 ≤ 2),
            decide_eq_true (by omega : 3 ≤ 2 ^ (M + 1) - 1),
            decide_eq_true (by omega : 7 ≤ 2 * M + 1 + 2),
            notHeadO1_pushZerosR _ rfl, hus1]
          simp only [Bool.true_and]
          rw [← hus1, hp_u1]
          simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero, Nat.one_mul,
            Nat.add_zero]
          rw [okEr_drain_3k k' (2 ^ (M + 1) - 1 - 1 - 1) (2 * M + 1 + 2) 1 hmU haU rfl rfl
            (fun h => nomatch h) (by decide) (by omega) (by omega)]
          have hc2_eq : 2 ^ (M + 1) - 1 - 1 - 1 - 4 * (2 ^ k' - 1) = 2 ^ M + 1 := by omega
          rw [hc2_eq]
          dsimp only [U]
          unfold okEr
          simp only [countO1, show (0 : ℕ) ≤ 2 by decide, decide_true,
            decide_eq_true (show 7 ≤ 2 * M + 1 + 2 by omega),
            decide_eq_true (show 1 ≤ 2 ^ M + 1 by omega), Bool.true_and]
          unfold okFr
          simp only [countO1, show (0 : ℕ) ≤ 2 by decide, decide_true,
            decide_eq_true (show 7 ≤ 2 * M + 1 + 2 by omega),
            decide_eq_true (show 1 ≤ 2 ^ M + 1 by omega), notHeadO1, Bool.true_and]
          have hnot13 : (decide (2 ^ M + 1 = 1) || decide (2 ^ M + 1 = 3)) = false := by
            rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
          unfold okBrO1
          simp only [countO1, show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide, decide_true,
            decide_eq_true (show 7 ≤ 2 * M + 1 + 2 by omega),
            decide_eq_true (show 1 ≤ 2 ^ M + 1 by omega),
            decide_eq_true (show 2 ≤ 3 * k' + 2 + 2 by omega), notHeadO1, Bool.true_and,
            peelZeroR, okPeelBr, pushW01Ones, Nat.one_ne_zero, countO1_pushZerosR, ↓reduceIte]
          rw [show (2 ^ M + 1 = 1 || 2 ^ M + 1 = 3) = false from hnot13]
          simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (show 5 ≤ 2 ^ M + 1 by omega),
            dite_eq_left (show 2 ≤ 3 * k' + 2 + 2 by omega)]
          have hmWO : MrgR [(.W01, 0), (.O1, 0)] := mrgR_pushW01Ones 1 trivial rfl
          have haWO : AncR [(.W01, 0), (.O1, 0)] := ancR_pushW01Ones 1 trivial
          have hsplit3 : pushZerosR (3 * k' + 2 + 2 - 1) [(.W01, 0), (.O1, 0)] =
              pushZerosR (3 * k') [(.Z00, 0), (.W001, 0), (.O1, 0)] := by
            rw [show 3 * k' + 2 + 2 - 1 = 3 * k' + 3 by omega,
              pushZerosR_add (3 * k') 3 hmWO haWO rfl rfl (fun h => nomatch h)]; rfl
          rw [hsplit3]
          have hmZWO : MrgR [(.Z00, 0), (.W001, 0), (.O1, 0)] :=
            mrgR_cons_fixed rfl (mrgR_pushW001 0 (R := [(.O1, 0)]) (fun h => by
              simp [oldStride] at h))
          have haZWO : AncR [(.Z00, 0), (.W001, 0), (.O1, 0)] :=
            ancR_cons_of_ne_nil (OldTokR.Z00, 0) (fun h => nomatch h)
              (ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 0 trivial))
          rw [okEr_drain_3k k' (2 ^ M + 1 - 4) (2 * M + 1 + 2) 1 hmZWO haZWO rfl rfl
            (fun h => nomatch h) (by decide) (by omega) (by omega)]
          have hc3_1 : 2 ^ M + 1 - 4 - 4 * (2 ^ k' - 1) = 1 := by omega
          rw [hc3_1]
          unfold okEr
          simp only [countO1, show (1 : ℕ) ≤ 2 by decide, decide_true,
            decide_eq_true (show 7 ≤ 2 * M + 1 + 2 by omega), Bool.true_and,
            reduceCtorEq, ↓reduceIte, peelZeroR, okPeelEr, peelW001, pushW01Ones,
            countO1_pushZerosR, Bool.true_or]
          have hnb : 2 * M + 1 + 2 = 2 * (M + 1) + 1 := by omega
          have hk'eq : k' = (M + 1) - 3 := by omega
          rw [hnb, hk'eq]
          exact ok_M_minus_3_o1_sound (M := M + 1) (by omega)
    · by_cases hc3eq : c = 3
      · subst hc3eq
        simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
          show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
        rw [hd0_eq, hbr_peel (3 * k)]
        rcases all2U_pushZerosR_3k k hmW1 haW1 rfl rfl hneW1 (by simp [all2U]) with
          ⟨hall', hezw', hke', _⟩
        exact all2U_descent_ok _ (2 ^ (M + 1) - 3) (Nat.le_refl _) _ _ (Nat.le_refl _) (M + 1) 0
          (by omega) (by omega) (by omega)
          (mrgR_pushZerosR _ hmW1) (ancR_pushZerosR _ hneW1 haW1)
          (noZ00_pushZerosR _ rfl rfl) hall'
          (Or.inl (by rw [hke', hezw']; simp [keU, endsZW]; omega))
      · have hc5 : 5 ≤ c := by omega
        simp only [ite_eq_right hc1eq, ite_eq_right hc3eq, ite_eq_left hc5]
        rw [hd0_eq, hp_3m_p1 k]
        rcases all2U_pushZerosR_3k k hmW001 haW001 rfl rfl (fun h => nomatch h) (by
          simp [all2U]) with
          ⟨hall', hezw', hke', hdrop'⟩
        exact all2U_descent_ok _ (c - 4) (Nat.le_refl _) _ _ (Nat.le_refl _) M 0 hM
          (by omega) (by omega)
          (mrgR_pushZerosR _ hmW001) (ancR_pushZerosR _ (fun h => nomatch h) haW001)
          (noZ00_pushZerosR _ rfl rfl) hall'
          (by
            rw [hke', hezw', hdrop']; simp only [keU, endsZW, dropU, Bool.false_eq_true, ↓reduceIte]
            by_cases hk2 : k + 2 ≤ M
            · exact Or.inl (by omega)
            · have hk1M : k + 1 = M := by omega
              have h2eq : 2 ^ M = 2 * 2 ^ k := by rw [← hk1M, Nat.pow_succ]; omega
              exact Or.inr ⟨by omega, by omega⟩)
  · rw [ite_eq_right hrem0] at hbound
    have hkM : k + 2 ≤ M := by omega
    have h4k_M : 4 * 2 ^ k ≤ 2 ^ M := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hkM
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ] at this; omega
    by_cases hrem1 : d0 % 3 = 1
    · have hd0_eq : d0 = 3 * k + 1 := by omega
      by_cases hc1eq : c = 1
      · subst hc1eq
        simp only [↓reduceIte, show (2 * M + 1 - 3) / 2 + 1 = M by omega]
        rw [show d0 + 2 = 3 * (k + 1) by omega]
        rcases all2U_pushZerosR_3k (k + 1) hmW1 haW1 rfl rfl hneW1 (by simp [all2U]) with
          ⟨hall', hezw', hke', hdrop'⟩
        exact all2U_descent_ok _ (2 ^ M - 1) (Nat.le_refl _) _ _ (Nat.le_refl _) M 0 hM
          (by omega) (by omega)
          (mrgR_pushZerosR _ hmW1) (ancR_pushZerosR _ hneW1 haW1)
          (noZ00_pushZerosR _ rfl rfl) hall'
          (by
            rw [hke', hezw', hdrop']; simp only [keU, endsZW, dropU, Bool.false_eq_true, ↓reduceIte]
            by_cases hk3 : k + 3 ≤ M
            · exact Or.inl (by omega)
            · have hk2M : k + 2 = M := by omega
              have h2eq : 2 ^ M = 4 * 2 ^ k := by
                rw [← hk2M, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
              rw [Nat.pow_succ]
              exact Or.inr ⟨by omega, by omega⟩)
      · by_cases hc3eq : c = 3
        · subst hc3eq
          simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
            show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
          rw [show d0 + 1 = (3 * k + 1) + 1 by omega, hbr_peel (3 * k + 1), hp_3m_p1 k]
          rcases all2U_pushZerosR_3k k hmW001 haW001 rfl rfl (fun h => nomatch h) (by
            simp [all2U]) with
            ⟨hall', hezw', hke', _⟩
          exact all2U_descent_ok _ (2 ^ (M + 1) - 3) (Nat.le_refl _) _ _ (Nat.le_refl _) (M + 1) 0
            (by omega) (by omega) (by omega)
            (mrgR_pushZerosR _ hmW001) (ancR_pushZerosR _ (fun h => nomatch h) haW001)
            (noZ00_pushZerosR _ rfl rfl) hall'
            (Or.inl (by rw [hke', hezw']; simp [keU, endsZW]; omega))
        · have hc5 : 5 ≤ c := by omega
          simp only [ite_eq_right hc1eq, ite_eq_right hc3eq, ite_eq_left hc5]
          rw [show d0 + 1 = 3 * k + 2 by omega, hp_3m_p2 k]
          rcases all2U_pushZerosR_3k k hmZW haZW rfl rfl (fun h => nomatch h) (by simp [all2U]) with
            ⟨hall', hezw', hke', hdrop'⟩
          exact all2U_descent_ok _ (c - 4) (Nat.le_refl _) _ _ (Nat.le_refl _) M 0 hM
            (by omega) (by omega)
            (mrgR_pushZerosR _ hmZW) (ancR_pushZerosR _ (fun h => nomatch h) haZW)
            (noZ00_pushZerosR _ rfl rfl) hall'
            (by
              rw [hke', hezw', hdrop']; simp only [keU, endsZW, dropU, ↓reduceIte]
              by_cases hk3 : k + 3 ≤ M
              · exact Or.inl (by omega)
              · have hk2M : k + 2 = M := by omega
                have h2eq : 2 ^ M = 4 * 2 ^ k := by
                  rw [← hk2M, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
                exact Or.inr ⟨by omega, by omega⟩)
    · have hd0_eq : d0 = 3 * k + 2 := by omega
      by_cases hc1eq : c = 1
      · subst hc1eq
        simp only [↓reduceIte, show (2 * M + 1 - 3) / 2 + 1 = M by omega]
        rw [show d0 + 2 = 3 * (k + 1) + 1 by omega, hp_3m_p1 (k + 1)]
        rcases all2U_pushZerosR_3k (k + 1) hmW001 haW001 rfl rfl (fun h => nomatch h) (by
          simp [all2U]) with
          ⟨hall', hezw', hke', hdrop'⟩
        exact all2U_descent_ok _ (2 ^ M - 1) (Nat.le_refl _) _ _ (Nat.le_refl _) M 0 hM
          (by omega) (by omega)
          (mrgR_pushZerosR _ hmW001) (ancR_pushZerosR _ (fun h => nomatch h) haW001)
          (noZ00_pushZerosR _ rfl rfl) hall'
          (by
            rw [hke', hezw', hdrop']; simp only [keU, endsZW, dropU, Bool.false_eq_true, ↓reduceIte]
            by_cases hk3 : k + 3 ≤ M
            · exact Or.inl (by omega)
            · have hk2M : k + 2 = M := by omega
              have h2eq : 2 ^ M = 4 * 2 ^ k := by
                rw [← hk2M, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
              rw [Nat.pow_succ]
              exact Or.inr ⟨by omega, by omega⟩)
      · by_cases hc3eq : c = 3
        · subst hc3eq
          simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
            show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
          rw [show d0 + 1 = (3 * k + 2) + 1 by omega, hbr_peel (3 * k + 2), hp_3m_p2 k]
          rcases all2U_pushZerosR_3k k hmZW haZW rfl rfl (fun h => nomatch h) (by simp [all2U]) with
            ⟨hall', hezw', hke', _⟩
          exact all2U_descent_ok _ (2 ^ (M + 1) - 3) (Nat.le_refl _) _ _ (Nat.le_refl _) (M + 1) 0
            (by omega) (by omega) (by omega)
            (mrgR_pushZerosR _ hmZW) (ancR_pushZerosR _ (fun h => nomatch h) haZW)
            (noZ00_pushZerosR _ rfl rfl) hall'
            (Or.inl (by rw [hke', hezw']; simp [keU, endsZW]; omega))
        · have hc5 : 5 ≤ c := by omega
          simp only [ite_eq_right hc1eq, ite_eq_right hc3eq, ite_eq_left hc5]
          rw [show d0 + 1 = 3 * (k + 1) by omega]
          rcases all2U_pushZerosR_3k (k + 1) hmW1 haW1 rfl rfl hneW1 (by simp [all2U]) with
            ⟨hall', hezw', hke', hdrop'⟩
          exact all2U_descent_ok _ (c - 4) (Nat.le_refl _) _ _ (Nat.le_refl _) M 0 hM
            (by omega) (by omega)
            (mrgR_pushZerosR _ hmW1) (ancR_pushZerosR _ hneW1 haW1)
            (noZ00_pushZerosR _ rfl rfl) hall'
            (by
              rw [hke', hezw', hdrop'];
              simp only [keU, endsZW, dropU, Bool.false_eq_true, ↓reduceIte]
              by_cases hk3 : k + 3 ≤ M
              · exact Or.inl (by omega)
              · have hk2M : k + 2 = M := by omega
                have h2eq : 2 ^ M = 4 * 2 ^ k := by
                  rw [← hk2M, show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
                rw [Nat.pow_succ]
                exact Or.inr ⟨by omega, by omega⟩)

-- ============================================================================
-- 11. Full Macro Soundness (`oldStepMacro_tm_sound`) & Halting Exit (`oldStepMacro_tm_none_halts`)
-- ============================================================================

private theorem vsb_er {d0 : ℕ} {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hvL : validSlStruct xs = true) (hepL : isEpL xs = false)
    (hnz : noZ00BeforeO1 R = true) (hco : countO1 R ≤ 2)
    (hok : okEr d0 (compSl xs) (stackBitLen specL xs) R 2 = true) :
    validStateBool .ER ((.O1, d0) :: xs) R = true := by
  cases hL : xs with
  | nil => rw [hL] at hvL; nomatch hvL
  | cons _ _ =>
      dsimp [validStateBool]
      rw [hnz, decide_eq_false (show ¬ 2 < countO1 R by omega)]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [← hL, hepL, hvL]; simpa using hok

private theorem vsb_fr {d0 : ℕ} {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hvL : validSlStruct xs = true) (hepL : isEpL xs = false)
    (hnz : noZ00BeforeO1 R = true) (hco : countO1 R ≤ 2)
    (hok : okFr d0 (compSl xs) (stackBitLen specL xs) R 2 = true) :
    validStateBool .FR ((.O1, d0) :: xs) R = true := by
  cases hL : xs with
  | nil => rw [hL] at hvL; nomatch hvL
  | cons _ _ =>
      dsimp [validStateBool]
      rw [hnz, decide_eq_false (show ¬ 2 < countO1 R by omega)]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [← hL, hepL, hvL]; simpa using hok

private theorem vsb_br_o1 {d0 : ℕ} {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hvL : validSlStruct xs = true) (hepL : isEpL xs = false)
    (hnz : noZ00BeforeO1 R = true) (hco : countO1 R ≤ 2)
    (hok : okBrO1 d0 (compSl xs) (stackBitLen specL xs) R 2 = true) :
    validStateBool .BR ((.O1, d0) :: xs) R = true := by
  cases hL : xs with
  | nil => rw [hL] at hvL; nomatch hvL
  | cons _ _ =>
      dsimp [validStateBool]
      rw [hnz, decide_eq_false (show ¬ 2 < countO1 R by omega)]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [← hL, hepL, hvL]; simpa using hok

private theorem vsb_cl_xs {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hvL : validSlStruct xs = true) (hepL : isEpL xs = false)
    (hnz : noZ00BeforeO1 R = true) (hco : countO1 R ≤ 2)
    (hok : okClXs (compSl xs) (stackBitLen specL xs) R 2 = true) :
    validStateBool .CL xs R = true := by
  cases hL : xs with
  | nil => rw [hL] at hvL; nomatch hvL
  | cons f0 r0 =>
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | O1 => rw [hL] at hvL; nomatch hvL
      | O01 =>
          cases r0 with
          | nil => rw [hL] at hvL; nomatch hvL
          | cons f1 r1 =>
              dsimp [validStateBool]
              rw [hnz, decide_eq_false (show ¬ 2 < countO1 R by omega)]
              simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              rw [← hL, hepL, hvL]; simpa using hok

private theorem oldProgL_ge1 {s s' : OldSys} {n : ℕ} (hn : 1 ≤ n)
    (hno1 : notHeadO1 s.R = false) (hw01 : isHeadW01O1 s.R = false)
    (hw001 : isHeadW001 s.R = false) (hz00 : isHeadZ00 s.R = false)
    (hL : stackBitLen specL s.L ≤ stackBitLen specL s'.L)
    (htopR : rTopBitLen s.R ≤ n) :
    OldProgress s s' n := by
  refine ⟨hn, (fun h => by rw [hno1] at h; nomatch h), (fun h => by rw [hw01] at h; nomatch h),
    (fun h => by rw [hw001] at h; nomatch h), (fun _ h => by rw [hz00] at h; nomatch h), ?_,
      fun _ => htopR⟩
  intro ⟨f, hpop⟩
  have hpos : 1 ≤ frameBitLen specL f := by
    rcases f with ⟨t, _⟩; cases t <;> (simp only [frameBitLen, specL, List.length]; omega)
  rw [hpop] at hL
  simp only [stackBitLen] at hL; omega

private theorem step_er_nil_raw (L : List (TokL × ℕ)) :
    (oldEvalCfg (mkOldSys .ER L [])) [tm]⊢^{2} oldEvalCfg (mkOldSys .BR (pushO1 1 L) []) := by
  rw [oldEvalCfg_mk_er, oldEvalCfg_mk_br, eL_pushO1 1 L]
  have hr0 : eR_old [] = [0, 0] +> (default : ListBlank (Fin 2)) := by
    change (default : ListBlank (Fin 2)) = (0 : Fin 2) >> ((0 : Fin 2) >> default)
    rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default]
  conv_lhs => rw [hr0]
  exact chk 2 4 1 [] [0, 0] [1, 1] [] (eL L) default rfl rfl (by decide)

private theorem step_er_w01_raw (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) :
    (oldEvalCfg (mkOldSys .ER L ((.W01, d) :: rest))) [tm]⊢^{2}
      oldEvalCfg (mkOldSys .FR (pushO1 1 L) rest) := by
  rw [oldEvalCfg_mk_er, oldEvalCfg_mk_fr, eR_f, eL_pushO1 1 L]
  exact chk 2 4 5 [] [0, 1] [1, 1] [] (eL L) (eR_old rest) rfl rfl (by decide)

private theorem step_er_z00_raw (dL : ℕ) (xs : List (TokL × ℕ))
    (dz : ℕ) (g : OldTokR × ℕ) (gs : List (OldTokR × ℕ))
    (hno1 : notHeadO1 (g :: gs) = true) (hnz : noZ00BeforeO1 (g :: gs) = true) :
    (oldEvalCfg (mkOldSys .ER ((.O1, dL) :: xs) ((.Z00, dz) :: g :: gs))) [tm]⊢^{dL + 6}
      oldEvalCfg (mkOldSys .CL xs (pushZerosR (dL + 2)
        (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2))) := by
  rw [oldEvalCfg_mk_er, oldEvalCfg_mk_cl, eR_f (t := .Z00), eR_peelZeroR hno1 hnz,
    eR_pushZerosR (dL + 2) (notHeadO1_pushW01Ones _ _) (noZ00_pushW01Ones _
      (noZ00_peelZeroR hno1 hnz)),
    eR_pushW01Ones, eL_O1]
  set r := (([1] : List (Fin 2)) ^ (peelZeroR (g :: gs)).1) +> eR_old (peelZeroR (g :: gs)).2
  set l := (([1] : List (Fin 2)) ^ (dL + 1)) +> eL xs
  have h12 : (l {{4}}> ([0, 0] +> ([0] +> r))) [tm]⊢^{2} (([1, 1] +> l) {{1}}> ([0] +> r)) :=
    chk 2 4 1 [] [0, 0] [1, 1] [] l ([0] +> r) rfl rfl (by decide)
  have h3 : (([1, 1] +> l) {{1}}> ([0] +> r)) [tm]⊢^{1} (([1, 1] +> l) <{{2}} ([1] +> r)) :=
    step_headRight_left rfl ([1, 1] +> l) r
  have hl_eq : [1, 1] +> l = (([1] : List (Fin 2)) ^ (dL + 3)) +> eL xs := by
    dsimp [l]; rw [show dL + 3 = (dL + 1 + 1) + 1 by omega]; rfl
  rw [hl_eq] at h3
  have hw := walkOnesLeftC (dL + 3) (eL xs) ([1] +> r)
  have hr_eq : (([0] : List (Fin 2)) ^ (dL + 3)) +> ([1] +> r) =
      (([0] : List (Fin 2)) ^ (dL + 2)) +> ([0] +> ((([1] : List (Fin 2)) ^
        ((peelZeroR (g :: gs)).1 + 1)) +>
        eR_old (peelZeroR (g :: gs)).2)) := by
    rw [show dL + 3 = (dL + 2) + 1 by omega, ← pow_one_snoc [0] (dL + 2) ([1] +> r)]
    rfl
  rw [hr_eq] at hw
  have hall := multiStep_trans (multiStep_trans h12 h3) hw
  rwa [show 2 + 1 + (dL + 3) = dL + 6 by omega] at hall

private theorem step_er_o1_raw (d0 : ℕ) (xs : List (TokL × ℕ)) (dR : ℕ)
    (rest : List (OldTokR × ℕ)) :
    (oldEvalCfg (mkOldSys .ER ((.O1, d0) :: xs) ((.O1, dR) :: rest))) [tm]⊢^{dR + 1}
      oldEvalCfg (finishOnesB (pushZeroFromO1 ((.O1, d0) :: xs)) dR rest) := by
  rw [oldEvalCfg_mk_er, eR_O1]
  have h1 : ((eL ((.O1, d0) :: xs)) {{4}}> ([1] +> (([1] : List (Fin 2)) ^ dR +> eR_old rest)))
    [tm]⊢^{1}
      ((eL (pushZeroFromO1 ((.O1, d0) :: xs))) {{1}}> (([1] : List
        (Fin 2)) ^ dR +> eR_old rest)) := by
    rw [eL_pushZeroFromO1]
    exact step_headRight_right rfl (eL ((.O1, d0) :: xs)) (([1] : List (Fin 2)) ^ dR +> eR_old rest)
  have h2 := finishOnesB_raw dR (pushZeroFromO1 ((.O1, d0) :: xs)) rest
  have h12 := multiStep_trans h1 h2
  rwa [show 1 + dR = dR + 1 by omega] at h12

private theorem step_fr_nil_raw (L : List (TokL × ℕ)) :
    (oldEvalCfg (mkOldSys .FR L [])) [tm]⊢^{2} oldEvalCfg (mkOldSys .BR (pushO1 1 L) []) := by
  rw [oldEvalCfg_mk_fr, oldEvalCfg_mk_br, eL_pushO1 1 L]
  have hr0 : eR_old [] = [0, 0] +> (default : ListBlank (Fin 2)) := by
    change (default : ListBlank (Fin 2)) = (0 : Fin 2) >> ((0 : Fin 2) >> default)
    rw [ListBlank.cons_zero_default, ListBlank.cons_zero_default]
  conv_lhs => rw [hr0]
  exact chk 2 5 1 [] [0, 0] [1, 1] [] (eL L) default rfl rfl (by decide)

private theorem step_fr_z00_raw (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) :
    (oldEvalCfg (mkOldSys .FR L ((.Z00, d) :: rest))) [tm]⊢^{2} oldEvalCfg
      (mkOldSys .BR (pushO1 1 L) rest) := by
  rw [oldEvalCfg_mk_fr, oldEvalCfg_mk_br, eR_f, eL_pushO1 1 L]
  exact chk 2 5 1 [] [0, 0] [1, 1] [] (eL L) (eR_old rest) rfl rfl (by decide)

private theorem step_fr_w001_raw (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) :
    (oldEvalCfg (mkOldSys .FR L ((.W001, d) :: rest))) [tm]⊢^{3}
      oldEvalCfg (mkOldSys .ER (pushO1 2 L) (peelW001 d rest)) := by
  rw [oldEvalCfg_mk_fr, oldEvalCfg_mk_er, ← eR_peelW001 d rest, eL_pushO1 2 L]
  exact chk 3 5 4 [] [0, 0, 1] [1, 1, 1] [] (eL L) (eR_old (peelW001 d rest)) rfl rfl (by decide)

private theorem step_fr_w01_raw (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) :
    (oldEvalCfg (mkOldSys .FR L ((.W01, d) :: rest))) [tm]⊢^{2} oldEvalCfg
      (mkOldSys .FR (pushO1 1 L) rest) := by
  rw [oldEvalCfg_mk_fr, oldEvalCfg_mk_fr, eR_f, eL_pushO1 1 L]
  exact chk 2 5 5 [] [0, 1] [1, 1] [] (eL L) (eR_old rest) rfl rfl (by decide)

private theorem step_br_o1_raw (d0 : ℕ) (xs : List (TokL × ℕ)) (R : List (OldTokR × ℕ))
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) :
    (oldEvalCfg (mkOldSys .BR ((.O1, d0) :: xs) R)) [tm]⊢^{d0 + 2}
      oldEvalCfg (mkOldSys .CL xs (pushZerosR d0 (pushW01Ones (peelZeroR R).1
        (peelZeroR R).2))) := by
  rw [oldEvalCfg_mk_br, oldEvalCfg_mk_cl, eR_peelZeroR hno1 hnz,
    eR_pushZerosR d0 (notHeadO1_pushW01Ones _ _) (noZ00_pushW01Ones _ (noZ00_peelZeroR hno1 hnz)),
    eR_pushW01Ones, eL_O1]
  set r := (([1] : List (Fin 2)) ^ (peelZeroR R).1) +> eR_old (peelZeroR R).2
  have h1 : (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs) {{1}}> ([0] +> r)) [tm]⊢^{1}
      ((((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs) <{{2}} ([1] +> r))) :=
    step_headRight_left rfl _ r
  have hw := walkOnesLeftC (d0 + 1) (eL xs) ([1] +> r)
  have hr_eq : (([0] : List (Fin 2)) ^ (d0 + 1)) +> ([1] +> r) =
      (([0] : List (Fin 2)) ^ d0) +> ([0] +> ((([1] : List (Fin 2)) ^ ((peelZeroR R).1 + 1)) +>
        eR_old (peelZeroR R).2)) := by
    rw [← pow_one_snoc [0] d0 ([1] +> r)]; rfl
  rw [hr_eq] at hw
  have hall := multiStep_trans h1 hw
  rwa [show 1 + (d0 + 1) = d0 + 2 by omega] at hall

theorem oldStepMacro_tm_sound :
    ∀ s s', OldValidState s → oldStepMacro s = some s' →
      OldValidState s' ∧ ∃ n, OldProgress s s' n ∧
        ((oldEvalCfg s) [tm]⊢^{n} (oldEvalCfg s')) := by
  intro s s' hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hsm ⊢
  rcases hv with ⟨hmL, hmR, haR, hvB⟩
  dsimp only [validStateBool] at hvB
  have hnzR : noZ00BeforeO1 R = true := by
    by_contra h
    have hf : noZ00BeforeO1 R = false := by cases h0 : noZ00BeforeO1 R <;> simp_all
    rw [hf] at hvB; simp at hvB
  have hcoR : countO1 R ≤ 2 := by
    by_contra hgt
    rw [hnzR, decide_eq_true (show 2 < countO1 R by omega)] at hvB; simp at hvB
  rw [hnzR, decide_eq_false (show ¬ 2 < countO1 R by omega)] at hvB
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hvB
  cases L with
  | nil => nomatch hvB
  | cons f0 r0 =>
      cases r0 with
      | nil => nomatch hvB
      | cons f1 r1 =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 =>
              dsimp only at hvB
              set xs := f1 :: r1
              have hmXs : MergedRunFrames specL xs := mergedRunFrames_tail hmL
              by_cases hep : isEpL xs = true
              · rw [ite_eq_left hep] at hvB
                cases hxs : xs with
                | nil => nomatch hxs
                | cons g0 gr =>
                    rcases g0 with ⟨tg0, dg0⟩
                    cases tg0 with
                    | O1 => rw [hxs] at hvB; nomatch hvB
                    | O01 =>
                        cases dg0 with
                        | succ _ => rw [hxs] at hvB; nomatch hvB
                        | zero =>
                            cases gr with
                            | nil => rw [hxs] at hvB; nomatch hvB
                            | cons g1 gr2 =>
                                rcases g1 with ⟨tg1, d1⟩
                                cases tg1 with
                                | O01 => rw [hxs] at hvB; nomatch hvB
                                | O1 =>
                                    cases gr2 with
                                    | nil => rw [hxs] at hvB; nomatch hvB
                                    | cons g2 gr3 =>
                                        rw [hxs] at hvB
                                        change (if (!validSlStruct (g2 :: gr3)) = true then false
                                          else match (generalizing := false) m with
                                            | .ER => decide (d0 = 0) && decide (R = []) &&
                                                okErEp (d1 / 2) (compSl (g2 :: gr3))
                                                  (stackBitLen specL (g2 :: gr3)) 2
                                            | .BR => decide (d0 = 2) && decide (R = []) &&
                                                okClEp (d1 / 2) (compSl (g2 :: gr3))
                                                  (stackBitLen specL (g2 :: gr3))
                                                  [(.Z00, 0), (.W01, 0)] 2
                                            | _ => false) = true at hvB
                                        set sl := g2 :: gr3
                                        have hvSl : validSlStruct sl = true := by
                                          by_contra h
                                          have hf : validSlStruct sl = false := by
                                            cases h0 : validSlStruct sl <;> simp_all
                                          rw [hf] at hvB; simp at hvB
                                        rw [hvSl] at hvB
                                        simp only [Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte] at hvB
                                        cases m with
                                        | CL | FR => nomatch hvB
                                        | ER =>
                                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                            rcases hvB with ⟨⟨rfl, rfl⟩, hok_ep⟩
                                            unfold okErEp at hok_ep
                                            simp only [Bool.and_eq_true,
                                              decide_eq_true_eq] at hok_ep
                                            dsimp only [oldStepMacro, stepErBody] at hsm
                                            injection hsm with hs'; subst hs'
                                            have hpush : pushO1 1 ((.O1, 0) :: xs) = (.O1, 2)
                                              :: xs := rfl
                                            refine ⟨⟨mrgL_pushO1 1 hmL, trivial, trivial, ?_⟩, 2,
                                              ?_, ?_⟩
                                            · rw [hpush]; dsimp only [validStateBool]
                                              rw [show noZ00BeforeO1 [] = true from rfl,
                                                show countO1 [] = 0 from rfl,
                                                decide_eq_false (show ¬ 2 < 0 by decide)]
                                              simp only [Bool.not_true, Bool.false_or,
                                                Bool.false_eq_true,
                                                ↓reduceIte]
                                              rw [hxs]; dsimp only [sl]
                                              have hep' : isEpL ((.O01, 0) :: (.O1, d1) :: g2
                                                :: gr3) = true := by
                                                rw [← hxs]; exact hep
                                              rw [hep']
                                              simp only [↓reduceIte]
                                              rw [show validSlStruct (g2 :: gr3) = true from hvSl]
                                              simp only [Bool.not_true, Bool.false_eq_true,
                                                ↓reduceIte,
                                                decide_true, Bool.true_and]
                                              exact okClEp_mono _ _ _ _ 1 2 (by decide) hok_ep.2
                                            · apply oldProgL (by omega) (fun h => by
                                                simp [isHeadW01O1] at h) (fun h => by
                                                  simp [isHeadW001] at h) (fun _ h => by
                                                    simp [isHeadZ00] at h)
                                              · dsimp [mkOldSys]; rw [hpush, hxs]; simp [bitLenL_O1]
                                              · intro hp; nomatch hp
                                            · rw [← hxs]; exact step_er_nil_raw ((.O1, 0) :: xs)
                                        | BR =>
                                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                            rcases hvB with ⟨⟨rfl, rfl⟩, hok_cl⟩
                                            dsimp only [oldStepMacro] at hsm
                                            simp only [notHeadO1, ↓reduceIte, peelZeroR,
                                              pushW01Ones] at hsm
                                            injection hsm with hs'; subst hs'
                                            have hRcl : pushZerosR 2 [(.W01, 0)] = [(.Z00, 0),
                                              (.W01, 0)] := rfl
                                            refine ⟨⟨hmXs, mrgR_pushZerosR 2 (fun _ => rfl),
                                              ancR_pushZerosR 2 (fun h => nomatch h)
                                                (ancR_nz (t := .W01) (R := []) (by
                                                  decide) 0 trivial),
                                              ?_⟩, 4, ?_, ?_⟩
                                            · rw [hRcl, hxs]; dsimp only [validStateBool]
                                              rw [show noZ00BeforeO1 [(.Z00, 0), (.W01, 0)]
                                                = true from rfl,
                                                show countO1 [(.Z00, 0), (.W01, 0)] = 0 from rfl,
                                                decide_eq_false (show ¬ 2 < 0 by decide)]
                                              simp only [Bool.not_true, Bool.false_or,
                                                Bool.false_eq_true, ↓reduceIte]
                                              rw [← hxs, hep, hxs]; dsimp only [sl]
                                              rw [show validSlStruct (g2 :: gr3) = true from hvSl]
                                              simp only [Bool.not_true, Bool.false_eq_true,
                                                ↓reduceIte]
                                              exact hok_cl
                                            · apply oldProgR (by omega) (fun h => by
                                                simp [isHeadW01O1] at h) (fun h => by
                                                  simp [isHeadW001] at h) (fun h _ => by simp at h)
                                              · dsimp [mkOldSys]; simp [rStackBitLen]
                                              · intro _; simp [topFrameBitLen, frameBitLen, specL]
                                            · rw [← hxs]; exact step_br_o1_raw 2 xs [] rfl rfl
              · have hepF : isEpL xs = false := by cases h0 : isEpL xs <;> simp_all
                rw [hepF] at hvB
                simp only [Bool.false_eq_true, ↓reduceIte] at hvB
                have hvXs : validSlStruct xs = true := by
                  by_contra h
                  have hf : validSlStruct xs = false := by cases h0 : validSlStruct xs <;> simp_all
                  rw [hf] at hvB; simp at hvB
                rw [hvXs] at hvB
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvB
                cases m with
                | CL => nomatch hvB
                | ER =>
                    dsimp only [oldStepMacro, stepErBody] at hsm
                    cases R with
                    | nil =>
                        injection hsm with hs'; subst hs'
                        unfold okEr at hvB
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                        have hpush : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs := rfl
                        refine ⟨⟨mrgL_pushO1 1 hmL, trivial, trivial, ?_⟩, 2, ?_,
                          step_er_nil_raw ((.O1, d0) :: xs)⟩
                        · rw [hpush]
                          apply vsb_br_o1 hvXs hepF rfl (by simp [countO1])
                          unfold okBrO1
                          simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
                            decide_eq_true hvB.1.1.2, decide_eq_true hvB.1.2,
                            decide_eq_true (show 2 ≤ d0 + 2 by omega),
                            show d0 + 2 - 2 = d0 by omega]
                          exact hvB.2
                        · apply oldProgL (by omega) (fun h => by simp [isHeadW01O1] at h) (fun h =>
                            by simp [isHeadW001] at h) (fun _ h => by simp [isHeadZ00] at h)
                          · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                          · intro hp; nomatch hp
                    | cons fR rsR =>
                        rcases fR with ⟨tR, dR⟩
                        cases tR with
                        | W001 =>
                            injection hsm with hs'; subst hs'
                            unfold okEr at hvB
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                            have hpush : pushO1 (3 * dR + 2) ((.O1, d0) :: xs) =
                                (.O1, d0 + 3 * dR + 3) :: xs := rfl
                            refine ⟨⟨mrgL_pushO1 (3 * dR + 2) hmL, mrgR_tail hmR,
                              ancR_tail haR, ?_⟩, 3 * (dR + 1), ?_,
                              sweepErW001 ((.O1, d0) :: xs) dR rsR⟩
                            · rw [hpush]
                              exact vsb_er hvXs hepF (noZ00_tail hnzR) (by
                                simpa [countO1] using hcoR) hvB.2
                            · apply oldProgL (by omega) (fun h => by
                                simp [isHeadW01O1] at h) (fun _ => by omega) (fun _ h => by
                                  simp [isHeadZ00] at h)
                              · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]; omega
                              · intro _; simp [rTopBitLen, rFrameBitLen]
                        | W01 =>
                            cases rsR with
                            | cons g gs =>
                                rcases g with ⟨tg, dg⟩
                                cases tg with
                                | O1 => nomatch hsm
                                | W001 | Z00 | W01 =>
                                    injection hsm with hs'; subst hs'
                                    unfold okEr at hvB
                                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                    have hdR0 : dR = 0 := hmR.1 rfl
                                    have hpush : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs :=
                                      rfl
                                    refine ⟨⟨mrgL_pushO1 1 hmL, mrgR_tail hmR,
                                      ancR_tail haR, ?_⟩, 2, ?_,
                                      step_er_w01_raw ((.O1, d0) :: xs) dR ((_, dg) :: gs)⟩
                                    · rw [hpush]
                                      exact vsb_fr hvXs hepF (noZ00_tail hnzR)
                                        (by simpa [countO1] using hcoR) hvB.2
                                    · apply oldProgL (by omega) (fun h => by
                                        simp [isHeadW01O1] at h) (fun h => by
                                          simp [isHeadW001] at h) (fun _ h => by
                                            simp [isHeadZ00] at h)
                                      · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                                      · intro _; simp [rTopBitLen, rFrameBitLen]
                            | nil =>
                                injection hsm with hs'; subst hs'
                                unfold okEr at hvB
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                have hdR0 : dR = 0 := hmR rfl
                                have hpush : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs := rfl
                                refine ⟨⟨mrgL_pushO1 1 hmL, trivial, trivial, ?_⟩, 2, ?_,
                                  step_er_w01_raw ((.O1, d0) :: xs) dR []⟩
                                · rw [hpush]
                                  exact vsb_fr hvXs hepF rfl (by simp [countO1]) hvB.2
                                · apply oldProgL (by omega) (fun h => by
                                    simp [isHeadW01O1] at h) (fun h => by
                                      simp [isHeadW001] at h) (fun _ h => by simp [isHeadZ00] at h)
                                  · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                                  · intro _; simp [rTopBitLen, rFrameBitLen]
                        | Z00 =>
                            cases rsR with
                            | nil => nomatch hsm
                            | cons g gs =>
                                dsimp only at hsm
                                by_cases hg : g.1 = .O1
                                · rw [ite_eq_left hg] at hsm; nomatch hsm
                                · rw [ite_eq_right hg] at hsm
                                  injection hsm with hs'; subst hs'
                                  unfold okEr at hvB
                                  simp only [Bool.and_eq_true, decide_eq_true_eq,
                                    ite_eq_right hg] at hvB
                                  rcases hvB with ⟨⟨⟨_, h7⟩, hc1⟩, hok_body⟩
                                  set ex1 := (peelZeroR (g :: gs)).1
                                  set Rs1 := (peelZeroR (g :: gs)).2
                                  set R_cl := pushZerosR (d0 + 2) (pushW01Ones ex1 Rs1)
                                  have hguard : okPeelEr d0 (compSl xs) (g :: gs) ex1 = true
                                    ∧ countO1 R_cl ≤ 2 := by
                                    by_contra hgf
                                    rw [ite_eq_right hgf] at hok_body; nomatch hok_body
                                  rw [ite_eq_left hguard] at hok_body
                                  have hco_cl : countO1 R_cl ≤ 2 := hguard.2
                                  have hno1_g : notHeadO1 (g :: gs) = true := by
                                    rcases g with ⟨tg, _⟩
                                    cases tg with
                                      | O1 => exact absurd rfl hg | W001 | Z00 | W01 => rfl
                                  have hnz_g : noZ00BeforeO1 (g :: gs) = true := noZ00_tail hnzR
                                  have hm_g : MrgR (g :: gs) := mrgR_tail hmR
                                  have ha_g : AncR (g :: gs) := ancR_tail haR
                                  have hno1_Rs1 := notHeadO1_peelZeroR hm_g hno1_g hnz_g
                                  have hnz_Rs1 := noZ00_peelZeroR hno1_g hnz_g
                                  have hm_pw := mrgR_pushW01Ones ex1 (mrgR_peelZeroR hm_g) hno1_Rs1
                                  have ha_pw := ancR_pushW01Ones ex1 (ancR_peelZeroR ha_g)
                                  have hno1_pw := notHeadO1_pushW01Ones ex1 Rs1
                                  have hnz_pw := noZ00_pushW01Ones ex1 hnz_Rs1
                                  have hne_pw := pushW01Ones_ne_nil ex1 Rs1
                                  have hok_cl : okClXs (compSl xs) (stackBitLen specL xs) R_cl 2
                                    = true := by
                                    by_cases hc13 : compSl xs = 1 ∨ compSl xs = 3
                                    · have hor : (decide (compSl xs = 1) || decide (compSl xs = 3))
                                        = true := by
                                        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq];
                                        exact hc13
                                      rw [show (compSl xs = 1 || compSl xs = 3)
                                        = true from hor] at hok_body
                                      exact okClXs_mono _ _ _ 1 2 (by decide) hok_body
                                    · have hnot13 : (decide (compSl xs = 1)
                                        || decide (compSl xs = 3)) = false := by
                                        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not,
                                          decide_eq_false_iff_not];
                                        omega
                                      rw [show (compSl xs = 1 || compSl xs = 3)
                                        = false from hnot13] at hok_body
                                      simp only [Bool.false_eq_true, ↓reduceIte] at hok_body
                                      have hc5 : 5 ≤ compSl xs := by
                                        by_contra hlt; rw [dite_eq_right hlt] at hok_body;
                                        nomatch hok_body
                                      rw [dite_eq_left hc5] at hok_body
                                      have hne_cl : R_cl ≠ [] := pushZerosR_ne_nil (d0 + 2) hne_pw
                                      rcases List.exists_cons_of_ne_nil hne_cl with ⟨u, us, hus⟩
                                      have hp_cl : peelZeroR R_cl = (0,
                                        pushZerosR (d0 + 1) (pushW01Ones ex1 Rs1)) :=
                                        peelZeroR_pushZerosR_succ
                                          (d0 + 1) hm_pw ha_pw hno1_pw hnz_pw hne_pw
                                      unfold okClXs
                                      rw [decide_eq_true hco_cl, decide_eq_true h7,
                                        notHeadO1_pushZerosR _ hno1_pw, hus]
                                      simp only [Bool.true_and]
                                      rw [← hus, hp_cl]
                                      simp only [ne_eq, not_true_eq_false, ↓reduceIte,
                                        ite_eq_right (show compSl xs ≠ 1 by omega),
                                        ite_eq_right (show compSl xs ≠ 3 by omega), ite_eq_left hc5]
                                      exact hok_body
                                  refine ⟨⟨hmXs, mrgR_pushZerosR _ hm_pw,
                                    ancR_pushZerosR _ hne_pw ha_pw,
                                    vsb_cl_xs hvXs hepF (noZ00_pushZerosR _ hno1_pw hnz_pw) hco_cl
                                      hok_cl⟩,
                                    d0 + 6, ?_, step_er_z00_raw d0 xs dR g gs hno1_g hnz_g⟩
                                  apply oldProgR (by omega) (fun h => by
                                    simp [isHeadW01O1] at h) (fun h => by simp [isHeadW001] at h)
                                    (fun _ _ => by simp [topFrameBitLen, frameBitLen, specL])
                                  · dsimp [mkOldSys]
                                    rw [bitLenR_Z00, bitLenR_peelZeroR hm_g ha_g hno1_g hnz_g
                                      (fun h => by simp at h),
                                      bitLenR_pushZerosR_eq _ hm_pw ha_pw hno1_pw hnz_pw hne_pw,
                                      bitLenR_pushW01Ones]
                                    omega
                                  · intro _; simp [topFrameBitLen, frameBitLen, specL]
                        | O1 =>
                            injection hsm with hs'; subst hs'
                            unfold okEr at hvB
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                            rcases stepErO1_alg hmL hepF hvXs (noZ00_tail hnzR) hvB.2 with
                              ⟨hsR, hblL, hmLs', hvs'⟩
                            refine ⟨⟨hmLs', by rw [hsR]; exact mrgR_tail hmR,
                              by rw [hsR]; exact ancR_tail haR, hvs'⟩, dR + 1, ?_,
                              step_er_o1_raw d0 xs dR rsR⟩
                            exact oldProgL_ge1 (by omega) rfl rfl rfl rfl hblL
                              (by simp [rTopBitLen, rFrameBitLen])
                | FR =>
                    dsimp only [oldStepMacro] at hsm
                    cases R with
                    | nil =>
                        injection hsm with hs'; subst hs'
                        unfold okFr at hvB
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                        have hpush : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs := rfl
                        refine ⟨⟨mrgL_pushO1 1 hmL, trivial, trivial, ?_⟩, 2, ?_,
                          step_fr_nil_raw ((.O1, d0) :: xs)⟩
                        · rw [hpush]
                          apply vsb_br_o1 hvXs hepF rfl (by simp [countO1])
                          unfold okBrO1
                          simp only [countO1, Nat.zero_le, decide_true, notHeadO1, Bool.true_and,
                            decide_eq_true hvB.1.1.1.2, decide_eq_true hvB.1.1.2,
                            decide_eq_true (show 2 ≤ d0 + 2 by omega), show d0 + 2 - 2 = d0 by
                              omega]
                          exact hvB.2
                        · apply oldProgL (by omega) (fun h => by simp [isHeadW01O1] at h) (fun h =>
                            by simp [isHeadW001] at h) (fun _ h => by simp [isHeadZ00] at h)
                          · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                          · intro hp; nomatch hp
                    | cons fR rsR =>
                        rcases fR with ⟨tR, dR⟩
                        cases tR with
                        | O1 => nomatch hsm
                        | Z00 =>
                            injection hsm with hs'; subst hs'
                            unfold okFr at hvB
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                            have hdR0 : dR = 0 := by
                              cases rsR with
                              | nil => exact False.elim (z00_not_last haR)
                              | cons _ _ => exact hmR.1 rfl
                            have hpush : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs := rfl
                            refine ⟨⟨mrgL_pushO1 1 hmL, mrgR_tail hmR,
                              ancR_tail haR, ?_⟩, 2, ?_,
                              step_fr_z00_raw ((.O1, d0) :: xs) dR rsR⟩
                            · rw [hpush]
                              exact vsb_br_o1 hvXs hepF (noZ00_tail hnzR)
                                (by simpa [countO1] using hcoR) hvB.2
                            · apply oldProgL (by omega) (fun h => by
                                simp [isHeadW01O1] at h) (fun h => by
                                  simp [isHeadW001] at h) (fun h _ => by simp at h)
                              · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                              · intro _; simp [rTopBitLen, rFrameBitLen]
                        | W001 =>
                            injection hsm with hs'; subst hs'
                            unfold okFr at hvB
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                            have hpush : pushO1 2 ((.O1, d0) :: xs) = (.O1, d0 + 3) :: xs := rfl
                            refine ⟨⟨mrgL_pushO1 2 hmL, mrgR_peelW001 dR hmR, ancR_peelW001 dR haR,
                              ?_⟩,
                              3, ?_, step_fr_w001_raw ((.O1, d0) :: xs) dR rsR⟩
                            · rw [hpush]
                              exact vsb_er hvXs hepF (noZ00_peelW001 dR hnzR)
                                (by rw [countO1_peelW001]; simpa [countO1] using hcoR) hvB.2
                            · apply oldProgL (by omega) (fun h => by
                                simp [isHeadW01O1] at h) (fun _ => by omega) (fun h _ => by
                                  simp at h)
                              · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                              · intro ⟨_, hpop⟩
                                cases dR with
                                | zero => simp [rTopBitLen, rFrameBitLen]
                                | succ dR' =>
                                    have hl := congrArg List.length hpop
                                    simp [peelW001] at hl
                        | W01 =>
                            cases rsR with
                            | cons g gs =>
                                rcases g with ⟨tg, dg⟩
                                cases tg with
                                | O1 => nomatch hsm
                                | W001 | Z00 | W01 =>
                                    injection hsm with hs'; subst hs'
                                    unfold okFr at hvB
                                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                    have hdR0 : dR = 0 := hmR.1 rfl
                                    have hpush : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs :=
                                      rfl
                                    refine ⟨⟨mrgL_pushO1 1 hmL, mrgR_tail hmR,
                                      ancR_tail haR, ?_⟩, 2, ?_,
                                      step_fr_w01_raw ((.O1, d0) :: xs) dR ((_, dg) :: gs)⟩
                                    · rw [hpush]
                                      exact vsb_fr hvXs hepF (noZ00_tail hnzR)
                                        (by simpa [countO1] using hcoR) hvB.2
                                    · apply oldProgL (by omega) (fun h => by
                                        simp [isHeadW01O1] at h) (fun h => by
                                          simp [isHeadW001] at h) (fun _ h => by
                                            simp [isHeadZ00] at h)
                                      · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                                      · intro _; simp [rTopBitLen, rFrameBitLen]
                            | nil =>
                                injection hsm with hs'; subst hs'
                                unfold okFr at hvB
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                have hdR0 : dR = 0 := hmR rfl
                                have hpush : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs := rfl
                                refine ⟨⟨mrgL_pushO1 1 hmL, trivial, trivial, ?_⟩, 2, ?_,
                                  step_fr_w01_raw ((.O1, d0) :: xs) dR []⟩
                                · rw [hpush]
                                  exact vsb_fr hvXs hepF rfl (by simp [countO1]) hvB.2
                                · apply oldProgL (by omega) (fun h => by
                                    simp [isHeadW01O1] at h) (fun h => by
                                      simp [isHeadW001] at h) (fun _ h => by simp [isHeadZ00] at h)
                                  · dsimp [mkOldSys]; rw [hpush]; simp [bitLenL_O1]
                                  · intro _; simp [rTopBitLen, rFrameBitLen]
                | BR =>
                    dsimp only [oldStepMacro] at hsm
                    unfold okBrO1 at hvB
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                    rcases hvB with ⟨⟨⟨⟨⟨_, h7⟩, hc1⟩, hd02⟩, hno1R⟩, hok_body⟩
                    rw [ite_eq_left hno1R] at hsm
                    injection hsm with hs'; subst hs'
                    set ex := (peelZeroR R).1
                    set Rs := (peelZeroR R).2
                    set R_cl := pushZerosR d0 (pushW01Ones ex Rs)
                    have hno1_Rs := notHeadO1_peelZeroR hmR hno1R hnzR
                    have hnz_Rs := noZ00_peelZeroR hno1R hnzR
                    have hm_pw := mrgR_pushW01Ones ex (mrgR_peelZeroR hmR) hno1_Rs
                    have ha_pw := ancR_pushW01Ones ex (ancR_peelZeroR haR)
                    have hno1_pw := notHeadO1_pushW01Ones ex Rs
                    have hnz_pw := noZ00_pushW01Ones ex hnz_Rs
                    have hne_pw := pushW01Ones_ne_nil ex Rs
                    have hok_and_co : countO1 R_cl ≤ 2 ∧
                        okClXs (compSl xs) (stackBitLen specL xs) R_cl 2 = true := by
                      cases R with
                      | nil =>
                          rcases validSlStruct_props hmXs hvXs with ⟨hb_odd, hb7, hc_odd, hc_pos,
                            hcb⟩
                          set M := (stackBitLen specL xs - 1) / 2
                          have hb_eq : stackBitLen specL xs = 2 * M + 1 := by omega
                          have hM3 : 3 ≤ M := by omega
                          have hd0_eq : d0 = (d0 - 2) + 2 := by omega
                          refine ⟨by simp [R_cl, ex, Rs, peelZeroR, pushW01Ones, countO1_pushZerosR,
                            countO1], ?_⟩
                          change okClXs (compSl xs) (stackBitLen specL xs)
                            (pushZerosR d0 [(.W01, 0)]) 2 = true
                          rw [hb_eq, hd0_eq]
                          rw [hb_eq] at hok_body
                          exact okBase_sound hM3 hc_pos hc_odd hcb hok_body
                      | cons g gs =>
                          dsimp only at hok_body
                          have hguard : okPeelBr (peelZeroR (g :: gs)).1 = true ∧
                              countO1 (pushZerosR d0 (pushW01Ones (peelZeroR (g :: gs)).1
                                (peelZeroR (g :: gs)).2)) ≤ 2 := by
                            by_contra hgf
                            rw [ite_eq_right hgf] at hok_body; nomatch hok_body
                          rw [ite_eq_left hguard] at hok_body
                          have hco_cl : countO1 R_cl ≤ 2 := hguard.2
                          refine ⟨hco_cl, ?_⟩
                          by_cases hc13 : compSl xs = 1 ∨ compSl xs = 3
                          · have hor : (decide (compSl xs = 1) || decide (compSl xs = 3))
                              = true := by
                              rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hc13
                            rw [show (compSl xs = 1 || compSl xs = 3) = true from hor] at hok_body
                            exact okClXs_mono _ _ _ 1 2 (by decide) hok_body
                          · have hnot13 : (decide (compSl xs = 1) || decide (compSl xs = 3))
                              = false := by
                              rw [Bool.or_eq_false_iff, decide_eq_false_iff_not,
                                decide_eq_false_iff_not];
                              omega
                            rw [show (compSl xs = 1 || compSl xs = 3)
                              = false from hnot13] at hok_body
                            simp only [Bool.false_eq_true, ↓reduceIte] at hok_body
                            have hc5 : 5 ≤ compSl xs := by
                              by_contra hlt; rw [dite_eq_right hlt] at hok_body; nomatch hok_body
                            rw [dite_eq_left hc5, dite_eq_left hd02] at hok_body
                            have hne_cl : R_cl ≠ [] := pushZerosR_ne_nil d0 hne_pw
                            rcases List.exists_cons_of_ne_nil hne_cl with ⟨u, us, hus⟩
                            have hp_cl : peelZeroR R_cl = (0, pushZerosR (d0 - 1)
                              (pushW01Ones ex Rs)) := by
                              dsimp [R_cl]
                              rw [show d0 = (d0 - 1) + 1 by omega]
                              exact peelZeroR_pushZerosR_succ (d0 - 1) hm_pw ha_pw hno1_pw hnz_pw
                                hne_pw
                            unfold okClXs
                            rw [decide_eq_true hco_cl, decide_eq_true h7,
                              notHeadO1_pushZerosR _ hno1_pw, hus]
                            simp only [Bool.true_and]
                            rw [← hus, hp_cl]
                            simp only [ne_eq, not_true_eq_false, ↓reduceIte,
                              ite_eq_right (show compSl xs ≠ 1 by omega),
                              ite_eq_right (show compSl xs ≠ 3 by omega), ite_eq_left hc5]
                            exact hok_body
                    refine ⟨⟨hmXs, mrgR_pushZerosR d0 hm_pw, ancR_pushZerosR d0 hne_pw ha_pw,
                      vsb_cl_xs hvXs hepF (noZ00_pushZerosR d0 hno1_pw hnz_pw)
                        hok_and_co.1 hok_and_co.2⟩,
                      d0 + 2, ?_, step_br_o1_raw d0 xs R hno1R hnzR⟩
                    apply oldProgR (by omega) (fun _ => by omega) (fun _ => by omega) (fun h _ => by
                      simp at h)
                    · dsimp [mkOldSys]
                      cases R with
                      | nil => simp [rStackBitLen]
                      | cons g gs =>
                          rw [bitLenR_peelZeroR hmR haR hno1R hnzR (fun h => nomatch h),
                            bitLenR_pushZerosR_eq d0 hm_pw ha_pw hno1_pw hnz_pw hne_pw,
                            bitLenR_pushW01Ones]
                          dsimp only [ex, Rs]
                          omega
                    · intro _; simp [topFrameBitLen, frameBitLen, specL]
          | O01 =>
              dsimp only at hvB
              set xs := (.O01, d0) :: f1 :: r1
              by_cases hep : isEpL xs = true
              · rw [ite_eq_left hep] at hvB
                cases f1 with
                | mk t1 d1 =>
                    cases t1 with
                    | O01 => nomatch hvB
                    | O1 =>
                        cases r1 with
                        | nil => nomatch hvB
                        | cons f2 r2 =>
                            dsimp only at hvB
                            set sl := f2 :: r2
                            have hd0_0 : d0 = 0 := by
                              cases d0 with
                              | zero => rfl
                              | succ _ => simp [xs, isEpL] at hep
                            subst hd0_0
                            have hd1_ev : d1 % 2 = 0 := by simpa [xs, isEpL] using hep
                            have hvSl : validSlStruct sl = true := by
                              by_contra h
                              have hf : validSlStruct sl = false := by
                                cases h0 : validSlStruct sl <;> simp_all
                              rw [hf] at hvB; simp at hvB
                            rw [hvSl] at hvB
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvB
                            have hmSl := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                            cases m with
                            | ER | FR => nomatch hvB
                            | BR =>
                                have hno1R : notHeadO1 R = true := by
                                  unfold okBrEp at hvB; simp only [Bool.and_eq_true] at hvB;
                                  exact hvB.1.2
                                dsimp only [oldStepMacro] at hsm
                                rw [ite_eq_left hno1R] at hsm
                                rcases stepBrEp_alg hd1_ev hmSl hvSl hmR haR hnzR hvB with
                                  ⟨s1, hstep1, hsR, hblL, hmLs1, hmRs1, haRs1, hvs1⟩
                                rw [hstep1] at hsm; injection hsm with hs'; subst hs'
                                rcases stepBrO01_raw xs R hno1R hnzR hstep1 with ⟨n, hn8, hraw⟩
                                refine ⟨⟨hmLs1, hmRs1, haRs1, hvs1⟩, n, ?_, ?_⟩
                                · apply oldProgL (by omega) (fun _ => by omega) (fun _ => by
                                    omega) (fun h _ => by simp at h) hblL
                                  intro hp
                                  rw [hsR] at hp
                                  exact Nat.le_trans (popR_peelZeroR_le hmR hno1R hp) (by omega)
                                · rw [oldEvalCfg_mk_br]; exact hraw
                            | CL =>
                                have hno1R : notHeadO1 R = true := by
                                  unfold okClEp at hvB; simp only [Bool.and_eq_true] at hvB;
                                  exact hvB.1.2
                                dsimp only [oldStepMacro] at hsm
                                rw [ite_eq_left hno1R] at hsm
                                rcases stepClEp_alg hd1_ev hmSl hvSl hmR haR hnzR hvB with
                                  ⟨s1, hstep1, hsR, hblL, hmLs1, hvs1⟩
                                rw [hstep1] at hsm; injection hsm with hs'; subst hs'
                                rcases stepClChain_raw xs R hno1R hnzR hstep1 with ⟨n, hn7, hraw⟩
                                refine ⟨⟨hmLs1, by rw [hsR]; exact hmR, by
                                  rw [hsR]; exact haR, hvs1⟩,
                                  n, ?_, ?_⟩
                                · apply oldProgL (by omega) (fun _ => by omega) (fun _ => by
                                    omega) (fun h _ => by simp at h) hblL
                                  intro ⟨f, hpop⟩
                                  rw [hsR] at hpop
                                  have hl := congrArg List.length hpop; simp at hl
                                · rw [oldEvalCfg_mk_cl]; exact hraw
              · have hepF : isEpL xs = false := by cases h0 : isEpL xs <;> simp_all
                rw [hepF] at hvB
                simp only [Bool.false_eq_true, ↓reduceIte] at hvB
                have hvXs : validSlStruct xs = true := by
                  by_contra h
                  have hf : validSlStruct xs = false := by cases h0 : validSlStruct xs <;> simp_all
                  rw [hf] at hvB; simp at hvB
                rw [hvXs] at hvB
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvB
                cases m with
                | ER | FR => nomatch hvB
                | BR =>
                    have hno1R : notHeadO1 R = true := by
                      unfold okBrNormal at hvB; simp only [Bool.and_eq_true] at hvB; exact hvB.1.2
                    dsimp only [oldStepMacro] at hsm
                    rw [ite_eq_left hno1R] at hsm
                    rcases stepBrNormal_alg hmL hvXs hepF hmR haR hnzR hvB with
                      ⟨s1, hstep1, hsR, hblL, hmLs1, hmRs1, haRs1, hvs1⟩
                    rw [hstep1] at hsm; injection hsm with hs'; subst hs'
                    rcases stepBrO01_raw xs R hno1R hnzR hstep1 with ⟨n, hn8, hraw⟩
                    refine ⟨⟨hmLs1, hmRs1, haRs1, hvs1⟩, n, ?_, ?_⟩
                    · apply oldProgL (by omega) (fun _ => by omega) (fun _ => by
                        omega) (fun h _ => by simp at h) hblL
                      intro hp
                      rw [hsR] at hp
                      exact Nat.le_trans (popR_peelZeroR_le hmR hno1R hp) (by omega)
                    · rw [oldEvalCfg_mk_br]; exact hraw
                | CL =>
                    have hno1R : notHeadO1 R = true := by
                      unfold okClXs at hvB; simp only [Bool.and_eq_true] at hvB; exact hvB.1.2
                    dsimp only [oldStepMacro] at hsm
                    rw [ite_eq_left hno1R] at hsm
                    rcases stepClChain_alg hmL hvXs hepF hmR haR hnzR hvB with
                      ⟨s1, hstep1, hsR, _, hblL, hmLs1, hmRs1, haRs1, hvs1⟩
                    rw [hstep1] at hsm; injection hsm with hs'; subst hs'
                    rcases stepClChain_raw xs R hno1R hnzR hstep1 with ⟨n, hn7, hraw⟩
                    refine ⟨⟨hmLs1, hmRs1, haRs1, hvs1⟩, n, ?_, ?_⟩
                    · apply oldProgL (by omega) (fun _ => by omega) (fun _ => by
                        omega) (fun h _ => by simp at h) hblL
                      intro hp
                      rcases hsR with h1 | h2
                      · rcases hp with ⟨f, hpop⟩; rw [h1] at hpop
                        have hl := congrArg List.length hpop; simp at hl
                      · rw [h2] at hp
                        exact Nat.le_trans (popR_peelZeroR_le hmR hno1R hp) (by omega)
                    · rw [oldEvalCfg_mk_cl]; exact hraw

theorem oldStepMacro_tm_none_halts :
    ∀ s, OldValidState s → oldStepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((oldEvalCfg s) [tm]⊢^{n_h} cfg_h) ∧
          (step tm cfg_h).isNone := by
  intro s hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hsm ⊢
  rcases hv with ⟨hmL, hmR, haR, hvB⟩
  dsimp only [validStateBool] at hvB
  have hnzR : noZ00BeforeO1 R = true := by
    by_contra h
    have hf : noZ00BeforeO1 R = false := by cases h0 : noZ00BeforeO1 R <;> simp_all
    rw [hf] at hvB; simp at hvB
  have hcoR : countO1 R ≤ 2 := by
    by_contra hgt
    rw [hnzR, decide_eq_true (show 2 < countO1 R by omega)] at hvB; simp at hvB
  rw [hnzR, decide_eq_false (show ¬ 2 < countO1 R by omega)] at hvB
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hvB
  -- Helper: from `q ∈ {4, 5}` reading `(.W01, d) :: (.O1, d2) :: r2`, halt in 2 raw steps!
  have hhalt_w01_o1 : ∀ (q : Fin 6), (q = 4 ∨ q = 5) → ∀ d d2 r2,
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧
        (((eL L) {{q}}> (eR_old ((.W01, d) :: (.O1, d2) :: r2))) [tm]⊢^{n_h} cfg_h) ∧
        (step tm cfg_h).isNone := by
    intro q hq d d2 r2
    rw [eR_f (t := .W01), eR_O1]
    set r_tail := (([1] : List (Fin 2)) ^ d2) +> eR_old r2
    have hstep2 : ((eL L) {{q}}> ([0, 1] +> ([1] +> r_tail))) [tm]⊢^{2}
        (([1, 1] +> eL L) {{5}}> ([1] +> r_tail)) := by
      rcases hq with rfl | rfl
      · exact chk 2 4 5 [] [0, 1] [1, 1] [] (eL L) ([1] +> r_tail) rfl rfl (by decide)
      · exact chk 2 5 5 [] [0, 1] [1, 1] [] (eL L) ([1] +> r_tail) rfl rfl (by decide)
    refine ⟨2, ([1, 1] +> eL L) {{5}}> ([1] +> r_tail), by decide, by decide, hstep2, ?_⟩
    simp [step, tm]
  cases L with
  | nil => nomatch hvB
  | cons f0 r0 =>
      cases r0 with
      | nil => nomatch hvB
      | cons f1 r1 =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 =>
              dsimp only at hvB
              set xs := f1 :: r1
              have hmXs : MergedRunFrames specL xs := mergedRunFrames_tail hmL
              by_cases hep : isEpL xs = true
              · rw [ite_eq_left hep] at hvB
                cases hxs : xs with
                | nil => nomatch hxs
                | cons g0 gr =>
                    rcases g0 with ⟨tg0, dg0⟩
                    cases tg0 with
                    | O1 => rw [hxs] at hvB; nomatch hvB
                    | O01 =>
                        cases dg0 with
                        | succ _ => rw [hxs] at hvB; nomatch hvB
                        | zero =>
                            cases gr with
                            | nil => rw [hxs] at hvB; nomatch hvB
                            | cons g1 gr2 =>
                                rcases g1 with ⟨tg1, d1⟩
                                cases tg1 with
                                | O01 => rw [hxs] at hvB; nomatch hvB
                                | O1 =>
                                    cases gr2 with
                                    | nil => rw [hxs] at hvB; nomatch hvB
                                    | cons g2 gr3 =>
                                        rw [hxs] at hvB
                                        change (if (!validSlStruct (g2 :: gr3)) = true then false
                                          else match (generalizing := false) m with
                                            | .ER => decide (d0 = 0) && decide (R = []) &&
                                                okErEp (d1 / 2) (compSl (g2 :: gr3))
                                                  (stackBitLen specL (g2 :: gr3)) 2
                                            | .BR => decide (d0 = 2) && decide (R = []) &&
                                                okClEp (d1 / 2) (compSl (g2 :: gr3))
                                                  (stackBitLen specL (g2 :: gr3))
                                                  [(.Z00, 0), (.W01, 0)] 2
                                            | _ => false) = true at hvB
                                        set sl := g2 :: gr3
                                        have hvSl : validSlStruct sl = true := by
                                          by_contra h
                                          have hf : validSlStruct sl = false := by
                                            cases h0 : validSlStruct sl <;> simp_all
                                          rw [hf] at hvB; simp at hvB
                                        rw [hvSl] at hvB
                                        simp only [Bool.not_true, Bool.false_eq_true,
                                          ↓reduceIte] at hvB
                                        cases m with
                                        | CL | FR => nomatch hvB
                                        | ER =>
                                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                            rcases hvB with ⟨⟨_, rfl⟩, _⟩
                                            nomatch hsm
                                        | BR =>
                                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                                            rcases hvB with ⟨⟨_, rfl⟩, _⟩
                                            simp [oldStepMacro, notHeadO1] at hsm
              · have hepF : isEpL xs = false := by cases h0 : isEpL xs <;> simp_all
                rw [hepF] at hvB
                simp only [Bool.false_eq_true, ↓reduceIte] at hvB
                have hvXs : validSlStruct xs = true := by
                  by_contra h
                  have hf : validSlStruct xs = false := by cases h0 : validSlStruct xs <;> simp_all
                  rw [hf] at hvB; simp at hvB
                rw [hvXs] at hvB
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvB
                cases m with
                | CL => nomatch hvB
                | BR =>
                    have hno1R : notHeadO1 R = true := by
                      unfold okBrO1 at hvB; simp only [Bool.and_eq_true] at hvB; exact hvB.1.2
                    dsimp only [oldStepMacro] at hsm; rw [ite_eq_left hno1R] at hsm; nomatch hsm
                | ER =>
                    dsimp only [oldStepMacro, stepErBody] at hsm
                    cases R with
                    | nil => nomatch hsm
                    | cons fR rsR =>
                        rcases fR with ⟨tR, dR⟩
                        cases tR with
                        | W001 | O1 => nomatch hsm
                        | Z00 =>
                            cases rsR with
                            | nil => unfold okEr at hvB; simp at hvB
                            | cons g gs =>
                                dsimp only at hsm
                                by_cases hg : g.1 = .O1
                                · unfold okEr at hvB; simp [hg] at hvB
                                · rw [ite_eq_right hg] at hsm; nomatch hsm
                        | W01 =>
                            cases rsR with
                            | nil => nomatch hsm
                            | cons g gs =>
                                rcases g with ⟨tg, dg⟩
                                cases tg with
                                | W001 | Z00 | W01 => nomatch hsm
                                | O1 =>
                                    rw [oldEvalCfg_mk_er]
                                    exact hhalt_w01_o1 4 (Or.inl rfl) dR dg gs
                | FR =>
                    dsimp only [oldStepMacro] at hsm
                    cases R with
                    | nil => nomatch hsm
                    | cons fR rsR =>
                        rcases fR with ⟨tR, dR⟩
                        cases tR with
                        | Z00 | W001 => nomatch hsm
                        | O1 => unfold okFr at hvB; simp [notHeadO1] at hvB
                        | W01 =>
                            cases rsR with
                            | nil => nomatch hsm
                            | cons g gs =>
                                rcases g with ⟨tg, dg⟩
                                cases tg with
                                | W001 | Z00 | W01 => nomatch hsm
                                | O1 =>
                                    rw [oldEvalCfg_mk_fr]
                                    exact hhalt_w01_o1 5 (Or.inr rfl) dR dg gs
          | O01 =>
              dsimp only at hvB
              set xs := (.O01, d0) :: f1 :: r1
              by_cases hep : isEpL xs = true
              · rw [ite_eq_left hep] at hvB
                cases f1 with
                | mk t1 d1 =>
                    cases t1 with
                    | O01 => nomatch hvB
                    | O1 =>
                        cases r1 with
                        | nil => nomatch hvB
                        | cons f2 r2 =>
                            dsimp only at hvB
                            set sl := f2 :: r2
                            have hd0_0 : d0 = 0 := by
                              cases d0 with | zero => rfl | succ _ => simp [xs, isEpL] at hep
                            subst hd0_0
                            have hd1_ev : d1 % 2 = 0 := by simpa [xs, isEpL] using hep
                            have hvSl : validSlStruct sl = true := by
                              by_contra h
                              have hf : validSlStruct sl = false := by
                                cases h0 : validSlStruct sl <;> simp_all
                              rw [hf] at hvB; simp at hvB
                            rw [hvSl] at hvB
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvB
                            have hmSl := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                            cases m with
                            | ER | FR => nomatch hvB
                            | BR =>
                                have hno1R : notHeadO1 R = true := by
                                  unfold okBrEp at hvB; simp only [Bool.and_eq_true] at hvB;
                                  exact hvB.1.2
                                rcases stepBrEp_alg hd1_ev hmSl hvSl hmR haR hnzR hvB with ⟨s1,
                                  hstep1, _⟩
                                dsimp only [oldStepMacro] at hsm
                                rw [ite_eq_left hno1R, hstep1] at hsm; nomatch hsm
                            | CL =>
                                have hno1R : notHeadO1 R = true := by
                                  unfold okClEp at hvB; simp only [Bool.and_eq_true] at hvB;
                                  exact hvB.1.2
                                rcases stepClEp_alg hd1_ev hmSl hvSl hmR haR hnzR hvB with ⟨s1,
                                  hstep1, _⟩
                                dsimp only [oldStepMacro] at hsm
                                rw [ite_eq_left hno1R, hstep1] at hsm; nomatch hsm
              · have hepF : isEpL xs = false := by cases h0 : isEpL xs <;> simp_all
                rw [hepF] at hvB
                simp only [Bool.false_eq_true, ↓reduceIte] at hvB
                have hvXs : validSlStruct xs = true := by
                  by_contra h
                  have hf : validSlStruct xs = false := by cases h0 : validSlStruct xs <;> simp_all
                  rw [hf] at hvB; simp at hvB
                rw [hvXs] at hvB
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvB
                cases m with
                | ER | FR => nomatch hvB
                | BR =>
                    have hno1R : notHeadO1 R = true := by
                      unfold okBrNormal at hvB; simp only [Bool.and_eq_true] at hvB; exact hvB.1.2
                    rcases stepBrNormal_alg hmL hvXs hepF hmR haR hnzR hvB with ⟨s1, hstep1, _⟩
                    dsimp only [oldStepMacro] at hsm
                    rw [ite_eq_left hno1R, hstep1] at hsm; nomatch hsm
                | CL =>
                    have hno1R : notHeadO1 R = true := by
                      unfold okClXs at hvB; simp only [Bool.and_eq_true] at hvB; exact hvB.1.2
                    rcases stepClChain_alg hmL hvXs hepF hmR haR hnzR hvB with ⟨s1, hstep1, _⟩
                    dsimp only [oldStepMacro] at hsm
                    rw [ite_eq_left hno1R, hstep1] at hsm; nomatch hsm


-- ============================================================================
-- 11. Public 5-Token `stepMacro` Soundness & Exit-Gate Termination
-- ============================================================================

private def stripW001 : List (OldTokR × ℕ) → ℕ × List (OldTokR × ℕ)
  | (.W001, d) :: r => (3 * (d + 1), r)
  | r => (0, r)

private theorem stripW001_pushW001_zero {R : List (OldTokR × ℕ)} (hm : MrgR R) :
    stripW001 (pushW001 0 R) = ((stripW001 R).1 + 3, (stripW001 R).2) := by
  cases R with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | W001 =>
          change (3 * (df + 0 + 1 + 1), rs) = (3 * (df + 1) + 3, rs)
          simp only [Prod.mk.injEq, and_true]; omega
      | Z00 | W01 | O1 => rfl

private theorem bounceTailB_R_eq (tl : List (TokL × ℕ)) (r e : ℕ) (Rs : List (OldTokR × ℕ))
    (s' : OldSys)
    (hb : bounceTailB tl r e Rs = some s') : s'.R = Rs := by
  cases tl with
  | nil =>
      dsimp only [bounceTailB] at hb; injection hb with h; subst h
      dsimp only [finishOnesB]; split_ifs <;> rfl
  | cons f r2 =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | O1 => nomatch hb
      | O01 =>
          dsimp only [bounceTailB] at hb; injection hb with h; subst h
          dsimp only [finishOnesB]; split_ifs <;> rfl

private theorem stepClO01_R_eq' (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) (s' : OldSys)
    (h : stepClO01 L R = some s') : s'.R = R := by
  cases L with
  | nil => nomatch h
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | O1 => nomatch h
      | O01 =>
          dsimp only [stepClO01] at h
          cases h1 : peelO01 d r with
          | nil => rw [h1] at h; exact bounceTailB_R_eq _ _ _ _ _ h
          | cons g gs =>
              rw [h1] at h
              rcases g with ⟨tg, dg⟩
              cases tg <;> exact bounceTailB_R_eq _ _ _ _ _ h

private theorem stepUntil_one_eq {f' : ℕ} {os os1 : OldSys} {s1 : Sys}
    (h1 : oldStepMacro os = some os1) (hf1 : fromOld os1 = some s1) :
    stepUntil (f' + 1) os = some s1 := by
  simp only [stepUntil, h1, hf1]

private theorem stepUntil_two_eq {f' : ℕ} {os os1 os2 : OldSys} {s2 : Sys}
    (h1 : oldStepMacro os = some os1) (hf1 : fromOld os1 = none)
    (h2 : oldStepMacro os1 = some os2) (hf2 : fromOld os2 = some s2) :
    stepUntil (f' + 2) os = some s2 := by
  simp only [stepUntil, h1, hf1, h2, hf2]

private theorem validStateBool_er_fr_o1 {m : WordMode} (hm : m = .ER ∨ m = .FR)
    {L : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (h : validStateBool m L R = true) : ∃ d0 xs, L = (.O1, d0) :: xs := by
  cases L with
  | nil => simp [validStateBool] at h
  | cons f0 r0 =>
      cases r0 with
      | nil => simp [validStateBool] at h
      | cons f1 r1 =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 => exact ⟨d0, f1 :: r1, rfl⟩
          | O01 =>
              exfalso
              dsimp only [validStateBool] at h
              rcases hm with rfl | rfl <;> (
                by_cases h1 : (!noZ00BeforeO1 R || decide (2 < countO1 R)) = true
                · rw [ite_eq_left h1] at h; nomatch h
                · rw [ite_eq_right h1] at h
                  by_cases h2 : isEpL ((.O01, d0) :: f1 :: r1) = true
                  · rw [ite_eq_left h2] at h
                    rcases f1 with ⟨t1, d1⟩
                    cases t1 with
                    | O01 => nomatch h
                    | O1 =>
                        cases r1 with
                        | nil => nomatch h
                        | cons f2 r2 =>
                            by_cases hvs : validSlStruct (f2 :: r2) = true <;> simp [hvs] at h
                  · rw [ite_eq_right h2] at h; by_cases hvs : validSlStruct ((.O01, d0) :: f1 :: r1)
                      = true <;> simp [hvs] at h)

private theorem drain3k_iter :
    ∀ (k : ℕ) (xs : List (TokL × ℕ)) (R : List (OldTokR × ℕ)),
      MergedRunFrames specL xs → validSlStruct xs = true → isEpL xs = false →
      MrgR R → AncR R → notHeadO1 R = true → noZ00BeforeO1 R = true → R ≠ [] →
      4 * (2 ^ k - 1) + 1 ≤ compSl xs →
      ∃ steps xs', steps ≤ 4 * 2 ^ k - 2 ∧
        iterWordMacro oldStepMacro steps (mkOldSys .ER ((.O1, 0) :: xs) (pushZerosR (3 * k) R)) =
          some (mkOldSys .ER ((.O1, 3 * k + (stripW001 R).1) :: xs') (stripW001 R).2) ∧
        MergedRunFrames specL xs' ∧ validSlStruct xs' = true ∧ isEpL xs' = false ∧
        compSl xs' = compSl xs - 4 * (2 ^ k - 1)
  | 0, xs, R, hmL, hvL, hepL, _, _, _, _, _, _ => by
      cases R with
      | nil => exact ⟨0, xs, by decide, rfl, hmL, hvL, hepL, by simp⟩
      | cons f rs =>
          rcases f with ⟨tf, df⟩
          cases tf with
          | W001 =>
              refine ⟨1, xs, by decide, ?_, hmL, hvL, hepL, by simp⟩
              simp only [Nat.mul_zero, pushZerosR, prependZ00, Nat.zero_mod, Nat.zero_div,
                show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, iterWordMacro, oldStepMacro, stepErBody,
                pushO1, pushRun, stripW001, Nat.zero_add]
              have h1 : 3 * df + 2 + 1 = 3 * (df + 1) := by omega
              rw [h1]
          | Z00 | W01 | O1 =>
              exact ⟨0, xs, by decide, rfl, hmL, hvL, hepL, by simp⟩
  | k + 1, xs, R, hmL, hvL, hepL, hmR, haR, hno1R, hnzR, hneR, hc => by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hsplit1 : pushZerosR (3 * (k + 1)) R = pushZerosR (3 * k) (pushZerosR 3 R) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by omega,
          pushZerosR_add (3 * k) 3 hmR haR hno1R hnzR hneR]
      rw [hsplit1]
      have hck : 4 * (2 ^ k - 1) + 1 ≤ compSl xs := by rw [Nat.pow_succ] at hc; omega
      rcases drain3k_iter k xs (pushZerosR 3 R) hmL hvL hepL
        (mrgR_pushZerosR 3 hmR) (ancR_pushZerosR 3 hneR haR)
        (notHeadO1_pushZerosR 3 hno1R) (noZ00_pushZerosR 3 hno1R hnzR)
        (pushZerosR_ne_nil 3 hneR) hck with
        ⟨t1, xs1, ht1, hit1, hm1, hv1, hep1, hcs1⟩
      have hp3 : pushZerosR 3 R = (.Z00, 0) :: bumpZeroR R := rfl
      have hstrip3 : stripW001 (pushZerosR 3 R) = (0, (.Z00, 0) :: bumpZeroR R) := rfl
      rw [hstrip3] at hit1
      dsimp only [Nat.add_zero] at hit1
      have hbnne : bumpZeroR R ≠ [] := bumpZeroR_ne_nil hneR
      rcases List.exists_cons_of_ne_nil hbnne with ⟨g, gs, hbg⟩
      have hgno1 : g.1 ≠ .O1 := by
        have h := notHeadO1_bumpZeroR hno1R
        rw [hbg] at h; rcases g with ⟨tg, dg⟩
        cases tg with | O1 => nomatch h | Z00 | W01 | W001 => intro hc'; nomatch hc'
      have hpb : peelZeroR (g :: gs) = (0, R) := by
        rw [← hbg]; exact peelZeroR_bumpZeroR hmR haR hno1R hnzR hneR
      have hstep_er : oldStepMacro (mkOldSys .ER ((.O1, 3 * k) :: xs1) ((.Z00, 0) :: bumpZeroR R)) =
          some (mkOldSys .CL xs1 (pushZerosR (3 * k + 2) ((.W01, 0) :: R))) := by
        rw [hbg]; dsimp only [oldStepMacro, stepErBody]
        rw [ite_eq_right hgno1, hpb]; rfl
      have hmW1 : MrgR ((.W01, 0) :: R) := mrgR_cons_fixed rfl hmR
      have haW1 : AncR ((.W01, 0) :: R) := ancR_nz (by decide) 0 haR
      have hnzW1 : noZ00BeforeO1 ((.W01, 0) :: R) = true := hnzR
      have hpeel_cl : peelZeroR (pushZerosR (3 * k + 2) ((.W01, 0) :: R)) =
          (0, pushZerosR (3 * k) (pushW001 0 R)) := by
        rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega,
          peelZeroR_pushZerosR_succ (3 * k + 1) hmW1 haW1 rfl hnzW1 (fun h => nomatch h),
          pushZerosR_add (3 * k) 1 hmW1 haW1 rfl hnzW1 (fun h => nomatch h)]
        rfl
      have hno1_cl : notHeadO1 (pushZerosR (3 * k + 2) ((.W01, 0) :: R)) = true :=
        notHeadO1_pushZerosR _ rfl
      have hcs1_5 : 5 ≤ compSl xs1 := by rw [hcs1]; rw [Nat.pow_succ] at hc; omega
      rcases stepClChain_ge5 hm1 hv1 hep1 hcs1_5 hno1_cl (by rw [hpeel_cl]) with
        ⟨xs2, hstep_cl, hm2, hep2, hv2, hcs2⟩
      rw [hpeel_cl] at hstep_cl
      have hxs1_o01 : ∃ d1 r1, xs1 = (.O01, d1) :: r1 := by
        cases xs1 with
        | nil => nomatch hv1
        | cons f r =>
            rcases f with ⟨t, d⟩; cases t with | O1 => nomatch hv1 | O01 => exact ⟨d, r, rfl⟩
      rcases hxs1_o01 with ⟨d1, r1, hxs1_eq⟩
      have hstep_cl' : oldStepMacro (mkOldSys .CL xs1 (pushZerosR (3 * k + 2) ((.W01, 0) :: R))) =
          some (mkOldSys .ER ((.O1, 0) :: xs2) (pushZerosR (3 * k) (pushW001 0 R))) := by
        rw [hxs1_eq]; dsimp only [oldStepMacro]; rw [ite_eq_left hno1_cl, ← hxs1_eq]; exact hstep_cl
      have hno1_w : notHeadO1 (pushW001 0 R) = true := by
        cases R with | nil => rfl | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> rfl
      have hcs2_ge : 4 * (2 ^ k - 1) + 1 ≤ compSl xs2 := by
        rw [hcs2, hcs1]; rw [Nat.pow_succ] at hc; omega
      rcases drain3k_iter k xs2 (pushW001 0 R) hm2 hv2 hep2
        (mrgR_pushW001 0 hmR) (ancR_pushW001 0 haR)
        hno1_w (noZ00_pushW001 0 hnzR) (pushRun_ne_nil .W001 0 R) hcs2_ge with
        ⟨t2, xs3, ht2, hit2, hm3, hv3, hep3, hcs3⟩
      rw [stripW001_pushW001_zero hmR] at hit2
      have hd_eq : 3 * k + ((stripW001 R).1 + 3) = 3 * (k + 1) + (stripW001 R).1 := by omega
      rw [hd_eq] at hit2
      have htot : iterWordMacro oldStepMacro (t1 + 1 + 1 + t2)
          (mkOldSys .ER ((.O1, 0) :: xs) (pushZerosR (3 * k) (pushZerosR 3 R))) =
          some (mkOldSys .ER ((.O1, 3 * (k + 1) + (stripW001 R).1) :: xs3) (stripW001 R).2) := by
        have h1s : iterWordMacro oldStepMacro 1
            (mkOldSys .ER ((.O1, 3 * k) :: xs1) ((.Z00, 0) :: bumpZeroR R)) =
            some (mkOldSys .CL xs1 (pushZerosR (3 * k + 2) ((.W01, 0) :: R))) := by
          simp only [iterWordMacro, hstep_er]
        have h2s : iterWordMacro oldStepMacro 1
            (mkOldSys .CL xs1 (pushZerosR (3 * k + 2) ((.W01, 0) :: R))) =
            some (mkOldSys .ER ((.O1, 0) :: xs2) (pushZerosR (3 * k) (pushW001 0 R))) := by
          simp only [iterWordMacro, hstep_cl']
        rw [iterWordMacro_add, iterWordMacro_add, iterWordMacro_add, hit1, Option.bind_some,
          h1s, Option.bind_some, h2s, Option.bind_some]
        exact hit2
      refine ⟨t1 + 1 + 1 + t2, xs3, ?_, htot, hm3, hv3, hep3, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [hcs3, hcs2, hcs1, Nat.pow_succ]; omega

private theorem stepUntil_sound :
    ∀ (fuel : ℕ) (os : OldSys) (s' : Sys),
      OldValidState os →
      stepUntil fuel os = some s' →
      ValidState s' ∧
      (∃ os1 n1, oldStepMacro os = some os1 ∧ OldProgress os os1 n1 ∧
        ((fromOld os1 = some s' ∧ (oldEvalCfg os) [tm]⊢^{n1} (evalCfg s')) ∨
         (fromOld os1 = none ∧ ∃ n2, 1 ≤ n2 ∧ (oldEvalCfg os) [tm]⊢^{n1 + n2} (evalCfg s'))))
  | 0, _, _, _, h => nomatch h
  | fuel + 1, os, s', hv, h => by
      dsimp only [stepUntil] at h
      cases h1 : oldStepMacro os with
      | none => rw [h1] at h; nomatch h
      | some os1 =>
          rw [h1] at h; dsimp only at h
          rcases oldStepMacro_tm_sound os os1 hv h1 with ⟨hv1, n1, hp1, hr1⟩
          cases hf1 : fromOld os1 with
          | some s1 =>
              rw [hf1] at h; injection h with hs; subst hs
              have hvs' : ValidState s1 := fromOld_valid hv1 hf1
              have hev : evalCfg s1 = oldEvalCfg os1 := by
                rw [evalCfg_eq_old, toOld_fromOld hv1.2.1 hf1]
              exact ⟨hvs', os1, n1, rfl, hp1, Or.inl ⟨hf1, hev.symm ▸ hr1⟩⟩
          | none =>
              rw [hf1] at h; dsimp only at h
              rcases stepUntil_sound fuel os1 s' hv1 h with ⟨hvs', os2, n2, _, hp2, hdisj⟩
              rcases hdisj with ⟨_, hr2⟩ | ⟨_, n3, hn3, hr2⟩
              · exact ⟨hvs', os1, n1, rfl, hp1,
                  Or.inr ⟨hf1, n2, hp2.1, multiStep_trans hr1 hr2⟩⟩
              · exact ⟨hvs', os1, n1, rfl, hp1,
                  Or.inr ⟨hf1, n2 + n3, by omega, multiStep_trans hr1 hr2⟩⟩

private theorem fromOldR_toOldR :
    ∀ {R : List (TokR × ℕ)}, MergedRunFrames specR R → fromOldR (toOldR R) = some R
  | [], _ => rfl
  | (.Z00, d) :: rest, hm => by
      have hd0 : d = 0 := by cases rest with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      simp [toOldR, fromOldR, fromOldR_toOldR (mergedRunFrames_tail hm)]
  | (.W01, d) :: rest, hm => by
      have hd0 : d = 0 := by cases rest with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      have ih := fromOldR_toOldR (mergedRunFrames_tail hm)
      have hno1 := notHeadO1_toOldR rest
      dsimp only [toOldR]
      cases hr : toOldR rest with
      | nil => rw [hr] at ih; simp [fromOldR] at ih; subst ih; simp [fromOldR]
      | cons g gs =>
          rw [hr] at hno1 ih
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 => nomatch hno1
          | Z00 | W01 | W001 => simp [fromOldR, ih]
  | (.D011, d) :: rest, hm => by
      have hd0 : d = 0 := by cases rest with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      simp [toOldR, fromOldR, fromOldR_toOldR (mergedRunFrames_tail hm)]
  | (.D0011, d) :: rest, hm => by
      have hd0 : d = 0 := by cases rest with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      simp [toOldR, fromOldR, fromOldR_toOldR (mergedRunFrames_tail hm)]
  | (.W001, d) :: rest, hm => by
      have ih := fromOldR_toOldR (mergedRunFrames_tail hm)
      cases rest with
      | nil => cases d <;> simp [toOldR, pushW001, pushRun, fromOldR]
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | W001 => exact False.elim (hm.2.1 (by decide) rfl)
          | D0011 =>
              have hdg0 : dg = 0 := by
                cases gs with
                | nil => exact (mergedRunFrames_tail hm) rfl
                | cons _ _ => exact (mergedRunFrames_tail hm).1 rfl
              subst hdg0
              have ih2 := fromOldR_toOldR (mergedRunFrames_tail (mergedRunFrames_tail hm))
              simp [toOldR, pushW001, pushRun, fromOldR, ih2]
          | Z00 =>
              have hdg0 : dg = 0 := by
                cases gs with
                | nil => exact (mergedRunFrames_tail hm) rfl
                | cons _ _ => exact (mergedRunFrames_tail hm).1 rfl
              subst hdg0
              cases d <;> simp [toOldR, pushW001, pushRun, fromOldR,
                fromOldR_toOldR (mergedRunFrames_tail (mergedRunFrames_tail hm))]
          | W01 =>
              have hdg0 : dg = 0 := by
                cases gs with
                | nil => exact (mergedRunFrames_tail hm) rfl
                | cons _ _ => exact (mergedRunFrames_tail hm).1 rfl
              subst hdg0
              have ih1 := fromOldR_toOldR (mergedRunFrames_tail hm)
              have hto1 : toOldR ((.W01, 0) :: gs) = (.W01, 0) :: toOldR gs := rfl
              dsimp only [toOldR, pushW001, pushRun]
              rw [← hto1]
              change (fromOldR (toOldR ((.W01, 0) :: gs))).map ((.W001, d) :: ·) =
                some ((.W001, d) :: (.W01, 0) :: gs)
              rw [ih1]; rfl
          | D011 =>
              have hdg0 : dg = 0 := by
                cases gs with
                | nil => exact (mergedRunFrames_tail hm) rfl
                | cons _ _ => exact (mergedRunFrames_tail hm).1 rfl
              subst hdg0
              have ih2 := fromOldR_toOldR (mergedRunFrames_tail (mergedRunFrames_tail hm))
              cases d <;> simp [toOldR, pushW001, pushRun, fromOldR, ih2]

private theorem toOldR_ne_W001_O1_tail {R : List (TokR × ℕ)} (hm : MergedRunFrames specR R)
    {d : ℕ} {r2 : List (OldTokR × ℕ)} (h : toOldR R = (.W001, d) :: (.O1, 0) :: r2) :
    ∃ rest, r2 = toOldR rest ∧ MergedRunFrames specR rest ∧
      ((d = 0 ∧ R = (.D0011, 0) :: rest) ∨ (1 ≤ d ∧ R = (.W001, d - 1) :: (.D0011, 0)
        :: rest)) := by
  have hfr : fromOldR (toOldR R) = some R := fromOldR_toOldR hm
  rw [h] at hfr
  cases d with
  | zero =>
      simp only [fromOldR] at hfr
      cases hr : fromOldR r2 with
      | none => rw [hr] at hfr; nomatch hfr
      | some rest =>
          rw [hr] at hfr; injection hfr with hR; subst hR
          have hmr : MergedRunFrames specR rest := mergedRunFrames_tail hm
          have hr2 : toOldR rest = r2 := by
            have hm_all := mrgR_toOldR ((.D0011, 0) :: rest)
            rw [h] at hm_all
            exact toOldR_fromOldR (mrgR_tail (mrgR_tail hm_all)) hr
          exact ⟨rest, hr2.symm, hmr, Or.inl ⟨rfl, rfl⟩⟩
  | succ d' =>
      simp only [fromOldR] at hfr
      cases hr : fromOldR r2 with
      | none => rw [hr] at hfr; nomatch hfr
      | some rest =>
          rw [hr] at hfr; injection hfr with hR; subst hR
          have hmr : MergedRunFrames specR rest := mergedRunFrames_tail (mergedRunFrames_tail hm)
          have hr2 : toOldR rest = r2 := by
            have hm_all := mrgR_toOldR ((.W001, d') :: (.D0011, 0) :: rest)
            rw [h] at hm_all
            exact toOldR_fromOldR (mrgR_tail (mrgR_tail hm_all)) hr
          exact ⟨rest, hr2.symm, hmr, Or.inr ⟨by omega, rfl⟩⟩

private theorem oldStepMacro_fromOld_none_cases {s : Sys} {os1 : OldSys}
    (hv : ValidState s)
    (h1 : oldStepMacro (toOld s) = some os1)
    (hnone : fromOld os1 = none) :
    (∃ d0 xs d' rest, s.mode = .ER ∧ s.L = (.O1, d0) :: xs ∧
      toOldR s.R = (.W001, d') :: (.O1, 0) :: toOldR rest ∧
      os1 = mkOldSys .ER ((.O1, d0 + 3 * d' + 3) :: xs) ((.O1, 0) :: toOldR rest) ∧
      MergedRunFrames specR rest ∧
      ((d' = 0 ∧ s.R = (.D0011, 0) :: rest) ∨ (1 ≤ d' ∧ s.R = (.W001, d' - 1) :: (.D0011, 0)
        :: rest))) ∨
    (∃ d0 xs rest, s.mode = .FR ∧ s.L = (.O1, d0) :: xs ∧
      s.R = (.D0011, 0) :: rest ∧
      os1 = mkOldSys .ER ((.O1, d0 + 3) :: xs) ((.O1, 0) :: toOldR rest) ∧
      MergedRunFrames specR rest) ∨
    (∃ d0 xs, s.mode = .ER ∧ s.L = (.O1, d0) :: xs ∧
      s.R = [(.Z00, 0), (.D011, 0)] ∧
      isEpL xs = false ∧ validSlStruct xs = true ∧
      d0 % 3 = 0 ∧ 4 * (2 ^ (d0 / 3) - 1) + 7 ≤ compSl xs) := by
  rcases oldStepMacro_tm_sound (toOld s) os1 hv.2.2.2 h1 with ⟨hv1, _, _, _⟩
  have hnot_good : ¬ (notHeadO1 os1.R = true ∧ allO1Zero os1.R = true) := by
    intro ⟨hno1, hall⟩
    have hnz1 : noZ00BeforeO1 os1.R = true := by
      have hvb := hv1.2.2.2
      dsimp only [validStateBool] at hvb
      by_contra h
      have hf : noZ00BeforeO1 os1.R = false := by cases h0 : noZ00BeforeO1 os1.R <;> simp_all
      rw [hf] at hvb; simp at hvb
    rcases fromOldR_isSome os1.R hv1.2.1 hnz1 hno1 hall with ⟨r, hr⟩
    dsimp only [fromOld] at hnone; rw [hr] at hnone; nomatch hnone
  have hno1R : notHeadO1 (toOldR s.R) = true := notHeadO1_toOldR s.R
  have hnzR : noZ00BeforeO1 (toOldR s.R) = true := noZ00_toOldR s.R
  have hallR : allO1Zero (toOldR s.R) = true := allO1Zero_toOldR s.R
  have hmR : MrgR (toOldR s.R) := hv.2.2.2.2.1
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv h1 hno1R hnzR hallR hmR ⊢
  dsimp only [toOld, mkOldSys] at h1
  cases m with
  | CL =>
      dsimp only [oldStepMacro] at h1
      cases L with
      | nil => nomatch h1
      | cons f0 r0 =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 => nomatch h1
          | O01 =>
              rw [ite_eq_left hno1R] at h1
              dsimp only [stepClChain] at h1
              cases hc1 : stepClO01 ((.O01, d0) :: r0) (toOldR R) with
              | none => rw [hc1] at h1; nomatch h1
              | some s1 =>
                  rw [hc1] at h1
                  have hR1 : s1.R = toOldR R := stepClO01_R_eq' _ _ _ hc1
                  rcases s1 with ⟨m1, rL1, rR1, L1, R1⟩
                  dsimp only at hR1; subst hR1
                  cases m1 with
                  | ER | CL | FR =>
                      dsimp only at h1; injection h1 with hs; subst hs
                      exact False.elim (hnot_good ⟨hno1R, hallR⟩)
                  | BR =>
                      cases L1 with
                      | nil =>
                          dsimp only at h1; injection h1 with hs; subst hs
                          exact False.elim (hnot_good ⟨hno1R, hallR⟩)
                      | cons g0 gr0 =>
                          rcases g0 with ⟨tg0, dg0⟩
                          cases tg0 with
                          | O1 =>
                              dsimp only at h1; injection h1 with hs; subst hs
                              exact False.elim (hnot_good ⟨hno1R, hallR⟩)
                          | O01 =>
                              dsimp only at h1
                              split_ifs at h1
                              · have hR2 : os1.R = (peelZeroR (toOldR R)).2 := by
                                  have hbtR : ∀ tl r e Rs s', bounceTailB tl r e Rs = some s' → s'.R
                                    = Rs := by
                                    intro tl r e Rs s' hb
                                    cases tl with
                                    | nil =>
                                        dsimp [bounceTailB] at hb; injection hb with h; subst h;
                                          dsimp [finishOnesB]; split_ifs <;> rfl
                                    | cons f r2 =>
                                        rcases f with ⟨tf, df⟩
                                        cases tf with
                                        | O1 => nomatch hb
                                        | O01 =>
                                            dsimp [bounceTailB] at hb; injection hb with h; subst h;
                                              dsimp [finishOnesB]; split_ifs <;> rfl
                                  dsimp only [stepBrO01] at h1
                                  cases dg0 with
                                  | succ _ => exact hbtR _ _ _ _ _ h1
                                  | zero =>
                                      cases gr0 with
                                      | nil => exact hbtR _ _ _ _ _ h1
                                      | cons u _ =>
                                          rcases u with ⟨tu, _⟩; cases tu <;> exact hbtR _ _ _ _ _
                                            h1
                                exact False.elim (hnot_good ⟨hR2 ▸ notHeadO1_peelZeroR hmR hno1R
                                  hnzR,
                                  hR2 ▸ allO1Zero_peelZeroR hallR⟩)
                              · injection h1 with hs; subst hs
                                exact False.elim (hnot_good ⟨hno1R, hallR⟩)
  | BR =>
      dsimp only [oldStepMacro] at h1
      cases L with
      | nil => nomatch h1
      | cons f0 r0 =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O01 =>
              rw [ite_eq_left hno1R] at h1
              have hR2 : os1.R = (peelZeroR (toOldR R)).2 := by
                have hbtR : ∀ tl r e Rs s', bounceTailB tl r e Rs = some s' → s'.R = Rs := by
                  intro tl r e Rs s' hb
                  cases tl with
                  | nil =>
                      dsimp [bounceTailB] at hb; injection hb with h; subst h; dsimp
                        [finishOnesB]; split_ifs <;> rfl
                  | cons f r2 =>
                      rcases f with ⟨tf, df⟩
                      cases tf with
                      | O1 => nomatch hb
                      | O01 =>
                          dsimp [bounceTailB] at hb; injection hb with h; subst h; dsimp
                            [finishOnesB]; split_ifs <;> rfl
                dsimp only [stepBrO01] at h1
                cases d0 with
                | succ _ => exact hbtR _ _ _ _ _ h1
                | zero =>
                    cases r0 with
                    | nil => exact hbtR _ _ _ _ _ h1
                    | cons u _ => rcases u with ⟨tu, _⟩; cases tu <;> exact hbtR _ _ _ _ _ h1
              exact False.elim (hnot_good ⟨hR2 ▸ notHeadO1_peelZeroR hmR hno1R hnzR,
                hR2 ▸ allO1Zero_peelZeroR hallR⟩)
          | O1 =>
              dsimp only at h1
              rw [ite_eq_left hno1R] at h1; injection h1 with hs; subst hs
              have hex1 : (peelZeroR (toOldR R)).1 ≤ 1 := by
                cases hR : toOldR R with
                | nil => simp [peelZeroR]
                | cons g gs =>
                    have hvb := hv.2.2.2.2.2.2
                    dsimp only [toOld, mkOldSys, validStateBool] at hvb
                    rw [hR] at hvb
                    cases r0 with
                    | nil => simp at hvb
                    | cons f1 r1 =>
                        have hnz' := hnzR; rw [hR] at hnz'
                        simp only [hnz', Bool.not_true, Bool.false_or] at hvb
                        by_cases hco : 2 < countO1 (g :: gs)
                        · rw [decide_eq_true hco, ite_eq_left rfl] at hvb; nomatch hvb
                        · rw [decide_eq_false hco, ite_eq_right (by decide)] at hvb
                          by_cases hep : isEpL (f1 :: r1) = true
                          · rw [ite_eq_left hep] at hvb
                            cases f1 with
                            | mk t1 d1 =>
                                cases t1 with
                                | O1 => nomatch hvb
                                | O01 =>
                                    cases d1 with
                                    | succ _ => nomatch hvb
                                    | zero =>
                                        cases r1 with
                                        | nil => nomatch hvb
                                        | cons f2 r2 =>
                                            rcases f2 with ⟨t2, d2⟩
                                            cases t2 with
                                            | O01 => nomatch hvb
                                            | O1 =>
                                                cases r2 with
                                                | nil => nomatch hvb
                                                | cons f3 r3 =>
                                                    by_cases hvs : validSlStruct (f3 :: r3) = true
                                                    · simp [hvs] at hvb
                                                    · simp [hvs] at hvb
                          · have hepF : isEpL (f1 :: r1) = false := by
                              cases h0 : isEpL (f1 :: r1) <;> simp_all
                            rw [hepF, ite_eq_right (by decide)] at hvb
                            by_cases hvs : validSlStruct (f1 :: r1) = true
                            · rw [hvs] at hvb
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvb
                              unfold okBrO1 at hvb
                              simp only [Bool.and_eq_true] at hvb
                              have h2 := hvb.2
                              have hokb : okPeelBr (peelZeroR (g :: gs)).1 = true := by
                                by_contra hp
                                rw [ite_eq_right (fun h => hp h.1)] at h2; nomatch h2
                              cases hx : (peelZeroR (g :: gs)).1 with
                              | zero => omega
                              | succ k =>
                                  cases k with
                                  | zero => omega
                                  | succ _ => rw [hx] at hokb; nomatch hokb
                            · have hvf : validSlStruct (f1 :: r1) = false := by
                                cases h0 : validSlStruct (f1 :: r1) <;> simp_all
                              rw [hvf] at hvb; simp at hvb
              exact False.elim (hnot_good ⟨notHeadO1_pushZerosR _ (notHeadO1_pushW01Ones _ _),
                allO1Zero_pushZerosR _ (allO1Zero_pushW01Ones hex1 (allO1Zero_peelZeroR hallR))⟩)
  | FR =>
      dsimp only [oldStepMacro] at h1
      cases hR : toOldR R with
      | nil =>
          rw [hR] at h1; injection h1 with hs; subst hs
          exact False.elim (hnot_good ⟨rfl, rfl⟩)
      | cons fR rsR =>
          rw [hR] at h1 hno1R hnzR hallR hmR
          rcases fR with ⟨tR, dR⟩
          cases tR with
          | O1 => nomatch hno1R
          | Z00 =>
              injection h1 with hs; subst hs
              have hno1' : notHeadO1 rsR = true := by
                cases rsR with
                | nil => rfl
                | cons g _ =>
                    rcases g with ⟨tg, _⟩; cases tg with
                      | O1 => nomatch hnzR | Z00 | W01 | W001 => rfl
              exact False.elim (hnot_good ⟨hno1', hallR⟩)
          | W01 =>
              cases rsR with
              | nil =>
                  injection h1 with hs; subst hs
                  exact False.elim (hnot_good ⟨rfl, rfl⟩)
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | O1 => nomatch h1
                  | Z00 | W01 | W001 =>
                      injection h1 with hs; subst hs
                      exact False.elim (hnot_good ⟨rfl, hallR⟩)
          | W001 =>
              injection h1 with hs; subst hs
              cases dR with
              | succ d' =>
                  exact False.elim (hnot_good ⟨rfl, hallR⟩)
              | zero =>
                  dsimp only [peelW001] at hnot_good
                  cases rsR with
                  | nil => exact False.elim (hnot_good ⟨rfl, rfl⟩)
                  | cons g gs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | Z00 | W01 | W001 => exact False.elim (hnot_good ⟨rfl, hallR⟩)
                      | O1 =>
                          simp only [allO1Zero, Bool.and_eq_true, decide_eq_true_eq] at hallR
                          rcases hallR with ⟨rfl, _⟩
                          rcases toOldR_ne_W001_O1_tail hv.2.1 hR with ⟨rest, rfl, hmrest, hdisj⟩
                          rcases hdisj with ⟨_, hReq⟩ | ⟨hge1, _⟩
                          · have hL_o1 : ∃ d0 xs, L = (.O1, d0) :: xs :=
                              validStateBool_er_fr_o1 (Or.inr rfl) hv.2.2.2.2.2.2
                            rcases hL_o1 with ⟨d0, xs, rfl⟩
                            exact Or.inr (Or.inl ⟨d0, xs, rest, rfl, rfl, hReq, rfl, hmrest⟩)
                          · omega
  | ER =>
      dsimp only [oldStepMacro, stepErBody] at h1
      cases hR : toOldR R with
      | nil =>
          rw [hR] at h1; injection h1 with hs; subst hs
          exact False.elim (hnot_good ⟨rfl, rfl⟩)
      | cons fR rsR =>
          rw [hR] at h1 hno1R hnzR hallR hmR
          rcases fR with ⟨tR, dR⟩
          cases tR with
          | O1 => nomatch hno1R
          | W01 =>
              cases rsR with
              | nil =>
                  injection h1 with hs; subst hs
                  exact False.elim (hnot_good ⟨rfl, rfl⟩)
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | O1 => nomatch h1
                  | Z00 | W01 | W001 =>
                      injection h1 with hs; subst hs
                      exact False.elim (hnot_good ⟨rfl, hallR⟩)
          | W001 =>
              injection h1 with hs; subst hs
              cases rsR with
              | nil => exact False.elim (hnot_good ⟨rfl, rfl⟩)
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | Z00 | W01 | W001 => exact False.elim (hnot_good ⟨rfl, hallR⟩)
                  | O1 =>
                      simp only [allO1Zero, Bool.and_eq_true, decide_eq_true_eq] at hallR
                      rcases hallR with ⟨rfl, _⟩
                      rcases toOldR_ne_W001_O1_tail hv.2.1 hR with ⟨rest, rfl, hmrest, hdisj⟩
                      have hL_o1 : ∃ d0 xs, L = (.O1, d0) :: xs :=
                        validStateBool_er_fr_o1 (Or.inl rfl) hv.2.2.2.2.2.2
                      rcases hL_o1 with ⟨d0, xs, rfl⟩
                      have hpush : pushO1 (3 * dR + 2) ((.O1, d0) :: xs) = (.O1, d0 + 3 * dR + 3)
                        :: xs := rfl
                      exact Or.inl ⟨d0, xs, dR, rest, rfl, rfl, rfl, by rw [hpush], hmrest, hdisj⟩
          | Z00 =>
              cases L with
              | nil => nomatch h1
              | cons f0 xs =>
                  rcases f0 with ⟨t0, d0⟩
                  cases t0 with
                  | O01 => nomatch h1
                  | O1 =>
                      cases rsR with
                      | nil => nomatch h1
                      | cons g gs =>
                          dsimp only at h1
                          by_cases hg : g.1 = .O1
                          · rw [ite_eq_left hg] at h1; nomatch h1
                          · rw [ite_eq_right hg] at h1; injection h1 with hs; subst hs
                            by_cases hex1 : (peelZeroR (g :: gs)).1 ≤ 1
                            · exact False.elim (hnot_good
                                ⟨notHeadO1_pushZerosR _ (notHeadO1_pushW01Ones _ _),
                                 allO1Zero_pushZerosR _ (allO1Zero_pushW01Ones hex1
                                   (allO1Zero_peelZeroR hallR))⟩)
                            · have hvb := hv.2.2.2.2.2.2
                              dsimp only [toOld, mkOldSys, validStateBool] at hvb
                              rw [hR] at hvb
                              cases xs with
                              | nil => simp at hvb
                              | cons f1 r1 =>
                                  have hnz' := hnzR
                                  simp only [hnz', Bool.not_true, Bool.false_or] at hvb
                                  by_cases hco : 2 < countO1 ((.Z00, dR) :: g :: gs)
                                  · rw [decide_eq_true hco, ite_eq_left rfl] at hvb; nomatch hvb
                                  · rw [decide_eq_false hco, ite_eq_right (by decide)] at hvb
                                    by_cases hep : isEpL (f1 :: r1) = true
                                    · rw [ite_eq_left hep] at hvb
                                      cases f1 with
                                      | mk t1 d1 =>
                                          cases t1 with
                                          | O1 => nomatch hvb
                                          | O01 =>
                                              cases d1 with
                                              | succ _ => nomatch hvb
                                              | zero =>
                                                  cases r1 with
                                                  | nil => nomatch hvb
                                                  | cons f2 r2 =>
                                                      rcases f2 with ⟨t2, d2⟩
                                                      cases t2 with
                                                      | O01 => nomatch hvb
                                                      | O1 =>
                                                          cases r2 with
                                                          | nil => nomatch hvb
                                                          | cons f3 r3 =>
                                                              by_cases hvs : validSlStruct
                                                                (f3 :: r3) = true
                                                              · simp [hvs] at hvb
                                                              · simp [hvs] at hvb
                                    · have hepF : isEpL (f1 :: r1) = false := by
                                        cases h0 : isEpL (f1 :: r1) <;> simp_all
                                      rw [hepF, ite_eq_right (by decide)] at hvb
                                      have hvXs : validSlStruct (f1 :: r1) = true := by
                                        by_contra hv'
                                        have hvf : validSlStruct (f1 :: r1) = false := by
                                          cases h0 : validSlStruct (f1 :: r1) <;> simp_all
                                        rw [hvf] at hvb; simp at hvb
                                      rw [hvXs] at hvb
                                      simp only [Bool.not_true, Bool.false_eq_true,
                                        ↓reduceIte] at hvb
                                      unfold okEr at hvb
                                      simp only [Bool.and_eq_true, ite_eq_right hg] at hvb
                                      have h2 := hvb.2
                                      have hokp : okPeelEr d0 (compSl (f1 :: r1)) (g :: gs)
                                        (peelZeroR (g :: gs)).1 = true := by
                                        by_contra hp
                                        rw [ite_eq_right (fun h => hp h.1)] at h2; nomatch h2
                                      cases hpx : (peelZeroR (g :: gs)).1 with
                                      | zero => omega
                                      | succ px =>
                                          cases px with
                                          | zero => omega
                                          | succ px' =>
                                              rw [hpx] at hokp
                                              simp only [okPeelEr, Bool.and_eq_true,
                                                decide_eq_true_eq] at hokp
                                              rcases hokp with ⟨⟨hggs, hmod3⟩, hcomp⟩
                                              have hdR0 : dR = 0 := hmR.1 rfl
                                              subst hdR0
                                              rw [hggs] at hR
                                              have hReq : R = [(.Z00, 0), (.D011, 0)] := by
                                                have hfr := fromOldR_toOldR hv.2.1
                                                rw [hR] at hfr
                                                simp [fromOldR] at hfr
                                                exact hfr.symm
                                              exact Or.inr (Or.inr ⟨d0, f1 :: r1, rfl, rfl, hReq,
                                                hepF, hvXs, hmod3, hcomp⟩)

private theorem fuel_ge2 (s : Sys) :
    ∃ f', (match s.mode, s.L, s.R with
      | .ER, (.O1, d0) :: _, [(.Z00, _), (.D011, _)] => 8 * 2 ^ (d0 / 3)
      | _, _, _ => 2) = f' + 2 := by
  rcases s with ⟨m, rL, rR, L, R⟩
  dsimp only
  cases m <;> try exact ⟨0, rfl⟩
  cases L with
  | nil => exact ⟨0, rfl⟩
  | cons f0 r0 =>
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | O01 => exact ⟨0, rfl⟩
      | O1 =>
          cases R with
          | nil => exact ⟨0, rfl⟩
          | cons g0 gr =>
              rcases g0 with ⟨tg0, dg0⟩
              cases tg0 <;> try exact ⟨0, rfl⟩
              cases gr with
              | nil => exact ⟨0, rfl⟩
              | cons g1 gr1 =>
                  rcases g1 with ⟨tg1, dg1⟩
                  cases tg1 <;> try exact ⟨0, rfl⟩
                  cases gr1 with
                  | cons _ _ => exact ⟨0, rfl⟩
                  | nil =>
                      have : 1 ≤ 2 ^ (d0 / 3) := Nat.one_le_two_pow
                      exact ⟨8 * 2 ^ (d0 / 3) - 2, by dsimp only; omega⟩

theorem stepMacro_tm_sound :
    ∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [tm]⊢^{n} (evalCfg s')) := by
  intro s s' hv hsm
  dsimp only [stepMacro] at hsm
  set fuel := match s.mode, s.L, s.R with
    | .ER, (.O1, d0) :: _, [(.Z00, _), (.D011, _)] => 8 * 2 ^ (d0 / 3)
    | _, _, _ => 2
  change stepUntil fuel (toOld s) = some s' at hsm
  rcases stepUntil_sound fuel (toOld s) s' hv.2.2.2 hsm with ⟨hvs', os1, n1, h1, hp1, hdisj⟩
  have hn1_ge2 : 2 ≤ n1 := hp1.2.1 (notHeadO1_toOldR s.R)
  rcases hdisj with ⟨hf1, hr1⟩ | ⟨hf1, n2, hn2, hr12⟩
  · -- 1-step transition (`fromOld os1 = some s'`)
    refine ⟨hvs', n1, ⟨by omega, fun _ _ => hn1_ge2, fun _ _ => hn1_ge2, ?_, ?_⟩,
      (evalCfg_eq_old s).symm ▸ hr1⟩
    · intro hpopL
      have hs'L : s'.L = os1.L := by
        dsimp only [fromOld] at hf1
        cases hr : fromOldR os1.R with
        | none => rw [hr] at hf1; nomatch hf1
        | some r => rw [hr] at hf1; injection hf1 with hs; subst hs; rfl
      rw [hs'L] at hpopL
      exact hp1.2.2.2.2.2.1 hpopL
    · intro ⟨f, hpopR⟩
      rcases f with ⟨t, d⟩
      cases t with
      | Z00 =>
          have hd0 : d = 0 := by
            have hm := hv.2.1; rw [hpopR] at hm
            cases hsr : s'.R with
              | nil => rw [hsr] at hm; exact hm rfl | cons _ _ => rw [hsr] at hm; exact hm.1 rfl
          rw [hpopR, hd0]; simp [topFrameBitLen, frameBitLen, specR]; omega
      | W01 =>
          have hd0 : d = 0 := by
            have hm := hv.2.1; rw [hpopR] at hm
            cases hsr : s'.R with
              | nil => rw [hsr] at hm; exact hm rfl | cons _ _ => rw [hsr] at hm; exact hm.1 rfl
          rw [hpopR, hd0]; simp [topFrameBitLen, frameBitLen, specR]; omega
      | D011 =>
          have hd0 : d = 0 := by
            have hm := hv.2.1; rw [hpopR] at hm
            cases hsr : s'.R with
              | nil => rw [hsr] at hm; exact hm rfl | cons _ _ => rw [hsr] at hm; exact hm.1 rfl
          have hw01o1 : isHeadW01O1 (toOld s).R = true := by
            simp [toOld, mkOldSys, hpopR, toOldR, isHeadW01O1]
          have hn3 := hp1.2.2.1 hw01o1
          rw [hpopR, hd0]; simp [topFrameBitLen, frameBitLen, specR]; omega
      | D0011 =>
          have hto1 : toOld s' = os1 := toOld_fromOld (oldStepMacro_tm_sound _ _ hv.2.2.2 h1).1.2.1
            hf1
          have hos1R : os1.R = toOldR s'.R := by rw [← hto1]; rfl
          have hosR : (toOld s).R = (.W001, 0) :: (.O1, 0) :: toOldR s'.R := by
            simp [toOld, mkOldSys, hpopR, toOldR]
          -- Show `os1.R = toOldR s'.R` is impossible in 1 `oldStepMacro` step from `(.W001, 0) ::
          -- (.O1, 0) :: _`
          exfalso
          rcases s with ⟨m, rL, rR, L, R⟩
          dsimp only at hpopR hosR h1
          rw [fin0_eq rL, fin0_eq rR] at h1
          dsimp only [toOld, mkOldSys] at h1 hosR
          rw [hosR] at h1
          cases m with
          | ER =>
              dsimp only [oldStepMacro, stepErBody] at h1; injection h1 with hs; subst hs
              have hl := congrArg List.length hos1R; simp at hl
          | FR =>
              dsimp only [oldStepMacro] at h1; injection h1 with hs; subst hs
              have hl := congrArg List.length hos1R; simp [peelW001] at hl
          | BR =>
              dsimp only [oldStepMacro] at h1
              cases L with
              | nil => nomatch h1
              | cons f0 r0 =>
                  rcases f0 with ⟨t0, d0⟩
                  cases t0 with
                  | O1 =>
                      simp only [notHeadO1, ↓reduceIte] at h1; injection h1 with hs; subst hs
                      dsimp only [mkOldSys, peelZeroR, peelW001] at hos1R
                      have hge : rMeasure (toOldR s'.R) <
                          rMeasure (pushZerosR d0 (pushW01Ones 0 ((.W01, 0) :: (.O1, 0)
                            :: toOldR s'.R))) := by
                        have hle : rMeasure (pushW01Ones 0 ((.W01, 0) :: (.O1, 0) :: toOldR s'.R)) ≤
                            rMeasure (pushZerosR d0 (pushW01Ones 0
                              ((.W01, 0) :: (.O1, 0) :: toOldR s'.R))) := by
                          dsimp only [pushZerosR]; rw [rMeasure_prependZ00]
                          split_ifs
                          · simp only [pushW01Ones, bumpZeroR, pushW001, pushRun, reduceCtorEq,
                              ↓reduceIte, rMeasure];
                            omega
                          · omega
                        have hbase : rMeasure (toOldR s'.R) < rMeasure
                          (pushW01Ones 0 ((.W01, 0) :: (.O1, 0) :: toOldR s'.R)) := by
                          simp [pushW01Ones, rMeasure]; omega
                        omega
                      rw [hos1R] at hge; omega
                  | O01 =>
                      simp only [notHeadO1, ↓reduceIte] at h1
                      have hos1_eq : os1.R = (.W01, 0) :: (.O1, 0) :: toOldR s'.R := by
                        dsimp only [stepBrO01, peelZeroR, peelW001] at h1
                        cases d0 with
                        | succ _ => exact bounceTailB_R_eq _ _ _ _ _ h1
                        | zero =>
                            cases r0 with
                            | nil => exact bounceTailB_R_eq _ _ _ _ _ h1
                            | cons u _ =>
                                rcases u with ⟨tu, _⟩; cases tu <;> exact bounceTailB_R_eq _ _ _ _ _
                                  h1
                      rw [hos1R] at hos1_eq
                      have hl := congrArg List.length hos1_eq; simp at hl; omega
          | CL =>
              dsimp only [oldStepMacro] at h1
              cases L with
              | nil => nomatch h1
              | cons f0 r0 =>
                  rcases f0 with ⟨t0, d0⟩
                  cases t0 with
                  | O1 => nomatch h1
                  | O01 =>
                      simp only [notHeadO1, ↓reduceIte, stepClChain] at h1
                      cases hc1 : stepClO01 ((.O01, d0) :: r0) ((.W001, 0) :: (.O1, 0)
                        :: toOldR s'.R) with
                      | none => rw [hc1] at h1; nomatch h1
                      | some s1 =>
                          rw [hc1] at h1
                          have hR1 := stepClO01_R_eq' _ _ _ hc1
                          rcases s1 with ⟨m1, rL1, rR1, L1, R1⟩
                          dsimp only at hR1; subst hR1
                          cases m1 with
                          | ER | CL | FR =>
                              dsimp only at h1; injection h1 with hs; subst hs
                              have hl := congrArg List.length hos1R; simp at hl; omega
                          | BR =>
                              cases L1 with
                              | nil =>
                                  dsimp only at h1; injection h1 with hs; subst hs
                                  have hl := congrArg List.length hos1R; simp at hl; omega
                              | cons g0 gr0 =>
                                  rcases g0 with ⟨tg0, dg0⟩
                                  cases tg0 with
                                  | O1 =>
                                      dsimp only at h1; injection h1 with hs; subst hs
                                      have hl := congrArg List.length hos1R; simp at hl; omega
                                  | O01 =>
                                      dsimp only at h1
                                      simp only [peelZeroR, decide_true, Bool.true_and,
                                        ↓reduceIte] at h1
                                      have hos1_eq : os1.R = (.W01, 0) :: (.O1, 0)
                                        :: toOldR s'.R := by
                                        dsimp only [stepBrO01, peelZeroR, peelW001] at h1
                                        cases dg0 with
                                        | succ _ => exact bounceTailB_R_eq _ _ _ _ _ h1
                                        | zero =>
                                            cases gr0 with
                                            | nil => exact bounceTailB_R_eq _ _ _ _ _ h1
                                            | cons u _ =>
                                                rcases u with ⟨tu,
                                                  _⟩; cases tu <;> exact bounceTailB_R_eq _ _ _ _ _
                                                    h1
                                      rw [hos1R] at hos1_eq
                                      have hl := congrArg List.length hos1_eq; simp at hl; omega
      | W001 =>
          have hto1 : toOld s' = os1 := toOld_fromOld (oldStepMacro_tm_sound _ _ hv.2.2.2 h1).1.2.1
            hf1
          have hos1R : os1.R = toOldR s'.R := by rw [← hto1]; rfl
          cases hsr : s'.R with
          | nil =>
              have hpopOld : PopsTop (toOld s).R os1.R := by
                refine ⟨(.W001, d), ?_⟩
                rw [hos1R, hsr]; simp [toOld, mkOldSys, hpopR, hsr, toOldR, pushW001, pushRun]
              have htop := hp1.2.2.2.2.2.2 hpopOld
              have heqTop : topFrameBitLen specR s.R = rTopBitLen (toOld s).R := by
                simp [hpopR, hsr, toOld, mkOldSys, toOldR, pushW001, pushRun,
                  topFrameBitLen, frameBitLen, specR, rTopBitLen, rFrameBitLen]
              omega
          | cons g gs =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | W001 =>
                  have hm := hv.2.1; rw [hpopR, hsr] at hm
                  exact False.elim (hm.2.1 (by decide) rfl)
              | Z00 | W01 | D011 =>
                  have hpopOld : PopsTop (toOld s).R os1.R := by
                    refine ⟨(.W001, d), ?_⟩
                    rw [hos1R, hsr]
                    simp [toOld, mkOldSys, hpopR, hsr, toOldR, pushW001, pushRun]
                  have htop := hp1.2.2.2.2.2.2 hpopOld
                  have heqTop : topFrameBitLen specR s.R = rTopBitLen (toOld s).R := by
                    simp [hpopR, hsr, toOld, mkOldSys, toOldR, pushW001, pushRun,
                      topFrameBitLen, frameBitLen, specR, rTopBitLen, rFrameBitLen]
                  omega
              | D0011 =>
                  have hdg0 : dg = 0 := by
                    have hm := hvs'.2.1; rw [hsr] at hm
                    cases gs with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
                  subst hdg0
                  have hosR : (toOld s).R = (.W001, d + 1) :: (.O1, 0) :: toOldR gs := by
                    simp [toOld, mkOldSys, hpopR, hsr, toOldR, pushW001, pushRun]
                  have hos1R' : os1.R = (.W001, 0) :: (.O1, 0) :: toOldR gs := by
                    rw [hos1R, hsr]; rfl
                  -- Only `.FR` can turn `(.W001, d+1) :: _` into `(.W001, 0) :: _`, forcing `d =
                  -- 0`!
                  have hd0 : d = 0 := by
                    rcases s with ⟨m, rL, rR, L, R⟩
                    dsimp only at hpopR hosR h1
                    rw [fin0_eq rL, fin0_eq rR] at h1
                    dsimp only [toOld, mkOldSys] at h1 hosR
                    rw [hosR] at h1
                    cases m with
                    | FR =>
                        dsimp only [oldStepMacro, peelW001] at h1; injection h1 with hs; subst hs
                        simp at hos1R'; exact hos1R'
                    | ER =>
                        dsimp only [oldStepMacro, stepErBody] at h1; injection h1 with hs; subst hs
                        have hl := congrArg List.length hos1R'; simp at hl
                    | BR =>
                        dsimp only [oldStepMacro] at h1
                        cases L with
                        | nil => nomatch h1
                        | cons f0 r0 =>
                            rcases f0 with ⟨t0, d0⟩
                            cases t0 with
                            | O1 =>
                                simp only [notHeadO1, ↓reduceIte] at h1; injection h1 with hs;
                                subst hs
                                dsimp only [mkOldSys, peelZeroR, pushW01Ones] at hos1R'
                                exfalso
                                have hne : pushZerosR d0 ((.W01, 0) :: (.W01, 0)
                                  :: peelW001 (d + 1) ((.O1, 0) :: toOldR gs)) ≠
                                    (.W001, 0) :: (.O1, 0) :: toOldR gs := by
                                  intro heq
                                  have hlen := congrArg List.length heq
                                  dsimp only [pushZerosR] at hlen
                                  have hlt : (toOldR gs).length + 2 < (prependZ00 (d0 / 2)
                                      (if d0 % 2 = 1 then bumpZeroR
                                        ((.W01, 0) :: (.W01, 0) :: peelW001 (d + 1)
                                          ((.O1, 0) :: toOldR gs))
                                       else (.W01, 0) :: (.W01, 0)
                                         :: peelW001 (d + 1) ((.O1, 0) :: toOldR gs))).length := by
                                    have hpz : ∀ q (r : List (OldTokR × ℕ)),
                                      r.length ≤ (prependZ00 q r).length := by
                                      intro q; induction q with
                                        | zero => intro _; exact le_rfl
                                        | succ q ih =>
                                            intro r; simp [prependZ00]; have := ih r; omega
                                    have h1 := hpz (d0 / 2)
                                    split_ifs
                                    · have h2 := h1 (bumpZeroR ((.W01, 0) :: (.W01, 0)
                                        :: peelW001 (d + 1) ((.O1, 0) :: toOldR gs)))
                                      simp [bumpZeroR, pushW001, pushRun, peelW001] at h2 ⊢; omega
                                    · have h2 := h1 ((.W01, 0) :: (.W01, 0)
                                        :: peelW001 (d + 1) ((.O1, 0) :: toOldR gs))
                                      simp [peelW001] at h2 ⊢; omega
                                  simp at hlen; omega
                                exact hne hos1R'
                            | O01 =>
                                simp only [notHeadO1, ↓reduceIte] at h1
                                have hos1_eq : os1.R = (.W01, 0) :: (.W001, d) :: (.O1, 0)
                                  :: toOldR gs := by
                                  dsimp only [stepBrO01, peelZeroR, peelW001] at h1
                                  cases d0 with
                                  | succ _ => exact bounceTailB_R_eq _ _ _ _ _ h1
                                  | zero =>
                                      cases r0 with
                                      | nil => exact bounceTailB_R_eq _ _ _ _ _ h1
                                      | cons u _ =>
                                          rcases u with ⟨tu, _⟩; cases tu <;> exact bounceTailB_R_eq
                                            _ _ _ _ _ h1
                                rw [hos1R'] at hos1_eq; nomatch hos1_eq
                    | CL =>
                        dsimp only [oldStepMacro] at h1
                        cases L with
                        | nil => nomatch h1
                        | cons f0 r0 =>
                            rcases f0 with ⟨t0, d0⟩
                            cases t0 with
                            | O1 => nomatch h1
                            | O01 =>
                                simp only [notHeadO1, ↓reduceIte, stepClChain] at h1
                                cases hc1 : stepClO01 ((.O01, d0) :: r0)
                                  ((.W001, d + 1) :: (.O1, 0) :: toOldR gs) with
                                | none => rw [hc1] at h1; nomatch h1
                                | some s1 =>
                                    rw [hc1] at h1
                                    have hR1 := stepClO01_R_eq' _ _ _ hc1
                                    rcases s1 with ⟨m1, rL1, rR1, L1, R1⟩
                                    dsimp only at hR1; subst hR1
                                    cases m1 with
                                    | ER | CL | FR =>
                                        dsimp only at h1; injection h1 with hs; subst hs
                                        dsimp only [mkOldSys] at hos1R'; injection hos1R' with hhd _
                                        injection hhd with _ hd; omega
                                    | BR =>
                                        cases L1 with
                                        | nil =>
                                            dsimp only at h1; injection h1 with hs; subst hs
                                            dsimp only [mkOldSys] at hos1R';
                                            injection hos1R' with hhd _
                                            injection hhd with _ hd; omega
                                        | cons g0 gr0 =>
                                            rcases g0 with ⟨tg0, dg0⟩
                                            cases tg0 with
                                            | O1 =>
                                                dsimp only at h1; injection h1 with hs; subst hs
                                                dsimp only [mkOldSys] at hos1R';
                                                injection hos1R' with hhd _
                                                injection hhd with _ hd; omega
                                            | O01 =>
                                                dsimp only at h1
                                                simp only [peelZeroR, decide_true, Bool.true_and,
                                                  ↓reduceIte] at h1
                                                have hos1_eq : os1.R = (.W01, 0) :: (.W001, d)
                                                  :: (.O1, 0) :: toOldR gs := by
                                                  dsimp only [stepBrO01, peelZeroR, peelW001] at h1
                                                  cases dg0 with
                                                  | succ _ => exact bounceTailB_R_eq _ _ _ _ _ h1
                                                  | zero =>
                                                      cases gr0 with
                                                      | nil => exact bounceTailB_R_eq _ _ _ _ _ h1
                                                      | cons u _ =>
                                                          rcases u with ⟨tu,
                                                            _⟩; cases tu <;> exact bounceTailB_R_eq
                                                              _ _ _ _ _ h1
                                                rw [hos1R'] at hos1_eq; nomatch hos1_eq
                  have hn3 := hp1.2.2.2.1 (by rw [hosR]; rfl)
                  rw [hpopR, hd0]; simp [topFrameBitLen, frameBitLen, specR]; omega
  · -- Multi-step transition (`fromOld os1 = none`, total steps `n1 + n2` with `1 ≤ n2`)
    refine ⟨hvs', n1 + n2, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩,
      (evalCfg_eq_old s).symm ▸ hr12⟩
    · intro hpopL
      rcases oldStepMacro_fromOld_none_cases hv h1 hf1 with hcase1 | hcase2 | hcase3
      · rcases hcase1 with ⟨d0, xs, d', rest, hm, hL, hRold, hos1, hmrest, _⟩
        -- Step 2 computes `s'.L = pushZeroFromO1 ((.O1, d0 + 3*d' + 3) :: xs)`, strictly larger
        -- than `s.L`!
        rcases fuel_ge2 s with ⟨f', hfuel_eq⟩
        change fuel = f' + 2 at hfuel_eq
        rw [hfuel_eq] at hsm
        have hstep2 : oldStepMacro os1 =
            some (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs)) (toOldR rest)) := by
          rw [hos1]; rfl
        have hfr2 : fromOld (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs))
          (toOldR rest)) =
            some (mkSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs)) rest) := by
          simp [fromOld, fromOldR_toOldR hmrest]
        rw [stepUntil_two_eq h1 hf1 hstep2 hfr2] at hsm; injection hsm with hs'; subst hs'
        rcases hpopL with ⟨f, hpf⟩
        have hbl := congrArg (stackBitLen specL) hpf
        rw [hL] at hbl
        dsimp only [mkSys] at hbl
        rw [bitLenL_O1, stackBitLen, bitLenL_pushZeroFromO1, bitLenL_O1] at hbl
        omega
      · rcases hcase2 with ⟨d0, xs, rest, hm, hL, hR, hos1, hmrest⟩
        have hfuel_eq : fuel = 0 + 2 := by dsimp only [fuel]; rw [hm]
        rw [hfuel_eq] at hsm
        have hstep2 : oldStepMacro os1 =
            some (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3) :: xs)) (toOldR rest)) := by
          rw [hos1]; rfl
        have hfr2 : fromOld (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3) :: xs)) (toOldR rest)) =
            some (mkSys .BR (pushZeroFromO1 ((.O1, d0 + 3) :: xs)) rest) := by
          simp [fromOld, fromOldR_toOldR hmrest]
        rw [stepUntil_two_eq h1 hf1 hstep2 hfr2] at hsm; injection hsm with hs'; subst hs'
        rcases hpopL with ⟨f, hpf⟩
        have hbl := congrArg (stackBitLen specL) hpf
        rw [hL] at hbl
        dsimp only [mkSys] at hbl
        rw [bitLenL_O1, stackBitLen, bitLenL_pushZeroFromO1, bitLenL_O1] at hbl
        omega
      · rcases hcase3 with ⟨d0, xs, hm, hL, hR, _, _, _, _⟩
        have hz00 : isHeadZ00 (toOld s).R = true := by simp [toOld, mkOldSys, hR, toOldR, isHeadZ00]
        have h5 : topFrameBitLen specL s.L ≤ n1 := hp1.2.2.2.2.1 hm hz00
        omega
    · intro hpopR
      rcases oldStepMacro_fromOld_none_cases hv h1 hf1 with hcase1 | hcase2 | hcase3
      · rcases hcase1 with ⟨d0, xs, d', rest, hm, hL, hRold, hos1, hmrest, hdisjR⟩
        rcases fuel_ge2 s with ⟨f', hfuel_eq⟩
        change fuel = f' + 2 at hfuel_eq
        rw [hfuel_eq] at hsm
        have hstep2 : oldStepMacro os1 =
            some (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs)) (toOldR rest)) := by
          rw [hos1]; rfl
        have hfr2 : fromOld (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs))
          (toOldR rest)) =
            some (mkSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs)) rest) := by
          simp [fromOld, fromOldR_toOldR hmrest]
        rw [stepUntil_two_eq h1 hf1 hstep2 hfr2] at hsm; injection hsm with hs'; subst hs'
        rcases hdisjR with ⟨_, hReq⟩ | ⟨_, hReq⟩
        · have hn3 : 3 ≤ n1 := hp1.2.2.2.1 (by dsimp [toOld, mkOldSys]; rw [hRold]; rfl)
          rw [hReq]; simp [topFrameBitLen, frameBitLen, specR]; omega
        · rcases hpopR with ⟨f, hpf⟩
          rw [hReq] at hpf; dsimp only [mkSys] at hpf
          have hl := congrArg List.length hpf; simp at hl
      · rcases hcase2 with ⟨d0, xs, rest, hm, hL, hReq, hos1, hmrest⟩
        have hn3 : 3 ≤ n1 := hp1.2.2.2.1 (by simp [toOld, mkOldSys, hReq, toOldR, isHeadW001])
        rw [hReq]; simp [topFrameBitLen, frameBitLen, specR]; omega
      · rcases hcase3 with ⟨d0, xs, hm, hL, hReq, _, _, _, _⟩
        rw [hReq]; simp [topFrameBitLen, frameBitLen, specR]; omega

theorem stepMacro_tm_none_halts :
    ∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧
          (step tm cfg_h).isNone := by
  intro s hv hsm
  have hold_none : oldStepMacro (toOld s) = none := by
    cases h1 : oldStepMacro (toOld s) with
    | none => rfl
    | some os1 =>
        exfalso
        dsimp only [stepMacro] at hsm
        set fuel := match s.mode, s.L, s.R with
          | .ER, (.O1, d0) :: _, [(.Z00, _), (.D011, _)] => 8 * 2 ^ (d0 / 3)
          | _, _, _ => 2
        change stepUntil fuel (toOld s) = none at hsm
        have hfuel_ge2 : ∃ f', fuel = f' + 2 := fuel_ge2 s
        cases hf1 : fromOld os1 with
        | some s1 =>
            rcases hfuel_ge2 with ⟨f', hfeq⟩
            rw [hfeq, stepUntil_one_eq (f' := f' + 1) h1 hf1] at hsm; nomatch hsm
        | none =>
            rcases oldStepMacro_fromOld_none_cases hv h1 hf1 with hcase1 | hcase2 | hcase3
            · rcases hcase1 with ⟨d0, xs, d', rest, _, _, _, hos1, hmrest, _⟩
              rcases hfuel_ge2 with ⟨f', hfeq⟩
              have hstep2 : oldStepMacro os1 =
                  some (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs))
                    (toOldR rest)) := by
                rw [hos1]; rfl
              have hfr2 : fromOld (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs))
                (toOldR rest)) =
                  some (mkSys .BR (pushZeroFromO1 ((.O1, d0 + 3 * d' + 3) :: xs)) rest) := by
                simp [fromOld, fromOldR_toOldR hmrest]
              rw [hfeq, stepUntil_two_eq h1 hf1 hstep2 hfr2] at hsm; nomatch hsm
            · rcases hcase2 with ⟨d0, xs, rest, _, _, _, hos1, hmrest⟩
              rcases hfuel_ge2 with ⟨f', hfeq⟩
              have hstep2 : oldStepMacro os1 =
                  some (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3) :: xs)) (toOldR rest)) := by
                rw [hos1]; rfl
              have hfr2 : fromOld (mkOldSys .BR (pushZeroFromO1 ((.O1, d0 + 3) :: xs))
                (toOldR rest)) =
                  some (mkSys .BR (pushZeroFromO1 ((.O1, d0 + 3) :: xs)) rest) := by
                simp [fromOld, fromOldR_toOldR hmrest]
              rw [hfeq, stepUntil_two_eq h1 hf1 hstep2 hfr2] at hsm; nomatch hsm
            · rcases hcase3 with ⟨d0, xs, hm, hL, hReq, hepXs, hvXs, hmod3, hcomp⟩
              set m := d0 / 3
              have hd0_eq : d0 = 3 * m := by omega
              have hfuel_eq : fuel = 8 * 2 ^ m := by
                dsimp only [fuel]; rw [hm, hL, hReq]
              have hto_eq : toOld s = mkOldSys .ER ((.O1, 3 * m) :: xs) [(.Z00, 0), (.W01, 0),
                (.O1, 0)] := by
                dsimp only [toOld]; rw [hm, hL, hReq, hd0_eq]; rfl
              have hmXs : MergedRunFrames specL xs := by
                have h := hv.1; rw [hL] at h; exact mergedRunFrames_tail h
              have hstep1 : oldStepMacro (mkOldSys .ER ((.O1, 3 * m) :: xs) [(.Z00, 0), (.W01, 0),
                (.O1, 0)]) =
                  some (mkOldSys .CL xs (pushZerosR (3 * m + 2) [(.W01, 0), (.O1, 1)])) := rfl
              have hpeel_cl : peelZeroR (pushZerosR (3 * m + 2) [(.W01, 0), (.O1, 1)]) =
                  (0, pushZerosR (3 * m) [(.W001, 0), (.O1, 1)]) := by
                rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega,
                  peelZeroR_pushZerosR_succ (3 * m + 1) hm_w01_o1_1 ha_w01_o1_1 rfl rfl (fun h =>
                    nomatch h),
                  pushZerosR_add (3 * m) 1 hm_w01_o1_1 ha_w01_o1_1 rfl rfl (fun h => nomatch h)]
                rfl
              have hno1_cl : notHeadO1 (pushZerosR (3 * m + 2) [(.W01, 0), (.O1, 1)]) = true :=
                notHeadO1_pushZerosR _ rfl
              have hcs_5 : 5 ≤ compSl xs := by omega
              rcases stepClChain_ge5 hmXs hvXs hepXs hcs_5 hno1_cl (by rw [hpeel_cl]) with
                ⟨xs1, hcl1, hm1, hep1, hv1, hcs1⟩
              rw [hpeel_cl] at hcl1
              have hxs_o01 : ∃ d1 r1, xs = (.O01, d1) :: r1 := by
                cases xs with
                | nil => nomatch hvXs
                | cons f r =>
                    rcases f with ⟨t, d⟩; cases t with
                      | O1 => nomatch hvXs | O01 => exact ⟨d, r, rfl⟩
              rcases hxs_o01 with ⟨d1, r1, hxs_eq⟩
              have hstep2 : oldStepMacro (mkOldSys .CL xs (pushZerosR (3 * m + 2) [(.W01, 0),
                (.O1, 1)])) =
                  some (mkOldSys .ER ((.O1, 0) :: xs1) (pushZerosR (3 * m) [(.W001, 0),
                    (.O1, 1)])) := by
                rw [hxs_eq]; dsimp only [oldStepMacro]; rw [ite_eq_left hno1_cl, ← hxs_eq];
                exact hcl1
              have hmW : MrgR [(.W001, 0), (.O1, 1)] :=
                mrgR_pushW001 0 (R := [(.O1, 1)]) (fun h => by simp [oldStride] at h)
              have haW : AncR [(.W001, 0), (.O1, 1)] :=
                ancR_pushW001 0 (ancR_nz (t := .O1) (R := []) (by decide) 1 trivial)
              rcases drain3k_iter m xs1 [(.W001, 0), (.O1, 1)] hm1 hv1 hep1 hmW haW rfl rfl
                (fun h => nomatch h) (by rw [hcs1]; omega) with
                ⟨steps, xs2, hsteps_le, hit_drain, _, _, _, _⟩
              dsimp only [stripW001] at hit_drain
              have hstep_last : oldStepMacro (mkOldSys .ER ((.O1, 3 * m + 3) :: xs2) [(.O1, 1)]) =
                  some (finishOnesB (pushZeroFromO1 ((.O1, 3 * m + 3) :: xs2)) 1 []) := rfl
              set os_fin := finishOnesB (pushZeroFromO1 ((.O1, 3 * m + 3) :: xs2)) 1 []
              have hos_fin_R : os_fin.R = [] := by
                dsimp only [os_fin, finishOnesB]; split_ifs <;> rfl
              have hfr_fin : fromOld os_fin = some (mkSys os_fin.mode os_fin.L []) := by
                simp [fromOld, hos_fin_R, fromOldR]
              have hit_all : iterWordMacro oldStepMacro ((steps + 2) + 1) (toOld s)
                = some os_fin := by
                have h1s : iterWordMacro oldStepMacro 1
                    (mkOldSys .ER ((.O1, 3 * m) :: xs) [(.Z00, 0), (.W01, 0), (.O1, 0)]) =
                    some (mkOldSys .CL xs (pushZerosR (3 * m + 2) [(.W01, 0), (.O1, 1)])) := by
                  simp only [iterWordMacro, hstep1]
                have h2s : iterWordMacro oldStepMacro 1
                    (mkOldSys .CL xs (pushZerosR (3 * m + 2) [(.W01, 0), (.O1, 1)])) =
                    some (mkOldSys .ER ((.O1, 0) :: xs1) (pushZerosR (3 * m) [(.W001, 0),
                      (.O1, 1)])) := by
                  simp only [iterWordMacro, hstep2]
                have hls : iterWordMacro oldStepMacro 1
                    (mkOldSys .ER ((.O1, 3 * m + 3) :: xs2) [(.O1, 1)]) = some os_fin := by
                  simp only [iterWordMacro, hstep_last]
                rw [hto_eq, show (steps + 2) + 1 = 1 + 1 + steps + 1 by omega,
                  iterWordMacro_add, iterWordMacro_add, iterWordMacro_add,
                  h1s, Option.bind_some, h2s, Option.bind_some, hit_drain, Option.bind_some]
                exact hls
              have hlt : steps + 2 < fuel := by
                rw [hfuel_eq]
                have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                omega
              have his := stepUntil_isSome_of_iter (steps + 2) fuel
                (toOld s) os_fin _ hlt hit_all hfr_fin
              rw [hsm] at his; nomatch his
  rcases oldStepMacro_tm_none_halts (toOld s) hv.2.2.2 hold_none with ⟨n_h, cfg_h, h1, h32, hr, hh⟩
  exact ⟨n_h, cfg_h, h1, h32, (evalCfg_eq_old s).symm ▸ hr, hh⟩

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH
