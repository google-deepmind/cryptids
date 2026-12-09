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
# Universal 3-Step Micro-Gadget Bisimulation Transfer: `797:`1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` → 797:`1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`

Transfers ANY `⊢⁺` transition (and halting reachability) of `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` whose endpoints have
`q ∉ {some 4, some 5}` directly to `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` via `mapCfg200To324`, in exact step count `n`
(or `1` step on halting at `(0, 1)` facing `0`). Zero `sorry`, zero `Classical.em`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD


/-- Exact state bijection `(A, B, C, D, E, F) ↦ (B, C, D, A, E, F)` between `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` and `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`. -/
def sigma200To324 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | 4 => 4
  | 5 => 5

/-- Map a `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` configuration to its synchronized `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` configuration (same tape, mapped state). -/
def mapCfg200To324 (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map sigma200To324, c.tape⟩

private theorem iter_bind_none (M : Machine (Fin 2) (Fin 6)) :
    ∀ n, (Option.bind · (step M))^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iter_bind_none M n

private theorem multiStep_succ_eq (M : Machine (Fin 2) (Fin 6)) (c : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep M c (n + 1) = (step M c).bind (fun c' => multiStep M c' n) := by
  unfold multiStep
  rw [Function.iterate_succ_apply]
  change (Option.bind · (step M))^[n] (step M c) = (step M c).bind _
  cases h : step M c with
  | none => exact iter_bind_none M n
  | some c' => rfl

private theorem multiStep_add_eq (M : Machine (Fin 2) (Fin 6)) (c c1 c2 : Cfg (Fin 2) (Fin 6))
    (m n : ℕ) (h1 : multiStep M c m = some c1) (h2 : multiStep M c1 n = some c2) :
    multiStep M c (m + n) = some c2 := by
  induction m generalizing c with
  | zero =>
    have hc : c = c1 := by simpa [multiStep] using h1
    subst hc
    simpa using h2
  | succ k ih =>
    rw [Nat.succ_add, multiStep_succ_eq]
    rw [multiStep_succ_eq] at h1
    cases hs : step M c with
    | none => rw [hs] at h1; cases h1
    | some c' =>
      rw [hs] at h1
      exact ih c' h1

private theorem multiStep_split3 (M : Machine (Fin 2) (Fin 6)) (c : Cfg (Fin 2) (Fin 6)) (k : ℕ) :
    multiStep M c (k + 3) = (multiStep M c 3).bind (fun c3 => multiStep M c3 k) := by
  unfold multiStep
  rw [Function.iterate_add_apply]
  cases h3 : (Option.bind · (step M))^[3] (some c) with
  | none => exact iter_bind_none M k
  | some c3 => rfl

private theorem step_match_non_A1 (q : Fin 6) (h : Fin 2) (l r : ListBlank (Fin 2))
    (hq5 : q ≠ 5) (hne : ¬(q = 0 ∧ h = 1)) :
    ∃ c', step tm ⟨some q, ⟨h, l, r⟩⟩ = some c' ∧
      c'.q ≠ some 5 ∧
      step tm324 (mapCfg200To324 ⟨some q, ⟨h, l, r⟩⟩) = some (mapCfg200To324 c') := by
  match q, h with
  | 0, 0 => exact ⟨_, rfl, by simp, rfl⟩
  | 0, 1 => exact absurd ⟨rfl, rfl⟩ hne
  | 1, 0 => exact ⟨_, rfl, by simp, rfl⟩
  | 1, 1 => exact ⟨_, rfl, by simp, rfl⟩
  | 2, 0 => exact ⟨_, rfl, by simp, rfl⟩
  | 2, 1 => exact ⟨_, rfl, by simp, rfl⟩
  | 3, 0 => exact ⟨_, rfl, by simp, rfl⟩
  | 3, 1 => exact ⟨_, rfl, by simp, rfl⟩
  | 4, 0 => exact ⟨_, rfl, by simp, rfl⟩
  | 4, 1 => exact ⟨_, rfl, by simp, rfl⟩
  | 5, _ => exact absurd rfl hq5

private theorem gadget3_200_324 (l r : ListBlank (Fin 2)) (hr : r.head = 1) :
    let c1 : Cfg (Fin 2) (Fin 6) := ⟨some 0, ⟨1, l, r⟩⟩
    let c3 : Cfg (Fin 2) (Fin 6) := ⟨some 0, ⟨l.head, l.tail, (1 : Fin 2) >> (0 : Fin 2) >> r.tail⟩⟩
    multiStep tm c1 3 = some c3 ∧
    multiStep tm324 (mapCfg200To324 c1) 3 = some (mapCfg200To324 c3) := by
  constructor
  · change multiStep tm ⟨some 0, ⟨1, l, r⟩⟩ (2 + 1) = _
    rw [multiStep_succ_eq]
    have s1 : step tm ⟨some 0, ⟨1, l, r⟩⟩ = some ⟨some 5, ⟨1, (1 : Fin 2) >> l, r.tail⟩⟩ := by
      simp [step, tm, Tape.write, Tape.move, hr]
    rw [s1]; dsimp only [Option.bind]
    rw [multiStep_succ_eq]
    have s2 : step tm ⟨some 5, ⟨1, (1 : Fin 2) >> l, r.tail⟩⟩ =
        some ⟨some 4, ⟨1, l, (0 : Fin 2) >> r.tail⟩⟩ := by
      simp [step, tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
    rw [s2]; dsimp only [Option.bind]
    rw [multiStep_succ_eq]
    simp [step, tm, Tape.write, Tape.move, multiStep]
  · change multiStep tm324 ⟨some 1, ⟨1, l, r⟩⟩ (2 + 1) = _
    rw [multiStep_succ_eq]
    have s1 : step tm324 ⟨some 1, ⟨1, l, r⟩⟩ = some ⟨some 5, ⟨1, (0 : Fin 2) >> l, r.tail⟩⟩ := by
      simp [step, tm324, Tape.write, Tape.move, hr]
    rw [s1]; dsimp only [Option.bind]
    rw [multiStep_succ_eq]
    have s2 : step tm324 ⟨some 5, ⟨1, (0 : Fin 2) >> l, r.tail⟩⟩ =
        some ⟨some 3, ⟨0, l, (0 : Fin 2) >> r.tail⟩⟩ := by
      simp [step, tm324, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
    rw [s2]; dsimp only [Option.bind]
    rw [multiStep_succ_eq]
    simp [step, tm324, Tape.write, Tape.move, multiStep, mapCfg200To324, sigma200To324]

/-- Universal exact-step `tm → tm324` reachability transfer for any endpoints with
`c₁.q ≠ some 5` and `c₂.q ≠ some 4 ∧ c₂.q ≠ some 5`. -/
theorem tm_multiStep_to_tm324 :
    ∀ n c₁ c₂,
      c₁.q ≠ some 5 → c₂.q ≠ some 4 → c₂.q ≠ some 5 →
      multiStep tm c₁ n = some c₂ →
      multiStep tm324 (mapCfg200To324 c₁) n = some (mapCfg200To324 c₂) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c₁ c₂ h1_5 h2_4 h2_5 hms
    cases n with
    | zero =>
      have heq : c₁ = c₂ := by simpa [multiStep] using hms
      subst heq
      rfl
    | succ k =>
      rcases c₁ with ⟨mq, T⟩
      cases mq with
      | none =>
        rw [multiStep_succ_eq] at hms
        simp [step] at hms
      | some q =>
        have hq5 : q ≠ 5 := fun h => h1_5 (congrArg some h)
        rcases T with ⟨h, l, r⟩
        have hdec : (q = 0 ∧ h = 1) ∨ ¬(q = 0 ∧ h = 1) := by
          match q, h with
          | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
          | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1
          | 4, 0 | 4, 1 | 5, 0 | 5, 1 => exact Or.inr (by decide)
        rcases hdec with ⟨rfl, rfl⟩ | hne
        · cases hr : r.head using Fin.cases with
          | zero =>
            rw [multiStep_succ_eq] at hms
            have hstep1 : step tm ⟨some 0, ⟨1, l, r⟩⟩ = some ⟨some 5, ⟨0, (1 : Fin 2) >> l, r.tail⟩⟩ := by
              simp [step, tm, Tape.write, Tape.move, hr]
            rw [hstep1] at hms
            dsimp only [Option.bind] at hms
            cases k with
            | zero =>
              have hc2 : ⟨some 5, ⟨0, (1 : Fin 2) >> l, r.tail⟩⟩ = c₂ := by simpa [multiStep] using hms
              rw [← hc2] at h2_5
              exact absurd rfl h2_5
            | succ k' =>
              rw [multiStep_succ_eq] at hms
              simp [step, tm] at hms
          | succ j =>
            have hr1 : r.head = 1 := by
              have hj : j = 0 := Fin.eq_zero j
              subst hj; exact hr
            cases k with
            | zero =>
              rw [multiStep_succ_eq] at hms
              have hstep1 : step tm ⟨some 0, ⟨1, l, r⟩⟩ = some ⟨some 5, ⟨1, (1 : Fin 2) >> l, r.tail⟩⟩ := by
                simp [step, tm, Tape.write, Tape.move, hr1]
              rw [hstep1] at hms
              have hc2 : ⟨some 5, ⟨1, (1 : Fin 2) >> l, r.tail⟩⟩ = c₂ := by simpa [multiStep] using hms
              rw [← hc2] at h2_5
              exact absurd rfl h2_5
            | succ k1 =>
              cases k1 with
              | zero =>
                have h2 : multiStep tm ⟨some 0, ⟨1, l, r⟩⟩ 2 =
                    some ⟨some 4, ⟨1, l, (0 : Fin 2) >> r.tail⟩⟩ := by
                  simp [multiStep, step, tm, Tape.write, Tape.move, hr1,
                    ListBlank.head_cons, ListBlank.tail_cons]
                rw [h2] at hms
                have hc2 : ⟨some 4, ⟨1, l, (0 : Fin 2) >> r.tail⟩⟩ = c₂ := Option.some.inj hms
                rw [← hc2] at h2_4
                exact absurd rfl h2_4
              | succ k2 =>
                obtain ⟨hg200, hg324⟩ := gadget3_200_324 l r hr1
                have hsplit := multiStep_split3 tm ⟨some 0, ⟨1, l, r⟩⟩ k2
                rw [hsplit, hg200] at hms
                have hrem : multiStep tm ⟨some 0, ⟨l.head, l.tail, (1 : Fin 2) >> (0 : Fin 2) >> r.tail⟩⟩ k2 = some c₂ := hms
                have h324_rem := ih k2 (by omega) _ c₂ (by simp) h2_4 h2_5 hrem
                have hadd := multiStep_add_eq tm324 _ _ _ 3 k2 hg324 h324_rem
                rw [show k2 + 1 + 1 + 1 = 3 + k2 by omega]
                exact hadd
        · obtain ⟨c', hs200, hc'5, hs324⟩ := step_match_non_A1 q h l r hq5 hne
          rw [multiStep_succ_eq, hs200] at hms
          rw [multiStep_succ_eq, hs324]
          exact ih k (by omega) c' c₂ hc'5 h2_4 h2_5 hms

/-- Universal `tm → tm324` halting transfer for any start with `c₁.q ≠ some 5`. -/
theorem tm_halt_to_tm324 :
    ∀ n c₁ ch,
      0 < n → c₁.q ≠ some 5 →
      multiStep tm c₁ n = some ch → (step tm ch).isNone →
      ∃ ch', ((mapCfg200To324 c₁) [tm324]⊢⁺ ch') ∧ (step tm324 ch').isNone := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c₁ ch hpos h1_5 hms hnone
    cases n with
    | zero => omega
    | succ k =>
      rcases c₁ with ⟨mq, T⟩
      cases mq with
      | none =>
        rw [multiStep_succ_eq] at hms
        simp [step] at hms
      | some q =>
        have hq5 : q ≠ 5 := fun h => h1_5 (congrArg some h)
        rcases T with ⟨h, l, r⟩
        have hdec : (q = 0 ∧ h = 1) ∨ ¬(q = 0 ∧ h = 1) := by
          match q, h with
          | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
          | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1
          | 4, 0 | 4, 1 | 5, 0 | 5, 1 => exact Or.inr (by decide)
        rcases hdec with ⟨rfl, rfl⟩ | hne
        · cases hr : r.head using Fin.cases with
          | zero =>
            refine ⟨⟨some 5, ⟨0, (0 : Fin 2) >> l, r.tail⟩⟩, ⟨1, by omega, ?_⟩, ?_⟩
            · simp [multiStep, mapCfg200To324, sigma200To324, step, tm324,
                Tape.write, Tape.move, hr]
            · simp [step, tm324]
          | succ j =>
            have hr1 : r.head = 1 := by
              have hj : j = 0 := Fin.eq_zero j
              subst hj; exact hr
            cases k with
            | zero =>
              rw [multiStep_succ_eq] at hms
              have hstep1 : step tm ⟨some 0, ⟨1, l, r⟩⟩ = some ⟨some 5, ⟨1, (1 : Fin 2) >> l, r.tail⟩⟩ := by
                simp [step, tm, Tape.write, Tape.move, hr1]
              rw [hstep1] at hms
              have hch : ⟨some 5, ⟨1, (1 : Fin 2) >> l, r.tail⟩⟩ = ch := by simpa [multiStep] using hms
              rw [← hch] at hnone
              simp [step, tm] at hnone
            | succ k1 =>
              cases k1 with
              | zero =>
                have h2 : multiStep tm ⟨some 0, ⟨1, l, r⟩⟩ 2 =
                    some ⟨some 4, ⟨1, l, (0 : Fin 2) >> r.tail⟩⟩ := by
                  simp [multiStep, step, tm, Tape.write, Tape.move, hr1,
                    ListBlank.head_cons, ListBlank.tail_cons]
                rw [h2] at hms
                have hch : ⟨some 4, ⟨1, l, (0 : Fin 2) >> r.tail⟩⟩ = ch := Option.some.inj hms
                rw [← hch] at hnone
                simp [step, tm] at hnone
              | succ k2 =>
                obtain ⟨hg200, hg324⟩ := gadget3_200_324 l r hr1
                have hsplit := multiStep_split3 tm ⟨some 0, ⟨1, l, r⟩⟩ k2
                rw [hsplit, hg200] at hms
                cases k2 with
                | zero =>
                  have hch : ⟨some 0, ⟨l.head, l.tail, (1 : Fin 2) >> (0 : Fin 2) >> r.tail⟩⟩ = ch := by
                    simpa [multiStep] using hms
                  rw [← hch] at hnone
                  cases hl : l.head using Fin.cases with
                  | zero => simp [step, tm, hl] at hnone
                  | succ j' =>
                    have hl1 : l.head = 1 := by have := Fin.eq_zero j'; subst this; exact hl
                    simp [step, tm, hl1] at hnone
                | succ k3 =>
                  obtain ⟨ch', ⟨m', hm'pos, hm'⟩, hch'none⟩ :=
                    ih (k3 + 1) (by omega) _ ch (by omega) (by simp) hms hnone
                  exact ⟨ch', ⟨3 + m', by omega, multiStep_add_eq tm324 _ _ _ 3 m' hg324 hm'⟩, hch'none⟩
        · obtain ⟨c', hs200, hc'5, hs324⟩ := step_match_non_A1 q h l r hq5 hne
          rw [multiStep_succ_eq, hs200] at hms
          cases k with
          | zero =>
            have hch : c' = ch := by simpa [multiStep] using hms
            subst hch
            refine ⟨mapCfg200To324 c', ⟨1, by omega, ?_⟩, ?_⟩
            · rw [multiStep_succ_eq, hs324]; rfl
            · rcases c' with ⟨mq', T'⟩
              cases mq' with
              | none => simp [mapCfg200To324, step]
              | some q' =>
                have hq'5 : q' ≠ 5 := fun hh => hc'5 (congrArg some hh)
                rcases T' with ⟨h', l', r'⟩
                match q', h' with
                | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
                | 3, 0 | 3, 1 | 4, 0 | 4, 1 => simp [step, tm] at hnone
                | 5, _ => exact absurd rfl hq'5
          | succ k' =>
            obtain ⟨ch', ⟨m', hm'pos, hm'⟩, hch'none⟩ :=
              ih (k' + 1) (by omega) c' ch (by omega) hc'5 hms hnone
            exact ⟨ch', ⟨m' + 1, by omega, by rw [multiStep_succ_eq, hs324]; exact hm'⟩, hch'none⟩

end BusyBeaver.M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD
