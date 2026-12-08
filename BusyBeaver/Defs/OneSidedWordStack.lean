/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs.GuardedStack

/-!
# One-Sided Word-Stack Schema (`BusyBeaver.Defs.OneSidedWordStack`)

Defines `HasOneSidedWordStackReduction`, a tightened, data-driven one-sided word-stack
reduction schema tailored for BB(6) `STACK` cryptids where:
1. **Multi-Cell Words on Both Half-Tapes**: both sides encode canonical merged word-run frames
   (`1 ≤ |word t| ≤ 8`, `stride t ≤ 8`, `1 ≤ offset t ≤ 2`, `stride = 0 → offset = 1`,
   `|word t| = 1 → 1 ≤ stride t`, mixed-symbol multi-cell tokens, `GuardedMergedFrames`,
   `NoAdjStride0`, `NoTripleCommute`, `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`,
   `GuardedAnchoredFrames`, and bilateral `GuardedCoalescedWord` + `orbit_word_sweep_{L,R}`).
2. **One-Sided Nowhere-Density + Active-Side Growth**: only the designated side
   `guard.dfa.side : StackSide` (left OR right, matching `L ∨ R`) is required to satisfy
   cylinder-exclusion `IsTrulyNowhereDenseFamily` (`int(cl(E)) = ∅`) and blank-orbit active-side
   stack growth (`2 ≤ len` and `≥ 24` bits within `≤ 16384` macro steps), while the opposite
   ("dense") half-tape may run a universal local binary representation (`ListBlank (Fin 2)`).
3. **Hard Data-Driven `ValidState` (`OneSidedWordStackGuard`, `Option B`)**: instead of an
   arbitrary propositional predicate `ValidState : ... → Prop`, state validity is fixed in the
   trusted definition to `evalOneSidedValid guard s = true`, built solely from:
   - bounded multiplicity tags `WordStackCountTag := Fin 5 × Bool` (`min d 4`, `d % 2 == 0`);
   - finite head checks (`headOkL` / `headOkR` on `take 2` tagged frames), 3-frame local sliding
     windows (`winOkL` / `winOkR`), and bottom-anchor checks (`tailOkL` / `tailOkR`);
   - at most ONE bounded DFA (`OneSidedDfaSpec`, `ndDfaStates ≤ 47`, i.e., `≤ 48` states)
     operating exclusively on `guard.dfa.side`, seeded from `(mode, dense.take 4,
         !(dense.drop 4).isEmpty)`.
     The opposite ("dense") half-tape permits ZERO DFAs and can only constrain finite local windows.

Structural parity with `HasGuardedStackReduction` is preserved across mode caps (`1..6` modes),
alphabet caps (`1..5` tokens per side), `UnifiedJBLU` + `GSFinalStepDir`, `state_eliminated`,
`step_none_halts` (`≤ 64` steps), `s_depth`, `s_sweep`, and global `evalStackCfg` injectivity.

Part of the trusted definitions re-exported by `BusyBeaver.Defs`.
-/

@[expose] public section

open Mathlib Relation Nat Turing

namespace BusyBeaver

section
universe u₁ v₁ w₁ x₁ y₁

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

/-- Bounded abstract multiplicity tag `(min d 4, decide (d % 2 = 0))` (`10` distinct values)
    visible to local window checks and the one-sided DFA guard. -/
abbrev WordStackCountTag := Fin 5 × Bool

/-- Maps an unbounded frame count `d : ℕ` to its `10`-value bounded tag. -/
def tagWordStackCount (d : ℕ) : WordStackCountTag :=
  (⟨min d 4, Nat.lt_succ_of_le (Nat.min_le_right d 4)⟩, decide (d % 2 = 0))

/-- Bounded deterministic finite automaton running over one half-tape (`ndSide`), seeded from
    `(mode, dense.take 4 mapped, !(dense.drop 4).isEmpty)`. When `topDown = true`, folds `step`
    top-to-bottom (`List.foldl`); when `topDown = false`, folds bottom-to-top (`List.foldr`)
    from state `0` and validates `(qSeed, qTop)` via `acc`. -/
structure OneSidedWordStackDfa (StackMode : Type u₁) (TokND : Type v₁)
    (TokDense : Type w₁) (ndDfaStates : ℕ) where
  topDown : Bool
  seed : StackMode → List (TokDense × WordStackCountTag) → Bool → Fin (ndDfaStates + 1)
  step : Fin (ndDfaStates + 1) → (TokND × WordStackCountTag) → Fin (ndDfaStates + 1)
  acc : Fin (ndDfaStates + 1) → Fin (ndDfaStates + 1) → Bool

/-- Evaluates a bounded one-sided DFA against `(m, nd,
    dense)` using only bounded `tagWordStackCount`
    frame summaries and at most `4` tagged head frames plus a non-empty tail bit from `dense`. -/
def evalOneSidedDfa {StackMode : Type u₁} {TokND : Type v₁} {TokDense : Type w₁} {ndDfaStates : ℕ}
    (dfa : OneSidedWordStackDfa StackMode TokND TokDense ndDfaStates)
    (m : StackMode) (nd : List (TokND × ℕ)) (dense : List (TokDense × ℕ)) : Bool :=
  let tagDense := (dense.take 4).map fun f => (f.1, tagWordStackCount f.2)
  let hasMoreDense := !(dense.drop 4).isEmpty
  let qSeed := dfa.seed m tagDense hasMoreDense
  if dfa.topDown then
    let qEnd := nd.foldl (fun q f => dfa.step q (f.1, tagWordStackCount f.2)) qSeed
    dfa.acc qSeed qEnd
  else
    let qTop := nd.foldr (fun f q => dfa.step q (f.1, tagWordStackCount f.2))
      ⟨0, Nat.zero_lt_succ ndDfaStates⟩
    dfa.acc qSeed qTop

/-- Disjoint sum selecting which half-tape (`leftSide` or `rightSide`) carries the single
    permitted bounded DFA (and cylinder-exclusion nowhere-density / blank-orbit growth). -/
inductive OneSidedDfaSpec (StackMode : Type u₁) (TokL : Type v₁)
    (TokR : Type w₁) (ndDfaStates : ℕ) where
  | leftSide : OneSidedWordStackDfa StackMode TokL TokR ndDfaStates →
      OneSidedDfaSpec StackMode TokL TokR ndDfaStates
  | rightSide : OneSidedWordStackDfa StackMode TokR TokL ndDfaStates →
      OneSidedDfaSpec StackMode TokL TokR ndDfaStates

/-- Returns the designated nowhere-dense half-tape side (`StackSide`). -/
def OneSidedDfaSpec.side {StackMode : Type u₁} {TokL : Type v₁} {TokR : Type w₁} {ndDfaStates : ℕ} :
    OneSidedDfaSpec StackMode TokL TokR ndDfaStates → StackSide
  | .leftSide _ => .leftSide
  | .rightSide _ => .rightSide

/-- Data-driven structural guard (`Option B`) fixing `ValidState` without arbitrary `Prop` logic:
    both sides are constrained locally by `headOk` (`take 2`), `winOk` (3-frame sliding window),
    and `tailOk` (`last` frame), plus a single bounded DFA restricted to `dfa.side`. -/
structure OneSidedWordStackGuard (StackMode : Type u₁) (TokL : Type v₁)
    (TokR : Type w₁) (ndDfaStates : ℕ) where
  headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  winOkL : (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
    Option (TokL × WordStackCountTag) → Bool
  winOkR : (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
    Option (TokR × WordStackCountTag) → Bool
  tailOkL : (TokL × WordStackCountTag) → Bool
  tailOkR : (TokR × WordStackCountTag) → Bool
  dfa : OneSidedDfaSpec StackMode TokL TokR ndDfaStates

/-- Checks every consecutive 2/3-frame sliding window `(f₁, f₂, Option f₃)` on tagged frames. -/
def checkWordStackWindows {Tok : Type u₁}
    (winOk : (Tok × WordStackCountTag) → (Tok × WordStackCountTag) →
      Option (Tok × WordStackCountTag) → Bool) :
    List (Tok × ℕ) → Bool
  | [] => true
  | [_] => true
  | [(t₁, d₁), (t₂, d₂)] =>
      winOk (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      winOk (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
        (some (t₃, tagWordStackCount d₃)) &&
      checkWordStackWindows winOk ((t₂, d₂) :: (t₃, d₃) :: rest)

/-- Checks the bottom-most tagged frame on a non-empty half-tape (`true` on `[]`). -/
def checkWordStackTail {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) (xs : List (Tok × ℕ)) : Bool :=
  List.rec true
    (fun f rest ih => List.casesOn rest (tailOk (f.1, tagWordStackCount f.2)) (fun _ _ => ih))
    xs

theorem checkWordStackTail_nil {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) :
    checkWordStackTail tailOk [] = true := rfl

theorem checkWordStackTail_singleton {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) (t : Tok) (d : ℕ) :
    checkWordStackTail tailOk [(t, d)] = tailOk (t, tagWordStackCount d) := rfl

theorem checkWordStackTail_cons_cons {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) (f₁ f₂ : Tok × ℕ) (rest : List (Tok × ℕ)) :
    checkWordStackTail tailOk (f₁ :: f₂ :: rest) = checkWordStackTail tailOk (f₂ :: rest) := rfl

/-- Evaluates the hard, data-driven `ValidState` check determined by `g` on `(mode, L, R)`. -/
def evalOneSidedValid {StackMode : Type u₁} {TokL : Type v₁} {TokR : Type w₁} {ndDfaStates : ℕ}
    (g : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates)
    (s : GuardedStackState StackMode TokL TokR) : Bool :=
  let headL := (s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)
  let headR := (s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)
  let dfaOk := match g.dfa with
    | .leftSide dfaL => evalOneSidedDfa dfaL s.mode s.L s.R
    | .rightSide dfaR => evalOneSidedDfa dfaR s.mode s.R s.L
  g.headOkL s.mode headL &&
  g.headOkR s.mode headR &&
  checkWordStackWindows g.winOkL s.L &&
  checkWordStackWindows g.winOkR s.R &&
  checkWordStackTail g.tailOkL s.L &&
  checkWordStackTail g.tailOkR s.R &&
  dfaOk

/--
Trusted Definition (`HasOneSidedWordStackReduction`):
`M`'s blank-tape trajectory enters a structurally guarded one-sided word-stack macro-system
`(GuardedStackState StackMode TokL TokR, guard, evalStackCfg, stepStack)` combining:
1. Finite nullary `StackMode` (`1..6`), `TokL` (`1..5`), `TokR` (`1..5`, `2 ≤ |TokL| + |TokR|`),
   multi-cell word encodings (`1 ≤ |word t| ≤ 8`, `stride ≤ 8`, `1 ≤ offset ≤ 2`,
   `stride = 0 → offset = 1`, `|word| = 1 → 1 ≤ stride`, mixed multi-cell words, `base.length ≤ 8`),
   bounded view prefixes `≤ 8` (`IsValidGuardedStackModes`), global `evalStackCfg` injectivity,
   control-state elimination (`state_eliminated`), canonical frame hygiene (`GuardedMergedFrames`,
   `NoAdjStride0`, `NoTripleCommute`, `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`,
   `GuardedAnchoredFrames`), and bilateral `GuardedCoalescedWord` (`tL`, `tR`).
2. One-sided topological nowhere-density: `guard.dfa.side` satisfies cylinder-exclusion
   `IsTrulyNowhereDenseFamily` (`int(cl(E)) = ∅`) and non-trivial blank-orbit stack growth
   (`2 ≤ len` and `≥ 24` bits within `≤ 16384` macro steps), while the dense opposite side
   needs zero DFAs and zero nowhere-density hypotheses.
3. Hard,
    data-driven `ValidState` (`evalOneSidedValid guard s = true`) with bounded `ndDfaStates ≤ 47`
   (`≤ 48` DFA states on `guard.dfa.side` only, `WordStackCountTag := Fin 5 × Bool`), plus
   `UnifiedJBLU`, `GSFinalStepDir`, `step_none_halts` (`≤ 64`), `s_depth`, `s_sweep`,
   blank-tape entry `s₀`, bilateral `orbit_word_sweep_{L,R}`, and `modes_visited ≤ 2048`.
-/
def HasOneSidedWordStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (StackMode TokL TokR : Type)
    (ndDfaStates : ℕ)
    (specL : GuardedStackSpec (Fin (k + 2)) TokL)
    (specR : GuardedStackSpec (Fin (k + 2)) TokR)
    (guard : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates)
    (evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ)
    (stepStack : GuardedStackState StackMode TokL TokR →
      Option (GuardedStackState StackMode TokL TokR))
    (IsInOneSidedWordStackSystem : Cfg (Fin (k + 2)) Λ → Prop)
    (modeIsRight : StackMode → Bool)
    (modePfxL modePfxR : StackMode → List (Fin (k + 2)))
    (tL : TokL)
    (tR : TokR),
    ndDfaStates ≤ 47 ∧
    specL.base.length ≤ 8 ∧ specR.base.length ≤ 8 ∧
    Function.Injective specL.word ∧ Function.Injective specR.word ∧
    (∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes) ∧
    (∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b))) ∧
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg ∧
    (∀ s₁ s₂, evalOneSidedValid guard s₁ = true → evalOneSidedValid guard s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂) ∧
    (∀ cfg, IsInOneSidedWordStackSystem cfg ↔
      ∃ s, evalOneSidedValid guard s = true ∧ cfg = evalStackCfg s) ∧
    (∀ s, evalOneSidedValid guard s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R) ∧
    (StackSide.casesOn (motive := fun _ => Prop) guard.dfa.side
      (IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
        (fun s => encGuardedHalf specL s.L))
      (IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
        (fun s => encGuardedHalf specR s.R))) ∧
    (2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
      (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
      ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specL tL s.L) ∧
    (2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
      (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
      ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specR tR s.R) ∧
    (∃ q_elim : Λ, ∀ s, evalOneSidedValid guard s = true → (evalStackCfg s).q ≠ some q_elim) ∧
    (∀ s s', evalOneSidedValid guard s = true → stepStack s = some s' →
      evalOneSidedValid guard s' = true ∧ ∃ n,
        UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
          (gsEffCushionLen specL (modePfxL s.mode) s.L)
          (gsEffCushionLen specR (modePfxR s.mode) s.R)
          (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
          (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
          s.L s'.L s.R s'.R n ∧
        (modeIsRight s.mode = true → modeIsRight s'.mode = false →
          GSFinalStepDir M (evalStackCfg s) n Dir.left) ∧
        (modeIsRight s.mode = false → modeIsRight s'.mode = true →
          GSFinalStepDir M (evalStackCfg s) n Dir.right) ∧
        ((evalStackCfg s) [M]⊢^{n} evalStackCfg s')) ∧
    (∀ s, evalOneSidedValid guard s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
        n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone) ∧
    (∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guard (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length) ∧
    (∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guard (s_sweep D) = true ∧
        ∃ s' n,
          stepStack (s_sweep D) = some s' ∧
          D + 1 ≤ n ∧
          UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
            (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
            (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
            (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
            (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
            (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
          (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
            GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg (s_sweep D)) [M]⊢^{n} evalStackCfg s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u))) ∧
    ∃ s₀ : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guard s₀ = true ∧
      s₀.L.length + s₀.R.length ≤ 6 ∧
      ((init []) [M]⊢⁺ evalStackCfg s₀) ∧
      (∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
        8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
        iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
        iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
        12 ≤ guardedTotalBitLen specL specR s_g1 ∧
        guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
        2 ≤ s_g1.L.length + s_g1.R.length) ∧
      (∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
        8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
        iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
        iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
        (StackSide.casesOn (motive := fun _ => Prop) guard.dfa.side
          (2 ≤ s_nd1.L.length ∧
           12 ≤ guardedStackBitLen specL s_nd1.L ∧
           guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L)
          (2 ≤ s_nd1.R.length ∧
           12 ≤ guardedStackBitLen specR s_nd1.R ∧
           guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R))) ∧
      (∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
        k_orbL ≤ 16384 ∧
        iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
        stepStack s_orbL = some s_orbL' ∧
        ∃ d rest, s_orbL.L = (tL, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L) ∧
      (∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
        k_orbR ≤ 16384 ∧
        iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
        stepStack s_orbR = some s_orbR' ∧
        ∃ d rest, s_orbR.R = (tR, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R) ∧
      (∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
        n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m)

-- END TRUSTED DEFINITIONS

namespace OneSidedWordStack

/-! ### Local Combinators & `evalOneSidedValid` Decomposition Helpers -/

theorem evalOneSidedValid_iff_parts {StackMode : Type u₁} {TokL : Type v₁}
    {TokR : Type w₁} {ndDfaStates : ℕ}
    (g : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates)
    (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid g s = true ↔
      g.headOkL s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      g.headOkR s.mode ((s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      checkWordStackWindows g.winOkL s.L = true ∧
      checkWordStackWindows g.winOkR s.R = true ∧
      checkWordStackTail g.tailOkL s.L = true ∧
      checkWordStackTail g.tailOkR s.R = true ∧
      (match g.dfa with
       | .leftSide dfaL => evalOneSidedDfa dfaL s.mode s.L s.R = true
       | .rightSide dfaR => evalOneSidedDfa dfaR s.mode s.R s.L = true) := by
  unfold evalOneSidedValid
  cases g.dfa <;> simp [Bool.and_eq_true, and_assoc]

theorem checkWordStackWindows_tail {Tok : Type u₁}
    (winOk : (Tok × WordStackCountTag) → (Tok × WordStackCountTag) →
      Option (Tok × WordStackCountTag) → Bool) :
    ∀ {f : Tok × ℕ} {rest : List (Tok × ℕ)},
      checkWordStackWindows winOk (f :: rest) = true →
      checkWordStackWindows winOk rest = true
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | _, _ :: _ :: _, h => (Bool.and_eq_true _ _ |>.mp h).2

theorem checkWordStackTail_tail {Tok : Type u₁}
    (tailOk : (Tok × WordStackCountTag) → Bool) :
    ∀ {f : Tok × ℕ} {rest : List (Tok × ℕ)},
      rest ≠ [] →
      checkWordStackTail tailOk (f :: rest) = true →
      checkWordStackTail tailOk rest = true
  | _, [], hne, _ => absurd rfl hne
  | _, _ :: _, _, h => h

/-! ### Named Witness Bundle & Constructive Soundness (`IsHalt` / `IsNotHalt`) -/

/-- Named witness bundle for `HasOneSidedWordStackReduction M`, compiling directly to the
    canonical existential spine while giving every obligation a readable field name. -/
structure OneSidedWordStackWitness {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) where
  StackMode : Type
  TokL : Type
  TokR : Type
  ndDfaStates : ℕ
  specL : GuardedStackSpec (Fin (k + 2)) TokL
  specR : GuardedStackSpec (Fin (k + 2)) TokR
  guard : OneSidedWordStackGuard StackMode TokL TokR ndDfaStates
  evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ
  stepStack : GuardedStackState StackMode TokL TokR →
    Option (GuardedStackState StackMode TokL TokR)
  IsInOneSidedWordStackSystem : Cfg (Fin (k + 2)) Λ → Prop
  modeIsRight : StackMode → Bool
  modePfxL : StackMode → List (Fin (k + 2))
  modePfxR : StackMode → List (Fin (k + 2))
  tL : TokL
  tR : TokR
  ndDfaStates_le : ndDfaStates ≤ 47
  baseL_le : specL.base.length ≤ 8
  baseR_le : specR.base.length ≤ 8
  wordL_inj : Function.Injective specL.word
  wordR_inj : Function.Injective specR.word
  modes : List StackMode
  modes_nodup : modes.Nodup
  modes_pos : 1 ≤ modes.length
  modes_le : modes.length ≤ 6
  modes_mem : ∀ m : StackMode, m ∈ modes
  toksL : List TokL
  toksR : List TokR
  toksL_nodup : toksL.Nodup
  toksR_nodup : toksR.Nodup
  toksL_pos : 1 ≤ toksL.length
  toksL_le : toksL.length ≤ 5
  toksR_pos : 1 ≤ toksR.length
  toksR_le : toksR.length ≤ 5
  toks_sum_ge : 2 ≤ toksL.length + toksR.length
  toksL_wf : ∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
    1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
    (specL.stride t = 0 → specL.offset t = 1) ∧
    ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
    (2 ≤ (specL.word t).length →
      ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)
  toksR_wf : ∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
    1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
    (specR.stride t = 0 → specR.offset t = 1) ∧
    ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
    (2 ≤ (specR.word t).length →
      ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)
  valid_modes : IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg
  eval_injective : ∀ s₁ s₂,
    evalOneSidedValid guard s₁ = true →
    evalOneSidedValid guard s₂ = true →
    evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂
  in_system_iff : ∀ cfg, IsInOneSidedWordStackSystem cfg ↔
    ∃ s, evalOneSidedValid guard s = true ∧ cfg = evalStackCfg s
  valid_frames : ∀ s, evalOneSidedValid guard s = true →
    GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
    NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
    NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
    NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
    No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
    GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R
  nowhere_dense_nd : match guard.dfa.side with
    | .leftSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
          (fun s => encGuardedHalf specL s.L)
    | .rightSide =>
        IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guard s = true)
          (fun s => encGuardedHalf specR s.R)
  coalesced_word_L : 2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
    (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
    ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specL tL s.L
  coalesced_word_R : 2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
    (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
    ∀ s, evalOneSidedValid guard s = true → GuardedCoalescedWord specR tR s.R
  state_eliminated : ∃ q_elim : Λ, ∀ s,
      evalOneSidedValid guard s = true → (evalStackCfg s).q ≠ some q_elim
  step_sound : ∀ s s', evalOneSidedValid guard s = true → stepStack s = some s' →
    evalOneSidedValid guard s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir M (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir M (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [M]⊢^{n} evalStackCfg s')
  step_none_halts : ∀ s, evalOneSidedValid guard s = true → stepStack s = none →
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
      n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone
  s_depth : ℕ → GuardedStackState StackMode TokL TokR
  depth_unbounded : ∀ D : ℕ, evalOneSidedValid guard (s_depth D) = true ∧
    D ≤ (s_depth D).L.length + (s_depth D).R.length
  s_sweep : ℕ → GuardedStackState StackMode TokL TokR
  sweep_unbounded : ∀ D : ℕ, evalOneSidedValid guard (s_sweep D) = true ∧
    ∃ s' n,
      stepStack (s_sweep D) = some s' ∧
      D + 1 ≤ n ∧
      UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
        (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
      (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.left) ∧
      (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir M (evalStackCfg (s_sweep D)) n Dir.right) ∧
      ((evalStackCfg (s_sweep D)) [M]⊢^{n} evalStackCfg s') ∧
      ((∃ u pfx rest,
          (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
          D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest,
          (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
          D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u))
  s₀ : GuardedStackState StackMode TokL TokR
  init_valid : evalOneSidedValid guard s₀ = true
  init_compact : s₀.L.length + s₀.R.length ≤ 6
  init_reaches : (init []) [M]⊢⁺ evalStackCfg s₀
  orbit_growth : ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
    8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
    iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
    iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
    12 ≤ guardedTotalBitLen specL specR s_g1 ∧
    guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
    2 ≤ s_g1.L.length + s_g1.R.length
  orbit_nd_growth : ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
    8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
    iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
    iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
    (match guard.dfa.side with
     | .leftSide =>
         2 ≤ s_nd1.L.length ∧
         12 ≤ guardedStackBitLen specL s_nd1.L ∧
         guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
     | .rightSide =>
         2 ≤ s_nd1.R.length ∧
         12 ≤ guardedStackBitLen specR s_nd1.R ∧
         guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R)
  orbit_word_sweep_L : ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
    k_orbL ≤ 16384 ∧
    iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
    stepStack s_orbL = some s_orbL' ∧
    ∃ d rest, s_orbL.L = (tL, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L
  orbit_word_sweep_R : ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
    k_orbR ≤ 16384 ∧
    iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
    stepStack s_orbR = some s_orbR' ∧
    ∃ d rest, s_orbR.R = (tR, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R
  modes_visited : ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
    n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m

/-- Converts a `OneSidedWordStackWitness M` into `HasOneSidedWordStackReduction M`. -/
theorem OneSidedWordStackWitness.toHasOneSidedWordStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M) :
    HasOneSidedWordStackReduction M :=
  ⟨W.StackMode, W.TokL, W.TokR, W.ndDfaStates, W.specL, W.specR, W.guard, W.evalStackCfg,
    W.stepStack, W.IsInOneSidedWordStackSystem, W.modeIsRight, W.modePfxL, W.modePfxR, W.tL, W.tR,
    W.ndDfaStates_le, W.baseL_le, W.baseR_le, W.wordL_inj, W.wordR_inj,
    ⟨W.modes, W.modes_nodup, W.modes_pos, W.modes_le, W.modes_mem⟩,
    ⟨W.toksL, W.toksR, W.toksL_nodup, W.toksR_nodup, W.toksL_pos, W.toksL_le,
      W.toksR_pos, W.toksR_le, W.toks_sum_ge, W.toksL_wf, W.toksR_wf⟩,
    W.valid_modes, W.eval_injective, W.in_system_iff, W.valid_frames,
    (by cases hside : W.guard.dfa.side <;> simpa [hside] using W.nowhere_dense_nd),
    W.coalesced_word_L, W.coalesced_word_R, W.state_eliminated,
    W.step_sound, W.step_none_halts,
    ⟨W.s_depth, W.depth_unbounded⟩, ⟨W.s_sweep, W.sweep_unbounded⟩,
    ⟨W.s₀, W.init_valid, W.init_compact, W.init_reaches, W.orbit_growth,
      (by cases hside : W.guard.dfa.side <;> simpa [hside] using W.orbit_nd_growth),
      W.orbit_word_sweep_L, W.orbit_word_sweep_R, W.modes_visited⟩⟩

private theorem multiStep_trans {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} {m n : ℕ}
    (h₁ : c₁ [M]⊢^{m} c₂) (h₂ : c₂ [M]⊢^{n} c₃) :
    c₁ [M]⊢^{m + n} c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rcases h : (Option.bind · (step M))^[m] (some c₁) with _ | c'
  · rw [h] at h₁; nomatch h₁
  · rw [h] at h₁; cases h₁; exact h₂

private theorem multiStep_none_of_step_none {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {cfg : Cfg Γ Λ} (hnone : (step M cfg).isNone = true) :
    ∀ r : ℕ, multiStep M cfg (r + 1) = none
  | 0 => by
      unfold multiStep
      cases hs : step M cfg with
      | none => simp [hs]
      | some _ => rw [hs] at hnone; nomatch hnone
  | r + 1 => by
      have ih := multiStep_none_of_step_none hnone r
      unfold multiStep at ih ⊢
      rw [Function.iterate_succ_apply', ih]
      rfl

private theorem multiStep_split_after {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} {c₀ cfg : Cfg Γ Λ} {m r : ℕ}
    (hm : multiStep M c₀ m = some cfg) :
    multiStep M c₀ (m + r) = multiStep M cfg r := by
  unfold multiStep at hm ⊢
  rw [Nat.add_comm m r, Function.iterate_add_apply, hm]

/-- Every state reached by `iterGuardedStack` from `s₀` satisfies `evalOneSidedValid guard s = true`
    and is reached from `init []` in at least `m + 1` raw TM steps. -/
theorem OneSidedWordStackWitness.iter_valid_and_reaches {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M) :
    ∀ (m : ℕ) {s : GuardedStackState W.StackMode W.TokL W.TokR},
      iterGuardedStack W.stepStack m W.s₀ = some s →
      evalOneSidedValid W.guard s = true ∧ ∃ N, m + 1 ≤ N ∧ ((init []) [M]⊢^{N} W.evalStackCfg s)
  | 0, s, h => by
      simp only [GuardedStack.iterGuardedStack_zero, Option.some.injEq] at h
      subst h
      rcases W.init_reaches with ⟨N₀, hN₀, hms₀⟩
      exact ⟨W.init_valid, N₀, by omega, hms₀⟩
  | m + 1, s, h => by
      have hsplit : iterGuardedStack W.stepStack (m + 1) W.s₀ =
          (iterGuardedStack W.stepStack m W.s₀).bind (iterGuardedStack W.stepStack 1) :=
        GuardedStack.iterGuardedStack_add W.stepStack m 1 W.s₀
      rw [hsplit] at h
      rcases hm : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
      · rw [hm] at h; nomatch h
      · rw [hm] at h
        change iterGuardedStack W.stepStack 1 s_m = some s at h
        rw [GuardedStack.iterGuardedStack_one] at h
        rcases W.iter_valid_and_reaches m hm with ⟨hval_m, N₁, hN₁, hreach_m⟩
        rcases W.step_sound s_m s hval_m h with ⟨hval_s, n₂, hprog, _, _, hstep⟩
        exact ⟨hval_s, N₁ + n₂, by have := hprog.1; omega, multiStep_trans hreach_m hstep⟩

/-- **Soundness Theorem 1 (Halting Exit)**: if `iterGuardedStack W.stepStack m W.s₀ = none`,
    then `M` genuinely halts from `init []` (`IsHalt M`). -/
theorem OneSidedWordStackWitness.halts_of_iter_none {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M)
    {m : ℕ} (hnone : iterGuardedStack W.stepStack m W.s₀ = none) :
    IsHalt M := by
  rcases GuardedStack.extract_iter_none W.stepStack m W.s₀ hnone with ⟨j, s, _, hij, hs_none⟩
  rcases W.iter_valid_and_reaches j hij with ⟨hval, N, _, hreach⟩
  rcases W.step_none_halts s hval hs_none with ⟨n_h, cfg_h, _, hms_h, hhalt⟩
  exact ⟨cfg_h, ⟨N + n_h, multiStep_trans hreach hms_h⟩, hhalt⟩

/-- **Soundness Theorem 2 (Non-Halting Soundness)**: if `iterGuardedStack W.stepStack m W.s₀` is
    `some` for every `m : ℕ`, then `M` never halts on the blank tape (`IsNotHalt M`). -/
theorem OneSidedWordStackWitness.isNotHalt_of_iter_some {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M)
    (htotal_orb : ∀ m : ℕ, (iterGuardedStack W.stepStack m W.s₀).isSome = true) :
    IsNotHalt M := by
  intro cfg ⟨m, hm⟩
  rcases hiter : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
  · have hc := htotal_orb m; rw [hiter] at hc; nomatch hc
  · rcases W.iter_valid_and_reaches m hiter with ⟨_, N, hN, hreachN⟩
    cases hs : step M cfg with
    | some _ => rfl
    | none =>
        have hsplit : N = m + ((N - (m + 1)) + 1) := by omega
        rw [hsplit, multiStep_split_after hm,
          multiStep_none_of_step_none (by simp [hs])] at hreachN
        nomatch hreachN

/-- Corollary: if `W.stepStack` is total on valid states, then `IsNotHalt M`. -/
theorem OneSidedWordStackWitness.isNotHalt_of_total {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M)
    (htotal : ∀ s, evalOneSidedValid W.guard s = true → (W.stepStack s).isSome = true) :
    IsNotHalt M := by
  refine W.isNotHalt_of_iter_some ?_
  intro m
  suffices ∃ s, iterGuardedStack W.stepStack m W.s₀ = some s by
    rcases this with ⟨s, hs⟩; simp [hs]
  induction m with
  | zero => exact ⟨W.s₀, rfl⟩
  | succ m ih =>
      rcases ih with ⟨s_m, hs_m⟩
      rcases W.iter_valid_and_reaches m hs_m with ⟨hval_m, _⟩
      rcases hst : W.stepStack s_m with _ | s'
      · have hc := htotal s_m hval_m; rw [hst] at hc; nomatch hc
      · refine ⟨s', ?_⟩
        rw [GuardedStack.iterGuardedStack_add W.stepStack m 1 W.s₀, hs_m]
        simp [iterGuardedStack, hst]

/-- **Soundness Theorem 3 (Constructive Biconditional Halting Equivalence)**:
    `M` halts on `init []` if and only if the guarded macro-orbit from `W.s₀` reaches `none`. -/
theorem OneSidedWordStackWitness.isHalt_iff {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : OneSidedWordStackWitness M) :
    IsHalt M ↔ ∃ j s, iterGuardedStack W.stepStack j W.s₀ = some s ∧ W.stepStack s = none := by
  constructor
  · rintro ⟨cfg, ⟨m, hm⟩, hnone⟩
    rcases hiter : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
    · rcases GuardedStack.extract_iter_none W.stepStack m W.s₀ hiter with ⟨j, s, _, hij, hs_none⟩
      exact ⟨j, s, hij, hs_none⟩
    · rcases W.iter_valid_and_reaches m hiter with ⟨_, N, hN, hreachN⟩
      have hsplit : N = m + ((N - (m + 1)) + 1) := by omega
      rw [hsplit, multiStep_split_after hm, multiStep_none_of_step_none hnone] at hreachN
      nomatch hreachN
  · rintro ⟨j, s, hij, hs_none⟩
    have hnone_succ : iterGuardedStack W.stepStack (j + 1) W.s₀ = none := by
      rw [GuardedStack.iterGuardedStack_add W.stepStack j 1 W.s₀, hij]
      simp [iterGuardedStack, hs_none]
    exact W.halts_of_iter_none hnone_succ

/-- **Anti-Vacuity & Anti-1-Step-Unrolling Theorem**:
    Every `HasOneSidedWordStackReduction M` admits valid states of arbitrarily large stack depth
    and single macro-transitions requiring arbitrarily many raw TM steps (`∀ C, ∃ s s' n,
        C + 1 ≤ n`). -/
theorem hasOneSidedWordStackReduction_unbounded {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (h : HasOneSidedWordStackReduction M) :
    ∀ C : ℕ, ∃ (cfg₁ cfg₂ : Cfg (Fin (k + 2)) Λ) (n : ℕ),
      C + 1 ≤ n ∧ (cfg₁ [M]⊢^{n} cfg₂) := by
  rcases h with ⟨StackMode, TokL, TokR, ndDfaStates, specL, specR, guard, evalStackCfg,
    stepStack, IsInOneSidedWordStackSystem,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨s_sweep, hsweep⟩, _⟩
  intro C
  rcases hsweep C with ⟨_, s', n, _, hCn, _, _, _, hreach, _⟩
  exact ⟨evalStackCfg (s_sweep C), evalStackCfg s', n, hCn, hreach⟩

end OneSidedWordStack

end

end BusyBeaver
