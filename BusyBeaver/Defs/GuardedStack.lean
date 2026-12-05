/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import BusyBeaver.Defs.Stack
public import BusyBeaver.Defs.WordRun

/-!
# Orbit-Guarded Stack Schema (`BusyBeaver.Defs.GuardedStack`)

Defines `HasGuardedStackReduction`, an invariant-relative (`ValidState`-guarded) stack
reduction schema for `BB(6)` stack machines whose closed stack grammars satisfy structural
invariants (`ValidState : GuardedStackState StackMode TokL TokR → Prop`) or coalesced
multi-cell word vocabularies (such as pair-run tokens `[0, 1]^(d+1)` / `[1, 0]^(d+1)`,
multi-cell block tokens `[0, 0, 1]^(d+1)`, and bounded separator runs) without holding
unconditionally across all unguarded lists.

## Structural Guarantees
1. **Fixed Canonical State Type (`GuardedStackState StackMode TokL TokR`)**:
   Restricts finite control tags to `StackMode` (`1..8` nullary constructors).
2. **Orbit-Closed Structural Guard (`ValidState`) & `stepStack`**:
   `init_valid` (`ValidState s₀` with `(init []) [M]⊢⁺ evalStackCfg s₀`),
   `step_preserves_valid`, and `step_simulates_plus` (`UnifiedJBLU` + `GSFinalStepDir` +
   `ReachesIn`).
3. **Exit-Gate Soundness (`step_none_halts`)**:
   Whenever `ValidState s` and `stepStack s = none`, `evalStackCfg s` must reach a genuine
   halting TM configuration within `≤ 64` steps, yielding the constructive biconditional
   `IsHalt M ↔ ∃ k s, iterGuardedStack stepStack k s₀ = some s ∧ stepStack s = none`
   and `IsNotHalt M` whenever `stepStack` is total on `ValidState`.
4. **Anti-Vacuity & Structural Compression (`GS-1`..`GS-5`)**:
   - **Bilateral Topological Nowhere-Density (`GS-1`, `IsTrulyNowhereDenseFamily`) & Global
     Injectivity**: Both `encGuardedHalf specL s.L` and `encGuardedHalf specR s.R` satisfy
     cylinder-exclusion nowhere-density `int(cl(E)) = ∅`, and `evalStackCfg` is globally
     injective on `ValidState`.
   - **Coalesced Multi-Cell Word Compression (`GS-2`, `GuardedCoalescedWord` +
     `takeNonTwPrefix` + `NoTripleCommute` + `NoAdjNonPrimRawNonComm` +
     `No3DistinctNonPrimGe2`)**:
     Every single-cell token has `1 ≤ stride t` (while `GuardedAnchoredFrames` bans trailing
     blank `[0]^d` frames), every multi-cell token (including `stride = 0`) is mixed-symbol
     (`∃ a ∈ word t, ∃ b ∈ word t, a ≠ b`), `NoTripleCommute` forbids 3 consecutive
     pairwise-commuting frames, `NoAdjNonPrimRawNonComm` forbids 2 adjacent non-commuting frames
     whose raw expansion is a proper power `u^m` (`m ≥ 2` via `gsIsProperPower`),
     `No3DistinctNonPrimGe2` forbids 3 consecutive distinct multi-cell tokens (`|word| ≥ 2`) whose
     concatenation is a proper power, and both `TokL` and `TokR` carry a mixed-symbol repeating
     multi-cell word token `tL` / `tR` (`2 ≤ |word| ≤ 8`) whose sliding-window non-`t_w` prefix
     (`takeNonTwPrefix` up to `3 * |word t_w|` symbols) cannot contain `(word t_w)^2` as a
     contiguous factor (`<:+:`).
   - **Unified Joint-Budget Anti-Peeling & Blank-Trimmed Cushions (`GS-3`, `UnifiedJBLU` +
     `HalfUpdate` + `gsEffCushionLen` + `GSFinalStepDir` + `NoAdjStride0`)**:
     `UnifiedJBLU` decomposes each stack transition `L ↦ L'`, `R ↦ R'` against an exact shared
     suffix `rest`, enforces joint read/write bit budgets `rdL + rdR ≤ n + 16` and
     `wrL + wrR ≤ n + 16`, forbids simultaneous two-sided non-growing repeating-frame peels,
     enforces directed same-orientation passive monotonicity and active non-peeling, and requires
     any single-side non-growing repeating-frame peel (`d' < d` with `2 ≤ d`) to execute a signed
     orientation flip paired with physical `GSFinalStepDir` while conserving total effective
     cushion-adjusted `L + R` bit-length via `gsEffCushionLen`. `NoAdjStride0` forbids adjacent
     `stride = 0` frames (`stride t₁ = 0 → stride t₂ ≠ 0`).
   - **Bilateral Real-Orbit Mixed-Symbol Word-Run Sweeps (`orbit_word_sweep_L` &
     `orbit_word_sweep_R`)**:
     Within `≤ 16384` blank-tape macro-steps from `s₀`, `stepStack` reaches and pops both `(tL, d)`
     on `L` (`3 ≤ d`) and `(tR, d)` on `R` (`3 ≤ d`).
   - **Control-State Macro-Elimination (`state_eliminated`)**:
     At least one raw TM control state `q_elim : Λ` is eliminated from `(evalStackCfg s).q`
     across `ValidState`.
   - **`GuardedMergedFrames` + `GuardedAnchoredFrames`** (canonical run merging and non-blank
     stack bottom anchors).
   - **Unbounded Valid Family (`s_depth`) & Unbounded Single-Step Bit-Sweep (`s_sweep`)**:
     For every `D : ℕ`, `ValidState (s_depth D)` has `D ≤ L.length + R.length`, and a single
     `stepStack (s_sweep D) = some s'` transition executes `n ≥ D + 1` raw TM steps while draining
     at least `D` active stack bits above a shared suffix.
   - **Blank-Tape Orbit Growth & Full Mode Exercise** from `s₀`.

Part of the trusted definitions re-exported by `BusyBeaver.Defs`. -/

@[expose] public section

open Mathlib Relation Nat Turing

namespace BusyBeaver

section
universe u₁ v₁ w₁ x₁ y₁

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def IsTrulyNowhereDenseFamily {Γ : Type u₁} {S : Type v₁} [Inhabited Γ]
    (Valid : S → Prop) (enc : S → ListBlank Γ) : Prop :=
  ∀ s, Valid s → ∀ n : ℕ, ∃ ext : List Γ,
    ext ≠ [] ∧
    ∀ s', Valid s' →
      ¬((∀ i, i < n → (enc s').nth i = (enc s).nth i) ∧
        (∀ j (hj : j < ext.length), (enc s').nth (n + j) = ext[j]))

/-- Specification for one half-tape of a guarded stack over finite token alphabet `Tok`. -/
structure GuardedStackSpec (Γ : Type u₁) (Tok : Type v₁) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ

/-- Encodes a guarded stack `List (Tok × ℕ)` onto `spec.base +> default`:
    `encGuardedHalf spec ((t,
        d) :: rest) = (word t)^(stride t * d + offset t) +> encGuardedHalf spec rest`. -/
def encGuardedHalf {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ListBlank Γ :=
  List.rec (spec.base +> default)
    (fun f _ ih => ((spec.word f.1) ^ (spec.stride f.1 * f.2 + spec.offset f.1)) +> ih) xs

theorem encGuardedHalf_nil {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) :
    encGuardedHalf spec [] = spec.base +> default := rfl

theorem encGuardedHalf_cons {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) (t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) :
    encGuardedHalf spec ((t, d) :: rest) =
      ((spec.word t) ^ (spec.stride t * d + spec.offset t)) +> encGuardedHalf spec rest := rfl

/-- Exact encoded symbol length of a single guarded stack frame `(t, d)`. -/
def guardedFrameBitLen {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) : ℕ :=
  (spec.word f.1).length * (spec.stride f.1 * f.2 + spec.offset f.1)

/-- Encoded symbol length of the active top frame (`0` on empty stack `[]`). -/
def guardedTopBitLen {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ℕ :=
  List.casesOn xs 0 (fun f _ => guardedFrameBitLen spec f)

theorem guardedTopBitLen_nil {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : guardedTopBitLen spec [] = 0 := rfl

theorem guardedTopBitLen_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    guardedTopBitLen spec (f :: rest) = guardedFrameBitLen spec f := rfl

/-- Total encoded symbol length across all frames of `xs`. -/
def guardedStackBitLen {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ℕ :=
  List.rec 0 (fun f _ ih => guardedFrameBitLen spec f + ih) xs

theorem guardedStackBitLen_nil {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : guardedStackBitLen spec [] = 0 := rfl

theorem guardedStackBitLen_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    guardedStackBitLen spec (f :: rest) =
      guardedFrameBitLen spec f + guardedStackBitLen spec rest := rfl

/-- Canonical symbolic state of a two-sided guarded stack system (`StackMode`, `L`, `R`). -/
structure GuardedStackState (StackMode : Type u₁) (TokL : Type v₁) (TokR : Type w₁) where
  mode : StackMode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)

/-- Total active bit-length across both stacks of `s`. -/
def guardedTotalBitLen {Γ : Type u₁} {StackMode : Type v₁} {TokL : Type w₁} {TokR : Type x₁}
    (specL : GuardedStackSpec Γ TokL)
    (specR : GuardedStackSpec Γ TokR)
    (s : GuardedStackState StackMode TokL TokR) : ℕ :=
  guardedStackBitLen specL s.L + guardedStackBitLen specR s.R

/-- Strips trailing `0` symbols from a mode view prefix or base `v` so blank-tape zeros
    (`v +> default = default`) cannot fabricate phantom cushion bits against an empty tail. -/
def gsDropTrailingZeros {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0] (xs : List Γ) : List Γ :=
  List.rec [] (fun x _ ih => List.casesOn ih (if x = 0 then [] else [x]) (fun _ _ => x :: ih)) xs

theorem gsDropTrailingZeros_nil {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0] :
    gsDropTrailingZeros ([] : List Γ) = [] := rfl

theorem gsDropTrailingZeros_cons {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0]
    (x : Γ) (xs : List Γ) :
    gsDropTrailingZeros (x :: xs) =
      match gsDropTrailingZeros xs with
      | [] => if x = 0 then [] else [x]
      | y :: ys => x :: y :: ys := by
  change List.casesOn (motive := fun _ => List Γ) (gsDropTrailingZeros xs)
      (if x = 0 then [] else [x]) (fun _ _ => x :: gsDropTrailingZeros xs) = _
  cases gsDropTrailingZeros xs <;> rfl

/-- Observable symbol cushion contributed by mode prefix `pfx : List Γ` and `spec.base` in front of
    stack `X : List (Tok × ℕ)`:
    - When `gsDropTrailingZeros spec.base` is non-empty (`base' ≠ []`), `spec.base` carries a
      non-zero anchor so every cell of `pfx` is observable regardless of `X`
      (`pfx.length + base'.length`);
    - When `spec.base` is all-zero (`gsDropTrailingZeros spec.base = []`),
        `pfx = []` contributes `0`
      definitionally; when `X = []`, trailing zeros of `pfx` merge into `default` so only
      `(gsDropTrailingZeros pfx).length` symbols are observable; when `X ≠ []`
      (`GuardedAnchoredFrames` guarantees a non-zero symbol in `X`), every cell of `pfx` is
      observable (`pfx.length`).
    Equivalently:
    - `gsEffCushionLen spec pfx [] = (gsDropTrailingZeros (pfx ++ spec.base)).length`, and
    - `gsEffCushionLen spec pfx (_ :: _) = pfx.length + (gsDropTrailingZeros spec.base).length`
      (also trimming trailing zeros of `spec.base` so an all-zero or trailing-zero `spec.base`
      cannot fabricate phantom cushion bits when transitioning `[] ↦ _ :: _`). -/
def gsEffCushionLen {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ] [OfNat Γ 0]
    (spec : GuardedStackSpec Γ Tok) (pfx : List Γ) (X : List (Tok × ℕ)) : ℕ :=
  match gsDropTrailingZeros spec.base with
  | [] =>
      match pfx, X with
      | [], _ => 0
      | _, [] => (gsDropTrailingZeros pfx).length
      | _, _ :: _ => pfx.length
  | base' => pfx.length + base'.length

/-- Physical tape-head movement direction `Dir` executed by `M` in a single raw step from `cfg`
    (`none` if `cfg` halts). -/
def gsStepMoveDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) : Option Dir :=
  Cfg.casesOn c fun q T => Option.casesOn q none (fun q => (M q T.1).map fun p => p.2.dir)

theorem gsStepMoveDir_none {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (T : Tape Γ) : gsStepMoveDir M ⟨none, T⟩ = none := rfl

theorem gsStepMoveDir_some {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (q : Λ) (T : Tape Γ) :
    gsStepMoveDir M ⟨some q, T⟩ = (M q T.1).map fun p => p.2.dir := rfl

/-- `GSFinalStepDir M c n d` holds when the final raw transition `(n - 1 → n)` of an `n`-step
    execution from `c` physically moves the tape head in direction `d : Dir`, preventing purely
    unidirectional TMs from spoofing a `dirFlip` bounce via `<{{q}}` vs `{{q}}>` syntax. -/
def GSFinalStepDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) (d : Dir) : Prop :=
  ∃ c_prev, multiStep M c (n - 1) = some c_prev ∧ gsStepMoveDir M c_prev = some d

/-- Every `StackMode` evaluates `⟨m, L, R⟩` as a fixed control state `q` and bounded
    `HalfTapeView.id` prefixes (`≤ 8` symbols) of `encGuardedHalf specL L` and
    `encGuardedHalf specR R`, kernel-tying the head orientation `modeIsRight m : Bool` and
    concrete mode-prefix lists `modePfxL m, modePfxR m : List Γ` directly to `evalStackCfg`
    so `gsEffCushionLen` trims phantom blank-tape trailing zeros:
    - `<{{q}}` fixes `modeIsRight m = false`, `modePfxL m = pfxL`, `modePfxR m = pfxR`;
    - `{{q}}>` fixes `modeIsRight m = true`, `modePfxL m = pfxL`, `modePfxR m = pfxR`;
    - explicit head-bit `⟨some q, ⟨b, ...⟩⟩` modes prepend the head symbol `b` onto the active
      side's prefix (`modePfxR m = b :: pfxR` when `modeIsRight m = true`, or
      `modePfxL m = b :: pfxL` when `modeIsRight m = false`), so a blank head symbol `b = 0`
      against an empty stack (`[0] +> default = default`) collapses to `0` observable cushion bits
      under `gsEffCushionLen` rather than inflating the cushion by `+1`. -/
def IsValidGuardedStackModes {Γ : Type u₁} {Λ : Type v₁} {StackMode : Type w₁}
    {TokL : Type x₁} {TokR : Type y₁} [Inhabited Γ]
    (specL : GuardedStackSpec Γ TokL)
    (specR : GuardedStackSpec Γ TokR)
    (modeIsRight : StackMode → Bool)
    (modePfxL modePfxR : StackMode → List Γ)
    (evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg Γ Λ) : Prop :=
  ∀ m : StackMode, ∃ (q : Λ) (pfxL pfxR : List Γ),
    let vL : HalfTapeView Γ := .id pfxL
    let vR : HalfTapeView Γ := .id pfxR
    pfxL.length ≤ 8 ∧
    pfxR.length ≤ 8 ∧
    ((modeIsRight m = false ∧
        modePfxL m = pfxL ∧ modePfxR m = pfxR ∧
        ∀ L R,
          evalStackCfg ⟨m, L, R⟩ =
            (applyView vL (encGuardedHalf specL L)) <{{q}}
              (applyView vR (encGuardedHalf specR R))) ∨
     (modeIsRight m = true ∧
        modePfxL m = pfxL ∧ modePfxR m = pfxR ∧
        ∀ L R,
          evalStackCfg ⟨m, L, R⟩ =
            (applyView vL (encGuardedHalf specL L)) {{q}}>
              (applyView vR (encGuardedHalf specR R))) ∨
     (∃ b : Γ,
        ((modeIsRight m = true ∧ modePfxL m = pfxL ∧ modePfxR m = b :: pfxR) ∨
         (modeIsRight m = false ∧ modePfxL m = b :: pfxL ∧ modePfxR m = pfxR)) ∧
        ∀ L R,
          evalStackCfg ⟨m, L, R⟩ =
            ⟨some q, ⟨b, applyView vL (encGuardedHalf specL L),
              applyView vR (encGuardedHalf specR R)⟩⟩))

/-- Iterates a partial guarded-stack macro-transition `stepStack : S → Option S` for `k` steps. -/
def iterGuardedStack {S : Type u₁} (stepStack : S → Option S) (k : ℕ) (s : S) : Option S :=
  Nat.rec (fun s => some s)
    (fun _ ih s => Option.casesOn (stepStack s) none ih) k s

/-- Half-side local update (`GS-3`) decomposing `xs ↦ xs'` against an exact shared suffix `rest`:
    - Case A: Full prefix edit / multi-frame sweep (`u ↦ v` above `rest`, `peeledSameTok = false`).
    - Case B: Repeating frame `(t, d)` (`1 ≤ spec.stride t`) preserved above the exact same suffix
      `rest` (`u ++ (t, d) :: rest ↦ v ++ (t, d') :: rest`, supporting `B_PRE` non-empty prefix
      `u ≠ []`), setting `peeledSameTok = decide (d' < d ∧ 2 ≤ d)`.
    Note: `v.length` is unconstrained here because `wrL + wrR ≤ n + 16` in `UnifiedJBLU` bounds
    emitted bits (and hence frames via `1 ≤ |word t|`), supporting genuine multi-record sweeps
    while still blocking `O(1)`-step frame/push unrolling. -/
def HalfUpdate {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs xs' : List (Tok × ℕ))
    (rd wr : ℕ) (peeledSameTok : Bool) : Prop :=
  (∃ u v rest, xs = u ++ rest ∧ xs' = v ++ rest ∧
    rd = guardedStackBitLen spec u ∧ wr = guardedStackBitLen spec v ∧
    peeledSameTok = false) ∨
  (∃ u v t d d' rest, xs = u ++ (t, d) :: rest ∧ xs' = v ++ (t, d') :: rest ∧
    1 ≤ spec.stride t ∧
    rd = guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length ∧
    wr = guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length ∧
    peeledSameTok = decide (d' < d ∧ 2 ≤ d))

/-- Unified joint-budget local-update anti-peeling law (`UnifiedJBLU`, `GS-3`):
    enforces positive raw step count `1 ≤ n`, exact shared-suffix `HalfUpdate` decompositions on
    both stacks with joint read/write bit budgets `rdL + rdR ≤ n + 16` and `wrL + wrR ≤ n + 16`,
    forbids simultaneous two-sided non-growing repeating-frame peels `¬ (shrinkPeelL ∧ shrinkPeelR)`
    (while allowing an active bounce peel on one side paired with passive compound-token absorption
    that strictly grows bits on the other side), enforces causal same-orientation monotonicity when
    `isRight = isRight'` (active side does not peel a repeating frame and passive side does not
    shrink), and requires signed orientation flips for non-growing repeating-frame peels
    (`peelL = true` requires strict `L` growth or `isRight = false ∧ isRight' = true` with total
    cushion-adjusted `L + R` conservation; `peelR = true` requires strict `R` growth or
    `isRight = true ∧ isRight' = false` with total cushion-adjusted `L + R` conservation). -/
def UnifiedJBLU {Γ : Type u₁} {TokL : Type v₁} {TokR : Type w₁}
    (specL : GuardedStackSpec Γ TokL) (specR : GuardedStackSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (n : ℕ) : Prop :=
  1 ≤ n ∧
  ∃ rdL wrL rdR wrR peelL peelR,
    HalfUpdate specL L L' rdL wrL peelL ∧
    HalfUpdate specR R R' rdR wrR peelR ∧
    rdL + rdR ≤ n + 16 ∧
    wrL + wrR ≤ n + 16 ∧
    ¬ ((peelL = true ∧ ¬ (cL + guardedStackBitLen specL L < cL' + guardedStackBitLen specL L')) ∧
       (peelR = true ∧ ¬ (cR + guardedStackBitLen specR R < cR' + guardedStackBitLen specR R'))) ∧
    (isRight = isRight' →
      if isRight then
        (L'
            = []
                ∨ cL + guardedStackBitLen specL L ≤ cL' + guardedStackBitLen specL L')
                ∧ peelR = false
      else
        (R'
            = []
                ∨ cR + guardedStackBitLen specR R ≤ cR' + guardedStackBitLen specR R')
                ∧ peelL = false) ∧
    (peelL = true →
      cL + guardedStackBitLen specL L < cL' + guardedStackBitLen specL L' ∨
      (isRight = false ∧ isRight' = true ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R')) ∧
    (peelR = true →
      cR + guardedStackBitLen specR R < cR' + guardedStackBitLen specR R' ∨
      (isRight = true ∧ isRight' = false ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R'))

/-- Non-adjacent zero-stride invariant (`NoAdjStride0`): forbids adjacent `stride = 0` frames
    (`spec.stride t₁ = 0 → spec.stride t₂ ≠ 0`), blocking passive-side fixed-block
    micro-stepping. -/
def NoAdjStride0 {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest True (fun f₂ _ => (spec.stride f₁.1 = 0 → spec.stride f₂.1 ≠ 0) ∧ ih)) xs

theorem NoAdjStride0_nil {Γ : Type u₁} {Tok : Type v₁} (spec : GuardedStackSpec Γ Tok) :
    NoAdjStride0 spec [] = True := rfl

theorem NoAdjStride0_singleton {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) :
    NoAdjStride0 spec [f] = True := rfl

theorem NoAdjStride0_cons_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (t₁ t₂ : Tok) (d₁ d₂ : ℕ) (rest : List (Tok × ℕ)) :
    NoAdjStride0 spec ((t₁, d₁) :: (t₂, d₂) :: rest) =
      ((spec.stride t₁ = 0 → spec.stride t₂ ≠ 0) ∧
        NoAdjStride0 spec ((t₂, d₂) :: rest)) := rfl

/-- Forbids 3 consecutive pairwise-commuting frames (`w₁ ++ w₂ = w₂ ++ w₁ ∧ w₂ ++ w₃ = w₃ ++ w₂`),
    blocking power-alias alternation and unary interleaving while allowing bounded 2-frame parity
    caps. -/
def NoTripleCommute {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      ¬ (spec.word t₁ ++ spec.word t₂ = spec.word t₂ ++ spec.word t₁ ∧
         spec.word t₂ ++ spec.word t₃ = spec.word t₃ ++ spec.word t₂) ∧
      NoTripleCommute spec ((t₂, d₂) :: (t₃, d₃) :: rest)

/-- Structurally recursive, kernel-reducible proper-power check (`decide`/`rfl`-friendly):
    returns `true` iff `w = u^m` for some `m ≥ 2` (`1 ≤ |u| < |w|`, `|u| ∣ |w|`, equivalently
    `w` equals a non-trivial cyclic shift `w.drop p ++ w.take p = w`). -/
def gsIsProperPower {Γ : Type u₁} [DecidableEq Γ] (w : List Γ) : Bool :=
  let n := w.length
  if n < 2 then false
  else
    (List.range (n - 1)).any fun i =>
      let p := i + 1
      n % p == 0 && decide (w.drop p ++ w.take p = w)

/-- Adjacent non-commuting proper-power ban (`NoAdjNonPrimRawNonComm`): no two adjacent frames
    `(t₁, d₁) :: (t₂, d₂)` with non-commuting base words
    (`word t₁ ++ word t₂ ≠ word t₂ ++ word t₁`) may expand to a proper power `u^m` (`m ≥ 2`),
    while preserving commuting length-2 parity pairs. -/
def NoAdjNonPrimRawNonComm {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest True (fun f₂ _ =>
      Prod.casesOn f₁ (fun t₁ d₁ =>
        Prod.casesOn f₂ (fun t₂ d₂ =>
          ¬ (spec.word t₁ ++ spec.word t₂ ≠ spec.word t₂ ++ spec.word t₁ ∧
             gsIsProperPower
               (((spec.word t₁) ^ (spec.stride t₁ * d₁ + spec.offset t₁)) ++
                ((spec.word t₂) ^ (spec.stride t₂ * d₂ + spec.offset t₂))) = true) ∧
          ih)))) xs

/-- 3-token distinct multi-cell proper-power ban (`No3DistinctNonPrimGe2`): no 3 consecutive
    distinct multi-cell tokens (`|word| ≥ 2`) may concatenate to a proper power `u^m` (`m ≥ 2`). -/
def No3DistinctNonPrimGe2 {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest =>
      ¬ (2 ≤ (spec.word t₁).length ∧ 2 ≤ (spec.word t₂).length ∧ 2 ≤ (spec.word t₃).length ∧
         t₁ ≠ t₂ ∧ t₂ ≠ t₃ ∧ t₁ ≠ t₃ ∧
         gsIsProperPower (spec.word t₁ ++ spec.word t₂ ++ spec.word t₃) = true) ∧
      No3DistinctNonPrimGe2 spec ((t₂, d₂) :: (t₃, d₃) :: rest)

/-- Canonical merged run-frame discipline for `GuardedStackSpec`: zero-stride tokens carry `d = 0`,
    and positive-stride repeating tokens never appear adjacent to the same token constructor. -/
def GuardedMergedFrames {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest (spec.stride f₁.1 = 0 → f₁.2 = 0)
      (fun f₂ _ => (spec.stride f₁.1 = 0 → f₁.2 = 0) ∧
        (1 ≤ spec.stride f₁.1 → f₁.1 ≠ f₂.1) ∧ ih)) xs

theorem GuardedMergedFrames_nil {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) : GuardedMergedFrames spec [] = True := rfl

theorem GuardedMergedFrames_singleton {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (t : Tok) (d : ℕ) :
    GuardedMergedFrames spec [(t, d)] = (spec.stride t = 0 → d = 0) := rfl

theorem GuardedMergedFrames_cons_cons {Γ : Type u₁} {Tok : Type v₁}
    (spec : GuardedStackSpec Γ Tok) (t₁ t₂ : Tok) (d₁ d₂ : ℕ) (rest : List (Tok × ℕ)) :
    GuardedMergedFrames spec ((t₁, d₁) :: (t₂, d₂) :: rest) =
      ((spec.stride t₁ = 0 → d₁ = 0) ∧ (1 ≤ spec.stride t₁ → t₁ ≠ t₂) ∧
        GuardedMergedFrames spec ((t₂, d₂) :: rest)) := rfl

/-- Non-blank bottom-anchor discipline: a non-empty stack cannot end in an all-blank bottom frame
    against a blank `spec.base`, preventing redundant blank-tail padding. -/
def GuardedAnchoredFrames {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f₁ rest ih =>
    List.casesOn rest ((∃ x ∈ spec.word f₁.1, x ≠ 0) ∨ (∃ x ∈ spec.base, x ≠ 0))
      (fun _ _ => ih)) xs

theorem GuardedAnchoredFrames_nil {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) :
    GuardedAnchoredFrames spec [] = True := rfl

theorem GuardedAnchoredFrames_singleton {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) (t : Tok) (d : ℕ) :
    GuardedAnchoredFrames spec [(t, d)] =
      ((∃ x ∈ spec.word t, x ≠ 0) ∨ (∃ x ∈ spec.base, x ≠ 0)) := rfl

theorem GuardedAnchoredFrames_cons_cons {k : ℕ} {Tok : Type u₁}
    (spec : GuardedStackSpec (Fin (k + 2)) Tok) (f₁ f₂ : Tok × ℕ) (rest : List (Tok × ℕ)) :
    GuardedAnchoredFrames spec (f₁ :: f₂ :: rest) =
      GuardedAnchoredFrames spec (f₂ :: rest) := rfl

/-- Flattens up to `fuel` symbols from consecutive frames whose token word differs from
    `spec.word t_w` (of ANY word length, not just single-cell tokens), stopping immediately at
    the first `t_w` frame. -/
def takeNonTwPrefix {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) : List (Tok × ℕ) → ℕ → List Γ
  | _, 0 => []
  | [], _ => []
  | (t, d) :: rest, fuel =>
      if spec.word t ≠ spec.word t_w then
        let chunk := ((spec.word t) ^ (spec.stride t * d + spec.offset t)).take fuel
        chunk ++ takeNonTwPrefix spec t_w rest (fuel - chunk.length)
      else []

/-- Anti-raw-RLE and anti-cofactoring sliding-window coalescing discipline (`GS-2`, `U-1`, `U-2`):
    no contiguous prefix of non-`t_w` frames up to `3 * |word t_w|` symbols may contain
    `(spec.word t_w) ^ 2` as a contiguous factor (`<:+:`), blocking uncoalesced single-cell runs,
    power-alias alternation, and non-commuting primitive co-factoring (`[0,1,0] ++ [1,0,1]`). -/
def GuardedCoalescedWord {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) (xs : List (Tok × ℕ)) : Prop :=
  List.rec True (fun f rest ih =>
    (¬ ((spec.word t_w ^ 2) <:+:
      takeNonTwPrefix spec t_w (f :: rest) (3 * (spec.word t_w).length))) ∧ ih) xs

theorem GuardedCoalescedWord_nil {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) :
    GuardedCoalescedWord spec t_w [] = True := rfl

theorem GuardedCoalescedWord_cons {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    GuardedCoalescedWord spec t_w (f :: rest) =
      ((¬ ((spec.word t_w ^ 2) <:+:
        takeNonTwPrefix spec t_w (f :: rest) (3 * (spec.word t_w).length))) ∧
       GuardedCoalescedWord spec t_w rest) := rfl

/--
Trusted Definition (`HasGuardedStackReduction`):
`M`'s blank-tape trajectory enters an orbit-closed, structurally guarded two-stack macro-system
`(GuardedStackState StackMode TokL TokR, ValidState, evalStackCfg, stepStack)` satisfying:
1. Finite nullary `StackMode` (`1..8`), `TokL` (`1..8`), `TokR` (`1..8`, `2 ≤ |TokL| + |TokR|`),
   with injective non-empty token words (`length ≤ 8`), positive stride on single-cell tokens
   (`|word t| = 1 → 1 ≤ stride t`, permitting interior `[0]^d` runs while `GuardedAnchoredFrames`
   still bans trailing blank `[0]^d` frames), unconditional mixed-symbol multi-cell words
   (`2 ≤ |word t| → ∃ a b ∈ word t, a ≠ b`, including `stride = 0` tokens), and bounded bases
   (`length ≤ 8`).
2. Bounded half-tape views (`IsValidGuardedStackModes` kernel-tying `modeIsRight`, `modePfxL`, and
   `modePfxR` directly to `evalStackCfg` for stack-aware `gsEffCushionLen` blank-tail trimming),
   global injectivity of `evalStackCfg` across `ValidState`,
   control-state macro-elimination (`∃ q_elim, ∀ s,
       ValidState s → (evalStackCfg s).q ≠ some q_elim`),
   and canonical membership characterization `IsInGuardedStackSystem cfg ↔ ∃ s,
       ValidState s ∧ cfg = evalStackCfg s`.
3. Canonical frame hygiene (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`,
   `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames`), bilateral
   cylinder-exclusion `IsTrulyNowhereDenseFamily` (`int(cl(E)) = ∅`) on both
   `encGuardedHalf specL s.L` and `encGuardedHalf specR s.R`, and bilateral `(w^2)`-factor-excluding
   `GuardedCoalescedWord`
       (`takeNonTwPrefix`) on designated mixed-symbol multi-cell tokens `tL` and `tR`.
4. Guarded
    simulation (`ValidState s
        → stepStack s = some s' → ValidState s' ∧ UnifiedJBLU ∧ GSFinalStepDir ∧ ⊢^{n}`)
   and exit-gate halting soundness (`ValidState s → stepStack s = none → halts within ≤ 64 steps`).
5. Anti-vacuity (`D ≤ L.length + R.length` on `s_depth D`), anti-1-step-unrolling unbounded
   bit-sweep (`s_sweep`), blank-tape entry (`init_valid` + `init [] ⊢⁺ evalStackCfg s₀`),
   bilateral real-orbit word-run sweeps (`orbit_word_sweep_L` on `tL` and `orbit_word_sweep_R`
   on `tR`), orbit growth, and full `StackMode` coverage within `n_m ≤ 2048` macro-steps. -/
def HasGuardedStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (StackMode TokL TokR : Type)
    (specL : GuardedStackSpec (Fin (k + 2)) TokL)
    (specR : GuardedStackSpec (Fin (k + 2)) TokR)
    (ValidState : GuardedStackState StackMode TokL TokR → Prop)
    (evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ)
    (stepStack : GuardedStackState StackMode TokL TokR →
      Option (GuardedStackState StackMode TokL TokR))
    (IsInGuardedStackSystem : Cfg (Fin (k + 2)) Λ → Prop)
    (modeIsRight : StackMode → Bool)
    (modePfxL modePfxR : StackMode → List (Fin (k + 2)))
    (tL : TokL)
    (tR : TokR),
    specL.base.length ≤ 8 ∧ specR.base.length ≤ 8 ∧
    Function.Injective specL.word ∧ Function.Injective specR.word ∧
    (∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : StackMode, m ∈ modes) ∧
    (∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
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
    (∀ s₁ s₂, ValidState s₁ → ValidState s₂ → evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂) ∧
    (∀ cfg, IsInGuardedStackSystem cfg ↔ ∃ s, ValidState s ∧ cfg = evalStackCfg s) ∧
    (∀ s, ValidState s →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R) ∧
    IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specL s.L) ∧
    IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specR s.R) ∧
    (2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
      (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
      ∀ s, ValidState s → GuardedCoalescedWord specL tL s.L) ∧
    (2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
      (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
      ∀ s, ValidState s → GuardedCoalescedWord specR tR s.R) ∧
    (∃ q_elim : Λ, ∀ s, ValidState s → (evalStackCfg s).q ≠ some q_elim) ∧
    (∀ s s', ValidState s → stepStack s = some s' →
      ValidState s' ∧ ∃ n,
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
    (∀ s, ValidState s → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
        n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone) ∧
    (∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, ValidState (s_depth D) ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length) ∧
    (∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, ValidState (s_sweep D) ∧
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
      ValidState s₀ ∧
      s₀.L.length + s₀.R.length ≤ 6 ∧
      ((init []) [M]⊢⁺ evalStackCfg s₀) ∧
      (∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
        8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
        iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
        iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
        12 ≤ guardedTotalBitLen specL specR s_g1 ∧
        guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
        2 ≤ s_g1.L.length + s_g1.R.length) ∧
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

namespace GuardedStack

/-- Named witness bundle for `HasGuardedStackReduction M`, compiling directly to the canonical
    existential spine while giving every proof obligation a readable field name. -/
structure GuardedStackWitness {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) where
  StackMode : Type
  TokL : Type
  TokR : Type
  specL : GuardedStackSpec (Fin (k + 2)) TokL
  specR : GuardedStackSpec (Fin (k + 2)) TokR
  ValidState : GuardedStackState StackMode TokL TokR → Prop
  evalStackCfg : GuardedStackState StackMode TokL TokR → Cfg (Fin (k + 2)) Λ
  stepStack : GuardedStackState StackMode TokL TokR →
    Option (GuardedStackState StackMode TokL TokR)
  IsInGuardedStackSystem : Cfg (Fin (k + 2)) Λ → Prop
  modeIsRight : StackMode → Bool
  modePfxL : StackMode → List (Fin (k + 2))
  modePfxR : StackMode → List (Fin (k + 2))
  tL : TokL
  tR : TokR
  baseL_le : specL.base.length ≤ 8
  baseR_le : specR.base.length ≤ 8
  wordL_inj : Function.Injective specL.word
  wordR_inj : Function.Injective specR.word
  modes : List StackMode
  modes_nodup : modes.Nodup
  modes_pos : 1 ≤ modes.length
  modes_le : modes.length ≤ 8
  modes_mem : ∀ m : StackMode, m ∈ modes
  toksL : List TokL
  toksR : List TokR
  toksL_nodup : toksL.Nodup
  toksR_nodup : toksR.Nodup
  toksL_pos : 1 ≤ toksL.length
  toksL_le : toksL.length ≤ 8
  toksR_pos : 1 ≤ toksR.length
  toksR_le : toksR.length ≤ 8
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
      ValidState s₁ → ValidState s₂ → evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂
  in_system_iff : ∀ cfg, IsInGuardedStackSystem cfg ↔ ∃ s, ValidState s ∧ cfg = evalStackCfg s
  valid_frames : ∀ s, ValidState s →
    GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
    NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
    NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
    NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
    No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
    GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R
  nowhere_dense_L : IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specL s.L)
  nowhere_dense_R : IsTrulyNowhereDenseFamily ValidState (fun s => encGuardedHalf specR s.R)
  coalesced_word_L : 2 ≤ (specL.word tL).length ∧ 1 ≤ specL.stride tL ∧
    (0 : Fin (k + 2)) ∈ specL.word tL ∧ (∃ x ∈ specL.word tL, x ≠ 0) ∧
    ∀ s, ValidState s → GuardedCoalescedWord specL tL s.L
  coalesced_word_R : 2 ≤ (specR.word tR).length ∧ 1 ≤ specR.stride tR ∧
    (0 : Fin (k + 2)) ∈ specR.word tR ∧ (∃ x ∈ specR.word tR, x ≠ 0) ∧
    ∀ s, ValidState s → GuardedCoalescedWord specR tR s.R
  state_eliminated : ∃ q_elim : Λ, ∀ s, ValidState s → (evalStackCfg s).q ≠ some q_elim
  step_sound : ∀ s s', ValidState s → stepStack s = some s' →
    ValidState s' ∧ ∃ n,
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
  step_none_halts : ∀ s, ValidState s → stepStack s = none →
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin (k + 2)) Λ),
      n_h ≤ 64 ∧ ((evalStackCfg s) [M]⊢^{n_h} cfg_h) ∧ (step M cfg_h).isNone
  s_depth : ℕ → GuardedStackState StackMode TokL TokR
  depth_unbounded : ∀ D : ℕ, ValidState (s_depth D) ∧
    D ≤ (s_depth D).L.length + (s_depth D).R.length
  s_sweep : ℕ → GuardedStackState StackMode TokL TokR
  sweep_unbounded : ∀ D : ℕ, ValidState (s_sweep D) ∧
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
  init_valid : ValidState s₀
  init_compact : s₀.L.length + s₀.R.length ≤ 6
  init_reaches : (init []) [M]⊢⁺ evalStackCfg s₀
  orbit_growth : ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
    8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
    iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
    iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
    12 ≤ guardedTotalBitLen specL specR s_g1 ∧
    guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
    2 ≤ s_g1.L.length + s_g1.R.length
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

/-- Converts a `GuardedStackWitness M` into `HasGuardedStackReduction M`. -/
theorem GuardedStackWitness.toHasGuardedStackReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M) :
    HasGuardedStackReduction M :=
  ⟨W.StackMode, W.TokL, W.TokR, W.specL, W.specR, W.ValidState, W.evalStackCfg, W.stepStack,
    W.IsInGuardedStackSystem, W.modeIsRight, W.modePfxL, W.modePfxR, W.tL, W.tR,
    W.baseL_le, W.baseR_le, W.wordL_inj, W.wordR_inj,
    ⟨W.modes, W.modes_nodup, W.modes_pos, W.modes_le, W.modes_mem⟩,
    ⟨W.toksL, W.toksR, W.toksL_nodup, W.toksR_nodup, W.toksL_pos, W.toksL_le,
      W.toksR_pos, W.toksR_le, W.toks_sum_ge, W.toksL_wf, W.toksR_wf⟩,
    W.valid_modes, W.eval_injective, W.in_system_iff, W.valid_frames,
    W.nowhere_dense_L, W.nowhere_dense_R,
    W.coalesced_word_L, W.coalesced_word_R, W.state_eliminated,
    W.step_sound, W.step_none_halts,
    ⟨W.s_depth, W.depth_unbounded⟩, ⟨W.s_sweep, W.sweep_unbounded⟩,
    ⟨W.s₀, W.init_valid, W.init_compact, W.init_reaches, W.orbit_growth,
      W.orbit_word_sweep_L, W.orbit_word_sweep_R, W.modes_visited⟩⟩

/-! ### Definitional Bridge from Zero-Register `WordStackSpec` (`numRegs = 0`) -/

/-- Zero-overhead projection of a `WordStackSpec Γ Tok 0` to `GuardedStackSpec Γ Tok`. -/
@[reducible] def ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁} (ws : WordStackSpec Γ Tok 0) :
    GuardedStackSpec Γ Tok where
  word := ws.word
  stride := ws.stride
  offset := ws.offset
  base := ws.base

@[simp] theorem encGuardedHalf_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (ws : WordStackSpec Γ Tok 0) (r : Fin 0 → ℕ) :
    ∀ xs : List (Tok × ℕ), encGuardedHalf (ofWordStackSpec ws) xs = encHalf ws r xs
  | [] => rfl
  | _ :: rest => congrArg (_ +> ·) (encGuardedHalf_ofWordStackSpec ws r rest)

@[simp] theorem guardedFrameBitLen_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) (f : Tok × ℕ) :
    guardedFrameBitLen (ofWordStackSpec ws) f = frameBitLen ws f := rfl

@[simp] theorem guardedTopBitLen_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) (xs : List (Tok × ℕ)) :
    guardedTopBitLen (ofWordStackSpec ws) xs = topFrameBitLen ws xs := by
  cases xs <;> rfl

@[simp] theorem guardedStackBitLen_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) :
    ∀ xs : List (Tok × ℕ), guardedStackBitLen (ofWordStackSpec ws) xs = stackBitLen ws xs
  | [] => rfl
  | _ :: rest => congrArg (_ + ·) (guardedStackBitLen_ofWordStackSpec ws rest)

theorem guardedMergedFrames_ofWordStackSpec {Γ : Type u₁} {Tok : Type v₁}
    (ws : WordStackSpec Γ Tok 0) :
    ∀ xs : List (Tok × ℕ), MergedRunFrames ws xs → GuardedMergedFrames (ofWordStackSpec ws) xs
  | [], _ => trivial
  | [_], h => h
  | _ :: f₂ :: rest, ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, guardedMergedFrames_ofWordStackSpec ws (f₂ :: rest) h3⟩

theorem guardedAnchoredFrames_ofWordStackSpec {k : ℕ} {Tok : Type u₁}
    (ws : WordStackSpec (Fin (k + 2)) Tok 0) :
    ∀ xs : List (Tok × ℕ), AnchoredFrames ws xs → GuardedAnchoredFrames (ofWordStackSpec ws) xs
  | [], _ => trivial
  | [_], h => h
  | _ :: f₂ :: rest, h => guardedAnchoredFrames_ofWordStackSpec ws (f₂ :: rest) h

/-! ### Iteration Algebra & Constructive Soundness Theorems (`IsHalt` / `IsNotHalt`) -/

@[simp] theorem iterGuardedStack_zero {S : Type u₁} (f : S → Option S) (s : S) :
    iterGuardedStack f 0 s = some s := rfl

@[simp] theorem iterGuardedStack_succ {S : Type u₁} (f : S → Option S) (k : ℕ) (s : S) :
    iterGuardedStack f (k + 1) s = (f s).bind (iterGuardedStack f k) := by
  cases h : f s <;> simp [iterGuardedStack, h]

theorem iterGuardedStack_add {S : Type u₁} (f : S → Option S) :
    ∀ (m n : ℕ) (s : S),
      iterGuardedStack f (m + n) s = (iterGuardedStack f m s).bind (iterGuardedStack f n)
  | 0, _, _ => by simp [iterGuardedStack]
  | m + 1, n, s => by
      rw [Nat.succ_add, iterGuardedStack_succ, iterGuardedStack_succ]
      cases f s with
      | none => rfl
      | some s' => exact iterGuardedStack_add f m n s'

theorem iterGuardedStack_one {S : Type u₁} (f : S → Option S) (s : S) :
    iterGuardedStack f 1 s = f s := by
  cases h : f s <;> simp [iterGuardedStack, h]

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

/-- Every state reached by `iterGuardedStack` from `s₀` satisfies `ValidState` and is reached
    from `init []` in at least `k + 1` raw TM steps. -/
theorem GuardedStackWitness.iter_valid_and_reaches {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M) :
    ∀ (m : ℕ) {s : GuardedStackState W.StackMode W.TokL W.TokR},
      iterGuardedStack W.stepStack m W.s₀ = some s →
      W.ValidState s ∧ ∃ N, m + 1 ≤ N ∧ ((init []) [M]⊢^{N} W.evalStackCfg s)
  | 0, s, h => by
      simp only [iterGuardedStack_zero, Option.some.injEq] at h
      subst h
      rcases W.init_reaches with ⟨N₀, hN₀, hms₀⟩
      exact ⟨W.init_valid, N₀, by omega, hms₀⟩
  | m + 1, s, h => by
      have hsplit : iterGuardedStack W.stepStack (m + 1) W.s₀ =
          (iterGuardedStack W.stepStack m W.s₀).bind (iterGuardedStack W.stepStack 1) :=
        iterGuardedStack_add W.stepStack m 1 W.s₀
      rw [hsplit] at h
      rcases hm : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
      · rw [hm] at h; nomatch h
      · rw [hm] at h
        change iterGuardedStack W.stepStack 1 s_m = some s at h
        rw [iterGuardedStack_one] at h
        rcases W.iter_valid_and_reaches m hm with ⟨hval_m, N₁, hN₁, hreach_m⟩
        rcases W.step_sound s_m s hval_m h with ⟨hval_s, n₂, hprog, _, _, hstep⟩
        exact ⟨hval_s, N₁ + n₂, by have := hprog.1; omega, multiStep_trans hreach_m hstep⟩

/-- Constructive extraction of the halting macro-step when `iterGuardedStack` returns `none`. -/
theorem extract_iter_none {S : Type u₁} (f : S → Option S) :
    ∀ (m : ℕ) (s₀ : S),
      iterGuardedStack f m s₀ = none →
      ∃ j s, j < m ∧ iterGuardedStack f j s₀ = some s ∧ f s = none
  | 0, _, h => nomatch h
  | m + 1, s₀, h => by
      rw [iterGuardedStack_succ] at h
      cases hfs : f s₀ with
      | none => exact ⟨0, s₀, Nat.zero_lt_succ m, rfl, hfs⟩
      | some s₁ =>
          rw [hfs] at h
          rcases extract_iter_none f m s₁ h with ⟨j, s, hj, hij, hnone⟩
          refine ⟨j + 1, s, Nat.succ_lt_succ hj, ?_, hnone⟩
          simp [iterGuardedStack_succ, hfs, hij]

/-- **Soundness Theorem 1 (Halting Exit)**: if `iterGuardedStack W.stepStack k W.s₀ = none`,
    then `M` genuinely halts from `init []` (`IsHalt M`). -/
theorem GuardedStackWitness.halts_of_iter_none {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M)
    {m : ℕ} (hnone : iterGuardedStack W.stepStack m W.s₀ = none) :
    IsHalt M := by
  rcases extract_iter_none W.stepStack m W.s₀ hnone with ⟨j, s, _, hij, hs_none⟩
  rcases W.iter_valid_and_reaches j hij with ⟨hval, N, _, hreach⟩
  rcases W.step_none_halts s hval hs_none with ⟨n_h, cfg_h, _, hms_h, hhalt⟩
  exact ⟨cfg_h, ⟨N + n_h, multiStep_trans hreach hms_h⟩, hhalt⟩

/-- **Soundness Theorem 2 (Non-Halting Soundness)**: if `iterGuardedStack W.stepStack k W.s₀` is
    `some` for every `k : ℕ`, then `M` never halts on the blank tape (`IsNotHalt M`). -/
theorem GuardedStackWitness.isNotHalt_of_iter_some {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M)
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

/-- Corollary: if `W.stepStack` is total on `W.ValidState`, then `IsNotHalt M`. -/
theorem GuardedStackWitness.isNotHalt_of_total {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M)
    (htotal : ∀ s, W.ValidState s → (W.stepStack s).isSome = true) :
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
        rw [show m + 1 = m + 1 from rfl, iterGuardedStack_add W.stepStack m 1 W.s₀, hs_m]
        simp [iterGuardedStack, hst]

/-- **Soundness Theorem 3 (Constructive Biconditional Halting Equivalence)**:
    `M` halts on `init []` if and only if the guarded macro-orbit from `W.s₀` reaches `none`. -/
theorem GuardedStackWitness.isHalt_iff {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (W : GuardedStackWitness M) :
    IsHalt M ↔ ∃ j s, iterGuardedStack W.stepStack j W.s₀ = some s ∧ W.stepStack s = none := by
  constructor
  · rintro ⟨cfg, ⟨m, hm⟩, hnone⟩
    rcases hiter : iterGuardedStack W.stepStack m W.s₀ with _ | s_m
    · rcases extract_iter_none W.stepStack m W.s₀ hiter with ⟨j, s, _, hij, hs_none⟩
      exact ⟨j, s, hij, hs_none⟩
    · rcases W.iter_valid_and_reaches m hiter with ⟨_, N, hN, hreachN⟩
      have hsplit : N = m + ((N - (m + 1)) + 1) := by omega
      rw [hsplit, multiStep_split_after hm, multiStep_none_of_step_none hnone] at hreachN
      nomatch hreachN
  · rintro ⟨j, s, hij, hs_none⟩
    have hnone_succ : iterGuardedStack W.stepStack (j + 1) W.s₀ = none := by
      rw [iterGuardedStack_add W.stepStack j 1 W.s₀, hij]
      simp [iterGuardedStack, hs_none]
    exact W.halts_of_iter_none hnone_succ

/-- **Anti-Vacuity & Anti-1-Step-Unrolling Theorem**:
    Every `HasGuardedStackReduction M` admits valid states of arbitrarily large encoded bit-length
    and single macro-transitions requiring arbitrarily many raw TM steps (`∀ C, ∃ s s' n,
        C ≤ n`). -/
theorem hasGuardedStackReduction_unbounded {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    {M : Machine (Fin (k + 2)) Λ} (h : HasGuardedStackReduction M) :
    ∀ C : ℕ, ∃ (cfg₁ cfg₂ : Cfg (Fin (k + 2)) Λ) (n : ℕ),
      C + 1 ≤ n ∧ (cfg₁ [M]⊢^{n} cfg₂) := by
  rcases h with ⟨StackMode, TokL, TokR, specL, specR, ValidState, evalStackCfg, stepStack,
    IsInGuardedStackSystem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨s_sweep, hsweep⟩, _⟩
  intro C
  rcases hsweep C with ⟨_, s', n, _, hCn, _, _, _, hreach, _⟩
  exact ⟨evalStackCfg (s_sweep C), evalStackCfg s', n, hCn, hreach⟩

end GuardedStack

section TrulyNowhereDenseHelpers

private def takeBlankPrefix {Γ : Type u₁} [Inhabited Γ] : ℕ → ListBlank Γ → List Γ
  | 0, _ => []
  | n + 1, t => t.head :: takeBlankPrefix n t.tail

private theorem nth_cons_zero_aux {Γ : Type u₁} [Inhabited Γ] (a : Γ) (t : ListBlank Γ) :
    (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]

private theorem nth_cons_succ_aux {Γ : Type u₁} [Inhabited Γ] (a : Γ) (t : ListBlank Γ) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem nth_append_lt_aux {Γ : Type u₁} [Inhabited Γ] :
    ∀ (l : List Γ) (t : ListBlank Γ) (i : ℕ) (hi : i < l.length),
      (l +> t).nth i = l[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, t, 0, _ => nth_cons_zero_aux a (l +> t)
  | a :: l, t, i + 1, hi => by
      change (a >> (l +> t)).nth (i + 1) = l[i]'(Nat.lt_of_succ_lt_succ hi)
      rw [nth_cons_succ_aux]
      exact nth_append_lt_aux l t i (Nat.lt_of_succ_lt_succ hi)

private theorem takeBlankPrefix_length {Γ : Type u₁} [Inhabited Γ] :
    ∀ (n : ℕ) (t : ListBlank Γ), (takeBlankPrefix n t).length = n
  | 0, _ => rfl
  | n + 1, t => congrArg Nat.succ (takeBlankPrefix_length n t.tail)

private theorem nth_takeBlankPrefix_lt {Γ : Type u₁} [Inhabited Γ] :
    ∀ (n : ℕ) (t : ListBlank Γ) (i : ℕ) (hi : i < n),
      (takeBlankPrefix n t)[i]'(by rw [takeBlankPrefix_length]; exact hi) = t.nth i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, t, 0, _ => by
      change t.head = t.nth 0
      exact (ListBlank.nth_zero t).symm
  | n + 1, t, i + 1, hi => by
      have ih := nth_takeBlankPrefix_lt n t.tail i (Nat.lt_of_succ_lt_succ hi)
      rw [ListBlank.nth_succ]
      exact ih

/-- Monotonicity: cylinder-exclusion nowhere-density strictly implies the legacy empty-interior
    predicate `IsNowhereDenseFamily`. -/
theorem IsTrulyNowhereDenseFamily.toIsNowhereDenseFamily {Γ : Type u₁} {S : Type v₁} [Inhabited Γ]
    {Valid : S → Prop} {enc : S → ListBlank Γ}
    (h : IsTrulyNowhereDenseFamily Valid enc) :
    IsNowhereDenseFamily Valid enc := by
  intro s hs n
  rcases h s hs n with ⟨ext, _, hforb⟩
  let pref := takeBlankPrefix n (enc s)
  have hplen : pref.length = n := takeBlankPrefix_length n (enc s)
  refine ⟨(pref ++ ext) +> (default : ListBlank Γ), ?_, ?_⟩
  · intro i hi
    have hi' : i < pref.length := by omega
    have hlt : i < (pref ++ ext).length := by simp [List.length_append]; omega
    rw [nth_append_lt_aux (pref ++ ext) default i hlt]
    rw [List.getElem_append_left hi']
    exact nth_takeBlankPrefix_lt n (enc s) i hi
  · intro s' hs' heq
    apply hforb s' hs'
    constructor
    · intro i hi
      have hi' : i < pref.length := by omega
      have hlt : i < (pref ++ ext).length := by simp [List.length_append]; omega
      rw [heq, nth_append_lt_aux (pref ++ ext) default i hlt, List.getElem_append_left hi']
      exact nth_takeBlankPrefix_lt n (enc s) i hi
    · intro j hj
      have hlt : n + j < (pref ++ ext).length := by simp [List.length_append, hplen]; omega
      rw [heq, nth_append_lt_aux (pref ++ ext) default (n + j) hlt]
      have hge : pref.length ≤ n + j := by omega
      rw [List.getElem_append_right hge]
      congr 1
      omega

/-- One-line constructor: any uniform non-empty forbidden finite factor `pat` directly certifies
    `IsTrulyNowhereDenseFamily` (cylinder exclusion). -/
theorem isTrulyNowhereDenseFamily_of_noFactor {Γ : Type u₁} {S : Type v₁} [Inhabited Γ]
    (Valid : S → Prop) (enc : S → ListBlank Γ) (pat : List Γ) (hne : pat ≠ [])
    (hforb : ∀ s, Valid s → ∀ pos : ℕ,
      ¬∀ j (hj : j < pat.length), (enc s).nth (pos + j) = pat[j]) :
    IsTrulyNowhereDenseFamily Valid enc := by
  intro s _ n
  exact ⟨pat, hne, fun s' hs' ⟨_, hmatch⟩ => hforb s' hs' n hmatch⟩

end TrulyNowhereDenseHelpers

end

end BusyBeaver
