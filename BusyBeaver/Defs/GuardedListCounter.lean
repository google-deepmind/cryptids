/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs.Segmented
public import BusyBeaver.Defs.GuardedStack

/-!
# Guarded list-counter reduction schema (`BusyBeaver.Defs.GuardedListCounter`)

Constructive `Bool`-guarded two-sided delimited unary-counter list systems
(`GLCState`, `GuardedListCounterSys`, `HasGuardedListCounterReduction`) with:
- active-side `IsTrulyNowhereDenseFamily` (Cantor cylinder exclusion, `GLC-3`),
- control-state macro-elimination `∃ q_elim : Λ` (`GLC-4`),
- canonical `MergedCounterSide` (including `NoAdjStride0` blocking adjacent fixed
  `stride = 0` records and `NoTripleCommute` blocking 3 consecutive pure-body commuting frames,
  while preserving length-2 parity pairs and delimited adjacent records) and
  `AnchoredCounterSide` representations,
- bounded record specs `IsValidGuardedRecordSpec` with `|body| ≤ 8`,
- kernel-tied oriented mode decoding `IsOrientedListCounterModes` binding `(modeIsRight, modePfxL,
  modePfxR)` directly to `evalListCounterCfg` with blank-trimmed cushions `glcEffCushionLen`,
- global `evalListCounterCfg` injectivity on `ValidState`,
- unified directed anti-peeling law `CounterUnifiedJBLU` (`CounterHalfUpdate` with exact shared
  suffix, joint `rdL + rdR ≤ k + 16` and `wrL + wrR ≤ k + 16`, `¬ (shrinkPeelL ∧ shrinkPeelR)`,
  directed same-orientation gate, and signed orientation bounce tied to `GLCFinalStepDir` inside
  `StrictCounterProgress`),
- bounded halting branch fidelity `k_halt ≤ 64` (`GLC-1`),
- blank-tape mode visitation (`∀ m : ListCounterMode, ∃ n_m ≤ 2048, ... s_m.mode = m`),
- unit-consistent `orbit_grow` (`2 ≤ r.2 ∧ 12 ≤ r.2 * stride * |body|`), and
- on-orbit + parametric whole-record counter sweeps.

Part of the trusted definitions re-exported by `BusyBeaver.Defs`.
-/

@[expose] public section

open Mathlib Relation Nat Turing

namespace BusyBeaver

section
universe u₁ v₁ w₁ x₁ y₁

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

/-- Specification for one half-tape of a delimited unary-counter list system. -/
structure CounterRecordSpec (Γ : Type u₁) (Tok : Type v₁) where
  delim : Tok → List Γ
  body : Tok → List Γ
  sfx : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ

/-- Evaluates a single counter record `(t, n)` into its `List Γ` bit-segment:
    `(delim t) ++ ((body t) ^ (stride t * n + offset t)) ++ (sfx t)`. -/
def evalCounterRecord {Γ : Type u₁} {Tok : Type v₁}
    (spec : CounterRecordSpec Γ Tok) (r : Tok × ℕ) : List Γ :=
  spec.delim r.1 ++ ((spec.body r.1) ^ (spec.stride r.1 * r.2 + spec.offset r.1)) ++ spec.sfx r.1

/-- Evaluates a list of delimited unary-counter records `List (Tok × ℕ)` onto `default`. -/
def encCounterHalf {Γ : Type u₁} {Tok : Type v₁} [Inhabited Γ]
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → ListBlank Γ
  | [] => default
  | r :: rs => (evalCounterRecord spec r) +> encCounterHalf spec rs

/-- Symbolic state of a two-sided guarded list-counter system: finite control `mode` plus left
and right stacks of `(token, count)` counter records. -/
structure GLCState (Mode : Type u₁) (TokL : Type v₁) (TokR : Type w₁) where
  mode : Mode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
  deriving DecidableEq, Repr

/-- Machine-independent specification of a guarded two-sided list-counter dynamical system over
tape alphabet `Γ`. Does not reference any TM state type `Λ` or `Machine Γ Λ`. -/
structure GuardedListCounterSys (Γ : Type u₁) (Mode : Type v₁)
    (TokL : Type w₁) (TokR : Type x₁) where
  specL : CounterRecordSpec Γ TokL
  specR : CounterRecordSpec Γ TokR
  validState : GLCState Mode TokL TokR → Bool
  stepMacro : GLCState Mode TokL TokR → Option (GLCState Mode TokL TokR)
  start : GLCState Mode TokL TokR

/-- Tail-recursive `n`-step macro-orbit iteration: returns `some s_n` if `stepMacro` succeeds `n`
consecutive times from `s`, or `none` if an earlier step returned `none`. -/
def iterGuardedMacro {State : Type u₁} (stepMacro : State → Option State) :
    ℕ → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match stepMacro s with
    | none => none
    | some s' => iterGuardedMacro stepMacro n s'

/-- Concrete symbol length of a single counter record `(t, d)`. -/
def recordBitLen {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok) (r : Tok × ℕ) : ℕ :=
  (evalCounterRecord spec r).length

/-- Total concrete symbol length of a stack of counter records. -/
def stackRecordBitLen {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok) :
    List (Tok × ℕ) → ℕ
  | [] => 0
  | r :: rest => recordBitLen spec r + stackRecordBitLen spec rest

/-- Concrete symbol length of the top record of `X` (`0` if `X = []`). -/
def topRecordBitLen {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok) :
    List (Tok × ℕ) → ℕ
  | [] => 0
  | r :: _ => recordBitLen spec r

/-- Total concrete symbol length across both stacks of `s`. -/
def totalRecordBitLen {Γ : Type u₁} {Mode : Type v₁} {TokL : Type w₁} {TokR : Type x₁}
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (s : GLCState Mode TokL TokR) : ℕ :=
  stackRecordBitLen specL s.L + stackRecordBitLen specR s.R

/-- Blank-tail canonicalization: if `X` is non-empty, its bottom-most (last) record contains at
least one non-zero symbol (`≠ 0`), forbidding trailing pure-zero records before `default`. -/
def AnchoredCounterSide {Γ : Type u₁} {Tok : Type v₁} [OfNat Γ 0]
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [r] => ∃ x ∈ evalCounterRecord spec r, x ≠ (0 : Γ)
  | _ :: r₂ :: rest => AnchoredCounterSide spec (r₂ :: rest)

/- Canonical merged counter records:
- fixed tokens (`stride = 0`) carry count `d = 0`;
- `NoAdjStride0`: no two adjacent fixed (`stride = 0`) records may appear;
- no two adjacent pure-body repeatable runs (`delim = [] ∧ sfx = []`) share the same `body` word
  (while delimited adjacent records with `sfx ≠ []` remain permitted);
- `NoTripleCommute`: no three consecutive pure-body (`delim = [] ∧ sfx = []`) records may have
  pairwise commuting bodies (`body₁ ++ body₂ = body₂ ++ body₁ ∧ body₂ ++ body₃ = body₃ ++ body₂`),
  while preserving length-2 parity pairs and delimited record triples. -/
def MergedCounterSide {Γ : Type u₁} {Tok : Type v₁}
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → Prop
  | [] => True
  | [(t, d)] => spec.stride t = 0 → d = 0
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      (spec.stride t₁ = 0 → d₁ = 0) ∧
      (spec.stride t₁ = 0 → spec.stride t₂ ≠ 0) ∧
      ¬(1 ≤ spec.stride t₁ ∧
        spec.delim t₁ = [] ∧ spec.sfx t₁ = [] ∧
        spec.delim t₂ = [] ∧ spec.sfx t₂ = [] ∧
        spec.body t₁ = spec.body t₂) ∧
      (match rest with
       | [] => True
       | (t₃, _) :: _ =>
           ¬(spec.delim t₁ = [] ∧ spec.sfx t₁ = [] ∧
             spec.delim t₂ = [] ∧ spec.sfx t₂ = [] ∧
             spec.delim t₃ = [] ∧ spec.sfx t₃ = [] ∧
             spec.body t₁ ++ spec.body t₂ = spec.body t₂ ++ spec.body t₁ ∧
             spec.body t₂ ++ spec.body t₃ = spec.body t₃ ++ spec.body t₂)) ∧
      MergedCounterSide spec ((t₂, d₂) :: rest)

/-- `ConsumesTopCounter spec X X'`: a single macro-step consumes the entire top record `r` of
`X = r :: rest`, either leaving a bounded cap `cap ++ rest` (`cap.length ≤ 2` and
`stackRecordBitLen
    spec cap ≤ 6`) or merging a bounded `≤ 4`-symbol cap into the next record of `rest`. -/
def ConsumesTopCounter {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok)
    (X X' : List (Tok × ℕ)) : Prop :=
  ∃ r rest, X = r :: rest ∧
    ((∃ cap, cap.length ≤ 2 ∧ stackRecordBitLen spec cap ≤ 6 ∧ X' = cap ++ rest) ∨
     (∃ t₂ d₂ d₂' rest₂,
        rest = (t₂, d₂) :: rest₂ ∧
        X' = (t₂, d₂') :: rest₂ ∧
        recordBitLen spec (t₂, d₂') ≤ recordBitLen spec (t₂, d₂) + 4))

/-- Strips trailing `0` symbols from a mode view prefix `v` so blank-tape zeros (`v +> default =
default`) cannot fabricate phantom cushion bits when the underlying stack is empty. -/
def glcDropTrailingZeros {Γ : Type u₁} [DecidableEq Γ] [OfNat Γ 0] : List Γ → List Γ
  | [] => []
  | x :: xs =>
      match glcDropTrailingZeros xs with
      | [] => if x = 0 then [] else [x]
      | rest => x :: rest

/-- Observable symbol cushion contributed by mode prefix `v : List Γ` in front of stack `X`:
returns `0` definitionally when `v = []`; when `X ≠ []` (`AnchoredCounterSide` guarantees a
non-zero symbol in `X`), every cell of `v` is observable (`v.length`); when `X = []`, trailing
zeros merge into `default` so only `(glcDropTrailingZeros v).length` symbols are observable. -/
def glcEffCushionLen {Γ : Type u₁} {Tok : Type v₁} [DecidableEq Γ] [OfNat Γ 0]
    (v : List Γ) (X : List (Tok × ℕ)) : ℕ :=
  match v, X with
  | [], _ => 0
  | _, [] => (glcDropTrailingZeros v).length
  | _, _ :: _ => v.length

/-- Physical tape-head movement direction `Dir` executed by `M` in a single raw step from `cfg`
(`none` if `cfg` halts). -/
def glcStepMoveDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) : Cfg Γ Λ → Option Dir
  | ⟨none, _⟩ => none
  | ⟨some q, T⟩ => (M q T.1).map fun ⟨_, a⟩ => a.dir

/-- `GLCFinalStepDir M c k d` holds when the final raw transition `(k - 1 → k)` of a `k`-step
execution from `c` physically moves the tape head in direction `d : Dir`, preventing purely
unidirectional TMs from spoofing a `dirFlip` bounce via `<{{q}}` vs `{{q}}>` syntax. -/
def GLCFinalStepDir {Γ : Type u₁} {Λ : Type v₁} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (k : ℕ) (d : Dir) : Prop :=
  ∃ c_prev, multiStep M c (k - 1) = some c_prev ∧ glcStepMoveDir M c_prev = some d

/-- Kernel-tied oriented mode decoding for `HasGuardedListCounterReduction`: binds every mode
`m : Mode` to an explicit head orientation `modeIsRight m : Bool` and bounded prefix lists
`modePfxL m`, `modePfxR m : List Γ` (`length ≤ 8`), tying:
- `modeIsRight
    m = false` ↦ `(modePfxL m +> encCounterHalf specL L) <{{q}} (modePfxR m +> encCounterHalf specR
        R)`
- `modeIsRight
    m = true`  ↦ `(modePfxL m +> encCounterHalf specL L) {{q}}> (modePfxR m +> encCounterHalf specR
        R)`
(Explicit head-bit configurations `⟨some q, ⟨b, encL, encR⟩⟩` are represented identically by
`modeIsRight m = true`, `modePfxR m = [b]`, automatically accounting for the head bit inside
`glcEffCushionLen` without phantom `.tail` offsets.) -/
def IsOrientedListCounterModes {Γ : Type u₁} {Λ : Type v₁} {Mode : Type w₁}
    {TokL : Type x₁} {TokR : Type y₁} [Inhabited Γ]
    (specL : CounterRecordSpec Γ TokL)
    (specR : CounterRecordSpec Γ TokR)
    (evalCfg : GLCState Mode TokL TokR → Cfg Γ Λ)
    (modeIsRight : Mode → Bool)
    (modePfxL modePfxR : Mode → List Γ) : Prop :=
  ∀ m : Mode,
    (modePfxL m).length ≤ 8 ∧
    (modePfxR m).length ≤ 8 ∧
    ∃ q : Λ,
      match modeIsRight m with
      | false =>
          ∀ L R, evalCfg ⟨m, L, R⟩ =
            (modePfxL m +> encCounterHalf specL L) <{{q}}
              (modePfxR m +> encCounterHalf specR R)
      | true =>
          ∀ L R, evalCfg ⟨m, L, R⟩ =
            (modePfxL m +> encCounterHalf specL L) {{q}}>
              (modePfxR m +> encCounterHalf specR R)

/-- Half-side local update decomposing `xs ↦ xs'` against an exact shared suffix `rest`:
- **Case A** (full prefix edit / multi-frame sweep):
  `xs = u ++ rest`, `xs' = v ++ rest`, `rd = stackRecordBitLen spec u`,
  `wr = stackRecordBitLen spec v`, `peeledSameTok = false`.
- **Case B** (deep repeating frame `(t, d)` preserved with exact shared suffix `rest`):
  `xs = u ++ (t, d) :: rest`, `xs' = v ++ (t, d') :: rest`, `1 ≤ spec.stride t`,
  `rd = stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length`,
  `wr = stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length`,
  `peeledSameTok = decide (d' < d ∧ 2 ≤ d)`. -/
def CounterHalfUpdate {Γ : Type u₁} {Tok : Type v₁} (spec : CounterRecordSpec Γ Tok)
    (xs xs' : List (Tok × ℕ)) (rd wr : ℕ) (peeledSameTok : Bool) : Prop :=
  (∃ u v rest, xs = u ++ rest ∧ xs' = v ++ rest ∧
    rd = stackRecordBitLen spec u ∧ wr = stackRecordBitLen spec v ∧
    peeledSameTok = false) ∨
  (∃ u v t d d' rest, xs = u ++ (t, d) :: rest ∧ xs' = v ++ (t, d') :: rest ∧
    1 ≤ spec.stride t ∧
    rd = stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length ∧
    wr = stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length ∧
    peeledSameTok = decide (d' < d ∧ 2 ≤ d))

/-- Unified Directed Joint Bounded Local Update anti-peeling law (`CounterUnifiedJBLU`, `GLC-2`):
- Requires `1 ≤ k` raw TM steps.
- Decomposes BOTH stacks via `CounterHalfUpdate` with joint budgets `rdL + rdR ≤ k + 16` and
  `wrL + wrR ≤ k + 16`.
- Forbids simultaneous non-growing peels `¬ (shrinkPeelL ∧ shrinkPeelR)`.
- **Directed same-orientation gate:** whenever `isRight = isRight'`, the active side satisfies
  `peel = false`, and the passive side cannot shrink (modulo blank-tail zero absorption to `[]`).
- **Signed orientation bounce:**
  `peelL = true` needs strict `L` growth or `isRight = false ∧ isRight' = true` (bouncing right off
  `L`) with total effective bit conservation; `peelR = true` needs strict `R` growth or
  `isRight = true ∧ isRight' = false` (bouncing left off `R`) with total effective bit conservation.
  Paired with unconditional `GLCFinalStepDir` inside `StrictCounterProgress`. -/
def CounterUnifiedJBLU {Γ : Type u₁} {TokL : Type v₁} {TokR : Type w₁}
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (k : ℕ) : Prop :=
  1 ≤ k ∧
  ∃ rdL wrL rdR wrR peelL peelR,
    CounterHalfUpdate specL L L' rdL wrL peelL ∧
    CounterHalfUpdate specR R R' rdR wrR peelR ∧
    rdL + rdR ≤ k + 16 ∧
    wrL + wrR ≤ k + 16 ∧
    ¬ ((peelL = true ∧ ¬ (cL + stackRecordBitLen specL L < cL' + stackRecordBitLen specL L')) ∧
       (peelR = true ∧ ¬ (cR + stackRecordBitLen specR R < cR' + stackRecordBitLen specR R'))) ∧
    (isRight = isRight' →
      if isRight then
        (L' = [] ∨ cL + stackRecordBitLen specL L ≤ cL' + stackRecordBitLen specL L') ∧
        peelR = false
      else
        (R' = [] ∨ cR + stackRecordBitLen specR R ≤ cR' + stackRecordBitLen specR R') ∧
        peelL = false) ∧
    (peelL = true →
      cL + stackRecordBitLen specL L < cL' + stackRecordBitLen specL L' ∨
      (isRight = false ∧ isRight' = true ∧
        cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
          cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R')) ∧
    (peelR = true →
      cR + stackRecordBitLen specR R < cR' + stackRecordBitLen specR R' ∨
      (isRight = true ∧ isRight' = false ∧
        cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
          cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R'))

/-- Per-step progress law (`GLC-2`): ties signed `CounterUnifiedJBLU` directly to the
kernel-verified mode orientation `modeIsRight`, blank-trimmed mode-cushion lengths
`glcEffCushionLen`, and unconditional `GLCFinalStepDir` on every head orientation flip:
- `true → false` MUST end with a physical `Dir.left` transition;
- `false → true` MUST end with a physical `Dir.right` transition. -/
def StrictCounterProgress {Γ : Type u₁} {Λ : Type v₁} {Mode : Type w₁}
    {TokL : Type x₁} {TokR : Type y₁}
    [DecidableEq Γ] [Inhabited Γ] [OfNat Γ 0] [Inhabited Λ]
    (M : Machine Γ Λ)
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (evalCfg : GLCState Mode TokL TokR → Cfg Γ Λ)
    (modeIsRight : Mode → Bool)
    (modePfxL modePfxR : Mode → List Γ)
    (s s' : GLCState Mode TokL TokR) (k : ℕ) : Prop :=
  let cL := glcEffCushionLen (modePfxL s.mode) s.L
  let cR := glcEffCushionLen (modePfxR s.mode) s.R
  let cL' := glcEffCushionLen (modePfxL s'.mode) s'.L
  let cR' := glcEffCushionLen (modePfxR s'.mode) s'.R
  CounterUnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
    cL cR cL' cR' s.L s'.L s.R s'.R k ∧
  (modeIsRight s.mode = true → modeIsRight s'.mode = false →
    GLCFinalStepDir M (evalCfg s) k Dir.left) ∧
  (modeIsRight s.mode = false → modeIsRight s'.mode = true →
    GLCFinalStepDir M (evalCfg s) k Dir.right)

/-- Structural bounds on each record tag in `spec`: `|delim| ≤ 4`, `1 ≤ |body| ≤ 8`,
`|sfx| ≤ 4`, `stride ≤ 8`, `1 ≤ offset ≤ 8`, normalized `offset = 1` for fixed (`stride = 0`)
tags, and `1 ≤ stride` for bare 1-cell tags. -/
def IsValidGuardedRecordSpec {Γ : Type u₁} {Tok : Type v₁}
    (spec : CounterRecordSpec Γ Tok) : Prop :=
  ∀ t : Tok,
    (spec.delim t).length ≤ 4 ∧
    1 ≤ (spec.body t).length ∧ (spec.body t).length ≤ 8 ∧
    (spec.sfx t).length ≤ 4 ∧
    spec.stride t ≤ 8 ∧
    1 ≤ spec.offset t ∧ spec.offset t ≤ 8 ∧
    (spec.stride t = 0 → spec.offset t = 1) ∧
    (spec.delim t = [] ∧ spec.sfx t = [] ∧ (spec.body t).length = 1 → 1 ≤ spec.stride t)

/--
Trusted Definition (`HasGuardedListCounterReduction`):
The blank-tape trajectory of `M` reduces with exact fate equivalence (`IsNotHalt` and `IsHalt`)
to a constructive `Bool`-guarded two-sided list-counter dynamical system `sys`:
1. Finite mode alphabet (`2..8` modes) and distinct record alphabets (`1..8` tags/side,
    `3 ≤ |TokL| + |TokR|`).
2. Bounded record specs (`IsValidGuardedRecordSpec`, `|body| ≤ 8`) allowing interior pure-zero runs
   while forcing bare 1-cell tokens to be repeatable (`1 ≤ stride`).
3. Kernel-tied oriented mode decoding (`IsOrientedListCounterModes`, `|modePfxL|, |modePfxR| ≤ 8`).
4. Canonical valid states: `MergedCounterSide` (including `NoAdjStride0` + pure-body
   `NoTripleCommute`), `AnchoredCounterSide`
   (no trailing pure-zero record at the open blank end),
   and global `evalListCounterCfg` injectivity.
5. **Active-side `IsTrulyNowhereDenseFamily` (`GLC-3`)**: at least one side (`L` or `R`) satisfies
   true Cantor cylinder-exclusion nowhere-density on `ValidState` *and* grows on the blank-tape
   orbit (`≤ 2048` steps) to `≥ 2` records with a `≥ 12`-symbol record.
6. **Control-state macro-elimination (`GLC-4`)**: at least one raw TM control state `q_elim : Λ`
   is absent from `(evalListCounterCfg s).q` across all valid states.
7. **Inductive closure & `StrictCounterProgress` (directed signed `CounterUnifiedJBLU` +
   unconditional `GLCFinalStepDir`, `GLC-2`)**.
8. **Bounded halting branch fidelity (`GLC-1`)**: `stepMacro s = none → ∃ k_halt cfg_h,
    k_halt ≤ 64 ∧ ... (step M cfg_h).isNone`.
9. **Blank-tape entry, blank-tape mode visitation (`modes_visited`, `n_m ≤ 2048`), multi-record
   unit-consistent orbit growth, and on-orbit accelerated sweep (`≤ 2048` steps)**.
10.
    **Unbounded `ValidState` depth and parametric `∀ n : ℕ` single-step counter sweep (`n + 2 ≤
        k`)**.
-/
def HasGuardedListCounterReduction {k : ℕ} {Λ : Type u₁} [Inhabited Λ]
    (M : Machine (Fin (k + 2)) Λ) : Prop :=
  ∃ (ListCounterMode TokL TokR : Type)
    (_ : DecidableEq ListCounterMode)
    (_ : DecidableEq TokL)
    (_ : DecidableEq TokR)
    (sys : GuardedListCounterSys (Fin (k + 2)) ListCounterMode TokL TokR)
    (evalListCounterCfg : GLCState ListCounterMode TokL TokR → Cfg (Fin (k + 2)) Λ)
    (modeIsRight : ListCounterMode → Bool)
    (modePfxL modePfxR : ListCounterMode → List (Fin (k + 2))),
    -- (1) Finite mode alphabet (2..8 modes)
    (∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes) ∧
    -- (2) Finite distinct record alphabets (1..8 per side, ≥ 3 total)
    (∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR)) ∧
    -- (3) Bounded record specifications
    IsValidGuardedRecordSpec sys.specL ∧
    IsValidGuardedRecordSpec sys.specR ∧
    -- (4) Kernel-tied oriented mode decoding (≤ 8-symbol prefixes)
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR ∧
    -- (5) Canonical merged (`NoAdjStride0` + `NoTripleCommute`) & blank-anchored valid states +
    -- global injectivity
    (∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R) ∧
    (∀ s₁ s₂, sys.validState s₁ = true → sys.validState s₂ = true →
      evalListCounterCfg s₁ = evalListCounterCfg s₂ → s₁ = s₂) ∧
    -- (6) Active-side IsTrulyNowhereDenseFamily (cylinder exclusion, closing GLC-3)
    ((IsTrulyNowhereDenseFamily (fun s => sys.validState s = true)
        (fun s => encCounterHalf sys.specL s.L) ∧
      ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
        2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r) ∨
     (IsTrulyNowhereDenseFamily (fun s => sys.validState s = true)
        (fun s => encCounterHalf sys.specR s.R) ∧
      ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
        2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r)) ∧
    -- (6b) Control-state macro-elimination (`GLC-4`): at least one raw TM state is absent
    (∃ q_elim : Λ, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim) ∧
    -- (7) Inductive ValidState closure & UnifiedJBLU + GLCFinalStepDir simulation (`GLC-2`)
    (∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress M sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep M (evalListCounterCfg s) k_step = some (evalListCounterCfg s')) ∧
    -- (8) Exact bounded halting branch fidelity (`GLC-1`: k_halt ≤ 64)
    (∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep M (evalListCounterCfg s) k_halt = some cfg_h ∧ (step M cfg_h).isNone) ∧
    -- (9) Blank-tape entry, mode visitation (`modes_visited`), orbit growth, and sweep (≤ 2048)
    sys.validState sys.start = true ∧
    sys.start.L.length + sys.start.R.length ≤ 4 ∧
    ReachesPlus M (init []) (evalListCounterCfg sys.start) ∧
    (∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧
      s_m.mode = m) ∧
    (∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length))) ∧
    (∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep M (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))) ∧
    -- (10) Unbounded ValidState stack depth + parametric ∀ n single-step counter sweep
    (∀ D : ℕ, ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length) ∧
    (∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (s_fam n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (s_fam n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep M (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨
           (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R)))

-- END TRUSTED DEFINITIONS

end

end BusyBeaver
