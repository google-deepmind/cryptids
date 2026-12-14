/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat

/-!
# Locked Shared Core (`SolutionPart0`) for `797:#676 / 608:#511` (`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`)

Provides the locked, strictly isolated `HasOneSidedWordStackReduction` specification and foundational
lemmas for `m_1rb1rf_1lc0rb_1rd0lc_1le1ra_0rc1lb_hhh1re`:
- 5 nullary modes (`StackMode`: `rA`, `rB`, `lC`, `rD`, `lE`), distinct TM states `{0, 1, 2, 3, 4}`,
  eliminating `q_elim = 5 = F`, zero cushions (`modePfxL = []`, `modePfxR = []`).
- Left nowhere-dense alphabet (`TokL = {LZ=[0], LO=[1], LW=[0,0,1,1,1]}`, all `stride=1, offset=1`,
  `base=[]`, `tL = .LW`), forbidding `[0, 1, 0]` (`NoFactor [0, 1, 0]`) directly via `winOkL`.
- Right dense universal alphabet (`TokR = {RZ=[0], RO=[1], RT=[0,0,1]}`, all `stride=1, offset=1`,
  `base=[]`, `tR = .RT`), uniquely parsing every `ListBlank (Fin 2)` with `winOkR` forbidding
  `t₁ = t₂` and `(RZ, d ≥ 1) :: RO`, and `tailOkR` forbidding trailing `RZ`.
- Pure data-driven `guardSpec : OneSidedWordStackGuard StackMode TokL TokR 11` (`dfa := .leftSide`,
  `topDown := true`, `12` states `≤ 48`) strictly isolated from `stepStack`, `tm676`, and `ListBlank`.
- Core `ListBlank` / encoding / push-preservation / `evalOneSidedDfa` finite-prefix bridge /
  4 inductive raw-TM sweeps (`sweep_rB_ones`, `sweep_lC_ones`, `sweep_rB_001`, `sweep_lC_00111`) /
  `GSFinalStepDir`, `HalfUpdate`, and `UnifiedJBLU` modular helpers.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `specL`, `specR`,
-- `guardSpec`, and `stepStack` (Strictly Isolated for ComparatorMain Check 8l)
-- ============================================================================

/-- Five zero-cushion control modes of Holdout `#676` (`F = 5` eliminated). -/
inductive StackMode
  | rA
  | rB
  | lC
  | rD
  | lE
  deriving DecidableEq, Repr

/-- Left half-tape word-stack tokens (nowhere-dense `NoFactor [0, 1, 0]`; `stride = 1, offset = 1`). -/
inductive TokL
  | LZ
  | LO
  | LW
  deriving DecidableEq, Repr

/-- Right half-tape word-stack tokens (dense universal binary parse; `stride = 1, offset = 1`). -/
inductive TokR
  | RZ
  | RO
  | RT
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .LZ => [0]
    | .LO => [1]
    | .LW => [0, 0, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .RZ => [0]
    | .RO => [1]
    | .RT => [0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack`, `tm676`, `ListBlank`) -----

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | .lC, _ => true
  | .rA, (.LO, (c, _)) :: _ => decide (1 ≤ c.val)
  | .rA, _ => false
  | .rB, (.LO, (c, _)) :: _ => decide (2 ≤ c.val)
  | .rB, (.LZ, (c, _)) :: (.LO, (c₂, _)) :: _ =>
      if c₂.val == 1 then c.val == 2 else true
  | .rB, (.LZ, _) :: _ => true
  | .rB, (.LW, _) :: _ => true
  | .rB, [] => false
  | .rD, (.LO, (c, _)) :: _ => (c.val == 0) || decide (3 ≤ c.val)
  | .rD, _ => false
  | .lE, (.LO, (c₁, _)) :: (.LZ, (c₂, _)) :: _ => (c₁.val == 0) && decide (1 ≤ c₂.val)
  | .lE, (.LO, (c₁, _)) :: (.LW, _) :: _ => c₁.val == 0
  | .lE, _ => false

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | _, _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (t₁, (c₁, _)), (t₂, (c₂, _)), opt₃ =>
      if t₁ == t₂ then false
      else
        let ok12 : Bool :=
          match t₁, t₂ with
          | .LZ, .LO =>
              if c₂.val == 0 then false
              else if c₁.val == 0 then c₂.val != 1
              else decide (c₂.val < 2)
          | _, _ => true
        let ok23 : Bool :=
          match t₂, opt₃ with
          | .LZ, some (.LO, (c₃, _)) =>
              if c₃.val == 1 then c₂.val == 1 else true
          | _, _ => true
        ok12 && ok23

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.LZ, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.RZ, _), (.RZ, _), _ => false
  | (.RO, _), (.RO, _), _ => false
  | (.RT, _), (.RT, _), _ => false
  | (.RZ, (c₁, _)), (.RO, _), _ => c₁.val == 0
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.RZ, _) => false
  | _ => true

def isHeadRO : List (TokR × WordStackCountTag) → Bool
  | (.RO, _) :: _ => true
  | _ => false

def isHeadRZ0RO : List (TokR × WordStackCountTag) → Bool
  | (.RZ, (c, _)) :: (.RO, _) :: _ => c.val == 0
  | _ => false

def dfaSeedL (m : StackMode) (tagR : List (TokR × WordStackCountTag)) (_hasMore : Bool) : Fin 12 :=
  match m with
  | .rA => ⟨0, by decide⟩
  | .rB => if isHeadRO tagR then ⟨8, by decide⟩ else ⟨0, by decide⟩
  | .lC =>
      if isHeadRO tagR then ⟨2, by decide⟩
      else if isHeadRZ0RO tagR then ⟨4, by decide⟩
      else ⟨3, by decide⟩
  | .rD =>
      if isHeadRO tagR then ⟨0, by decide⟩
      else if isHeadRZ0RO tagR then ⟨11, by decide⟩
      else ⟨9, by decide⟩
  | .lE => ⟨9, by decide⟩

def dfaStepL (q : Fin 12) (f : TokL × WordStackCountTag) : Fin 12 :=
  let t := f.1
  let c := f.2.1.val
  match q.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 =>
      match t with
      | .LZ => if c != 2 then ⟨5, by decide⟩ else ⟨0, by decide⟩
      | .LO => if c == 0 then ⟨6, by decide⟩ else ⟨0, by decide⟩
      | .LW => ⟨0, by decide⟩
  | 3 =>
      match t with
      | .LZ => if 2 ≤ c then ⟨5, by decide⟩ else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 4 =>
      match t with
      | .LZ =>
          if 2 ≤ c then ⟨5, by decide⟩
          else if c == 0 then ⟨7, by decide⟩
          else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 5 =>
      match t with
      | .LO => if c == 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 6 =>
      match t with
      | .LZ => if c == 0 then ⟨7, by decide⟩ else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 7 =>
      match t with
      | .LO => if c == 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 8 =>
      match t with
      | .LZ => if c == 2 then ⟨5, by decide⟩ else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 9 =>
      match t with
      | .LO => if c == 0 then ⟨10, by decide⟩ else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 10 =>
      match t with
      | .LZ => if c == 1 then ⟨5, by decide⟩ else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | 11 =>
      match t with
      | .LO =>
          if c == 3 then ⟨1, by decide⟩
          else if c == 0 then ⟨10, by decide⟩
          else ⟨0, by decide⟩
      | _ => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def dfaAccL (_qSeed qEnd : Fin 12) : Bool :=
  qEnd.val != 1

def dfaSpecL : OneSidedWordStackDfa StackMode TokL TokR 11 where
  topDown := true
  seed := dfaSeedL
  step := dfaStepL
  acc := dfaAccL

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 11 where
  headOkL := headOkL
  headOkR := headOkR
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .leftSide dfaSpecL

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec`, `tm676`, `ListBlank`) -----

def decLZ : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.LZ, d) :: rest

def decLO : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.LO, d) :: rest

def decLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.LW, d) :: rest

def pushLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LW, d) :: rest => (.LW, d + n + 1) :: rest
  | n + 1, xs => (.LW, n) :: xs

def pushLO : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LO, d) :: rest => (.LO, d + n + 1) :: rest
  | n + 1, xs => (.LO, n) :: xs

def pushLZ : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, (.LZ, d) :: (.LO, e + 2) :: rest =>
      let mid := match e with
        | 0 => pushLW 1 rest
        | r + 1 => (.LW, 0) :: (.LO, r) :: rest
      match d + n with
      | 0 => mid
      | z + 1 => (.LZ, z) :: mid
  | n + 1, (.LZ, d) :: rest => (.LZ, d + n + 1) :: rest
  | n + 2, (.LO, e + 2) :: rest =>
      let mid := match e with
        | 0 => pushLW 1 rest
        | r + 1 => (.LW, 0) :: (.LO, r) :: rest
      match n with
      | 0 => mid
      | z + 1 => (.LZ, z) :: mid
  | n + 1, xs => (.LZ, n) :: xs

def decRZ : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.RZ, d) :: rest

def decRO : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.RO, d) :: rest

def decRT : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.RT, d) :: rest

def pushRT : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.RT, d) :: rest => (.RT, d + n + 1) :: rest
  | n + 1, xs => (.RT, n) :: xs

def pushRO : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.RO, d) :: rest => (.RO, d + n + 1) :: rest
  | n + 1, xs => (.RO, n) :: xs

def pushRZ : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, (.RZ, d) :: (.RO, e) :: rest =>
      let mid := match e with
        | 0 => pushRT 1 rest
        | r + 1 => (.RT, 0) :: (.RO, r) :: rest
      match d + n with
      | 0 => mid
      | z + 1 => (.RZ, z) :: mid
  | n + 1, (.RZ, d) :: rest => (.RZ, d + n + 1) :: rest
  | n + 2, (.RO, e) :: rest =>
      let mid := match e with
        | 0 => pushRT 1 rest
        | r + 1 => (.RT, 0) :: (.RO, r) :: rest
      match n with
      | 0 => mid
      | z + 1 => (.RZ, z) :: mid
  | n + 1, xs => (.RZ, n) :: xs

def repRTRO1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, acc => acc
  | k + 1, acc => (.RT, 0) :: (.RO, 1) :: repRTRO1 k acc

def pushR00111Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, xs => repRTRO1 k ((.RT, 0) :: pushRO 2 xs)

def pushL111Drop0 : List (TokL × ℕ) → List (TokL × ℕ)
  | (.LZ, 0) :: rest => pushLO 3 rest
  | (.LZ, d + 1) :: rest => (.LO, 2) :: (.LZ, d) :: rest
  | (.LW, d) :: rest => (.LO, 2) :: (.LZ, 0) :: pushLO 3 (decLW d rest)
  | xs => xs

def pushL013kDrop0 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.LZ, 0) :: rest => (.LZ, 0) :: pushLO (3 * k) rest
  | (.LZ, d + 1) :: rest => (.LZ, 0) :: (.LO, 3 * k - 1) :: (.LZ, d) :: rest
  | (.LW, d) :: rest => (.LZ, 0) :: (.LO, 3 * k - 1) :: (.LZ, 0) :: pushLO 3 (decLW d rest)
  | xs => xs

def flipTop0R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.RO, 0)]
  | (.RZ, 0) :: rest => pushRO 1 rest
  | (.RZ, d + 1) :: rest => (.RO, 0) :: (.RZ, d) :: rest
  | (.RT, d) :: rest => (.RO, 0) :: (.RZ, 0) :: pushRO 1 (decRT d rest)
  | xs => xs

def flipTop0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.LO, 0)]
  | (.LZ, 0) :: rest => pushLO 1 rest
  | (.LZ, d + 1) :: rest => (.LO, 0) :: (.LZ, d) :: rest
  | (.LW, d) :: rest => (.LO, 0) :: (.LZ, 0) :: pushLO 3 (decLW d rest)
  | xs => xs

def drop1Flip0R : List (TokR × ℕ) → List (TokR × ℕ)
  | (.RZ, 1) :: rest => pushRO 1 rest
  | (.RZ, d + 2) :: rest => (.RO, 0) :: (.RZ, d) :: rest
  | (.RT, d) :: rest => pushRO 2 (decRT d rest)
  | xs => xs

def pushR111Drop0 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.RO, 2)]
  | (.RZ, 0) :: rest => pushRO 3 rest
  | (.RZ, d + 1) :: rest => (.RO, 2) :: (.RZ, d) :: rest
  | (.RT, d) :: rest => (.RO, 2) :: (.RZ, 0) :: pushRO 1 (decRT d rest)
  | xs => xs

def stepRE (L1 : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | [] => some ⟨.rD, (.LO, 0) :: (.LZ, 0) :: L1, []⟩
  | (.RZ, 0) :: (.RO, e) :: rest2 =>
      some ⟨.lC, pushLZ 1 L1, pushRZ 1 (decRO e rest2)⟩
  | (.RZ, 0) :: (.RT, e) :: rest2 =>
      some ⟨.lC, L1, pushRO 4 (decRT e rest2)⟩
  | (.RZ, 0) :: _ => none
  | (.RZ, 1) :: rest => some ⟨.rD, (.LO, 0) :: (.LZ, 0) :: L1, rest⟩
  | (.RZ, 2) :: rest => some ⟨.lC, L1, pushRO 3 rest⟩
  | (.RZ, d + 3) :: rest => some ⟨.lC, L1, (.RO, 2) :: (.RZ, d) :: rest⟩
  | (.RT, 0) :: rest => some ⟨.rA, (.LO, 1) :: (.LZ, 0) :: L1, rest⟩
  | (.RT, d + 1) :: rest => some ⟨.lC, (.LO, 2) :: (.LZ, 0) :: L1, pushRO 2 (decRT d rest)⟩
  | (.RO, _) :: _ => none

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .rB =>
      match s.R with
      | [] => some ⟨.lC, s.L, [(.RO, 0)]⟩
      | (.RT, d) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.rB, pushL013kDrop0 (d + 1) s.L, Rt⟩
          | (.LW, _) :: _ => some ⟨.rB, pushL013kDrop0 (d + 1) s.L, Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RT, d) :: Rt)⟩
      | (.RO, d) :: Rt =>
          let L1 := pushLZ (d + 1) s.L
          match Rt with
          | (.RT, _) :: _ => some ⟨.rB, L1, Rt⟩
          | (.RZ, 1) :: Rt2 => some ⟨.rB, pushL111Drop0 L1, Rt2⟩
          | (.RZ, 2) :: Rt2 => some ⟨.lC, pushL111Drop0 L1, pushRO 1 Rt2⟩
          | (.RZ, e + 3) :: Rt2 => some ⟨.lC, pushL111Drop0 L1, (.RO, 0) :: (.RZ, e) :: Rt2⟩
          | _ => some ⟨.lC, L1, flipTop0R Rt⟩
      | (.RZ, 1) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.rB, pushL111Drop0 s.L, Rt⟩
          | (.LW, _) :: _ => some ⟨.rB, pushL111Drop0 s.L, Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RZ, 1) :: Rt)⟩
      | (.RZ, 2) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, pushRO 1 Rt⟩
          | (.LW, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, pushRO 1 Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RZ, 2) :: Rt)⟩
      | (.RZ, d + 3) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, (.RO, 0) :: (.RZ, d) :: Rt⟩
          | (.LW, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, (.RO, 0) :: (.RZ, d) :: Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RZ, d + 3) :: Rt)⟩
      | (.RZ, 0) :: Rt => some ⟨.lC, s.L, flipTop0R ((.RZ, 0) :: Rt)⟩
  | .lC =>
      match s.L with
      | [] => some ⟨.rD, [(.LO, 0)], s.R⟩
      | (.LW, d) :: Lt =>
          match s.R with
          | [] => some ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d + 1) []⟩
          | (.RZ, e) :: Rt =>
              some ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d + 1) (decRZ e Rt)⟩
          | (.RT, e) :: Rt =>
              some ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d + 1) ((.RZ, 0) :: pushRO 1 (decRT e Rt))⟩
          | (.RO, _) :: _ => some ⟨.rD, flipTop0L ((.LW, d) :: Lt), s.R⟩
      | (.LO, d) :: Lt =>
          let R1 := pushRZ (d + 1) s.R
          match Lt with
          | (.LW, _) :: _ => some ⟨.lC, Lt, R1⟩
          | (.LZ, 1) :: Lt2 => some ⟨.lC, Lt2, pushR111Drop0 R1⟩
          | (.LZ, _ + 2) :: _ =>
              some (if s.R.isEmpty then ⟨.lC, Lt, []⟩ else ⟨.rD, flipTop0L Lt, R1⟩)
          | _ => some ⟨.rD, flipTop0L Lt, R1⟩
      | (.LZ, 1) :: Lt =>
          match s.R with
          | (.RO, _) :: _ => some ⟨.rD, flipTop0L ((.LZ, 1) :: Lt), s.R⟩
          | _ => some ⟨.lC, Lt, pushR111Drop0 s.R⟩
      | (.LZ, d) :: Lt => some ⟨.rD, flipTop0L ((.LZ, d) :: Lt), s.R⟩
  | .rD =>
      match s.R with
      | (.RO, 0) :: Rt => some ⟨.rA, pushLO 1 s.L, Rt⟩
      | (.RO, 1) :: _ => none
      | (.RO, 2) :: Rt => stepRE (pushLO 3 s.L) Rt
      | (.RO, d + 3) :: Rt => some ⟨.rB, pushLZ (d + 2) (pushLO 2 s.L), Rt⟩
      | R =>
          match s.L with
          | [(.LO, 0)] => some ⟨.lC, [], pushR111Drop0 R⟩
          | (.LO, 0) :: (.LZ, 0) :: Lt2 => some ⟨.lC, Lt2, pushR111Drop0 R⟩
          | (.LO, 0) :: _ :: _ => some ⟨.lE, s.L, flipTop0R R⟩
          | (.LO, dL + 3) :: Lt =>
              let Lnew := pushLZ 3 ((.LO, dL + 1) :: Lt)
              match R with
              | [] => some ⟨.rB, Lnew, []⟩
              | (.RZ, 0) :: Rt => some ⟨.rB, Lnew, Rt⟩
              | R => some ⟨.lC, Lnew, drop1Flip0R R⟩
          | _ => none
  | .lE =>
      match s.L with
      | (.LO, 0) :: (.LZ, 1) :: Lt2 => some ⟨.rD, pushLO 1 Lt2, pushRO 2 s.R⟩
      | (.LO, 0) :: (.LZ, d₂ + 2) :: Lt2 => some ⟨.rD, (.LO, 0) :: (.LZ, d₂) :: Lt2, pushRO 2 s.R⟩
      | (.LO, 0) :: (.LW, d₂) :: Lt2 => some ⟨.rD, pushLO 4 (decLW d₂ Lt2), pushRO 2 s.R⟩
      | _ => none
  | .rA =>
      match s.R with
      | [] => some ⟨.lC, pushLO 1 s.L, [(.RO, 0)]⟩
      | (.RZ, 0) :: Rt => some ⟨.rB, pushLO 1 s.L, Rt⟩
      | (.RZ, d + 1) :: Rt => some ⟨.lC, pushLO 1 s.L, drop1Flip0R ((.RZ, d + 1) :: Rt)⟩
      | (.RT, d) :: Rt => some ⟨.lC, pushLO 1 s.L, drop1Flip0R ((.RT, d) :: Rt)⟩
      | (.RO, 0) :: _ => none
      | (.RO, 1) :: Rt => stepRE (pushLO 2 s.L) Rt
      | (.RO, d + 2) :: Rt => some ⟨.rB, pushLZ (d + 2) (pushLO 1 s.L), Rt⟩

/-- Blank-tape entry state reached from `init []` in 2 raw TM steps (`A0 → 1RB`, `B0 → 1LC`). -/
def startState : GuardedStackState StackMode TokL TokR :=
  ⟨.lC, [(.LO, 0)], [(.RO, 0)]⟩

-- ============================================================================
-- Section 2: `tm676`, Mode Decoding (`evalStackCfg`), and `ListBlank` Encoding
-- ============================================================================

/-- Local copy of `target_tm` for `SolutionPart0`..`SolutionPartK` (`tm676 = target_tm` by `rfl`). -/
def tm676 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 4, Stmt.write 1 Dir.right)

def modeIsRight : StackMode → Bool
  | .rA | .rB | .rD => true
  | .lC | .lE => false

def modePfxL : StackMode → List (Fin 2) := fun _ => []
def modePfxR : StackMode → List (Fin 2) := fun _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .rA => (encGuardedHalf specL s.L) {{0}}> (encGuardedHalf specR s.R)
  | .rB => (encGuardedHalf specL s.L) {{1}}> (encGuardedHalf specR s.R)
  | .lC => (encGuardedHalf specL s.L) <{{2}} (encGuardedHalf specR s.R)
  | .rD => (encGuardedHalf specL s.L) {{3}}> (encGuardedHalf specR s.R)
  | .lE => (encGuardedHalf specL s.L) <{{4}} (encGuardedHalf specR s.R)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ----- Basic `List` power and `ListBlank` lemmas -----

lemma list_pow_zero {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl
lemma list_pow_one {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
lemma list_pow_succ_left {α : Type*} (l : List α) (n : ℕ) :
    l ^ (n + 1) = l ++ (l ^ n) := rfl

lemma list_pow_add {α : Type*} (l : List α) (m n : ℕ) :
    l ^ (m + n) = (l ^ m) ++ (l ^ n) := by
  induction m with
  | zero => rw [Nat.zero_add, list_pow_zero, List.nil_append]
  | succ m ih => rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

lemma list_pow_length {α : Type*} (l : List α) (n : ℕ) :
    (l ^ n).length = n * l.length := by
  induction n with
  | zero => rw [list_pow_zero]; simp
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul]; omega

lemma append_assoc_lb (a b : List (Fin 2)) (s : ListBlank (Fin 2)) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

lemma zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

lemma zeros_pow_default (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih => rw [list_pow_succ_left, append_assoc_lb, ih]; exact zero_cons_default_lb

lemma cons_inj_lb {a b : Fin 2} {x y : ListBlank (Fin 2)}
    (h : a >> x = b >> y) : a = b ∧ x = y :=
  ⟨by simpa [ListBlank.head_cons] using congrArg ListBlank.head h,
   by simpa [ListBlank.tail_cons] using congrArg ListBlank.tail h⟩

-- ----- `encGuardedHalf specL` & `encGuardedHalf specR` lemmas -----

@[simp] lemma gEffCushionL (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := rfl

@[simp] lemma gEffCushionR (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := rfl

@[simp] lemma gStackBitLen_nil {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) :
    guardedStackBitLen spec [] = 0 := rfl

@[simp] lemma gStackBitLen_cons {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    guardedStackBitLen spec (f :: rest) =
      guardedFrameBitLen spec f + guardedStackBitLen spec rest := rfl

lemma gStackBitLen_append {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (a b : List (Tok × ℕ)) :
    guardedStackBitLen spec (a ++ b) =
      guardedStackBitLen spec a + guardedStackBitLen spec b := by
  induction a with
  | nil => simp
  | cons f rest ih => simp [ih]; omega

@[simp] lemma frameBitLenL_LZ (d : ℕ) : guardedFrameBitLen specL (.LZ, d) = d + 1 := by
  simp [guardedFrameBitLen, specL]
@[simp] lemma frameBitLenL_LO (d : ℕ) : guardedFrameBitLen specL (.LO, d) = d + 1 := by
  simp [guardedFrameBitLen, specL]
@[simp] lemma frameBitLenL_LW (d : ℕ) : guardedFrameBitLen specL (.LW, d) = 5 * (d + 1) := by
  simp [guardedFrameBitLen, specL]

@[simp] lemma frameBitLenR_RZ (d : ℕ) : guardedFrameBitLen specR (.RZ, d) = d + 1 := by
  simp [guardedFrameBitLen, specR]
@[simp] lemma frameBitLenR_RO (d : ℕ) : guardedFrameBitLen specR (.RO, d) = d + 1 := by
  simp [guardedFrameBitLen, specR]
@[simp] lemma frameBitLenR_RT (d : ℕ) : guardedFrameBitLen specR (.RT, d) = 3 * (d + 1) := by
  simp [guardedFrameBitLen, specR]

lemma encL_nil : encGuardedHalf specL [] = default := rfl
lemma encR_nil : encGuardedHalf specR [] = default := rfl

lemma encL_LZ (d : ℕ) (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LZ, d) :: Xs) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Xs := by
  simp [encGuardedHalf, specL]

lemma encL_LO (d : ℕ) (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LO, d) :: Xs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Xs := by
  simp [encGuardedHalf, specL]

lemma encL_LW (d : ℕ) (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d) :: Xs) =
      (([0, 0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Xs := by
  simp [encGuardedHalf, specL]

lemma encL_LZ_zero (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LZ, 0) :: Xs) = (0 : Fin 2) >> encGuardedHalf specL Xs := by
  simp [encL_LZ, list_pow_one, ListBlank.append]

lemma encL_LO_zero (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LO, 0) :: Xs) = (1 : Fin 2) >> encGuardedHalf specL Xs := by
  simp [encL_LO, list_pow_one, ListBlank.append]

lemma encL_LZ_succ (d : ℕ) (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LZ, d + 1) :: Xs) = (0 : Fin 2) >> encGuardedHalf specL ((.LZ, d) :: Xs) := by
  rw [encL_LZ, list_pow_succ_left, append_assoc_lb, ← encL_LZ]; rfl

lemma encL_LO_succ (d : ℕ) (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LO, d + 1) :: Xs) = (1 : Fin 2) >> encGuardedHalf specL ((.LO, d) :: Xs) := by
  rw [encL_LO, list_pow_succ_left, append_assoc_lb, ← encL_LO]; rfl

lemma encL_LW_succ (d : ℕ) (Xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d + 1) :: Xs) =
      ([0, 0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL ((.LW, d) :: Xs) := by
  rw [encL_LW, list_pow_succ_left, append_assoc_lb, ← encL_LW]

lemma encL_decLZ (d : ℕ) (Xs : List (TokL × ℕ)) :
    (0 : Fin 2) >> encGuardedHalf specL (decLZ d Xs) = encGuardedHalf specL ((.LZ, d) :: Xs) := by
  cases d with
  | zero => exact (encL_LZ_zero Xs).symm
  | succ d => exact (encL_LZ_succ d Xs).symm

lemma encL_decLO (d : ℕ) (Xs : List (TokL × ℕ)) :
    (1 : Fin 2) >> encGuardedHalf specL (decLO d Xs) = encGuardedHalf specL ((.LO, d) :: Xs) := by
  cases d with
  | zero => exact (encL_LO_zero Xs).symm
  | succ d => exact (encL_LO_succ d Xs).symm

lemma encL_decLW (d : ℕ) (Xs : List (TokL × ℕ)) :
    ([0, 0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL (decLW d Xs) =
      encGuardedHalf specL ((.LW, d) :: Xs) := by
  cases d with
  | zero => simp [decLW, encL_LW, list_pow_one]
  | succ d => exact (encL_LW_succ d Xs).symm

lemma encL_pushLW (n : ℕ) (X : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLW n X) =
      (([0, 0, 1, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL X := by
  cases n with
  | zero => rfl
  | succ n =>
      cases X with
      | nil => simp [pushLW, encL_LW]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW =>
              simp only [pushLW, encL_LW]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | LZ | LO => simp [pushLW, encL_LW]

lemma encL_pushLO (n : ℕ) (X : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLO n X) =
      (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL X := by
  cases n with
  | zero => rfl
  | succ n =>
      cases X with
      | nil => simp [pushLO, encL_LO]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LO =>
              simp only [pushLO, encL_LO]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | LZ | LW => simp [pushLO, encL_LO]

lemma encL_pushLZ (n : ℕ) (X : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLZ n X) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specL X := by
  cases n with
  | zero => rfl
  | succ n =>
      cases X with
      | nil => simp [pushLZ, encL_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LZ =>
              cases rest with
              | nil =>
                  simp only [pushLZ, encL_LZ]
                  rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
              | cons f₂ rest₂ =>
                  rcases f₂ with ⟨t₂, e₂⟩
                  cases t₂ with
                  | LO =>
                      cases e₂ with
                      | zero =>
                          simp only [pushLZ, encL_LZ]
                          rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
                      | succ e₁ =>
                          cases e₁ with
                          | zero =>
                              simp only [pushLZ, encL_LZ]
                              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
                          | succ e =>
                              simp only [pushLZ]
                              have hmid :
                                  encGuardedHalf specL
                                    (match e with
                                     | 0 => pushLW 1 rest₂
                                     | r + 1 => (.LW, 0) :: (.LO, r) :: rest₂) =
                                    ([0, 0] : List (Fin 2)) +>
                                      ((([1] : List (Fin 2)) ^ (e + 3)) +> encGuardedHalf specL rest₂) := by
                                cases e with
                                | zero =>
                                    rw [encL_pushLW, list_pow_one]
                                    rfl
                                | succ r =>
                                    rw [encL_LW, list_pow_one, encL_LO, show r + 1 + 3 = 3 + (r + 1) by omega, list_pow_add ([1] : List (Fin 2)) 3 (r + 1), append_assoc_lb]
                                    rfl
                              cases hdn : d + n with
                              | zero =>
                                  have hd0 : d = 0 := by omega
                                  have hn0 : n = 0 := by omega
                                  subst hd0; subst hn0
                                  rw [hmid, encL_LZ, encL_LO]
                                  rfl
                              | succ z =>
                                  rw [encL_LZ, hmid, encL_LZ, encL_LO, ← append_assoc_lb, ← append_assoc_lb]
                                  have hlen : (([0] : List (Fin 2)) ^ (z + 1)) ++ [0, 0] =
                                      (([0] : List (Fin 2)) ^ (n + 1)) ++ (([0] : List (Fin 2)) ^ (d + 1)) := by
                                    rw [show ([0, 0] : List (Fin 2)) = ([0] : List (Fin 2)) ^ 2 by rfl,
                                      ← list_pow_add, ← list_pow_add]
                                    congr 1; omega
                                  rw [hlen, append_assoc_lb, append_assoc_lb]
                  | LZ | LW =>
                      simp only [pushLZ, encL_LZ]
                      rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | LO =>
              cases n with
              | zero => simp [pushLZ, encL_LZ]
              | succ n' =>
                  cases d with
                  | zero => simp [pushLZ, encL_LZ]
                  | succ d₁ =>
                      cases d₁ with
                      | zero => simp [pushLZ, encL_LZ]
                      | succ e =>
                          simp only [pushLZ]
                          have hmid :
                              encGuardedHalf specL
                                (match e with
                                 | 0 => pushLW 1 rest
                                 | r + 1 => (.LW, 0) :: (.LO, r) :: rest) =
                                ([0, 0] : List (Fin 2)) +>
                                  ((([1] : List (Fin 2)) ^ (e + 3)) +> encGuardedHalf specL rest) := by
                            cases e with
                            | zero => rw [encL_pushLW, list_pow_one]; rfl
                            | succ r =>
                                rw [encL_LW, list_pow_one, encL_LO, show r + 1 + 3 = 3 + (r + 1) by omega, list_pow_add ([1] : List (Fin 2)) 3 (r + 1), append_assoc_lb]
                                rfl
                          cases n' with
                          | zero => rw [hmid, encL_LO]; rfl
                          | succ z =>
                              rw [encL_LZ, hmid, encL_LO, ← append_assoc_lb]
                              have hlen : (([0] : List (Fin 2)) ^ (z + 1)) ++ [0, 0] =
                                  (([0] : List (Fin 2)) ^ (z + 3)) := by
                                rw [show ([0, 0] : List (Fin 2)) = ([0] : List (Fin 2)) ^ 2 by rfl,
                                  ← list_pow_add]
                              rw [hlen]
          | LW => simp [pushLZ, encL_LZ]

lemma encR_RZ (d : ℕ) (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RZ, d) :: Xs) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Xs := by
  simp [encGuardedHalf, specR]

lemma encR_RO (d : ℕ) (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RO, d) :: Xs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Xs := by
  simp [encGuardedHalf, specR]

lemma encR_RT (d : ℕ) (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RT, d) :: Xs) =
      (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Xs := by
  simp [encGuardedHalf, specR]

lemma encR_RZ_zero (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RZ, 0) :: Xs) = (0 : Fin 2) >> encGuardedHalf specR Xs := by
  simp [encR_RZ, list_pow_one, ListBlank.append]

lemma encR_RO_zero (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RO, 0) :: Xs) = (1 : Fin 2) >> encGuardedHalf specR Xs := by
  simp [encR_RO, list_pow_one, ListBlank.append]

lemma encR_RZ_succ (d : ℕ) (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RZ, d + 1) :: Xs) = (0 : Fin 2) >> encGuardedHalf specR ((.RZ, d) :: Xs) := by
  rw [encR_RZ, list_pow_succ_left, append_assoc_lb, ← encR_RZ]; rfl

lemma encR_RO_succ (d : ℕ) (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RO, d + 1) :: Xs) = (1 : Fin 2) >> encGuardedHalf specR ((.RO, d) :: Xs) := by
  rw [encR_RO, list_pow_succ_left, append_assoc_lb, ← encR_RO]; rfl

lemma encR_RT_succ (d : ℕ) (Xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RT, d + 1) :: Xs) =
      ([0, 0, 1] : List (Fin 2)) +> encGuardedHalf specR ((.RT, d) :: Xs) := by
  rw [encR_RT, list_pow_succ_left, append_assoc_lb, ← encR_RT]

lemma encR_decRZ (d : ℕ) (Xs : List (TokR × ℕ)) :
    (0 : Fin 2) >> encGuardedHalf specR (decRZ d Xs) = encGuardedHalf specR ((.RZ, d) :: Xs) := by
  cases d with
  | zero => exact (encR_RZ_zero Xs).symm
  | succ d => exact (encR_RZ_succ d Xs).symm

lemma encR_decRO (d : ℕ) (Xs : List (TokR × ℕ)) :
    (1 : Fin 2) >> encGuardedHalf specR (decRO d Xs) = encGuardedHalf specR ((.RO, d) :: Xs) := by
  cases d with
  | zero => exact (encR_RO_zero Xs).symm
  | succ d => exact (encR_RO_succ d Xs).symm

lemma encR_decRT (d : ℕ) (Xs : List (TokR × ℕ)) :
    ([0, 0, 1] : List (Fin 2)) +> encGuardedHalf specR (decRT d Xs) =
      encGuardedHalf specR ((.RT, d) :: Xs) := by
  cases d with
  | zero => simp [decRT, encR_RT, list_pow_one]
  | succ d => exact (encR_RT_succ d Xs).symm

lemma encR_pushRT (n : ℕ) (X : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRT n X) =
      (([0, 0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR X := by
  cases n with
  | zero => rfl
  | succ n =>
      cases X with
      | nil => simp [pushRT, encR_RT]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RT =>
              simp only [pushRT, encR_RT]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | RZ | RO => simp [pushRT, encR_RT]

lemma encR_pushRO (n : ℕ) (X : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRO n X) =
      (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specR X := by
  cases n with
  | zero => rfl
  | succ n =>
      cases X with
      | nil => simp [pushRO, encR_RO]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO =>
              simp only [pushRO, encR_RO]
              rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | RZ | RT => simp [pushRO, encR_RO]

lemma encR_pushRZ (n : ℕ) (X : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRZ n X) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR X := by
  cases n with
  | zero => rfl
  | succ n =>
      cases X with
      | nil => simp [pushRZ, encR_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RZ =>
              cases rest with
              | nil =>
                  simp only [pushRZ, encR_RZ]
                  rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
              | cons f₂ rest₂ =>
                  rcases f₂ with ⟨t₂, e⟩
                  cases t₂ with
                  | RO =>
                      simp only [pushRZ]
                      have hmid :
                          encGuardedHalf specR
                            (match e with
                             | 0 => pushRT 1 rest₂
                             | r + 1 => (.RT, 0) :: (.RO, r) :: rest₂) =
                            ([0, 0] : List (Fin 2)) +>
                              ((([1] : List (Fin 2)) ^ (e + 1)) +> encGuardedHalf specR rest₂) := by
                        cases e with
                        | zero => rw [encR_pushRT, list_pow_one]; rfl
                        | succ r =>
                            rw [encR_RT, list_pow_one, encR_RO, show r + 1 + 1 = 1 + (r + 1) by omega, list_pow_add ([1] : List (Fin 2)) 1 (r + 1), append_assoc_lb]
                            rfl
                      cases hdn : d + n with
                      | zero =>
                          have hd0 : d = 0 := by omega
                          have hn0 : n = 0 := by omega
                          subst hd0; subst hn0
                          rw [hmid, encR_RZ, encR_RO]; rfl
                      | succ z =>
                          rw [encR_RZ, hmid, encR_RZ, encR_RO, ← append_assoc_lb, ← append_assoc_lb]
                          have hlen : (([0] : List (Fin 2)) ^ (z + 1)) ++ [0, 0] =
                              (([0] : List (Fin 2)) ^ (n + 1)) ++ (([0] : List (Fin 2)) ^ (d + 1)) := by
                            rw [show ([0, 0] : List (Fin 2)) = ([0] : List (Fin 2)) ^ 2 by rfl,
                              ← list_pow_add, ← list_pow_add]
                            congr 1; omega
                          rw [hlen, append_assoc_lb, append_assoc_lb]
                  | RZ | RT =>
                      simp only [pushRZ, encR_RZ]
                      rw [show d + n + 1 + 1 = (n + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | RO =>
              cases n with
              | zero => simp [pushRZ, encR_RZ]
              | succ n' =>
                  simp only [pushRZ]
                  have hmid :
                      encGuardedHalf specR
                        (match d with
                         | 0 => pushRT 1 rest
                         | r + 1 => (.RT, 0) :: (.RO, r) :: rest) =
                        ([0, 0] : List (Fin 2)) +>
                          ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR rest) := by
                    cases d with
                    | zero => rw [encR_pushRT, list_pow_one]; rfl
                    | succ r =>
                        rw [encR_RT, list_pow_one, encR_RO, show r + 1 + 1 = 1 + (r + 1) by omega, list_pow_add ([1] : List (Fin 2)) 1 (r + 1), append_assoc_lb]
                        rfl
                  cases n' with
                  | zero => rw [hmid, encR_RO]; rfl
                  | succ z =>
                      rw [encR_RZ, hmid, encR_RO, ← append_assoc_lb]
                      have hlen : (([0] : List (Fin 2)) ^ (z + 1)) ++ [0, 0] =
                          (([0] : List (Fin 2)) ^ (z + 3)) := by
                        rw [show ([0, 0] : List (Fin 2)) = ([0] : List (Fin 2)) ^ 2 by rfl,
                          ← list_pow_add]
                      rw [hlen]
          | RT => simp [pushRZ, encR_RZ]

lemma encR_repRTRO1 (k : ℕ) (acc : List (TokR × ℕ)) :
    encGuardedHalf specR (repRTRO1 k acc) =
      (([0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [repRTRO1, encR_RT, encR_RO, list_pow_succ_left, ih]
      rw [append_assoc_lb]
      rfl

lemma encR_pushR00111Rep (n : ℕ) (X : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR00111Rep n X) =
      (([0, 0, 1, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR X := by
  cases n with
  | zero => rfl
  | succ k =>
      simp only [pushR00111Rep, encR_repRTRO1, encR_RT, encR_pushRO]
      rw [list_pow_add ([0, 0, 1, 1, 1] : List (Fin 2)) k 1, append_assoc_lb]
      rfl

lemma encL_pushL111Drop0_LZ (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL111Drop0 ((.LZ, d) :: rest)) =
      ([1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL (decLZ d rest) := by
  cases d with
  | zero => rw [pushL111Drop0, encL_pushLO, decLZ]; rfl
  | succ d => rw [pushL111Drop0, encL_LO, decLZ]; rfl

lemma encL_pushL111Drop0_LW (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL111Drop0 ((.LW, d) :: rest)) =
      ([1, 1, 1, 0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL (decLW d rest) := by
  rw [pushL111Drop0, encL_LO, encL_LZ_zero, encL_pushLO]; rfl

lemma encL_pushL013kDrop0_LZ {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL013kDrop0 k ((.LZ, d) :: rest)) =
      (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * k)) +> encGuardedHalf specL (decLZ d rest)) := by
  cases d with
  | zero => rw [pushL013kDrop0, encL_LZ_zero, encL_pushLO, decLZ]
  | succ d =>
      rw [pushL013kDrop0, encL_LZ_zero, encL_LO, decLZ]
      rw [show 3 * k - 1 + 1 = 3 * k by omega]

lemma encL_pushL013kDrop0_LW {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL013kDrop0 k ((.LW, d) :: rest)) =
      (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * k)) +>
        (([0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL (decLW d rest))) := by
  rw [pushL013kDrop0, encL_LZ_zero, encL_LO, encL_LZ_zero, encL_pushLO]
  rw [show 3 * k - 1 + 1 = 3 * k by omega]; rfl

lemma encR_flipTop0R_nil :
    encGuardedHalf specR (flipTop0R []) = (1 : Fin 2) >> default := by
  simp [flipTop0R, encR_RO_zero, encR_nil]

lemma encR_flipTop0R_RZ (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (flipTop0R ((.RZ, d) :: rest)) =
      (1 : Fin 2) >> encGuardedHalf specR (decRZ d rest) := by
  cases d with
  | zero => rw [flipTop0R, encR_pushRO, decRZ]; rfl
  | succ d => rw [flipTop0R, encR_RO_zero, decRZ]

lemma encR_flipTop0R_RT (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (flipTop0R ((.RT, d) :: rest)) =
      ([1, 0, 1] : List (Fin 2)) +> encGuardedHalf specR (decRT d rest) := by
  rw [flipTop0R, encR_RO_zero, encR_RZ_zero, encR_pushRO]; rfl

lemma encL_flipTop0L_nil :
    encGuardedHalf specL (flipTop0L []) = (1 : Fin 2) >> default := by
  simp [flipTop0L, encL_LO_zero, encL_nil]

lemma encL_flipTop0L_LZ (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (flipTop0L ((.LZ, d) :: rest)) =
      (1 : Fin 2) >> encGuardedHalf specL (decLZ d rest) := by
  cases d with
  | zero => rw [flipTop0L, encL_pushLO, decLZ]; rfl
  | succ d => rw [flipTop0L, encL_LO_zero, decLZ]

lemma encL_flipTop0L_LW (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (flipTop0L ((.LW, d) :: rest)) =
      ([1, 0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL (decLW d rest) := by
  rw [flipTop0L, encL_LO_zero, encL_LZ_zero, encL_pushLO]; rfl

lemma encR_drop1Flip0R_RZ (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (drop1Flip0R ((.RZ, d + 1) :: rest)) =
      (1 : Fin 2) >> encGuardedHalf specR (decRZ d rest) := by
  cases d with
  | zero => rw [drop1Flip0R, encR_pushRO, decRZ]; rfl
  | succ d => rw [drop1Flip0R, encR_RO_zero, decRZ]

lemma encR_drop1Flip0R_RT (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (drop1Flip0R ((.RT, d) :: rest)) =
      ([1, 1] : List (Fin 2)) +> encGuardedHalf specR (decRT d rest) := by
  rw [drop1Flip0R, encR_pushRO]; rfl

lemma encR_pushR111Drop0_nil :
    encGuardedHalf specR (pushR111Drop0 []) = ([1, 1, 1] : List (Fin 2)) +> default := by
  simp [pushR111Drop0, encR_RO, encR_nil]; rfl

lemma encR_pushR111Drop0_RZ (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR111Drop0 ((.RZ, d) :: rest)) =
      ([1, 1, 1] : List (Fin 2)) +> encGuardedHalf specR (decRZ d rest) := by
  cases d with
  | zero => rw [pushR111Drop0, encR_pushRO, decRZ]; rfl
  | succ d => rw [pushR111Drop0, encR_RO, decRZ]; rfl

lemma encR_pushR111Drop0_RT (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR111Drop0 ((.RT, d) :: rest)) =
      ([1, 1, 1, 0, 1] : List (Fin 2)) +> encGuardedHalf specR (decRT d rest) := by
  rw [pushR111Drop0, encR_RO, encR_RZ_zero, encR_pushRO]; rfl

-- ============================================================================
-- Section 3: `evalOneSidedValid` Decomposition & Finite-Prefix DFA Bridge
-- ============================================================================

/-- Shorthand for local canonical + nowhere-dense validity of `L`. -/
def validL (L : List (TokL × ℕ)) : Prop :=
  checkWordStackWindows winOkL L = true ∧ checkWordStackTail tailOkL L = true

/-- Shorthand for local canonical validity of `R`. -/
def validR (R : List (TokR × ℕ)) : Prop :=
  checkWordStackWindows winOkR R = true ∧ checkWordStackTail tailOkR R = true

lemma validL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)} (h : validL (f :: rest)) :
    validL rest := by
  refine ⟨OneSidedWordStack.checkWordStackWindows_tail winOkL h.1, ?_⟩
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ => exact OneSidedWordStack.checkWordStackTail_tail tailOkL (by simp) h.2

lemma validR_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)} (h : validR (f :: rest)) :
    validR rest := by
  refine ⟨OneSidedWordStack.checkWordStackWindows_tail winOkR h.1, ?_⟩
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ => exact OneSidedWordStack.checkWordStackTail_tail tailOkR (by simp) h.2

def dfaRun (q : Fin 12) (xs : List (TokL × ℕ)) : Fin 12 :=
  xs.foldl (fun q f => dfaStepL q (f.1, tagWordStackCount f.2)) q

private lemma dfaRun_nil (q : Fin 12) : dfaRun q [] = q := rfl
private lemma dfaRun_cons (q : Fin 12) (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    dfaRun q (f :: rest) = dfaRun (dfaStepL q (f.1, tagWordStackCount f.2)) rest := rfl

lemma foldl_dfaStepL_zero (xs : List (TokL × ℕ)) :
    dfaRun ⟨0, by decide⟩ xs = ⟨0, by decide⟩ := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma foldl_dfaStepL_one (xs : List (TokL × ℕ)) :
    dfaRun ⟨1, by decide⟩ xs = ⟨1, by decide⟩ := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Direct finite-prefix characterization of `evalOneSidedDfa dfaSpecL m L R = true`
    (inspects only `L.take 3` and `R.take 2`!). -/
def dfaOkProp (m : StackMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  let r0RO : Prop := ∃ d rest, R = (.RO, d) :: rest
  let rRZ0RO : Prop := ∃ d rest, R = (.RZ, 0) :: (.RO, d) :: rest
  match m with
  | .rA => True
  | .rB => r0RO → ∀ rest, L ≠ (.LZ, 2) :: (.LO, 1) :: rest
  | .lC =>
      (r0RO →
        (∀ d rest, d ≠ 2 → L ≠ (.LZ, d) :: (.LO, 1) :: rest) ∧
        (∀ rest, L ≠ (.LO, 0) :: (.LZ, 0) :: (.LO, 2) :: rest)) ∧
      (¬ r0RO → ∀ d rest, 2 ≤ d → L ≠ (.LZ, d) :: (.LO, 1) :: rest) ∧
      (rRZ0RO → ∀ rest, L ≠ (.LZ, 0) :: (.LO, 2) :: rest)
  | .rD =>
      (¬ r0RO → ∀ rest, L ≠ (.LO, 0) :: (.LZ, 1) :: (.LO, 1) :: rest) ∧
      (rRZ0RO → ∀ rest, L ≠ (.LO, 3) :: rest)
  | .lE => ∀ rest, L ≠ (.LO, 0) :: (.LZ, 1) :: (.LO, 1) :: rest

private lemma tag_val_eq_zero (d : ℕ) : (tagWordStackCount d).1.val = 0 ↔ d = 0 := by
  simp only [tagWordStackCount]; omega
private lemma tag_val_eq_one (d : ℕ) : (tagWordStackCount d).1.val = 1 ↔ d = 1 := by
  simp only [tagWordStackCount]; omega
private lemma tag_val_eq_two (d : ℕ) : (tagWordStackCount d).1.val = 2 ↔ d = 2 := by
  simp only [tagWordStackCount]; omega
private lemma tag_val_eq_three (d : ℕ) : (tagWordStackCount d).1.val = 3 ↔ d = 3 := by
  simp only [tagWordStackCount]; omega
private lemma tag_val_ge_two (d : ℕ) : 2 ≤ (tagWordStackCount d).1.val ↔ 2 ≤ d := by
  simp only [tagWordStackCount]; omega

private lemma dfaAccL_zero : dfaAccL ⟨0, by decide⟩ ⟨0, by decide⟩ = true := rfl
private lemma dfaAccL_one : dfaAccL ⟨0, by decide⟩ ⟨1, by decide⟩ = false := rfl

private lemma dfa_state5_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨5, by decide⟩ xs) = true ↔
      ∀ rest, xs ≠ (.LO, 1) :: rest := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LZ =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LO =>
          by_cases hd : d = 1
          · subst hd
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨1, by decide⟩ rest) = true ↔ _
            rw [foldl_dfaStepL_one, dfaAccL_one]; simp
          · have hne : ((tagWordStackCount d).1.val == 1) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd ((tag_val_eq_one d).mp h)
            have hstep : dfaStepL ⟨5, by decide⟩ (.LO, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hne]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]; simp [hd]

private lemma dfa_state7_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨7, by decide⟩ xs) = true ↔
      ∀ rest, xs ≠ (.LO, 2) :: rest := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LZ =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LO =>
          by_cases hd : d = 2
          · subst hd
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨1, by decide⟩ rest) = true ↔ _
            rw [foldl_dfaStepL_one, dfaAccL_one]; simp
          · have hne : ((tagWordStackCount d).1.val == 2) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd ((tag_val_eq_two d).mp h)
            have hstep : dfaStepL ⟨7, by decide⟩ (.LO, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hne]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]; simp [hd]

private lemma dfa_state6_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨6, by decide⟩ xs) = true ↔
      ∀ rest, xs ≠ (.LZ, 0) :: (.LO, 2) :: rest := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LO =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LZ =>
          by_cases hd : d = 0
          · subst hd
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨7, by decide⟩ rest) = true ↔ _
            rw [dfa_state7_acc_iff]; simp
          · have hne : ((tagWordStackCount d).1.val == 0) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd ((tag_val_eq_zero d).mp h)
            have hstep : dfaStepL ⟨6, by decide⟩ (.LZ, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hne]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]; simp [hd]

private lemma dfa_state10_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨10, by decide⟩ xs) = true ↔
      ∀ rest, xs ≠ (.LZ, 1) :: (.LO, 1) :: rest := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LO =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LZ =>
          by_cases hd : d = 1
          · subst hd
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨5, by decide⟩ rest) = true ↔ _
            rw [dfa_state5_acc_iff]; simp
          · have hne : ((tagWordStackCount d).1.val == 1) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd ((tag_val_eq_one d).mp h)
            have hstep : dfaStepL ⟨10, by decide⟩ (.LZ, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hne]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]; simp [hd]

private lemma dfa_state9_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨9, by decide⟩ xs) = true ↔
      ∀ rest, xs ≠ (.LO, 0) :: (.LZ, 1) :: (.LO, 1) :: rest := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LZ =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LO =>
          by_cases hd : d = 0
          · subst hd
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨10, by decide⟩ rest) = true ↔ _
            rw [dfa_state10_acc_iff]; simp
          · have hne : ((tagWordStackCount d).1.val == 0) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd ((tag_val_eq_zero d).mp h)
            have hstep : dfaStepL ⟨9, by decide⟩ (.LO, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hne]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]; simp [hd]

private lemma dfa_state8_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨8, by decide⟩ xs) = true ↔
      ∀ rest, xs ≠ (.LZ, 2) :: (.LO, 1) :: rest := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LO =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LZ =>
          by_cases hd : d = 2
          · subst hd
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨5, by decide⟩ rest) = true ↔ _
            rw [dfa_state5_acc_iff]; simp
          · have hne : ((tagWordStackCount d).1.val == 2) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd ((tag_val_eq_two d).mp h)
            have hstep : dfaStepL ⟨8, by decide⟩ (.LZ, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hne]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]; simp [hd]

private lemma dfa_state3_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨3, by decide⟩ xs) = true ↔
      ∀ d rest, 2 ≤ d → xs ≠ (.LZ, d) :: (.LO, 1) :: rest := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LO =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LZ =>
          by_cases hd : 2 ≤ d
          · have hge : 2 ≤ (tagWordStackCount d).1.val := (tag_val_ge_two d).mpr hd
            have hstep : dfaStepL ⟨3, by decide⟩ (.LZ, tagWordStackCount d) = ⟨5, by decide⟩ := by
              simp [dfaStepL, hge]
            rw [hstep, dfa_state5_acc_iff]
            constructor
            · intro h d' rest' _ heq; cases heq; exact h rest' rfl
            · intro h rest' heq; subst heq; exact h d rest' hd rfl
          · have hlt : ¬ 2 ≤ (tagWordStackCount d).1.val := fun h => hd ((tag_val_ge_two d).mp h)
            have hstep : dfaStepL ⟨3, by decide⟩ (.LZ, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hlt]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]
            simp only [true_iff]
            intro d' rest' hd' heq; cases heq; omega

private lemma dfa_state4_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨4, by decide⟩ xs) = true ↔
      (∀ d rest, 2 ≤ d → xs ≠ (.LZ, d) :: (.LO, 1) :: rest) ∧
      (∀ rest, xs ≠ (.LZ, 0) :: (.LO, 2) :: rest) := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LO =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LZ =>
          by_cases hd : 2 ≤ d
          · have hge : 2 ≤ (tagWordStackCount d).1.val := (tag_val_ge_two d).mpr hd
            have hstep : dfaStepL ⟨4, by decide⟩ (.LZ, tagWordStackCount d) = ⟨5, by decide⟩ := by
              simp [dfaStepL, hge]
            rw [hstep, dfa_state5_acc_iff]
            constructor
            · intro h
              refine ⟨fun d' rest' _ heq => ?_, fun rest' heq => ?_⟩
              · cases heq; exact h rest' rfl
              · cases heq; omega
            · intro h rest' heq; subst heq; exact h.1 d rest' hd rfl
          · have hlt : ¬ 2 ≤ (tagWordStackCount d).1.val := fun h => hd ((tag_val_ge_two d).mp h)
            by_cases hd0 : d = 0
            · subst hd0
              change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨7, by decide⟩ rest) = true ↔ _
              rw [dfa_state7_acc_iff]
              constructor
              · intro h
                refine ⟨fun d' rest' hd' heq => ?_, fun rest' heq => ?_⟩
                · cases heq; omega
                · cases heq; exact h rest' rfl
              · intro h rest' heq; subst heq; exact h.2 rest' rfl
            · have hne0 : ((tagWordStackCount d).1.val == 0) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]
                intro h; exact hd0 ((tag_val_eq_zero d).mp h)
              have hstep : dfaStepL ⟨4, by decide⟩ (.LZ, tagWordStackCount d) = ⟨0, by decide⟩ := by
                simp [dfaStepL, hlt, hne0]
              rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]
              simp only [true_iff]
              refine ⟨fun d' rest' hd' heq => ?_, fun rest' heq => ?_⟩
              · cases heq; omega
              · cases heq; exact hd0 rfl

private lemma dfa_state2_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨2, by decide⟩ xs) = true ↔
      (∀ d rest, d ≠ 2 → xs ≠ (.LZ, d) :: (.LO, 1) :: rest) ∧
      (∀ rest, xs ≠ (.LO, 0) :: (.LZ, 0) :: (.LO, 2) :: rest) := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LZ =>
          by_cases hd2 : d = 2
          · subst hd2
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
            rw [foldl_dfaStepL_zero, dfaAccL_zero]
            simp only [true_iff]
            refine ⟨fun d' rest' hd' heq => ?_, fun _ heq => (by cases heq)⟩
            cases heq; exact hd' rfl
          · have hne2 : ((tagWordStackCount d).1.val != 2) = true := by
              simp only [bne_iff_ne, ne_eq]
              intro h; exact hd2 ((tag_val_eq_two d).mp h)
            have hstep : dfaStepL ⟨2, by decide⟩ (.LZ, tagWordStackCount d) = ⟨5, by decide⟩ := by
              simp [dfaStepL, hne2]
            rw [hstep, dfa_state5_acc_iff]
            constructor
            · intro h
              refine ⟨fun d' rest' _ heq => ?_, fun _ heq => (by cases heq)⟩
              cases heq; exact h rest' rfl
            · intro h rest' heq; subst heq; exact h.1 d rest' hd2 rfl
      | LO =>
          by_cases hd0 : d = 0
          · subst hd0
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨6, by decide⟩ rest) = true ↔ _
            rw [dfa_state6_acc_iff]
            constructor
            · intro h
              refine ⟨fun _ _ _ heq => (by cases heq), fun rest' heq => ?_⟩
              cases heq; exact h rest' rfl
            · intro h rest' heq; subst heq; exact h.2 rest' rfl
          · have hne0 : ((tagWordStackCount d).1.val == 0) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd0 ((tag_val_eq_zero d).mp h)
            have hstep : dfaStepL ⟨2, by decide⟩ (.LO, tagWordStackCount d) = ⟨0, by decide⟩ := by
              simp [dfaStepL, hne0]
            rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]
            simp only [true_iff]
            refine ⟨fun _ _ _ heq => (by cases heq), fun rest' heq => ?_⟩
            cases heq; exact hd0 rfl

private lemma dfa_state11_acc_iff (xs : List (TokL × ℕ)) :
    dfaAccL ⟨0, by decide⟩ (dfaRun ⟨11, by decide⟩ xs) = true ↔
      (∀ rest, xs ≠ (.LO, 0) :: (.LZ, 1) :: (.LO, 1) :: rest) ∧
      (∀ rest, xs ≠ (.LO, 3) :: rest) := by
  cases xs with
  | nil => simp [dfaRun_nil, dfaAccL]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      rw [dfaRun_cons]
      cases t with
      | LZ =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LW =>
          change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ rest) = true ↔ _
          rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
      | LO =>
          by_cases hd3 : d = 3
          · subst hd3
            change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨1, by decide⟩ rest) = true ↔ _
            rw [foldl_dfaStepL_one, dfaAccL_one]; simp
          · have hne3 : ((tagWordStackCount d).1.val == 3) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; exact hd3 ((tag_val_eq_three d).mp h)
            by_cases hd0 : d = 0
            · subst hd0
              change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨10, by decide⟩ rest) = true ↔ _
              rw [dfa_state10_acc_iff]
              constructor
              · intro h
                refine ⟨fun rest' heq => ?_, fun _ heq => (by cases heq)⟩
                cases heq; exact h rest' rfl
              · intro h rest' heq; subst heq; exact h.1 rest' rfl
            · have hne0 : ((tagWordStackCount d).1.val == 0) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]
                intro h; exact hd0 ((tag_val_eq_zero d).mp h)
              have hstep : dfaStepL ⟨11, by decide⟩ (.LO, tagWordStackCount d) = ⟨0, by decide⟩ := by
                simp [dfaStepL, hne3, hne0]
              rw [hstep, foldl_dfaStepL_zero, dfaAccL_zero]
              simp only [true_iff]
              refine ⟨fun rest' heq => ?_, fun rest' heq => ?_⟩
              · cases heq; exact hd0 rfl
              · cases heq; exact hd3 rfl

private lemma isHeadRO_iff (R : List (TokR × ℕ)) :
    isHeadRO ((R.take 4).map (fun f => (f.1, tagWordStackCount f.2))) = true ↔
      ∃ d rest, R = (.RO, d) :: rest := by
  cases R with
  | nil => simp [isHeadRO]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [isHeadRO]

private lemma isHeadRZ0RO_iff (R : List (TokR × ℕ)) :
    isHeadRZ0RO ((R.take 4).map (fun f => (f.1, tagWordStackCount f.2))) = true ↔
      ∃ d rest, R = (.RZ, 0) :: (.RO, d) :: rest := by
  cases R with
  | nil => simp [isHeadRZ0RO]
  | cons f₁ rest₁ =>
      rcases f₁ with ⟨t₁, d₁⟩
      cases t₁ with
      | RO => simp [isHeadRZ0RO]
      | RT => simp [isHeadRZ0RO]
      | RZ =>
          cases rest₁ with
          | nil => simp [isHeadRZ0RO]
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | RZ => simp [isHeadRZ0RO]
              | RT => simp [isHeadRZ0RO]
              | RO =>
                  simp only [List.take, List.map, isHeadRZ0RO, beq_iff_eq, tag_val_eq_zero]
                  constructor
                  · intro hd1; subst hd1; exact ⟨d₂, rest₂, rfl⟩
                  · rintro ⟨_, _, h⟩; cases h; rfl

/-- Exact equivalence between the kernel `evalOneSidedDfa dfaSpecL` and the 3-frame `dfaOkProp`. -/
theorem evalOneSidedDfa_iff_dfaOkProp (m : StackMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalOneSidedDfa dfaSpecL m L R = true ↔ dfaOkProp m L R := by
  simp only [evalOneSidedDfa, dfaSpecL, ite_true]
  set tagR := (R.take 4).map fun f => (f.1, tagWordStackCount f.2)
  change dfaAccL ⟨0, by decide⟩ (dfaRun (dfaSeedL m tagR (!(R.drop 4).isEmpty)) L) =
      true ↔ dfaOkProp m L R
  cases m with
  | rA =>
      change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨0, by decide⟩ L) = true ↔ True
      rw [foldl_dfaStepL_zero, dfaAccL_zero]; simp
  | rB =>
      dsimp only [dfaSeedL, dfaOkProp]
      cases hROb : isHeadRO tagR with
      | true =>
          have hRO : ∃ d rest, R = (.RO, d) :: rest := (isHeadRO_iff R).mp hROb
          rw [if_pos rfl, dfa_state8_acc_iff]
          exact ⟨fun h _ => h, fun h => h hRO⟩
      | false =>
          have hRO : ¬ ∃ d rest, R = (.RO, d) :: rest := fun h => by
            have := (isHeadRO_iff R).mpr h; rw [hROb] at this; exact Bool.false_ne_true this
          rw [if_neg (by decide), foldl_dfaStepL_zero, dfaAccL_zero]
          exact ⟨fun _ h => absurd h hRO, fun _ => rfl⟩
  | lE =>
      change dfaAccL ⟨0, by decide⟩ (dfaRun ⟨9, by decide⟩ L) = true ↔ dfaOkProp .lE L R
      exact dfa_state9_acc_iff L
  | rD =>
      dsimp only [dfaSeedL, dfaOkProp]
      cases hROb : isHeadRO tagR with
      | true =>
          have hRO : ∃ d rest, R = (.RO, d) :: rest := (isHeadRO_iff R).mp hROb
          rw [if_pos rfl, foldl_dfaStepL_zero, dfaAccL_zero]
          refine ⟨fun _ => ⟨fun hn => absurd hRO hn, fun hRZ0 => ?_⟩, fun _ => rfl⟩
          rcases hRO with ⟨_, _, h1⟩; rcases hRZ0 with ⟨_, _, h2⟩; rw [h1] at h2; cases h2
      | false =>
          have hRO : ¬ ∃ d rest, R = (.RO, d) :: rest := fun h => by
            have := (isHeadRO_iff R).mpr h; rw [hROb] at this; exact Bool.false_ne_true this
          rw [if_neg (by decide)]
          cases hRZ0b : isHeadRZ0RO tagR with
          | true =>
              have hRZ0 : ∃ d rest, R = (.RZ, 0) :: (.RO, d) :: rest := (isHeadRZ0RO_iff R).mp hRZ0b
              rw [if_pos rfl, dfa_state11_acc_iff]
              exact ⟨fun ⟨h1, h2⟩ => ⟨fun _ => h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1 hRO, h2 hRZ0⟩⟩
          | false =>
              have hRZ0 : ¬ ∃ d rest, R = (.RZ, 0) :: (.RO, d) :: rest := fun h => by
                have := (isHeadRZ0RO_iff R).mpr h; rw [hRZ0b] at this; exact Bool.false_ne_true this
              rw [if_neg (by decide), dfa_state9_acc_iff]
              exact ⟨fun h => ⟨fun _ => h, fun h2 => absurd h2 hRZ0⟩, fun ⟨h1, _⟩ => h1 hRO⟩
  | lC =>
      dsimp only [dfaSeedL, dfaOkProp]
      cases hROb : isHeadRO tagR with
      | true =>
          have hRO : ∃ d rest, R = (.RO, d) :: rest := (isHeadRO_iff R).mp hROb
          rw [if_pos rfl, dfa_state2_acc_iff]
          refine ⟨fun h => ⟨fun _ => h, fun hn => absurd hRO hn, fun hRZ0 => ?_⟩, fun ⟨h1, _, _⟩ => h1 hRO⟩
          rcases hRO with ⟨_, _, h1⟩; rcases hRZ0 with ⟨_, _, h2⟩; rw [h1] at h2; cases h2
      | false =>
          have hRO : ¬ ∃ d rest, R = (.RO, d) :: rest := fun h => by
            have := (isHeadRO_iff R).mpr h; rw [hROb] at this; exact Bool.false_ne_true this
          rw [if_neg (by decide)]
          cases hRZ0b : isHeadRZ0RO tagR with
          | true =>
              have hRZ0 : ∃ d rest, R = (.RZ, 0) :: (.RO, d) :: rest := (isHeadRZ0RO_iff R).mp hRZ0b
              rw [if_pos rfl, dfa_state4_acc_iff]
              exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => absurd h hRO, fun _ => h1, fun _ => h2⟩,
                fun ⟨_, h2, h3⟩ => ⟨h2 hRO, h3 hRZ0⟩⟩
          | false =>
              have hRZ0 : ¬ ∃ d rest, R = (.RZ, 0) :: (.RO, d) :: rest := fun h => by
                have := (isHeadRZ0RO_iff R).mpr h; rw [hRZ0b] at this; exact Bool.false_ne_true this
              rw [if_neg (by decide), dfa_state3_acc_iff]
              exact ⟨fun h => ⟨fun h1 => absurd h1 hRO, fun _ => h, fun h2 => absurd h2 hRZ0⟩,
                fun ⟨_, h2, _⟩ => h2 hRO⟩

/-- Full decomposition of `evalOneSidedValid guardSpec s = true` into clean propositional pieces. -/
theorem evalOneSidedValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headOkL s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      validL s.L ∧ validR s.R ∧ dfaOkProp s.mode s.L s.R := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  simp only [guardSpec, headOkR, true_and, validL, validR, evalOneSidedDfa_iff_dfaOkProp]
  tauto

-- ----- `bitLen` lemmas for all symbolic push/dec helpers -----

lemma bitLen_decLZ (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.LZ, d) :: rest) = guardedStackBitLen specL (decLZ d rest) + 1 := by
  cases d <;> simp [decLZ] <;> omega

lemma bitLen_decLO (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.LO, d) :: rest) = guardedStackBitLen specL (decLO d rest) + 1 := by
  cases d <;> simp [decLO] <;> omega

lemma bitLen_decLW (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.LW, d) :: rest) = guardedStackBitLen specL (decLW d rest) + 5 := by
  cases d <;> simp [decLW] <;> omega

lemma bitLen_decRZ (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.RZ, d) :: rest) = guardedStackBitLen specR (decRZ d rest) + 1 := by
  cases d <;> simp [decRZ] <;> omega

lemma bitLen_decRO (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.RO, d) :: rest) = guardedStackBitLen specR (decRO d rest) + 1 := by
  cases d <;> simp [decRO] <;> omega

lemma bitLen_decRT (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.RT, d) :: rest) = guardedStackBitLen specR (decRT d rest) + 3 := by
  cases d <;> simp [decRT] <;> omega

lemma bitLen_pushLW (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushLW n L) = guardedStackBitLen specL L + 5 * n := by
  cases n with
  | zero => simp [pushLW]
  | succ n =>
      cases L with
      | nil => simp [pushLW]
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simp [pushLW] <;> omega

lemma bitLen_pushLO (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushLO n L) = guardedStackBitLen specL L + n := by
  cases n with
  | zero => simp [pushLO]
  | succ n =>
      cases L with
      | nil => simp [pushLO]
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simp [pushLO] <;> omega

lemma bitLen_pushLZ (n : ℕ) (L : List (TokL × ℕ)) :
    (L = [] → pushLZ n L = []) ∧
    (L ≠ [] → guardedStackBitLen specL (pushLZ n L) = guardedStackBitLen specL L + n) := by
  constructor
  · intro h; subst h; cases n <;> rfl
  · intro hne
    cases n with
    | zero => simp [pushLZ]
    | succ n =>
        cases L with
        | nil => exact absurd rfl hne
        | cons f rest =>
            rcases f with ⟨t, d⟩
            cases t with
            | LW => simp [pushLZ]; omega
            | LZ =>
                cases rest with
                | nil => simp [pushLZ]; omega
                | cons f₂ rest₂ =>
                    rcases f₂ with ⟨t₂, e₂⟩
                    cases t₂ with
                    | LZ | LW => simp [pushLZ]; omega
                    | LO =>
                        cases e₂ with
                        | zero => simp [pushLZ]; omega
                        | succ e₁ =>
                            cases e₁ with
                            | zero => simp [pushLZ]; omega
                            | succ e =>
                                simp only [pushLZ]
                                cases hdn : d + n with
                                | zero =>
                                    cases e <;> simp [bitLen_pushLW] <;> omega
                                | succ z =>
                                    cases e <;> simp [bitLen_pushLW] <;> omega
            | LO =>
                cases n with
                | zero => simp [pushLZ]; omega
                | succ n' =>
                    cases d with
                    | zero => simp [pushLZ]; omega
                    | succ d₁ =>
                        cases d₁ with
                        | zero => simp [pushLZ]; omega
                        | succ e =>
                            simp only [pushLZ]
                            cases n' with
                            | zero => cases e <;> simp [bitLen_pushLW] <;> omega
                            | succ z => cases e <;> simp [bitLen_pushLW] <;> omega

lemma bitLen_pushRT (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushRT n R) = guardedStackBitLen specR R + 3 * n := by
  cases n with
  | zero => simp [pushRT]
  | succ n =>
      cases R with
      | nil => simp [pushRT]
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simp [pushRT] <;> omega

lemma bitLen_pushRO (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushRO n R) = guardedStackBitLen specR R + n := by
  cases n with
  | zero => simp [pushRO]
  | succ n =>
      cases R with
      | nil => simp [pushRO]
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simp [pushRO] <;> omega

lemma bitLen_pushRZ (n : ℕ) (R : List (TokR × ℕ)) :
    (R = [] → pushRZ n R = []) ∧
    (R ≠ [] → guardedStackBitLen specR (pushRZ n R) = guardedStackBitLen specR R + n) := by
  constructor
  · intro h; subst h; cases n <;> rfl
  · intro hne
    cases n with
    | zero => simp [pushRZ]
    | succ n =>
        cases R with
        | nil => exact absurd rfl hne
        | cons f rest =>
            rcases f with ⟨t, d⟩
            cases t with
            | RT => simp [pushRZ]; omega
            | RZ =>
                cases rest with
                | nil => simp [pushRZ]; omega
                | cons f₂ rest₂ =>
                    rcases f₂ with ⟨t₂, e⟩
                    cases t₂ with
                    | RZ | RT => simp [pushRZ]; omega
                    | RO =>
                        simp only [pushRZ]
                        cases hdn : d + n with
                        | zero => cases e <;> simp [bitLen_pushRT] <;> omega
                        | succ z => cases e <;> simp [bitLen_pushRT] <;> omega
            | RO =>
                cases n with
                | zero => simp [pushRZ]; omega
                | succ n' =>
                    simp only [pushRZ]
                    cases n' with
                    | zero => cases d <;> simp [bitLen_pushRT] <;> omega
                    | succ z => cases d <;> simp [bitLen_pushRT] <;> omega

lemma bitLen_repRTRO1 (k : ℕ) (acc : List (TokR × ℕ)) :
    guardedStackBitLen specR (repRTRO1 k acc) = guardedStackBitLen specR acc + 5 * k := by
  induction k with
  | zero => simp [repRTRO1]
  | succ k ih => simp [repRTRO1, ih]; omega

lemma bitLen_pushR00111Rep (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR00111Rep n R) = guardedStackBitLen specR R + 5 * n := by
  cases n with
  | zero => simp [pushR00111Rep]
  | succ k => simp [pushR00111Rep, bitLen_repRTRO1, bitLen_pushRO]; omega

-- ============================================================================
-- Section 4: Raw `tm676` Step Lemmas, 4 Inductive Sweeps, `GSFinalStepDir`,
-- and `HalfUpdate` / `UnifiedJBLU` Modular Helpers
-- ============================================================================

lemma tm676_step_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h₁ : c₁ [tm676]⊢^{m} c₂) (h₂ : c₂ [tm676]⊢^{n} c₃) :
    c₁ [tm676]⊢^{m + n} c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rcases hm : (Option.bind · (step tm676))^[m] (some c₁) with _ | c'
  · rw [hm] at h₁; nomatch h₁
  · rw [hm] at h₁; cases h₁; exact h₂

lemma tm676_step_one {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : step tm676 c₁ = some c₂) :
    c₁ [tm676]⊢^{1} c₂ := by
  simpa [multiStep] using h

lemma tm676_step_A0 (L R : ListBlank (Fin 2)) :
    (L {{0}}> ((0 : Fin 2) >> R)) [tm676]⊢^{1} (((1 : Fin 2) >> L) {{1}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_A1 (L R : ListBlank (Fin 2)) :
    (L {{0}}> ((1 : Fin 2) >> R)) [tm676]⊢^{1} (((1 : Fin 2) >> L) {{5}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_B0 (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((0 : Fin 2) >> R)) [tm676]⊢^{1} (L <{{2}} ((1 : Fin 2) >> R)) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_B1 (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((1 : Fin 2) >> R)) [tm676]⊢^{1} (((0 : Fin 2) >> L) {{1}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_B0_left (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> L) <{{1}} R) [tm676]⊢^{1} (L <{{2}} ((1 : Fin 2) >> R)) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_B1_left (L R : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> L) <{{1}} R) [tm676]⊢^{1} (((0 : Fin 2) >> L) {{1}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_C0_left (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> L) <{{2}} R) [tm676]⊢^{1} (((1 : Fin 2) >> L) {{3}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_C1_left (L R : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> L) <{{2}} R) [tm676]⊢^{1} (L <{{2}} ((0 : Fin 2) >> R)) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_C0_right (L R : ListBlank (Fin 2)) :
    (L {{2}}> ((0 : Fin 2) >> R)) [tm676]⊢^{1} (((1 : Fin 2) >> L) {{3}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_C1_right (L R : ListBlank (Fin 2)) :
    (L {{2}}> ((1 : Fin 2) >> R)) [tm676]⊢^{1} (L <{{2}} ((0 : Fin 2) >> R)) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_D0 (L R : ListBlank (Fin 2)) :
    (L {{3}}> ((0 : Fin 2) >> R)) [tm676]⊢^{1} (L <{{4}} ((1 : Fin 2) >> R)) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_D1 (L R : ListBlank (Fin 2)) :
    (L {{3}}> ((1 : Fin 2) >> R)) [tm676]⊢^{1} (((1 : Fin 2) >> L) {{0}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_E0_right (L R : ListBlank (Fin 2)) :
    (L {{4}}> ((0 : Fin 2) >> R)) [tm676]⊢^{1} (((0 : Fin 2) >> L) {{2}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_E1_right (L R : ListBlank (Fin 2)) :
    (L {{4}}> ((1 : Fin 2) >> R)) [tm676]⊢^{1} (L <{{1}} ((1 : Fin 2) >> R)) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_E1_left (L R : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> L) <{{4}} R) [tm676]⊢^{1} (L <{{1}} ((1 : Fin 2) >> R)) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_step_F1 (L R : ListBlank (Fin 2)) :
    (L {{5}}> ((1 : Fin 2) >> R)) [tm676]⊢^{1} (((1 : Fin 2) >> L) {{4}}> R) :=
  tm676_step_one (by simp [step, tm676, Tape.move, ListBlank.head_cons, ListBlank.tail_cons])

lemma tm676_halt_F0 (L R : ListBlank (Fin 2)) :
    (step tm676 (L {{5}}> ((0 : Fin 2) >> R))).isNone = true := by
  simp [step, tm676, ListBlank.head_cons]

-- ----- 4 Core Inductive Raw-TM Sweeps -----

/-- Sweep 1: `rB` sweeps `1^k` on `R` to `0^k` on `L` in `k` raw steps. -/
theorem sweep_rB_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((([1] : List (Fin 2)) ^ k) +> R)) [tm676]⊢^{k}
      (((([0] : List (Fin 2)) ^ k) +> L) {{1}}> R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
      have h1 : (L {{1}}> ((([1] : List (Fin 2)) ^ (k + 1)) +> R)) [tm676]⊢^{1}
          (((0 : Fin 2) >> L) {{1}}> ((([1] : List (Fin 2)) ^ k) +> R)) := by
        simpa [list_pow_succ_left, append_assoc_lb, ListBlank.append] using
          tm676_step_B1 L ((([1] : List (Fin 2)) ^ k) +> R)
      have h2 := ih ((0 : Fin 2) >> L)
      have hcomb := tm676_step_add h1 h2
      have hL : (([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> L) =
          (([0] : List (Fin 2)) ^ (k + 1)) +> L := by
        rw [show ((0 : Fin 2) >> L) = (([0] : List (Fin 2)) ^ 1) +> L by rfl, ← append_assoc_lb,
          ← list_pow_add]
      rw [Nat.add_comm 1 k, hL] at hcomb
      exact hcomb

/-- Sweep 2: `lC` sweeps `1^k` on `L` to `0^k` on `R` in `k` raw steps. -/
theorem sweep_lC_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ k) +> L) <{{2}} R) [tm676]⊢^{k}
      (L <{{2}} ((([0] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
      have h1 : (((([1] : List (Fin 2)) ^ (k + 1)) +> L) <{{2}} R) [tm676]⊢^{1}
          (((([1] : List (Fin 2)) ^ k) +> L) <{{2}} ((0 : Fin 2) >> R)) := by
        simpa [list_pow_succ_left, append_assoc_lb, ListBlank.append] using
          tm676_step_C1_left ((([1] : List (Fin 2)) ^ k) +> L) R
      have h2 := ih ((0 : Fin 2) >> R)
      have hcomb := tm676_step_add h1 h2
      have hR : (([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> R) =
          (([0] : List (Fin 2)) ^ (k + 1)) +> R := by
        rw [show ((0 : Fin 2) >> R) = (([0] : List (Fin 2)) ^ 1) +> R by rfl, ← append_assoc_lb,
          ← list_pow_add]
      rw [Nat.add_comm 1 k, hR] at hcomb
      exact hcomb

/-- Single 5-step `rB` word-sweep of `[0, 0, 1]` on `R` against `0 >> L`. -/
lemma step_rB_001_one (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> L) {{1}}> (([0, 0, 1] : List (Fin 2)) +> R)) [tm676]⊢^{5}
      (((0 : Fin 2) >> (([1, 1, 1] : List (Fin 2)) +> L)) {{1}}> R) := by
  have h1 := tm676_step_B0 ((0 : Fin 2) >> L) ((0 : Fin 2) >> ((1 : Fin 2) >> R))
  have h2 := tm676_step_C0_left L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R)))
  have h3 := tm676_step_D1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> ((1 : Fin 2) >> R))
  have h4 := tm676_step_A0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) ((1 : Fin 2) >> R)
  have h5 := tm676_step_B1 ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) R
  exact tm676_step_add (tm676_step_add (tm676_step_add (tm676_step_add h1 h2) h3) h4) h5

/-- Sweep 3: `rB` sweeps `[0, 0, 1]^k` on `R` against `0 >> L` in `5 * k` raw steps. -/
theorem sweep_rB_001 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> L) {{1}}> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R)) [tm676]⊢^{5 * k}
      (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * k)) +> L)) {{1}}> R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
      have h1 : (((0 : Fin 2) >> L) {{1}}> ((([0, 0, 1] : List (Fin 2)) ^ (k + 1)) +> R)) [tm676]⊢^{5}
          (((0 : Fin 2) >> (([1, 1, 1] : List (Fin 2)) +> L)) {{1}}>
            ((([0, 0, 1] : List (Fin 2)) ^ k) +> R)) := by
        simpa [list_pow_succ_left, append_assoc_lb] using
          step_rB_001_one L ((([0, 0, 1] : List (Fin 2)) ^ k) +> R)
      have h2 := ih (([1, 1, 1] : List (Fin 2)) +> L)
      have hcomb := tm676_step_add h1 h2
      have hL : (([1] : List (Fin 2)) ^ (3 * k)) +> (([1, 1, 1] : List (Fin 2)) +> L) =
          (([1] : List (Fin 2)) ^ (3 * (k + 1))) +> L := by
        rw [show ([1, 1, 1] : List (Fin 2)) = ([1] : List (Fin 2)) ^ 3 by rfl,
          ← append_assoc_lb, ← list_pow_add, show 3 * k + 3 = 3 * (k + 1) by omega]
      rw [show 5 + 5 * k = 5 * (k + 1) by omega, hL] at hcomb
      exact hcomb

/-- Single 7-step `lC` word-sweep of `[0, 0, 1, 1, 1]` on `L` against `0 >> R`. -/
lemma step_lC_00111_one (L R : ListBlank (Fin 2)) :
    ((([0, 0, 1, 1, 1] : List (Fin 2)) +> L) <{{2}} ((0 : Fin 2) >> R)) [tm676]⊢^{7}
      (L <{{2}} ((0 : Fin 2) >> (([0, 0, 1, 1, 1] : List (Fin 2)) +> R))) := by
  have h1 := tm676_step_C0_left ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))) ((0 : Fin 2) >> R)
  have h2 := tm676_step_D0 ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))))) R
  have h3 := tm676_step_E1_left ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))) ((1 : Fin 2) >> R)
  have h4 := tm676_step_B0_left ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) ((1 : Fin 2) >> ((1 : Fin 2) >> R))
  have h5 := tm676_step_C1_left ((1 : Fin 2) >> ((1 : Fin 2) >> L)) ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R)))
  have h6 := tm676_step_C1_left ((1 : Fin 2) >> L) ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R))))
  have h7 := tm676_step_C1_left L ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R)))))
  exact tm676_step_add (tm676_step_add (tm676_step_add (tm676_step_add
    (tm676_step_add (tm676_step_add h1 h2) h3) h4) h5) h6) h7

/-- Sweep 4: `lC` sweeps `[0, 0, 1, 1, 1]^k` on `L` against `0 >> R` in `7 * k` raw steps. -/
theorem sweep_lC_00111 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((([0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> L) <{{2}} ((0 : Fin 2) >> R)) [tm676]⊢^{7 * k}
      (L <{{2}} ((0 : Fin 2) >> ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> R))) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
      have h1 : (((([0, 0, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> L) <{{2}} ((0 : Fin 2) >> R)) [tm676]⊢^{7}
          (((([0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> L) <{{2}}
            ((0 : Fin 2) >> (([0, 0, 1, 1, 1] : List (Fin 2)) +> R))) := by
        simpa [list_pow_succ_left, append_assoc_lb] using
          step_lC_00111_one ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> L) R
      have h2 := ih (([0, 0, 1, 1, 1] : List (Fin 2)) +> R)
      have hcomb := tm676_step_add h1 h2
      have hR : (([0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> (([0, 0, 1, 1, 1] : List (Fin 2)) +> R) =
          (([0, 0, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> R := by
        rw [list_pow_add ([0, 0, 1, 1, 1] : List (Fin 2)) k 1, append_assoc_lb, list_pow_one]
      rw [show 7 + 7 * k = 7 * (k + 1) by omega, hR] at hcomb
      exact hcomb

-- ----- `GSFinalStepDir`, `HalfUpdate`, and `UnifiedJBLU` Modular Helpers -----

lemma gsFinalStepDir_of_prefix {c₁ c_prev : Cfg (Fin 2) (Fin 6)} {k : ℕ} {d : Dir}
    (hreach : c₁ [tm676]⊢^{k} c_prev) (hdir : gsStepMoveDir tm676 c_prev = some d) :
    GSFinalStepDir tm676 c₁ (k + 1) d :=
  ⟨c_prev, by simpa using hreach, hdir⟩

lemma halfUpdate_refl {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

lemma halfUpdate_prefix {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (u v rest : List (Tok × ℕ)) :
    HalfUpdate spec (u ++ rest) (v ++ rest)
      (guardedStackBitLen spec u) (guardedStackBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

lemma halfUpdate_peel {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (u v : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (rest : List (Tok × ℕ))
    (hs : 1 ≤ spec.stride t) :
    HalfUpdate spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length)
      (guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length)
      (decide (d' < d ∧ 2 ≤ d)) :=
  Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hs, rfl, rfl, rfl⟩

lemma halfUpdate_pushLO (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushLO n L) 0 n false := by
  cases n with
  | zero => exact halfUpdate_refl specL L
  | succ n =>
      cases L with
      | nil => simpa [pushLO] using halfUpdate_prefix specL [] [(.LO, n)] []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LO =>
              have h := halfUpdate_peel specL [] [] .LO d (d + n + 1) rest (by decide)
              have hpeel : decide (d + n + 1 < d ∧ 2 ≤ d) = false := by
                simp only [decide_eq_false_iff_not]; omega
              simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add, specL, List.length_cons,
                List.length_nil, Nat.mul_one, hpeel] at h
              rw [show d - (d + n + 1) = 0 by omega, show d + n + 1 - d = n + 1 by omega] at h
              exact h
          | LZ => simpa [pushLO] using halfUpdate_prefix specL [] [(.LO, n)] ((.LZ, d) :: rest)
          | LW => simpa [pushLO] using halfUpdate_prefix specL [] [(.LO, n)] ((.LW, d) :: rest)

lemma halfUpdate_pushRO (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushRO n R) 0 n false := by
  cases n with
  | zero => exact halfUpdate_refl specR R
  | succ n =>
      cases R with
      | nil => simpa [pushRO] using halfUpdate_prefix specR [] [(.RO, n)] []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO =>
              have h := halfUpdate_peel specR [] [] .RO d (d + n + 1) rest (by decide)
              have hpeel : decide (d + n + 1 < d ∧ 2 ≤ d) = false := by
                simp only [decide_eq_false_iff_not]; omega
              simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add, specR, List.length_cons,
                List.length_nil, Nat.mul_one, hpeel] at h
              rw [show d - (d + n + 1) = 0 by omega, show d + n + 1 - d = n + 1 by omega] at h
              exact h
          | RZ => simpa [pushRO] using halfUpdate_prefix specR [] [(.RO, n)] ((.RZ, d) :: rest)
          | RT => simpa [pushRO] using halfUpdate_prefix specR [] [(.RO, n)] ((.RT, d) :: rest)

lemma halfUpdate_pushR00111Rep (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushR00111Rep n R) 0 (5 * n) false := by
  cases n with
  | zero => exact halfUpdate_refl specR R
  | succ k =>
      have hrep : ∀ m (acc : List (TokR × ℕ)),
          repRTRO1 m acc = repRTRO1 m [] ++ acc := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro acc
            rw [repRTRO1, repRTRO1, ih acc]
            rfl
      cases R with
      | nil =>
          have h := halfUpdate_prefix specR [] (pushR00111Rep (k + 1) []) []
          simpa [bitLen_pushR00111Rep] using h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO =>
              have h := halfUpdate_peel specR [] (repRTRO1 k [(.RT, 0)]) .RO d (d + 2) rest (by decide)
              have hpeel : decide (d + 2 < d ∧ 2 ≤ d) = false := by
                simp only [decide_eq_false_iff_not]; omega
              have hlist : repRTRO1 k [(.RT, 0)] ++ (.RO, d + 2) :: rest =
                  pushR00111Rep (k + 1) ((.RO, d) :: rest) := by
                simp only [pushR00111Rep, pushRO]
                rw [hrep k [(.RT, 0)], hrep k ((.RT, 0) :: (.RO, d + 2) :: rest), List.append_assoc]
                rfl
              have hbl : guardedStackBitLen specR (repRTRO1 k [(.RT, 0)]) = 5 * k + 3 := by
                rw [bitLen_repRTRO1]; simp; omega
              rw [hlist, hbl, hpeel] at h
              simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add, specR, List.length_cons,
                List.length_nil, Nat.mul_one] at h
              rw [show d - (d + 2) = 0 by omega, show 5 * k + 3 + (d + 2 - d) = 5 * (k + 1) by omega] at h
              exact h
          | RZ =>
              have h := halfUpdate_prefix specR [] (repRTRO1 k [(.RT, 0), (.RO, 1)]) ((.RZ, d) :: rest)
              have hlist : repRTRO1 k [(.RT, 0), (.RO, 1)] ++ (.RZ, d) :: rest =
                  pushR00111Rep (k + 1) ((.RZ, d) :: rest) := by
                simp only [pushR00111Rep, pushRO]
                rw [hrep k [(.RT, 0), (.RO, 1)], hrep k ((.RT, 0) :: (.RO, 1) :: (.RZ, d) :: rest),
                  List.append_assoc]
                rfl
              have hbl : guardedStackBitLen specR (repRTRO1 k [(.RT, 0), (.RO, 1)]) = 5 * (k + 1) := by
                rw [bitLen_repRTRO1]; simp; omega
              rw [hlist, hbl] at h
              simpa using h
          | RT =>
              have h := halfUpdate_prefix specR [] (repRTRO1 k [(.RT, 0), (.RO, 1)]) ((.RT, d) :: rest)
              have hlist : repRTRO1 k [(.RT, 0), (.RO, 1)] ++ (.RT, d) :: rest =
                  pushR00111Rep (k + 1) ((.RT, d) :: rest) := by
                simp only [pushR00111Rep, pushRO]
                rw [hrep k [(.RT, 0), (.RO, 1)], hrep k ((.RT, 0) :: (.RO, 1) :: (.RT, d) :: rest),
                  List.append_assoc]
                rfl
              have hbl : guardedStackBitLen specR (repRTRO1 k [(.RT, 0), (.RO, 1)]) = 5 * (k + 1) := by
                rw [bitLen_repRTRO1]; simp; omega
              rw [hlist, hbl] at h
              simpa using h

lemma jblu_mk {isR isR' : Bool} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {peelL peelR : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL peelL)
    (hR : HalfUpdate specR R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hno2 : ¬ ((peelL = true ∧ ¬ (guardedStackBitLen specL L < guardedStackBitLen specL L')) ∧
               (peelR = true ∧ ¬ (guardedStackBitLen specR R < guardedStackBitLen specR R'))))
    (hsame : isR = isR' →
      if isR then
        (L' = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL L') ∧ peelR = false
      else
        (R' = [] ∨ guardedStackBitLen specR R ≤ guardedStackBitLen specR R') ∧ peelL = false)
    (hpL : peelL = true →
      guardedStackBitLen specL L < guardedStackBitLen specL L' ∨
      (isR = false ∧ isR' = true ∧
        guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          guardedStackBitLen specL L' + guardedStackBitLen specR R'))
    (hpR : peelR = true →
      guardedStackBitLen specR R < guardedStackBitLen specR R' ∨
      (isR = true ∧ isR' = false ∧
        guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          guardedStackBitLen specL L' + guardedStackBitLen specR R')) :
    UnifiedJBLU specL specR isR isR' 0 0 0 0 L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, peelL, peelR, hL, hR, hrd, hwr,
    by simpa using hno2, by simpa using hsame, by simpa using hpL, by simpa using hpR⟩

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
