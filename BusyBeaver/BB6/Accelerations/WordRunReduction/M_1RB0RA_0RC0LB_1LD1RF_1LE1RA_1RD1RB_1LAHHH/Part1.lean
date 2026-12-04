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
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.Part0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Shared Proof Module `Part1` for `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver
open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH

inductive LTokKind where
  | pair (z o : ℕ)
  | q
deriving DecidableEq, Repr

abbrev LTok := LTokKind × ℕ

/-- Right stack token kinds:
- `.r2`   : segment `[0, 1, 1]` (width `3`)
- `.r3`   : segment `[0, 1, 1, 1]` (width `4`)
- `.r1 z` : segment `0^(z+1) ++ [1]` (width `z + 2`)
- `.p`    : compound motif `P = [.r2, .r1 0]` encoding `[0, 1, 1, 0, 1]` (width `5`) -/
inductive RTokKind where
  | r2
  | r3
  | r1 (z : ℕ)
  | p
deriving DecidableEq, Repr

abbrev RTok := RTokKind × ℕ

abbrev State := Mode × List LTok × List RTok


def toBaseL : List LTok → BaseL
  | [] => []
  | (.pair z o, c) :: xs => repCons (z, o) (c + 1) (toBaseL xs)
  | (.q, c) :: xs => repQ (c + 1) (toBaseL xs)

def toBaseR : List RTok → BaseR
  | [] => []
  | (.r2, c) :: xs => repCons .r2 (c + 1) (toBaseR xs)
  | (.r3, c) :: xs => repCons .r3 (c + 1) (toBaseR xs)
  | (.r1 z, c) :: xs => repCons (.r1 z) (c + 1) (toBaseR xs)
  | (.p, c) :: xs => repP (c + 1) (toBaseR xs)


def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  baseEncode (s.1, toBaseL s.2.1, toBaseR s.2.2)

def pushTokL (k : LTokKind) (c : ℕ) : List LTok → List LTok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
    if k = k0 then (k0, (c + 1) + c0) :: xs
    else (k, c) :: (k0, c0) :: xs

def pushQN : ℕ → List LTok → List LTok
  | 0, xs => xs
  | n + 1, xs => pushTokL .q n xs

def pushPair1 (z o : ℕ) : List LTok → List LTok
  | [] => [(.pair z o, 0)]
  | (k0, c0) :: xs =>
    if z = 0 ∧ o = 0 ∧ k0 = .pair 1 0 then
      match c0 with
      | 0 => pushTokL .q 0 xs
      | c' + 1 => (.q, 0) :: (.pair 1 0, c') :: xs
    else
      pushTokL (.pair z o) 0 ((k0, c0) :: xs)

def popL : List LTok → Option ((ℕ × ℕ) × List LTok)
  | [] => none
  | (k, c) :: xs =>
    let rem := match c with | 0 => xs | c' + 1 => (k, c') :: xs
    match k with
    | .pair z o => some ((z, o), rem)
    | .q => some ((0, 0), pushTokL (.pair 1 0) 0 rem)

def push0LTok (L : List LTok) : List LTok :=
  match popL L with
  | none => []
  | some ((z, o), L1) => pushPair1 (z + 1) o L1

def push1LTok (L : List LTok) : List LTok :=
  match popL L with
  | none => pushPair1 0 0 []
  | some ((0, o), L1) => pushPair1 0 (o + 1) L1
  | some ((z + 1, o), L1) => pushPair1 0 0 (pushPair1 z o L1)

def segToKind : SegR → RTokKind
  | .r2 => .r2
  | .r3 => .r3
  | .r1 z => .r1 z

def pushTokR (k : RTokKind) (c : ℕ) : List RTok → List RTok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
    if k = k0 then (k0, (c + 1) + c0) :: xs
    else (k, c) :: (k0, c0) :: xs

def pushPN : ℕ → List RTok → List RTok
  | 0, xs => xs
  | n + 1, xs => pushTokR .p n xs

def pushSeg1 (s : SegR) : List RTok → List RTok
  | [] => [(segToKind s, 0)]
  | (k0, c0) :: xs =>
    if s = .r2 ∧ k0 = .r1 0 then
      match c0 with
      | 0 => pushTokR .p 0 xs
      | c' + 1 => (.p, 0) :: (.r1 0, c') :: xs
    else
      pushTokR (segToKind s) 0 ((k0, c0) :: xs)

def popR : List RTok → Option (SegR × List RTok)
  | [] => none
  | (k, c) :: xs =>
    let rem := match c with | 0 => xs | c' + 1 => (k, c') :: xs
    match k with
    | .r2 => some (.r2, rem)
    | .r3 => some (.r3, rem)
    | .r1 z => some (.r1 z, rem)
    | .p => some (.r2, pushTokR (.r1 0) 0 rem)

def parseMids : List RTok → Option (List ℕ × ℕ × List RTok)
  | (.r1 3, c0) :: rest => some ([], c0 + 1, rest)
  | (.p, cm) :: (.r3, 0) :: rAfter =>
    match parseMids rAfter with
    | some (msSub, cVal, rt) => some ((cm + 1) :: msSub, cVal, rt)
    | none => none
  | (.p, cm) :: (.r3, 1) :: (.r1 3, cc) :: rest =>
    some ([cm + 1, 0], cc + 1, rest)
  | _ => none

def parseEraBodyAux : ℕ → List RTok → Option (ℕ × List ℕ × ℕ × List RTok)
  | a, (.r3, 0) :: r3 =>
    match parseMids r3 with
    | some (ms, cVal, rt) => some (a, ms, cVal, rt)
    | none => none
  | a, (.r3, 1) :: (.r1 3, cc) :: rest =>
    some (a, [0], cc + 1, rest)
  | _, _ => none

def parseEraBody : List RTok → Option (ℕ × List ℕ × ℕ × List RTok)
  | (.p, ca) :: r2 => parseEraBodyAux (ca + 1) r2
  | r1 => parseEraBodyAux 0 r1


def pushBlocksTok : List ℕ → List RTok → List RTok
  | [], tail => tail
  | m :: ms, tail => pushPN m (pushTokR .r3 0 (pushBlocksTok ms tail))

def pushR13N : ℕ → List RTok → List RTok
  | 0, tail => tail
  | n + 1, tail => pushTokR (.r1 3) n tail

def buildEraBodyToks (aNew : ℕ) (msNew : List ℕ) (cRem : ℕ) (tail : List RTok) : List RTok :=
  pushPN aNew (pushTokR .r3 0 (pushBlocksTok msNew (pushR13N cRem tail)))

def sweepARBGo (acc : ℕ) (L : List LTok) : List RTok → ℕ × List LTok × List RTok
  | (.p, rc) :: rRest =>
    sweepARBGo (acc + 13 * (rc + 1)) (pushTokL .q rc L) rRest
  | (.r3, rc) :: rRest =>
    sweepARBGo (acc + 8 * (rc + 1)) (pushTokL (.pair 2 0) rc L) rRest
  | rRest => (acc, L, rRest)

def sweepEL1R14Go (acc : ℕ) : List LTok → List RTok → ℕ × List LTok × List RTok
  | (.q, cm) :: lRest, R =>
    sweepEL1R14Go (acc + 37 * (cm + 1)) lRest (pushTokR .p cm R)
  | (.pair 2 0, 0) :: (.q, cm) :: lRest, R =>
    sweepEL1R14Go (acc + 37 * (cm + 1) + 36) lRest
      (pushPN cm (pushTokR .r3 0 (pushTokR .p 0 R)))
  | lRest, R => (acc, lRest, R)

def sweepEL1Top10Go (acc : ℕ) : List LTok → List RTok → ℕ × List LTok × List RTok
  | (.q, lc) :: lRest, R =>
    sweepEL1Top10Go (acc + 7 * (lc + 1)) lRest (pushTokR (.r1 3) lc R)
  | (.pair 2 0, lc) :: lRest, R =>
    sweepEL1Top10Go (acc + 6 * (lc + 1)) lRest (pushTokR (.r1 2) lc R)
  | lRest, R => (acc, lRest, R)



def tryHubEra (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match L, R with
  | [], (.r1 2, 0) :: r1 =>
    match parseEraBody r1 with
    | some (a, ms, cVal, rt) =>
      let r := ms.length
      let M := ms.sum
      let out := bounceOut cVal a ms
      let rOut := pushSeg1 (.r1 2) (buildEraBodyToks out.1 out.2 0 rt)
      let c := cVal * (50 * (a + M) + 44 * r + 93) + 50 * cVal * cVal
      some ((.sEL1, [], rOut), c)
    | none => none
  | _, _ => none

def trySubhubEra (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match L with
  | (.pair 0 1, 0) :: (.q, cu) :: lt =>
    let uVal := cu + 1
    match parseEraBody R with
    | some (a, ms, cVal, rt) =>
      if 1 ≤ a then
        let kSteps := Nat.min uVal cVal
        let r := ms.length
        let M := ms.sum
        let out := bounceOut kSteps a ms
        let rOut := buildEraBodyToks out.1 out.2 (cVal - kSteps) rt
        let lOut := pushPair1 0 1 (pushQN (uVal - kSteps) lt)
        let c := kSteps * (50 * (a + M) + 44 * r + 39) + 50 * kSteps * kSteps
        some ((.sARB, lOut, rOut), c)
      else
        none
    | none => none
  | _ => none

def tryEL1R14Sweep (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match R with
  | (.r1 4, rc) :: rTail =>
    let rBase := match rc with | 0 => rTail | rc' + 1 => (.r1 4, rc') :: rTail
    let sw := sweepEL1R14Go 0 L rBase
    if 0 < sw.1 then
      some ((.sEL1, sw.2.1, pushTokR (.r1 4) 0 sw.2.2), sw.1)
    else
      none
  | _ => none

def tryEL1Sweeps (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match tryEL1R14Sweep L R with
  | some res => some res
  | none =>
    match L with
    | (.pair 1 0, 0) :: lTail =>
      let sw := sweepEL1Top10Go 0 lTail R
      if 0 < sw.1 then
        some ((.sEL1, pushPair1 1 0 sw.2.1, sw.2.2), sw.1)
      else
        none
    | (.pair 1 0, 1) :: (.q, cm) :: lt =>
      some ((.sEL1, pushTokL (.pair 1 0) 1 lt, pushTokR .p cm R), 15 * (cm + 1))
    | _ => none

def stepFast : State → Option (State × ℕ)
  | (.sHalt, _, _) => none
  | (.sEL1, L, R) =>
    match tryHubEra L R with
    | some res => some res
    | none =>
      match tryEL1Sweeps L R with
      | some res => some res
      | none =>
        match popL L with
        | none => some ((.sARA, [], R), 1)
        | some ((0, 0), L1) => some ((.sARB, push0LTok L1, R), 3)
        | some ((0, o + 1), L1) => some ((.sARB, pushPair1 0 o L1, R), 3)
        | some ((z + 1, o), L1) => some ((.sARA, pushPair1 z o L1, R), 1)
  | (.sARA, L, R) =>
    match popL L with
    | none => some ((.sARB, push1LTok [], R), 6)
    | some ((0, 0), L1) => some ((.sDL 2, L1, R), 4)
    | some ((0, 1), L1) => some ((.sHalt, push0LTok L1, R), 1)
    | some ((0, o + 2), L1) => some ((.sHalt, pushPair1 0 o L1, R), 1)
    | some ((z + 1, o), L1) => some ((.sARB, push1LTok (pushPair1 z o L1), R), 6)
  | (.sARB, L, R) =>
    match trySubhubEra L R with
    | some res => some res
    | none =>
      let sw := sweepARBGo 0 L R
      if 0 < sw.1 then
        some ((.sARB, sw.2.1, sw.2.2), sw.1)
      else
        match popR R with
        | none => some ((.sEL1, L, pushSeg1 .r2 []), 6)
        | some (.r2, R1) => some ((.sARB, push0LTok (push1LTok (push0LTok L)), R1), 7)
        | some (.r3, R1) => some ((.sARB, push0LTok (push0LTok (push1LTok (push0LTok L))), R1), 8)
        | some (.r1 0, R1) => some ((.sARB, push1LTok (push0LTok L), R1), 6)
        | some (.r1 1, R1) => some ((.sEL1, L, pushSeg1 .r3 R1), 6)
        | some (.r1 (z + 2), R1) => some ((.sEL1, L, pushSeg1 .r2 (pushSeg1 (.r1 z) R1)), 6)
  | (.sDL dk, L, R) =>
    match popL L with
    | none => some ((.sEL1, [], pushSeg1 (.r1 dk) R), 1)
    | some ((0, o), L1) => some ((.sDL (dk + o + 1), push0LTok L1, R), o + 1)
    | some ((z + 1, o), L1) => some ((.sEL1, pushPair1 z o L1, pushSeg1 (.r1 dk) R), 1)

def runBatchAux : ℕ → State → ℕ → State × ℕ
  | 0, s, acc => (s, acc)
  | k + 1, s, acc =>
    match stepFast s with
    | none => (s, acc)
    | some (s', c) => runBatchAux k s' (acc + c)


/-! ### Part D: Token Commutation Lemmas & `stepFast_spec` -/

private theorem toBaseL_pushTokL (k : LTokKind) (c : ℕ) (xs : List LTok) :
    toBaseL (pushTokL k c xs) =
      match k with
      | .pair z o => repCons (z, o) (c + 1) (toBaseL xs)
      | .q => repQ (c + 1) (toBaseL xs) := by
  rcases xs with _ | ⟨⟨k0, c0⟩, xs'⟩
  · cases k <;> rfl
  · unfold pushTokL
    by_cases hk : k = k0
    · subst hk
      simp only [↓reduceIte]
      cases k with
      | pair z o =>
        simp only [toBaseL]
        have h_add : (c + 1) + c0 + 1 = (c + 1) + (c0 + 1) := by omega
        rw [h_add, repCons_add]
      | q =>
        simp only [toBaseL]
        have h_add : (c + 1) + c0 + 1 = (c + 1) + (c0 + 1) := by omega
        rw [h_add, repQ_add]
    · simp only [hk, ↓reduceIte]
      cases k <;> rfl

private theorem toBaseL_pushQN (n : ℕ) (xs : List LTok) :
    toBaseL (pushQN n xs) = repQ n (toBaseL xs) := by
  cases n with
  | zero => rfl
  | succ n' => simpa [pushQN] using toBaseL_pushTokL .q n' xs

private theorem toBaseL_pushPair1 (z o : ℕ) (xs : List LTok) :
    toBaseL (pushPair1 z o xs) = (z, o) :: toBaseL xs := by
  rcases xs with _ | ⟨⟨k0, c0⟩, xs'⟩
  · rfl
  · simp only [pushPair1]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      cases c0 with
      | zero =>
        rw [toBaseL_pushTokL]
        rfl
      | succ c' => rfl
    · rw [toBaseL_pushTokL]
      rfl

private theorem popL_none {L : List LTok} (h : popL L = none) : toBaseL L = [] := by
  rcases L with _ | ⟨⟨k, c⟩, xs⟩
  · rfl
  · cases k <;> simp [popL] at h

private theorem popL_some {L L1 : List LTok} {p : ℕ × ℕ} (h : popL L = some (p, L1)) :
    toBaseL L = p :: toBaseL L1 := by
  rcases L with _ | ⟨⟨k, c⟩, xs⟩
  · simp [popL] at h
  · cases k with
    | pair z o =>
      simp only [popL, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      cases c <;> rfl
    | q =>
      simp only [popL, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [toBaseL_pushTokL]
      cases c <;> rfl

private theorem toBaseL_push0LTok (L : List LTok) :
    toBaseL (push0LTok L) = push0L (toBaseL L) := by
  unfold push0LTok
  rcases hp : popL L with _ | ⟨⟨z, o⟩, L1⟩
  · rw [popL_none hp]; rfl
  · rw [popL_some hp, toBaseL_pushPair1]; rfl

private theorem toBaseL_push1LTok (L : List LTok) :
    toBaseL (push1LTok L) = push1L (toBaseL L) := by
  unfold push1LTok
  rcases hp : popL L with _ | ⟨⟨_ | z, o⟩, L1⟩
  · rw [popL_none hp]; rfl
  · rw [popL_some hp, toBaseL_pushPair1]; rfl
  · rw [popL_some hp, toBaseL_pushPair1, toBaseL_pushPair1]; rfl

private theorem toBaseR_pushTokR (k : RTokKind) (c : ℕ) (xs : List RTok) :
    toBaseR (pushTokR k c xs) =
      match k with
      | .r2 => repCons .r2 (c + 1) (toBaseR xs)
      | .r3 => repCons .r3 (c + 1) (toBaseR xs)
      | .r1 z => repCons (.r1 z) (c + 1) (toBaseR xs)
      | .p => repP (c + 1) (toBaseR xs) := by
  rcases xs with _ | ⟨⟨k0, c0⟩, xs'⟩
  · cases k <;> rfl
  · unfold pushTokR
    by_cases hk : k = k0
    · subst hk
      simp only [↓reduceIte]
      have h_add : (c + 1) + c0 + 1 = (c + 1) + (c0 + 1) := by omega
      cases k with
      | r2 => simp only [toBaseR, h_add, repCons_add]
      | r3 => simp only [toBaseR, h_add, repCons_add]
      | r1 z => simp only [toBaseR, h_add, repCons_add]
      | p => simp only [toBaseR, h_add, repP_add]
    · simp only [hk, ↓reduceIte]
      cases k <;> rfl

private theorem toBaseR_pushPN (n : ℕ) (xs : List RTok) :
    toBaseR (pushPN n xs) = repP n (toBaseR xs) := by
  cases n with
  | zero => rfl
  | succ n' => simpa [pushPN] using toBaseR_pushTokR .p n' xs

private theorem toBaseR_pushR13N (n : ℕ) (xs : List RTok) :
    toBaseR (pushR13N n xs) = repCons (.r1 3) n (toBaseR xs) := by
  cases n with
  | zero => rfl
  | succ n' => simpa [pushR13N] using toBaseR_pushTokR (.r1 3) n' xs

private theorem toBaseR_pushSeg1 (s : SegR) (xs : List RTok) :
    toBaseR (pushSeg1 s xs) = s :: toBaseR xs := by
  rcases xs with _ | ⟨⟨k0, c0⟩, xs'⟩
  · cases s <;> rfl
  · simp only [pushSeg1]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩
      cases c0 with
      | zero => rw [toBaseR_pushTokR]; rfl
      | succ c' => rfl
    · rw [toBaseR_pushTokR]
      cases s <;> rfl

private theorem popR_none {R : List RTok} (h : popR R = none) : toBaseR R = [] := by
  rcases R with _ | ⟨⟨k, c⟩, xs⟩
  · rfl
  · cases k <;> simp [popR] at h

private theorem popR_some {R R1 : List RTok} {s : SegR} (h : popR R = some (s, R1)) :
    toBaseR R = s :: toBaseR R1 := by
  rcases R with _ | ⟨⟨k, c⟩, xs⟩
  · simp [popR] at h
  · cases k with
    | r2 =>
      simp only [popR, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; cases c <;> rfl
    | r3 =>
      simp only [popR, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; cases c <;> rfl
    | r1 z =>
      simp only [popR, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; cases c <;> rfl
    | p =>
      simp only [popR, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [toBaseR_pushTokR]
      cases c <;> rfl

private theorem toBaseR_pushBlocksTok : ∀ (ms : List ℕ) (tail : List RTok),
    toBaseR (pushBlocksTok ms tail) = encBlocks ms (toBaseR tail)
  | [], _ => rfl
  | m :: ms, tail => by
    simp only [pushBlocksTok, encBlocks, toBaseR_pushPN, toBaseR_pushTokR, repCons,
      toBaseR_pushBlocksTok ms tail]

private theorem toBaseR_buildEraBodyToks (aNew : ℕ) (msNew : List ℕ) (cRem : ℕ) (tail : List RTok) :
    toBaseR (buildEraBodyToks aNew msNew cRem tail) =
      repP aNew (.r3 :: encBlocks msNew (repCons (.r1 3) cRem (toBaseR tail))) := by
  simp only [buildEraBodyToks, toBaseR_pushPN, toBaseR_pushTokR, repCons,
    toBaseR_pushBlocksTok, toBaseR_pushR13N]

private theorem parseMids_spec : ∀ (R : List RTok) {ms : List ℕ} {cVal : ℕ} {rt : List RTok},
    parseMids R = some (ms, cVal, rt) →
      1 ≤ cVal ∧ ValidMids ms ∧ toBaseR R = encBlocks ms (repCons (.r1 3) cVal (toBaseR rt))
  | [], _, _, _, h => by simp [parseMids] at h
  | [(k0, c0)], ms, cVal, rt, h => by
    cases k0 with
    | r1 z =>
      rcases z with _ | _ | _ | _ | z'
      · simp [parseMids] at h
      · simp [parseMids] at h
      · simp [parseMids] at h
      · simp only [zero_add, reduceAdd] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, trivial, rfl⟩
      · simp [parseMids] at h
    | r2 | r3 | p => simp [parseMids] at h
  | (k0, c0) :: (k1, c1) :: rAfter, ms, cVal, rt, h => by
    cases k0 with
    | r1 z =>
      rcases z with _ | _ | _ | _ | z'
      · simp [parseMids] at h
      · simp [parseMids] at h
      · simp [parseMids] at h
      · simp only [zero_add, reduceAdd] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, trivial, rfl⟩
      · simp [parseMids] at h
    | r2 | r3 => simp [parseMids] at h
    | p =>
      cases k1 with
      | r3 =>
        rcases c1 with _ | _ | c1'
        · simp only [parseMids] at h
          rcases hsub : parseMids rAfter with _ | ⟨⟨msSub, cSub, rtSub⟩⟩
          · simp [hsub] at h
          · simp [hsub] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have ⟨hc, hv, hbase⟩ := parseMids_spec rAfter hsub
            refine ⟨hc, validMids_cons_succ c0 msSub hv, ?_⟩
            simp only [toBaseR, repCons, encBlocks, hbase]
        · rcases rAfter with _ | ⟨⟨k2, cc⟩, rest⟩
          · simp [parseMids] at h
          · cases k2 with
            | r1 z2 =>
              rcases z2 with _ | _ | _ | _ | z2'
              · simp [parseMids] at h
              · simp [parseMids] at h
              · simp [parseMids] at h
              · simp only [zero_add, reduceAdd] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                exact ⟨by omega, ⟨by omega, trivial⟩, rfl⟩
              · simp [parseMids] at h
            | r2 | r3 | p => simp [parseMids] at h
        · simp [parseMids] at h
      | r2 | r1 _ | p => simp [parseMids] at h

private theorem parseEraBodyAux_spec (a : ℕ) (R : List RTok) {aOut : ℕ} {ms : List ℕ} {cVal : ℕ}
    {rt : List RTok}
    (h : parseEraBodyAux a R = some (aOut, ms, cVal, rt)) :
    aOut = a ∧ 1 ≤ cVal ∧ ValidMids ms ∧
      toBaseR R = .r3 :: encBlocks ms (repCons (.r1 3) cVal (toBaseR rt)) := by
  rcases R with _ | ⟨⟨k0, c0⟩, r3⟩
  · simp [parseEraBodyAux] at h
  · cases k0 with
    | r3 =>
      rcases c0 with _ | _ | c0'
      · simp only [parseEraBodyAux] at h
        rcases hm : parseMids r3 with _ | ⟨⟨msSub, cSub, rtSub⟩⟩
        · simp [hm] at h
        · simp [hm] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          have ⟨hc, hv, hbase⟩ := parseMids_spec r3 hm
          exact ⟨rfl, hc, hv, by simp [toBaseR, repCons, hbase]⟩
      · rcases r3 with _ | ⟨⟨k1, cc⟩, rest⟩
        · simp [parseEraBodyAux] at h
        · cases k1 with
          | r1 z1 =>
            rcases z1 with _ | _ | _ | _ | z1'
            · simp [parseEraBodyAux] at h
            · simp [parseEraBodyAux] at h
            · simp [parseEraBodyAux] at h
            · simp only [zero_add, reduceAdd] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨rfl, by omega, trivial, rfl⟩
            · simp [parseEraBodyAux] at h
          | r2 | r3 | p => simp [parseEraBodyAux] at h
      · simp [parseEraBodyAux] at h
    | r2 | r1 _ | p => simp [parseEraBodyAux] at h

private theorem parseEraBody_spec (R : List RTok) {a : ℕ} {ms : List ℕ} {cVal : ℕ} {rt : List RTok}
    (h : parseEraBody R = some (a, ms, cVal, rt)) :
    1 ≤ cVal ∧ ValidMids ms ∧
      toBaseR R = repP a (.r3 :: encBlocks ms (repCons (.r1 3) cVal (toBaseR rt))) := by
  rcases R with _ | ⟨⟨k0, ca⟩, r2⟩
  · simp [parseEraBody, parseEraBodyAux] at h
  · cases k0 with
    | p =>
      simp only [parseEraBody] at h
      have ⟨ha, hc, hv, hbase⟩ := parseEraBodyAux_spec (ca + 1) r2 h
      subst ha
      exact ⟨hc, hv, by simp [toBaseR, hbase]⟩
    | r2 | r3 | r1 _ =>
      simp only [parseEraBody] at h
      have ⟨ha, hc, hv, hbase⟩ := parseEraBodyAux_spec 0 (_ :: r2) h
      subst ha
      exact ⟨hc, hv, by simpa [repP] using hbase⟩

private theorem tryHubEra_spec (L : List LTok) (R : List RTok) {s' : State} {c : ℕ}
    (h : tryHubEra L R = some (s', c)) :
    0 < c ∧ ReachesIn tm c (encode (.sEL1, L, R)) (encode s') := by
  rcases L with _ | ⟨lh, lt⟩
  · rcases R with _ | ⟨⟨rk, rc⟩, r1⟩
    · simp [tryHubEra] at h
    · cases rk with
      | r1 rz =>
        rcases rz with _ | _ | _ | rz'
        · simp [tryHubEra] at h
        · simp [tryHubEra] at h
        · rcases rc with _ | rc'
          · dsimp only [tryHubEra] at h
            rcases hp : parseEraBody r1 with _ | ⟨⟨a, ms, cVal, rt⟩⟩
            · simp [hp] at h
            · simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨hcVal, hv, hbase⟩ := parseEraBody_spec r1 hp
              refine ⟨by positivity, ?_⟩
              simpa only [encode, toBaseL, toBaseR, repCons, hbase,
                toBaseR_pushSeg1, toBaseR_buildEraBodyToks] using
                hub_multi_bounce cVal a ms hv (toBaseR rt)
          · simp [tryHubEra] at h
        · simp [tryHubEra] at h
      | r2 | r3 | p => simp [tryHubEra] at h
  · simp [tryHubEra] at h

private theorem trySubhubEra_spec (L : List LTok) (R : List RTok) {s' : State} {c : ℕ}
    (h : trySubhubEra L R = some (s', c)) :
    0 < c ∧ ReachesIn tm c (encode (.sARB, L, R)) (encode s') := by
  rcases L with _ | ⟨⟨lk0, lc0⟩, L1⟩
  · simp [trySubhubEra] at h
  · cases lk0 with
    | pair lz lo =>
      rcases lz with _ | _
      · rcases lo with _ | _ | _
        · simp [trySubhubEra] at h
        · rcases lc0 with _ | _
          · rcases L1 with _ | ⟨⟨lk1, cu⟩, lt⟩
            · simp [trySubhubEra] at h
            · cases lk1 with
              | q =>
                dsimp only [trySubhubEra] at h
                rcases hp : parseEraBody R with _ | ⟨⟨a, ms, cVal, rt⟩⟩
                · simp [hp] at h
                · simp only [hp] at h
                  split_ifs at h with ha
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ⟨hcVal, hv, hbase⟩ := parseEraBody_spec R hp
                  set kSteps := Nat.min (cu + 1) cVal
                  have hkpos : 1 ≤ kSteps := Nat.le_min.mpr ⟨by omega, hcVal⟩
                  have hku : kSteps + (cu + 1 - kSteps) = cu + 1 :=
                    Nat.add_sub_of_le (Nat.min_le_left _ _)
                  have hkc : kSteps + (cVal - kSteps) = cVal :=
                    Nat.add_sub_of_le (Nat.min_le_right _ _)
                  refine ⟨by positivity, ?_⟩
                  have hgoal := subhub_multi_bounce kSteps a ha ms hv (cu + 1 - kSteps)
                    (cVal - kSteps)
                    (toBaseL lt) (toBaseR rt)
                  rw [hku, hkc] at hgoal
                  simpa only [encode, toBaseL, repCons, hbase,
                    toBaseL_pushPair1, toBaseL_pushQN, toBaseR_buildEraBodyToks] using hgoal
              | pair _ _ => simp [trySubhubEra] at h
          · simp [trySubhubEra] at h
        · simp [trySubhubEra] at h
      · simp [trySubhubEra] at h
    | q => simp [trySubhubEra] at h

private theorem sweepARBGo_spec : ∀ (R : List RTok) (acc : ℕ) (L : List LTok),
    ∃ d : ℕ, (sweepARBGo acc L R).1 = acc + d ∧
      ReachesIn tm d (encode (.sARB, L, R))
        (encode (.sARB, (sweepARBGo acc L R).2.1, (sweepARBGo acc L R).2.2))
  | [], acc, L => ⟨0, by simp [sweepARBGo], ReachesIn.zero tm _⟩
  | (rk, rc) :: rRest, acc, L => by
    cases rk with
    | p =>
      simp only [sweepARBGo]
      have ⟨d, hd, hreach⟩ := sweepARBGo_spec rRest (acc + 13 * (rc + 1)) (pushTokL .q rc L)
      have h1 : ReachesIn tm (13 * (rc + 1))
          (encode (.sARB, L, (.p, rc) :: rRest))
          (encode (.sARB, pushTokL .q rc L, rRest)) := by
        simp only [encode, toBaseR, toBaseL_pushTokL]
        exact sARB_sweep_P (rc + 1) (toBaseL L) (toBaseR rRest)
      exact ⟨13 * (rc + 1) + d, by omega, reachesIn_trans_eq h1 hreach rfl⟩
    | r3 =>
      simp only [sweepARBGo]
      have ⟨d, hd, hreach⟩ := sweepARBGo_spec rRest (acc + 8 * (rc + 1)) (pushTokL (.pair 2 0) rc L)
      have h1 : ReachesIn tm (8 * (rc + 1))
          (encode (.sARB, L, (.r3, rc) :: rRest))
          (encode (.sARB, pushTokL (.pair 2 0) rc L, rRest)) := by
        simp only [encode, toBaseR, toBaseL_pushTokL]
        exact sARB_sweep_r3 (rc + 1) (toBaseL L) (toBaseR rRest)
      exact ⟨8 * (rc + 1) + d, by omega, reachesIn_trans_eq h1 hreach rfl⟩
    | r2 | r1 _ =>
      simp only [sweepARBGo]
      exact ⟨0, by omega, ReachesIn.zero tm _⟩

private theorem sweepEL1R14Go_spec : ∀ (L : List LTok) (acc : ℕ) (R : List RTok),
    ∃ d : ℕ, (sweepEL1R14Go acc L R).1 = acc + d ∧
      ReachesIn tm d
        (baseEncode (.sEL1, toBaseL L, .r1 4 :: toBaseR R))
        (baseEncode (.sEL1, toBaseL (sweepEL1R14Go acc L R).2.1, .r1 4
          :: toBaseR (sweepEL1R14Go acc L R).2.2))
  | [], acc, R => by simp only [sweepEL1R14Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
  | [(lk, lc)], acc, R => by
    cases lk with
    | q =>
      simp only [sweepEL1R14Go]
      have h1 : ReachesIn tm (37 * (lc + 1))
          (baseEncode (.sEL1, toBaseL [(.q, lc)], .r1 4 :: toBaseR R))
          (baseEncode (.sEL1, toBaseL [], .r1 4 :: toBaseR (pushTokR .p lc R))) := by
        simp only [toBaseL, toBaseR_pushTokR]
        exact sEL1_r1_4_sweep_Q (lc + 1) [] (toBaseR R)
      exact ⟨37 * (lc + 1), rfl, h1⟩
    | pair _ _ =>
      simp only [sweepEL1R14Go]
      exact ⟨0, by omega, ReachesIn.zero tm _⟩
  | (lk0, lc0) :: (lk1, lc1) :: lRest, acc, R => by
    cases lk0 with
    | q =>
      have ⟨d, hd, hreach⟩ := sweepEL1R14Go_spec ((lk1, lc1) :: lRest) (acc + 37 * (lc0 + 1))
        (pushTokR .p lc0 R)
      have h_eq : sweepEL1R14Go acc ((.q, lc0) :: (lk1, lc1) :: lRest) R =
          sweepEL1R14Go (acc + 37 * (lc0 + 1)) ((lk1, lc1) :: lRest) (pushTokR .p lc0 R) := rfl
      rw [h_eq]
      have h1 : ReachesIn tm (37 * (lc0 + 1))
          (baseEncode (.sEL1, toBaseL ((.q, lc0) :: (lk1, lc1) :: lRest), .r1 4 :: toBaseR R))
          (baseEncode (.sEL1, toBaseL ((lk1, lc1) :: lRest), .r1 4
            :: toBaseR (pushTokR .p lc0 R))) := by
        simp only [toBaseL, toBaseR_pushTokR]
        exact sEL1_r1_4_sweep_Q (lc0 + 1) (toBaseL ((lk1, lc1) :: lRest)) (toBaseR R)
      exact ⟨37 * (lc0 + 1) + d, by omega, reachesIn_trans_eq h1 hreach rfl⟩
    | pair lz lo =>
      match lz with
      | 0 => simp only [sweepEL1R14Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
      | 1 => simp only [sweepEL1R14Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
      | 2 =>
        match lo with
        | 0 =>
          match lc0 with
          | 0 =>
            cases lk1 with
            | q =>
              set rNext := pushPN lc1 (pushTokR .r3 0 (pushTokR .p 0 R))
              have h_eq : sweepEL1R14Go acc ((.pair 2 0, 0) :: (.q, lc1) :: lRest) R =
                  sweepEL1R14Go (acc + 37 * (lc1 + 1) + 36) lRest rNext := rfl
              rw [h_eq]
              have ⟨d, hd, hreach⟩ := sweepEL1R14Go_spec lRest (acc + 37 * (lc1 + 1) + 36) rNext
              have h_step1 := sEL1_r1_4_20_Q (repQ lc1 (toBaseL lRest)) (toBaseR R)
              have h_step2 := sEL1_r1_4_sweep_Q lc1 (toBaseL lRest)
                (.r3 :: .r2 :: .r1 0 :: toBaseR R)
              have h_comb := reachesIn_trans_eq h_step1 h_step2 (by
                omega : 73 + 37 * lc1 = 37 * (lc1 + 1) + 36)
              have hrNext : toBaseR rNext = repP lc1 (.r3 :: .r2 :: .r1 0 :: toBaseR R) := by
                simp [rNext, toBaseR_pushPN, toBaseR_pushTokR, repCons, repP]
              have h1 : ReachesIn tm (37 * (lc1 + 1) + 36)
                  (baseEncode (.sEL1, toBaseL ((.pair 2 0, 0) :: (.q, lc1) :: lRest),
                    .r1 4 :: toBaseR R))
                  (baseEncode (.sEL1, toBaseL lRest, .r1 4 :: toBaseR rNext)) := by
                simpa only [toBaseL, repCons, repQ, hrNext] using h_comb
              exact ⟨(37 * (lc1 + 1) + 36) + d, by omega, reachesIn_trans_eq h1 hreach rfl⟩
            | pair _ _ =>
              simp only [sweepEL1R14Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
          | lc0' + 1 => simp only [sweepEL1R14Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
        | lo' + 1 => simp only [sweepEL1R14Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
      | lz' + 3 => simp only [sweepEL1R14Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩

private theorem sweepEL1Top10Go_spec : ∀ (L : List LTok) (acc : ℕ) (R : List RTok),
    ∃ d : ℕ, (sweepEL1Top10Go acc L R).1 = acc + d ∧
      ReachesIn tm d
        (baseEncode (.sEL1, (1, 0) :: toBaseL L, toBaseR R))
        (baseEncode (.sEL1, (1, 0) :: toBaseL (sweepEL1Top10Go acc L R).2.1,
          toBaseR (sweepEL1Top10Go acc L R).2.2))
  | [], acc, R => by simp only [sweepEL1Top10Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
  | (lk, lc) :: lRest, acc, R => by
    cases lk with
    | q =>
      have h_eq : sweepEL1Top10Go acc ((.q, lc) :: lRest) R =
          sweepEL1Top10Go (acc + 7 * (lc + 1)) lRest (pushTokR (.r1 3) lc R) := rfl
      rw [h_eq]
      have ⟨d, hd, hreach⟩ := sweepEL1Top10Go_spec lRest (acc + 7 * (lc + 1))
        (pushTokR (.r1 3) lc R)
      have h1 : ReachesIn tm (7 * (lc + 1))
          (baseEncode (.sEL1, (1, 0) :: toBaseL ((.q, lc) :: lRest), toBaseR R))
          (baseEncode (.sEL1, (1, 0) :: toBaseL lRest, toBaseR (pushTokR (.r1 3) lc R))) := by
        simp only [toBaseL, toBaseR_pushTokR]
        exact sEL1_10_sweep_Q (lc + 1) (toBaseL lRest) (toBaseR R)
      exact ⟨7 * (lc + 1) + d, by omega, reachesIn_trans_eq h1 hreach rfl⟩
    | pair lz lo =>
      match lz with
      | 0 => simp only [sweepEL1Top10Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
      | 1 => simp only [sweepEL1Top10Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
      | 2 =>
        match lo with
        | 0 =>
          have h_eq : sweepEL1Top10Go acc ((.pair 2 0, lc) :: lRest) R =
              sweepEL1Top10Go (acc + 6 * (lc + 1)) lRest (pushTokR (.r1 2) lc R) := rfl
          rw [h_eq]
          have ⟨d, hd, hreach⟩ := sweepEL1Top10Go_spec lRest (acc + 6 * (lc + 1))
            (pushTokR (.r1 2) lc R)
          have h1 : ReachesIn tm (6 * (lc + 1))
              (baseEncode (.sEL1, (1, 0) :: toBaseL ((.pair 2 0, lc) :: lRest), toBaseR R))
              (baseEncode (.sEL1, (1, 0) :: toBaseL lRest, toBaseR (pushTokR (.r1 2) lc R))) := by
            simp only [toBaseL, toBaseR_pushTokR]
            exact sEL1_10_sweep_20 (lc + 1) (toBaseL lRest) (toBaseR R)
          exact ⟨6 * (lc + 1) + d, by omega, reachesIn_trans_eq h1 hreach rfl⟩
        | lo' + 1 => simp only [sweepEL1Top10Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩
      | lz' + 3 => simp only [sweepEL1Top10Go]; exact ⟨0, by omega, ReachesIn.zero tm _⟩

private theorem tryEL1R14Sweep_spec (L : List LTok) (R : List RTok) {s' : State} {c : ℕ}
    (h : tryEL1R14Sweep L R = some (s', c)) :
    0 < c ∧ ReachesIn tm c (encode (.sEL1, L, R)) (encode s') := by
  rcases R with _ | ⟨⟨rk, rc⟩, rTail⟩
  · simp [tryEL1R14Sweep] at h
  · cases rk with
    | r1 rz =>
      match rz with
      | 0 | 1 | 2 | 3 => simp [tryEL1R14Sweep] at h
      | 4 =>
        simp only [tryEL1R14Sweep] at h
        set rBase := match rc with | 0 => rTail | rc' + 1 => (.r1 4, rc') :: rTail
        split_ifs at h with hsw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨d, hd, hreach⟩ := sweepEL1R14Go_spec L 0 rBase
        rw [Nat.zero_add] at hd
        subst hd
        have hr_in : toBaseR ((.r1 4, rc) :: rTail) = .r1 4 :: toBaseR rBase := by
          cases rc <;> rfl
        refine ⟨hsw, ?_⟩
        simpa only [encode, hr_in, toBaseR_pushTokR, repCons] using hreach
      | rz' + 5 => simp [tryEL1R14Sweep] at h
    | r2 | r3 | p => simp [tryEL1R14Sweep] at h

private theorem tryEL1Sweeps_spec (L : List LTok) (R : List RTok) {s' : State} {c : ℕ}
    (h : tryEL1Sweeps L R = some (s', c)) :
    0 < c ∧ ReachesIn tm c (encode (.sEL1, L, R)) (encode s') := by
  unfold tryEL1Sweeps at h
  rcases ho1 : tryEL1R14Sweep L R with _ | ⟨s1, c1⟩
  · rw [ho1] at h
    simp only at h
    rcases L with _ | ⟨⟨lk0, lc0⟩, lTail⟩
    · simp at h
    · cases lk0 with
      | pair lz lo =>
        match lz with
        | 0 => simp at h
        | 1 =>
          match lo with
          | 0 =>
            match lc0 with
            | 0 =>
              simp only at h
              split_ifs at h with hsw
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨d, hd, hreach⟩ := sweepEL1Top10Go_spec lTail 0 R
              rw [Nat.zero_add] at hd
              subst hd
              refine ⟨hsw, ?_⟩
              simpa only [encode, toBaseL, repCons, toBaseL_pushPair1] using hreach
            | 1 =>
              rcases lTail with _ | ⟨⟨lk1, cm⟩, lt⟩
              · simp at h
              · cases lk1 with
                | q =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨by omega, ?_⟩
                  simp only [encode, toBaseL, repCons, toBaseL_pushTokL, toBaseR_pushTokR]
                  exact sEL1_10_10_sweep_Q (cm + 1) (toBaseL lt) (toBaseR R)
                | pair _ _ => simp at h
            | lc0' + 2 => simp at h
          | lo' + 1 => simp at h
        | lz' + 2 => simp at h
      | q => simp at h
  · rw [ho1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact tryEL1R14Sweep_spec L R ho1


private theorem stepFast_spec (s : State) :
    match stepFast s with
    | some (s', c) => 0 < c ∧ ReachesIn tm c (encode s) (encode s')
    | none => ∃ cfg', ReachesStar tm (encode s) cfg' ∧ (step tm cfg').isNone := by
  rcases s with ⟨mode, L, R⟩
  cases mode with
  | sHalt =>
    simp only [stepFast]
    exact ⟨encode (.sHalt, L, R), (ReachesIn.zero tm _).to_star,
      by simp [encode, baseEncode, mkCfg, step, tm]⟩
  | sEL1 =>
    simp only [stepFast]
    rcases hh : tryHubEra L R with _ | ⟨sh, ch⟩
    · simp only
      rcases hs : tryEL1Sweeps L R with _ | ⟨ss, cs⟩
      · simp only
        rcases hp : popL L with _ | ⟨⟨_ | z, _ | o⟩, L1⟩
        · refine ⟨by omega, ?_⟩
          simpa [encode, popL_none hp, toBaseL] using base_sEL1_nil (toBaseR R)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popL_some hp, toBaseL_push0LTok] using base_sEL1_0_0 (toBaseL L1)
            (toBaseR R)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popL_some hp, toBaseL_pushPair1] using base_sEL1_0_succ o (toBaseL L1)
            (toBaseR R)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popL_some hp, toBaseL_pushPair1] using base_sEL1_succ z 0 (toBaseL L1)
            (toBaseR R)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popL_some hp, toBaseL_pushPair1] using base_sEL1_succ z (o + 1)
            (toBaseL L1) (toBaseR R)
      · exact tryEL1Sweeps_spec L R hs
    · exact tryHubEra_spec L R hh
  | sARA =>
    simp only [stepFast]
    rcases hp : popL L with _ | ⟨⟨_ | z, _ | _ | o⟩, L1⟩
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_none hp, toBaseL_push1LTok, toBaseL, push1L] using base_sARA_nil
        (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp] using base_sARA_0_0 (toBaseL L1) (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp, toBaseL_push0LTok] using base_sARA_0_1 (toBaseL L1) (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp, toBaseL_pushPair1] using base_sARA_0_succ2 o (toBaseL L1)
        (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp, toBaseL_push1LTok, toBaseL_pushPair1] using base_sARA_succ z 0
        (toBaseL L1) (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp, toBaseL_push1LTok, toBaseL_pushPair1] using base_sARA_succ z 1
        (toBaseL L1) (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp, toBaseL_push1LTok, toBaseL_pushPair1] using base_sARA_succ z
        (o + 2) (toBaseL L1) (toBaseR R)
  | sARB =>
    simp only [stepFast]
    rcases hsub : trySubhubEra L R with _ | ⟨ss, cs⟩
    · simp only
      set sw := sweepARBGo 0 L R
      split_ifs with hsw
      · have ⟨d, hd, hreach⟩ := sweepARBGo_spec R 0 L
        rw [Nat.zero_add] at hd
        subst hd
        exact ⟨hsw, hreach⟩
      · rcases hp : popR R with _ | ⟨_ | _ | ⟨_ | _ | z⟩, R1⟩
        · refine ⟨by omega, ?_⟩
          simpa [encode, popR_none hp, toBaseR_pushSeg1, toBaseR] using base_sARB_nil (toBaseL L)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popR_some hp, toBaseL_push0LTok, toBaseL_push1LTok, push_r2_eq] using
            base_sARB_r2_clean (toBaseL L) (toBaseR R1)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popR_some hp, toBaseL_push0LTok, toBaseL_push1LTok, push_r3_eq] using
            base_sARB_r3_clean (toBaseL L) (toBaseR R1)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popR_some hp, toBaseL_push0LTok, toBaseL_push1LTok] using
            base_sARB_r1_0 (toBaseL L) (toBaseR R1)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popR_some hp, toBaseR_pushSeg1] using
            base_sARB_r1_1 (toBaseL L) (toBaseR R1)
        · refine ⟨by omega, ?_⟩
          simpa [encode, popR_some hp, toBaseR_pushSeg1] using
            base_sARB_r1_s2 z (toBaseL L) (toBaseR R1)
    · exact trySubhubEra_spec L R hsub
  | sDL dk =>
    simp only [stepFast]
    rcases hp : popL L with _ | ⟨⟨_ | z, o⟩, L1⟩
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_none hp, toBaseL, toBaseR_pushSeg1] using base_sDL_nil dk (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp, toBaseL_push0LTok] using sDL_sweep_0_o o dk (toBaseL L1)
        (toBaseR R)
    · refine ⟨by omega, ?_⟩
      simpa [encode, popL_some hp, toBaseL_pushPair1, toBaseR_pushSeg1] using
        base_sDL_succ dk z o (toBaseL L1) (toBaseR R)

private theorem runBatchAux_spec : ∀ (k : ℕ) (s : State) (acc : ℕ),
    ∃ d : ℕ, (runBatchAux k s acc).2 = acc + d ∧
      ReachesIn tm d (encode s) (encode (runBatchAux k s acc).1)
  | 0, s, acc => ⟨0, by simp [runBatchAux], ReachesIn.zero tm _⟩
  | k + 1, s, acc => by
    simp only [runBatchAux]
    have hsf := stepFast_spec s
    rcases hs : stepFast s with _ | ⟨s', c⟩
    · dsimp only; exact ⟨0, by omega, ReachesIn.zero tm _⟩
    · rw [hs] at hsf
      simp only
      have ⟨d, hd, hreach⟩ := runBatchAux_spec k s' (acc + c)
      exact ⟨c + d, by omega, reachesIn_trans_eq hsf.2 hreach rfl⟩


def s0Fast : State := (.sARB, [], [(.p, 0), (.r2, 0)])

def s1Fast : State :=
  (.sARB, [], [(.p, 25), (.r3, 0), (.p, 11), (.r3, 0), (.p, 3), (.r3, 0),
    (.p, 3), (.r3, 0), (.p, 3), (.r1 3, 1), (.r1 2, 0), (.r3, 0), (.r2, 0)])

theorem s0_reaches_s1_base :
    BR 100 (.sARB, toBaseL s0Fast.2.1, toBaseR s0Fast.2.2)
      (.sARB, toBaseL s1Fast.2.1, toBaseR s1Fast.2.2) := by
  have ⟨d, hd, hreach⟩ := runBatchAux_spec 1263 s0Fast 0
  have heval : runBatchAux 1263 s0Fast 0 = (s1Fast, 53509) := by decide +kernel
  have h1 : (runBatchAux 1263 s0Fast 0).1 = s1Fast := congrArg Prod.fst heval
  have h2 : (runBatchAux 1263 s0Fast 0).2 = 53509 := congrArg Prod.snd heval
  rw [h1] at hreach
  have hd_eq : d = 53509 := by omega
  subst hd_eq
  exact (BR.of_reachesIn hreach).mono (by omega)

end BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH
