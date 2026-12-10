/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`

Formal `IsValidAcceleration` equivalence proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`, a bilateral base-2 / shifted balanced-base-3
mixed-radix bi-stack machine.

## Bi-Stack Arithmetic Model

* **Left stack (`List ElemL`):** packed LSB-first binary blocks `.bin m1 v` (`0 ≤ v < 2^(m1 + 1)`)
  interleaved with ternary division gates `.tri k` (`÷ 3^(k + 1)`) and boundary bits `.b0`, `.b1`.
  Draining a chain evaluates `M ↦ (2^(m1 + 1) · M + v) / 3^(k + 1)` while emitting the base-3
  remainders and flipping binary blocks into doubling gates onto the right stack.
* **Right stack (`List ElemR`):** binary doubling gates `.dbl k` (`× 2^(k + 1)`) interleaved with
  packed LSB-first shifted balanced-ternary blocks `.tern d1 x` (`0 ≤ x < 3^(d1 + 1)`, where digit
  `1` encodes balanced-ternary `0` and matches the infinite blank tail `0000`) and boundary bits
  `.b0`, `.b1`. Injecting a carry doubles across `.dbl` gates, adds modulo `3^(d1 + 1)` across
  `.tern` blocks, and on blank-tape overflow writes the minimal shifted balanced-ternary expansion
  `(3^d - 1) / 2 + c` (`d = ⌈log_3(2c)⌉`).
* **Halting doorway:** `next` returns `none` on `.halt l r`, reached when the right-moving head
  encounters a zero-capacity boundary exposing the 3-bit pattern `010`.

See [`artifacts/bb6_mixed_radix_bistack/README.md`][analysis-page]
for the complete mathematical problem statement, mixed-radix structure, and
independent verification commands.

[analysis-page]: ../../../../artifacts/bb6_mixed_radix_bistack/README.md
-/

@[expose] public section

namespace BusyBeaver.M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD

open Turing

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

/-! ## Pure Mixed-Radix Bi-Stack System -/

/-- Computes `(d, 3 ^ d)` with `d = ⌈log_3(n)⌉` (taking `d = 0` for `n ≤ 1`). -/
def ceilLog3 (n : ℕ) : ℕ × ℕ :=
  if n ≤ 1 then
    (0, 1)
  else
    let r := ceilLog3 ((n + 2) / 3)
    (r.1 + 1, 3 * r.2)
termination_by n
decreasing_by omega

/-- Shifted balanced-ternary encoding of `c ≥ 1`: returns `(d, (3^d - 1) / 2 + c)` where
`d = ⌈log_3(2c)⌉`. Digit `1` represents balanced-ternary `0` (blank right-tape block `0000`). -/
def balancedTernShift (c : ℕ) : ℕ × ℕ :=
  let dp := ceilLog3 (2 * c)
  (dp.1, (dp.2 - 1) / 2 + c)

/-- Left-stack tokens (0-indexed positive widths: `m1` denotes `m1 + 1` units). -/
inductive ElemL where
  /-- Packed `(m1 + 1)`-bit LSB-first binary integer `0 ≤ v < 2^(m1 + 1)`. -/
  | bin (m1 v : ℕ)
  /-- `(k + 1)` ternary division slots (`÷ 3^(k + 1)`). -/
  | tri (k : ℕ)
  /-- `(k + 1)` boundary zero bits. -/
  | b0 (k : ℕ)
  /-- `(k + 1)` boundary one bits. -/
  | b1 (k : ℕ)

/-- Right-stack tokens (0-indexed positive widths). -/
inductive ElemR where
  /-- `(k + 1)` binary doubling gates (`× 2^(k + 1)`). -/
  | dbl (k : ℕ)
  /-- Packed `(d1 + 1)`-trit LSB-first shifted balanced-ternary integer `0 ≤ x < 3^(d1 + 1)`. -/
  | tern (d1 x : ℕ)
  /-- `(k + 1)` boundary zero bits. -/
  | b0 (k : ℕ)
  /-- `(k + 1)` boundary one bits. -/
  | b1 (k : ℕ)

/-- Capacity-annotated right-stack node (`isBlank = true` iff no `.b0`/`.b1` defect lies below). -/
structure RNode where
  elem : ElemR
  cap : ℕ
  isBlank : Bool

def topCap : List RNode → ℕ
  | [] => 0
  | nd :: _ => nd.cap

def topBlank : List RNode → Bool
  | [] => true
  | nd :: _ => nd.isBlank

/-- Exact excursion-absorption capacity recurrence across alternating base-2 and base-3 gates. -/
def stepCap (e : ElemR) (pc : ℕ) (pb : Bool) : ℕ × Bool :=
  match e with
  | .b0 _ => (0, false)
  | .b1 _ => (0, false)
  | .dbl k => if pb then (0, true) else (pc / 2 ^ (k + 1), false)
  | .tern d1 x =>
    if pb then (0, true)
    else
      let p3 := 3 ^ (d1 + 1)
      (p3 * pc + (p3 - 1 - x), false)

def mkRNode (e : ElemR) (rest : List RNode) : RNode :=
  let cb := stepCap e (topCap rest) (topBlank rest)
  ⟨e, cb.1, cb.2⟩

/-- Raw symbolic bi-stack control state (`halt` is the unique doorway). -/
inductive BaseState where
  | init
  | fwd (l : List ElemL) (r : List RNode)
  | rev (l : List ElemL) (r : List RNode)
  | halt (l : List ElemL) (r : List RNode)

def pushBinL (m1 v : ℕ) : List ElemL → List ElemL
  | [] => [.bin m1 v]
  | .bin m0 v0 :: rest => .bin (m1 + m0 + 1) (v + v0 * 2 ^ (m1 + 1)) :: rest
  | .tri k :: rest => .bin m1 v :: .tri k :: rest
  | .b0 k :: rest => .bin m1 v :: .b0 k :: rest
  | .b1 k :: rest => .bin m1 v :: .b1 k :: rest

def pushTriL (k : ℕ) : List ElemL → List ElemL
  | [] => [.tri k]
  | .bin m0 v0 :: rest => .tri k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .tri (k + k0 + 1) :: rest
  | .b0 k0 :: rest => .tri k :: .b0 k0 :: rest
  | .b1 k0 :: rest => .tri k :: .b1 k0 :: rest

def pushB0L (k : ℕ) : List ElemL → List ElemL
  | [] => []
  | .bin m0 v0 :: rest => .b0 k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .b0 k :: .tri k0 :: rest
  | .b0 k0 :: rest => .b0 (k + k0 + 1) :: rest
  | .b1 k0 :: rest => .b0 k :: .b1 k0 :: rest

def pushB1L (k : ℕ) : List ElemL → List ElemL
  | [] => [.b1 k]
  | .bin m0 v0 :: rest => .b1 k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .b1 k :: .tri k0 :: rest
  | .b0 k0 :: rest => .b1 k :: .b0 k0 :: rest
  | .b1 k0 :: rest => .b1 (k + k0 + 1) :: rest

def pushBitL (b : Bool) (es : List ElemL) : List ElemL :=
  if b then
    pushB1L 0 es
  else
    match es with
    | [] => []
    | .bin m0 v0 :: rest => .b0 0 :: .bin m0 v0 :: rest
    | .tri k0 :: rest => .b0 0 :: .tri k0 :: rest
    | .b0 0 :: [] => [.b0 1]
    | .b0 0 :: .bin m0 v0 :: rest => .b0 1 :: .bin m0 v0 :: rest
    | .b0 0 :: .tri 0 :: rest => pushBinL 0 1 rest
    | .b0 0 :: .tri (kw + 1) :: rest => pushBinL 0 1 (.tri kw :: rest)
    | .b0 0 :: .b0 k0 :: rest => .b0 1 :: .b0 k0 :: rest
    | .b0 0 :: .b1 k0 :: rest => .b0 1 :: .b1 k0 :: rest
    | .b0 (k + 1) :: rest => .b0 (k + 2) :: rest
    | .b1 0 :: [] => [.b0 0, .b1 0]
    | .b1 0 :: .bin m0 v0 :: rest => .b0 0 :: .b1 0 :: .bin m0 v0 :: rest
    | .b1 0 :: .tri 0 :: rest => pushBinL 0 0 rest
    | .b1 0 :: .tri (kw + 1) :: rest => pushBinL 0 0 (.tri kw :: rest)
    | .b1 0 :: .b0 k0 :: rest => .b0 0 :: .b1 0 :: .b0 k0 :: rest
    | .b1 0 :: .b1 k0 :: rest => .b0 0 :: .b1 0 :: .b1 k0 :: rest
    | .b1 1 :: [] => pushTriL 0 []
    | .b1 1 :: .bin m0 v0 :: rest => .b0 0 :: .b1 1 :: .bin m0 v0 :: rest
    | .b1 1 :: .tri k0 :: rest => .b0 0 :: .b1 1 :: .tri k0 :: rest
    | .b1 1 :: .b0 0 :: rest => pushTriL 0 rest
    | .b1 1 :: .b0 (kb + 1) :: rest => pushTriL 0 (.b0 kb :: rest)
    | .b1 1 :: .b1 k0 :: rest => .b0 0 :: .b1 1 :: .b1 k0 :: rest
    | .b1 (k + 2) :: rest => .b0 0 :: .b1 (k + 2) :: rest

def pushZerosL : ℕ → List ElemL → List ElemL
  | 0, l => pushBitL false l
  | 1, l => pushBitL false (pushBitL false l)
  | k + 2, l => pushB0L k (pushBitL false (pushBitL false l))

def popBitL : List ElemL → Bool × List ElemL
  | [] => (false, [])
  | .b0 0 :: rest => (false, rest)
  | .b0 (k + 1) :: rest => (false, .b0 k :: rest)
  | .b1 0 :: rest => (true, rest)
  | .b1 (k + 1) :: rest => (true, .b1 k :: rest)
  | .tri 0 :: rest => (false, pushBitL true (pushBitL true (pushBitL false rest)))
  | .tri (k + 1) :: rest =>
    (false, pushBitL true (pushBitL true (pushBitL false (.tri k :: rest))))
  | .bin 0 v :: rest => (false, pushBitL (v % 2 == 0) (pushTriL 0 rest))
  | .bin (m1 + 1) v :: rest =>
    (false, pushBitL (v % 2 == 0) (pushTriL 0 (.bin m1 (v / 2) :: rest)))

def pushDblR (k : ℕ) : List RNode → List RNode
  | [] => [mkRNode (.dbl k) []]
  | ⟨.dbl k0, _, _⟩ :: rest => mkRNode (.dbl (k + k0 + 1)) rest :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest =>
    let ns := ⟨.tern d0 x0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns
  | ⟨.b0 k0, c, b⟩ :: rest =>
    let ns := ⟨.b0 k0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns
  | ⟨.b1 k0, c, b⟩ :: rest =>
    let ns := ⟨.b1 k0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns

def pushTernR (d1 x : ℕ) : List RNode → List RNode
  | [] => if d1 == 0 && x == 1 then [] else [⟨.tern d1 x, 0, true⟩]
  | ⟨.dbl k0, c, b⟩ :: rest =>
    let ns := ⟨.dbl k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns
  | ⟨.tern d0 x0, _, _⟩ :: rest =>
    mkRNode (.tern (d1 + d0 + 1) (x + x0 * 3 ^ (d1 + 1))) rest :: rest
  | ⟨.b0 k0, c, b⟩ :: rest =>
    let ns := ⟨.b0 k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns
  | ⟨.b1 k0, c, b⟩ :: rest =>
    let ns := ⟨.b1 k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns

def pushB1R (k : ℕ) : List RNode → List RNode
  | [] => [⟨.b1 k, 0, false⟩]
  | ⟨.dbl k0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.dbl k0, c, b⟩ :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.tern d0 x0, c, b⟩ :: rest
  | ⟨.b0 k0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.b0 k0, c, b⟩ :: rest
  | ⟨.b1 k0, _, _⟩ :: rest => ⟨.b1 (k + k0 + 1), 0, false⟩ :: rest

def pushZeroR : List RNode → List RNode
  | [] => []
  | ⟨.dbl k0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.dbl k0, c, b⟩ :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.tern d0 x0, c, b⟩ :: rest
  | ⟨.b0 0, _, _⟩ :: rest => ⟨.b0 1, 0, false⟩ :: rest
  | ⟨.b0 1, _, _⟩ :: rest => ⟨.b0 2, 0, false⟩ :: rest
  | ⟨.b0 2, _, _⟩ :: rest => pushTernR 0 1 rest
  | ⟨.b0 (k + 3), _, _⟩ :: rest => ⟨.b0 (k + 4), 0, false⟩ :: rest
  | ⟨.b1 k0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.b1 k0, c, b⟩ :: rest

/-- Prepends the half-doubler defect `H = [0, 1, 1]` onto `R`, commuting past `.dbl` blocks. -/
def push011R : List RNode → List RNode
  | [] => pushTernR 0 2 []
  | ⟨.dbl k, _, _⟩ :: rest => pushDblR k (push011R rest)
  | ⟨.b0 0, _, _⟩ :: rest => pushTernR 0 2 rest
  | ⟨.b0 (k + 1), _, _⟩ :: rest => pushTernR 0 2 (⟨.b0 k, 0, false⟩ :: rest)
  | ⟨.b1 0, _, _⟩ :: rest => pushTernR 0 0 rest
  | ⟨.b1 (k + 1), _, _⟩ :: rest => pushTernR 0 0 (⟨.b1 k, 0, false⟩ :: rest)
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn d1 rest (fun d0 => mkRNode (.tern d0 (x / 3)) rest :: rest)
    if x % 3 = 0 then
      pushDblR 0 (pushB1R 0 tail)
    else if x % 3 = 1 then
      pushTernR 0 2 (pushZeroR (pushZeroR (pushZeroR tail)))
    else
      pushDblR 0 (pushZeroR tail)

def pushBitR (b : Bool) (ns : List RNode) : List RNode :=
  if b then
    pushB1R 0 ns
  else
    match ns with
    | [] => []
    | ⟨.dbl k0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.dbl k0, c, b0⟩ :: rest
    | ⟨.tern d0 x0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.tern d0 x0, c, b0⟩ :: rest
    | ⟨.b0 0, _, _⟩ :: rest => ⟨.b0 1, 0, false⟩ :: rest
    | ⟨.b0 1, _, _⟩ :: rest => ⟨.b0 2, 0, false⟩ :: rest
    | ⟨.b0 2, _, _⟩ :: rest => pushTernR 0 1 rest
    | ⟨.b0 (k + 3), _, _⟩ :: rest => ⟨.b0 (k + 4), 0, false⟩ :: rest
    | ⟨.b1 0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.b1 0, c, b0⟩ :: rest
    | ⟨.b1 1, _, _⟩ :: rest => push011R rest
    | ⟨.b1 2, _, _⟩ :: rest => pushTernR 0 0 rest
    | ⟨.b1 (k + 3), _, _⟩ :: rest => pushTernR 0 0 (⟨.b1 k, 0, false⟩ :: rest)

def popBitR : List RNode → Bool × List RNode
  | [] => (false, [])
  | ⟨.b0 0, _, _⟩ :: rest => (false, rest)
  | ⟨.b0 (k + 1), _, _⟩ :: rest => (false, ⟨.b0 k, 0, false⟩ :: rest)
  | ⟨.b1 0, _, _⟩ :: rest => (true, rest)
  | ⟨.b1 (k + 1), _, _⟩ :: rest => (true, ⟨.b1 k, 0, false⟩ :: rest)
  | ⟨.dbl k, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn k rest (fun k0 => mkRNode (.dbl k0) rest :: rest)
    (false, pushB1R 1 (pushBitR false (pushB1R 1 tail)))
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn d1 rest (fun d0 => mkRNode (.tern d0 (x / 3)) rest :: rest)
    if x % 3 = 0 then
      (false, pushB1R 2 tail)
    else if x % 3 = 1 then
      (false, pushZeroR (pushZeroR (pushZeroR tail)))
    else
      (false, pushB1R 1 (pushZeroR tail))

def pushRevElemR : List ElemR → List RNode → List RNode
  | [], r => r
  | .dbl k :: rest, r => pushRevElemR rest (pushDblR k r)
  | .tern d1 x :: rest, r => pushRevElemR rest (pushTernR d1 x r)
  | .b0 _ :: rest, r => pushRevElemR rest r
  | .b1 k :: rest, r => pushRevElemR rest (pushB1R k r)

/-- Drains `cur` right-excursions into empty blank tape (`0^∞ = Z4^∞`), emitting the shifted
balanced-ternary expansion of `cur`. -/
def drainBlank (c : ℕ) : List RNode :=
  Nat.casesOn c [] fun c0 =>
    let res := balancedTernShift (c0 + 1)
    pushTernR (res.1 - 1) res.2 []

/-- Injects `cur` rightward excursions into `r`, doubling across `.dbl` gates, carry-adding in
base `3` across `.tern` blocks, and expanding blank tape via `drainBlank`. Returns `none` iff
the carry hits a `.b0`/`.b1` defect. -/
def applyCarry : ℕ → List RNode → Option (List RNode)
  | 0, ns => some ns
  | c + 1, [] => some (drainBlank (c + 1))
  | c + 1, ⟨.dbl k, _, _⟩ :: rest =>
    match applyCarry (2 ^ (k + 1) * (c + 1)) rest with
    | none => none
    | some r' => some (pushDblR k r')
  | c + 1, ⟨.tern d1 x, _, _⟩ :: rest =>
    let p3 := 3 ^ (d1 + 1)
    let tot := x + (c + 1)
    match applyCarry (tot / p3) rest with
    | none => none
    | some r' => some (pushTernR d1 (tot % p3) r')
  | _ + 1, ⟨.b0 _, _, _⟩ :: _ => none
  | _ + 1, ⟨.b1 _, _, _⟩ :: _ => none

/-- Evaluates a pure left chain of `{bin, tri}` elements into `(M, revPushed)`, where `M` is the
total rightward carry emitted and `revPushed` holds the dual `{dbl, tern}` tokens. -/
def evalLeftChain : List ElemL → ℕ × List ElemR
  | [] => (0, [])
  | .bin m1 v :: rest =>
    let sub := evalLeftChain rest
    (2 ^ (m1 + 1) * sub.1 + v, .dbl m1 :: sub.2)
  | .tri k :: rest =>
    let sub := evalLeftChain rest
    let p3 := 3 ^ (k + 1)
    (sub.1 / p3, .tern k (sub.1 % p3) :: sub.2)
  | .b0 _ :: rest => evalLeftChain rest
  | .b1 _ :: rest => evalLeftChain rest

def fitWordLen (v cap : ℕ) : ℕ :=
  if v = 0 then
    0
  else if v % 2 == 1 then
    if cap == 0 then 0
    else 1 + fitWordLen (v / 2) ((cap - 1) / 2)
  else
    1 + fitWordLen (v / 2) (cap / 2)
termination_by v
decreasing_by all_goals omega

def takeAllL : List ElemL → List ElemL × List ElemL
  | [] => ([], [])
  | .bin m1 v :: rest => let r := takeAllL rest; (.bin m1 v :: r.1, r.2)
  | .tri k :: rest => let r := takeAllL rest; (.tri k :: r.1, r.2)
  | .b0 k :: rest => ([], .b0 k :: rest)
  | .b1 k :: rest => ([], .b1 k :: rest)

def takeFitL : List ElemL → ℕ → List ElemL × List ElemL
  | [], _ => ([], [])
  | .tri k :: rest, cap =>
    let p3 := 3 ^ (k + 1)
    let r := takeFitL rest (p3 * cap + (p3 - 1))
    (.tri k :: r.1, r.2)
  | .bin m1 v :: rest, cap =>
    let m := m1 + 1
    if v ≤ cap then
      let r := takeFitL rest ((cap - v) / 2 ^ m)
      (.bin m1 v :: r.1, r.2)
    else
      let fit := fitWordLen v cap
      if fit == 0 then
        ([], .bin m1 v :: rest)
      else
        let p2f := 2 ^ fit
        ([.bin (fit - 1) (v % p2f)], .bin (m - fit - 1) (v / p2f) :: rest)
  | .b0 k :: rest, _ => ([], .b0 k :: rest)
  | .b1 k :: rest, _ => ([], .b1 k :: rest)

/-- Single-pass capacity-overflow inversion across a non-blank `{dbl, tern}` prefix of `R`:
exhausts the exact capacity of each node and writes its inverted `{bin, tri}` dual onto `L`. -/
def driveB (l : List ElemL) : List RNode → List ElemL × List RNode
  | [] => (l, [])
  | ⟨.dbl k, _, false⟩ :: rest =>
    let co := topCap rest
    let p2 := 2 ^ (k + 1)
    driveB (pushBinL k (p2 - 1 - co % p2) l) rest
  | ⟨.dbl k, c, true⟩ :: rest => (l, ⟨.dbl k, c, true⟩ :: rest)
  | ⟨.tern d1 _, _, false⟩ :: rest =>
    driveB (pushTriL d1 l) rest
  | ⟨.tern d1 x, c, true⟩ :: rest => (l, ⟨.tern d1 x, c, true⟩ :: rest)
  | ⟨.b0 k, c, b⟩ :: rest => (l, ⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, c, b⟩ :: rest => (l, ⟨.b1 k, c, b⟩ :: rest)

def sweepB1 (l : List ElemL) : List RNode → List ElemL × List RNode
  | [] => (l, [])
  | ⟨.dbl k, c, b⟩ :: rest => (l, ⟨.dbl k, c, b⟩ :: rest)
  | ⟨.tern d1 x, c, b⟩ :: rest => (l, ⟨.tern d1 x, c, b⟩ :: rest)
  | ⟨.b0 k, c, b⟩ :: rest => (l, ⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, _, _⟩ :: rest => (pushZerosL k l, rest)

def singleStepB (l : List ElemL) (r : List RNode) : BaseState :=
  let sw := sweepB1 l r
  let l1 := sw.1
  let r1 := sw.2
  let p0 := popBitR r1
  if p0.1 then
    .fwd (pushBitL false l1) p0.2
  else
    let p1 := popBitR p0.2
    let p2 := popBitR p1.2
    if !p1.1 then
      .rev l1 (push011R p2.2)
    else if !p2.1 then
      .halt l1 p2.2
    else
      let p3 := popBitR p2.2
      if !p3.1 then
        .fwd (pushTriL 0 l1) p3.2
      else
        .rev l1 (pushTernR 0 1 p3.2)

def singleStepD (l : List ElemL) (r : List RNode) : BaseState :=
  let p0 := popBitL l
  let p1 := popBitL p0.2
  if !p0.1 then
    if !p1.1 then
      .fwd (pushBitL false (pushBitL true p1.2)) r
    else
      let p2 := popBitL p1.2
      if !p2.1 then
        .rev p2.2 (push011R r)
      else
        let p3 := popBitL p2.2
        if !p3.1 then
          .rev p3.2 (pushTernR 0 0 r)
        else
          let pr := popBitR r
          if !pr.1 then
            .fwd (pushBitL true (pushBitL true (pushBitL false (pushBitL false p3.2))))
              (pushBitR true pr.2)
          else
            .rev (pushBitL true (pushBitL false (pushBitL false p3.2)))
              (pushBitR false (pushBitR false pr.2))
  else
    if !p1.1 then
      .rev p1.2 (pushBitR false (pushBitR false r))
    else
      let p2 := popBitL p1.2
      if !p2.1 then
        .rev p2.2 (push011R r)
      else
        let pr := popBitR r
        .rev (pushBitL false p2.2) (push011R pr.2)

def stepModeB (l : List ElemL) (r : List RNode) : BaseState :=
  match r with
  | [] => singleStepB l []
  | ⟨.dbl k, c, b⟩ :: rest =>
    let r0 := ⟨.dbl k, c, b⟩ :: rest
    if b || 0 < c then
      match applyCarry 1 r0 with
      | some r' => .rev l r'
      | none => singleStepB l r0
    else
      let dr := driveB l r0
      singleStepB dr.1 dr.2
  | ⟨.tern d1 x, c, b⟩ :: rest =>
    let r0 := ⟨.tern d1 x, c, b⟩ :: rest
    if b || 0 < c then
      match applyCarry 1 r0 with
      | some r' => .rev l r'
      | none => singleStepB l r0
    else
      let dr := driveB l r0
      singleStepB dr.1 dr.2
  | ⟨.b0 k, c, b⟩ :: rest => singleStepB l (⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, c, b⟩ :: rest => singleStepB l (⟨.b1 k, c, b⟩ :: rest)

def runLeftDrain (taken lRem : List ElemL) (r : List RNode) : Option BaseState :=
  match taken with
  | [] => none
  | _ :: _ =>
    let ev := evalLeftChain taken
    match applyCarry ev.1 r with
    | none => none
    | some r1 => some (.rev lRem (pushRevElemR ev.2 r1))

def stepModeD (l : List ElemL) (r : List RNode) : BaseState :=
  match l with
  | [] => singleStepD [] r
  | .bin m1 v :: rest =>
    let l0 := .bin m1 v :: rest
    if topBlank r then
      let sp := takeAllL l0
      match runLeftDrain sp.1 sp.2 r with
      | some bs' => bs'
      | none => singleStepD l0 r
    else
      let cap := topCap r
      let sp := takeFitL l0 cap
      match sp.1 with
      | _ :: _ =>
        match runLeftDrain sp.1 sp.2 r with
        | some bs' => bs'
        | none => singleStepD l0 r
      | [] =>
        if v % 2 == 1 && cap == 0 then
          let dr := driveB (.bin m1 (v - 1) :: rest) r
          singleStepB dr.1 dr.2
        else
          singleStepD l0 r
  | .tri k :: rest =>
    let l0 := .tri k :: rest
    let sp := if topBlank r then takeAllL l0 else takeFitL l0 (topCap r)
    match runLeftDrain sp.1 sp.2 r with
    | some bs' => bs'
    | none => singleStepD l0 r
  | .b0 k :: rest => singleStepD (.b0 k :: rest) r
  | .b1 k :: rest => singleStepD (.b1 k :: rest) r

/-- Totalized 1-step mixed-radix transition fixing `.halt` states. -/
def stepTotBase : BaseState → BaseState
  | .init => .fwd [.b1 0] []
  | .fwd l r => stepModeB l r
  | .rev l r => stepModeD l r
  | .halt l r => .halt l r

def buildR : List ElemR → List RNode
  | [] => []
  | e :: rest =>
    let tail := buildR rest
    mkRNode e tail :: tail

def popFin (l : List (Fin 2)) : Fin 2 × List (Fin 2) :=
  List.casesOn l (0, []) fun b xs => (b, xs)

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

def encB (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  mkCfg 1 (popFin r).1 l (popFin r).2

def encD (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  mkCfg 3 (popFin l).1 (popFin l).2 r

def repBits (u : List (Fin 2)) (k : ℕ) : List (Fin 2) :=
  Nat.rec [] (fun _ ih => u ++ ih) k

def wordBitBits (b : ℕ) : List (Fin 2) :=
  if b % 2 == 1 then [0, 0, 0, 1, 1, 0] else [0, 1, 0, 1, 1, 0]

def wordBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | m + 1, v => wordBitBits v ++ wordBits m (v / 2)

def digit3Bits (dg : ℕ) : List (Fin 2) :=
  match dg % 3 with
  | 0 => [0, 1, 1, 1]
  | 1 => [0, 0, 0, 0]
  | _ => [0, 1, 1, 0]

def ternBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | d + 1, x => digit3Bits x ++ ternBits d (x / 3)

def elemLBits : ElemL → List (Fin 2)
  | .bin m1 v => wordBits (m1 + 1) v
  | .tri k => repBits [0, 1, 1, 0] (k + 1)
  | .b0 k => repBits [0] (k + 1)
  | .b1 k => repBits [1] (k + 1)

def toListL : List ElemL → List (Fin 2)
  | [] => []
  | e :: rest => elemLBits e ++ toListL rest

def elemRBits : ElemR → List (Fin 2)
  | .dbl k => repBits [0, 1, 1, 0, 1, 1] (k + 1)
  | .tern d1 x => ternBits (d1 + 1) x
  | .b0 k => repBits [0] (k + 1)
  | .b1 k => repBits [1] (k + 1)

def toListR : List RNode → List (Fin 2)
  | [] => []
  | nd :: rest => elemRBits nd.elem ++ toListR rest

/-- Canonical encoding from `BaseState` into `Cfg (Fin 2) (Fin 6)`. -/
def encodeBase : BaseState → Cfg (Fin 2) (Fin 6)
  | .init => init []
  | .fwd l r => encB (toListL l) (toListR r)
  | .rev l r => encD (toListL l) (toListR r)
  | .halt l r => mkCfg 5 0 (1 :: 0 :: toListL l) (toListR r)

/-- Normalize a left-stack token so `.bin m1 v` satisfies `v < 2^(m1 + 1)`. -/
def normElemL : ElemL → ElemL
  | .bin m1 v => .bin m1 (v % 2 ^ (m1 + 1))
  | .tri k => .tri k
  | .b0 k => .b0 k
  | .b1 k => .b1 k

/-- Normalize a right-stack token so `.tern d1 x` satisfies `x < 3^(d1 + 1)`. -/
def normElemR : ElemR → ElemR
  | .dbl k => .dbl k
  | .tern d1 x => .tern d1 (x % 3 ^ (d1 + 1))
  | .b0 k => .b0 k
  | .b1 k => .b1 k

/-- Pure bilateral base-2 / balanced-base-3 state space (without cached capacities). -/
inductive State where
  | init
  | fwd (l : List ElemL) (r : List ElemR)
  | rev (l : List ElemL) (r : List ElemR)
  | halt (l : List ElemL) (r : List ElemR)

/-- Lift a pure `State` to a capacity-annotated, normalized `BaseState`. -/
def toBaseState : State → BaseState
  | .init => .init
  | .fwd l r => .fwd (l.map normElemL) (buildR (r.map normElemR))
  | .rev l r => .rev (l.map normElemL) (buildR (r.map normElemR))
  | .halt l r => .halt (l.map normElemL) (buildR (r.map normElemR))

/-- Project a `BaseState` back to `State` by forgetting cached right-stack capacities. -/
def fromBaseState : BaseState → State
  | .init => .init
  | .fwd l r => .fwd l (r.map RNode.elem)
  | .rev l r => .rev l (r.map RNode.elem)
  | .halt l r => .halt l (r.map RNode.elem)

/-- Initial blank-tape state of the bilateral mixed-radix system. -/
def start : State := .init

/-- Decode a symbolic `State` into a concrete Turing machine configuration. -/
def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  encodeBase (toBaseState s)

/-- Accelerated transition function for the bilateral base-2 / balanced-base-3 system. -/
def next : State → Option State
  | .init => some (fromBaseState (stepTotBase (toBaseState .init)))
  | .fwd l r => some (fromBaseState (stepTotBase (toBaseState (.fwd l r))))
  | .rev l r => some (fromBaseState (stepTotBase (toBaseState (.rev l r))))
  | .halt _ _ => none

/-! ## Soundness and Equivalence Proof -/

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem pow2_pos (e : ℕ) : 0 < 2 ^ e := Nat.two_pow_pos e

private theorem pow3_pos (e : ℕ) : 0 < 3 ^ e := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ]; omega

private theorem pow3_odd (e : ℕ) : 3 ^ e % 2 = 1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ]; omega

/-- Exact specification of `ceilLog3 m`, including the tight lower bound `3 ^ (d - 1) < m`
for every `m ≥ 2`. -/
private theorem ceilLog3_spec (m : ℕ) :
    let res := ceilLog3 m
    res.2 = 3 ^ res.1 ∧ m ≤ res.2 ∧ (2 ≤ m → 1 ≤ res.1 ∧ 3 ^ (res.1 - 1) < m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rw [ceilLog3]; exact ⟨rfl, Nat.zero_le 1, fun h => absurd h (by decide)⟩
    | 1 => rw [ceilLog3]; exact ⟨rfl, Nat.le_refl 1, fun h => absurd h (by decide)⟩
    | 2 =>
      rw [ceilLog3]; simp only [show ¬ (2 ≤ 1) by decide, ↓reduceIte]
      rw [show (2 + 2) / 3 = 1 from rfl, ceilLog3]
      exact ⟨rfl, by decide, fun _ => ⟨by decide, by decide⟩⟩
    | 3 =>
      rw [ceilLog3]; simp only [show ¬ (3 ≤ 1) by decide, ↓reduceIte]
      rw [show (3 + 2) / 3 = 1 from rfl, ceilLog3]
      exact ⟨rfl, by decide, fun _ => ⟨by decide, by decide⟩⟩
    | n + 4 =>
      have hlt : (n + 2 + 4) / 3 < n + 4 := by omega
      have hih := ih ((n + 2 + 4) / 3) hlt
      dsimp only at hih
      rw [show ceilLog3 (n + 4) =
        ((ceilLog3 ((n + 2 + 4) / 3)).1 + 1, 3 * (ceilLog3 ((n + 2 + 4) / 3)).2) from by
          rw [ceilLog3]; simp only [show ¬ (n + 4 ≤ 1) by omega, ↓reduceIte]]
      dsimp only
      refine ⟨?_, ?_, fun _ => ⟨Nat.succ_pos _, ?_⟩⟩
      · rw [hih.1, Nat.pow_succ, Nat.mul_comm]
      · omega
      · have ⟨hr1, hrlt⟩ := hih.2.2 (by omega)
        have hpow : 3 ^ (ceilLog3 ((n + 2 + 4) / 3)).1 =
            3 * 3 ^ ((ceilLog3 ((n + 2 + 4) / 3)).1 - 1) := by
          conv => lhs; rw [show (ceilLog3 ((n + 2 + 4) / 3)).1 =
            (ceilLog3 ((n + 2 + 4) / 3)).1 - 1 + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [Nat.add_sub_cancel, hpow]
        omega

/-- For every `c ≥ 1`, `balancedTernShift c = (d, x)` satisfies `1 ≤ d`, `2 · 3^(d - 1) ≤ x < 3^d`,
and hence the most-significant base-3 digit of `x` is always `2` (`W = [0,1,1,0]`). -/
private theorem balancedTernShift_top_trit_eq_two {c : ℕ} (hc : 1 ≤ c) :
    let res := balancedTernShift c
    1 ≤ res.1 ∧
      2 * 3 ^ (res.1 - 1) ≤ res.2 ∧
      res.2 < 3 ^ res.1 ∧
      res.2 / 3 ^ (res.1 - 1) = 2 := by
  unfold balancedTernShift; dsimp only
  have hsp := ceilLog3_spec (2 * c)
  dsimp only at hsp
  rcases hsp with ⟨hp3, hle, htight⟩
  obtain ⟨hd1, hlt⟩ := htight (by omega)
  generalize (ceilLog3 (2 * c)).1 = d at hp3 hd1 hlt ⊢
  have hodd_d : 3 ^ d % 2 = 1 := pow3_odd d
  have hodd_d1 : 3 ^ (d - 1) % 2 = 1 := pow3_odd (d - 1)
  have hpos_d1 : 0 < 3 ^ (d - 1) := pow3_pos (d - 1)
  have hpow : 3 ^ d = 3 * 3 ^ (d - 1) := by
    calc 3 ^ d
      _ = 3 ^ ((d - 1) + 1) := congrArg (3 ^ ·) (by omega)
      _ = 3 * 3 ^ (d - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp3]
  have hlo : 2 * 3 ^ (d - 1) ≤ (3 ^ d - 1) / 2 + c := by omega
  have hhi : (3 ^ d - 1) / 2 + c < 3 ^ d := by omega
  refine ⟨hd1, hlo, hhi, ?_⟩
  have hq_ge : 2 ≤ ((3 ^ d - 1) / 2 + c) / 3 ^ (d - 1) := by
    have := Nat.div_le_div_right (c := 3 ^ (d - 1)) hlo
    rwa [Nat.mul_div_cancel _ hpos_d1] at this
  have hq_lt : ((3 ^ d - 1) / 2 + c) / 3 ^ (d - 1) < 3 := by
    rw [Nat.div_lt_iff_lt_mul hpos_d1]
    omega
  omega

private def ValidElemL : ElemL → Prop
  | .bin m1 v => v < 2 ^ (m1 + 1)
  | _ => True

private def ValidElemsL : List ElemL → Prop
  | [] => True
  | e :: rest => ValidElemL e ∧ ValidElemsL rest

private def ValidElemR : ElemR → Prop
  | .tern d1 x => x < 3 ^ (d1 + 1)
  | _ => True

private def ValidElemsR : List ElemR → Prop
  | [] => True
  | e :: rest => ValidElemR e ∧ ValidElemsR rest

private def ValidRNodes : List RNode → Prop
  | [] => True
  | nd :: rest =>
    ValidElemR nd.elem ∧ (nd.cap, nd.isBlank) = stepCap nd.elem (topCap rest) (topBlank rest) ∧
      ValidRNodes rest

private def ValidBase : BaseState → Prop
  | .init => True
  | .fwd l r => ValidElemsL l ∧ ValidRNodes r
  | .rev l r => ValidElemsL l ∧ ValidRNodes r
  | .halt l r => ValidElemsL l ∧ ValidRNodes r

private theorem mul_pow_bound {base m n a b : ℕ} (ha : a < base ^ m) (hb : b < base ^ n) :
    a + b * base ^ m < base ^ (m + n) := by
  have h1 : a + b * base ^ m < (b + 1) * base ^ m := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (b + 1) * base ^ m ≤ base ^ n * base ^ m :=
    Nat.mul_le_mul_right (base ^ m) hb
  rw [Nat.pow_add, Nat.mul_comm (base ^ m)]
  exact Nat.lt_of_lt_of_le h1 h2

private theorem pushBinL_valid {m1 v : ℕ} (hv : v < 2 ^ (m1 + 1))
    {l : List ElemL} (hl : ValidElemsL l) :
    ValidElemsL (pushBinL m1 v l) := by
  cases l with
  | nil => exact ⟨hv, trivial⟩
  | cons e rest =>
    cases e with
    | bin m0 v0 =>
      refine ⟨?_, hl.2⟩
      have heq : m1 + m0 + 1 + 1 = (m1 + 1) + (m0 + 1) := by omega
      change v + v0 * 2 ^ (m1 + 1) < 2 ^ (m1 + m0 + 1 + 1)
      rw [heq]
      exact mul_pow_bound hv hl.1
    | tri _ | b0 _ | b1 _ => exact ⟨hv, hl⟩

private theorem pushTriL_valid (k : ℕ) {l : List ElemL} (hl : ValidElemsL l) :
    ValidElemsL (pushTriL k l) := by
  cases l with
  | nil => exact ⟨trivial, trivial⟩
  | cons e rest => cases e with
    | tri _ => exact ⟨trivial, hl.2⟩
    | bin _ _ | b0 _ | b1 _ => exact ⟨trivial, hl⟩

private theorem pushB0L_valid (k : ℕ) {l : List ElemL} (hl : ValidElemsL l) :
    ValidElemsL (pushB0L k l) := by
  cases l with
  | nil => trivial
  | cons e rest => cases e with
    | b0 _ => exact ⟨trivial, hl.2⟩
    | bin _ _ | tri _ | b1 _ => exact ⟨trivial, hl⟩

private theorem pushB1L_valid (k : ℕ) {l : List ElemL} (hl : ValidElemsL l) :
    ValidElemsL (pushB1L k l) := by
  cases l with
  | nil => exact ⟨trivial, trivial⟩
  | cons e rest => cases e with
    | b1 _ => exact ⟨trivial, hl.2⟩
    | bin _ _ | tri _ | b0 _ => exact ⟨trivial, hl⟩

private theorem pushBitL_valid (b : Bool) {l : List ElemL} (hl : ValidElemsL l) :
    ValidElemsL (pushBitL b l) := by
  cases b with
  | true => exact pushB1L_valid 0 hl
  | false =>
    unfold pushBitL; simp only [Bool.false_eq_true, ↓reduceIte]
    match l with
    | [] => trivial
    | .b0 0 :: .tri 0 :: rest => exact pushBinL_valid (by decide) hl.2.2
    | .b0 0 :: .tri (_ + 1) :: rest => exact pushBinL_valid (by decide) ⟨trivial, hl.2.2⟩
    | .b0 (_ + 1) :: rest => exact ⟨trivial, hl.2⟩
    | .b0 0 :: [] | .b0 0 :: .bin _ _ :: _ | .b0 0 :: .b0 _ :: _ | .b0 0 :: .b1 _ :: _ =>
      exact ⟨trivial, hl.2⟩
    | .b1 0 :: .tri 0 :: rest => exact pushBinL_valid (by decide) hl.2.2
    | .b1 0 :: .tri (_ + 1) :: rest => exact pushBinL_valid (by decide) ⟨trivial, hl.2.2⟩
    | .b1 1 :: [] => exact pushTriL_valid 0 trivial
    | .b1 1 :: .b0 0 :: rest => exact pushTriL_valid 0 hl.2.2
    | .b1 1 :: .b0 (_ + 1) :: rest => exact pushTriL_valid 0 ⟨trivial, hl.2.2⟩
    | .b1 0 :: [] | .b1 0 :: .bin _ _ :: _ | .b1 0 :: .b0 _ :: _ | .b1 0 :: .b1 _ :: _
    | .b1 1 :: .bin _ _ :: _ | .b1 1 :: .tri _ :: _ | .b1 1 :: .b1 _ :: _
    | .b1 (_ + 2) :: _ | .bin _ _ :: _ | .tri _ :: _ => exact ⟨trivial, hl⟩

private theorem pushZerosL_valid (k : ℕ) {l : List ElemL} (hl : ValidElemsL l) :
    ValidElemsL (pushZerosL k l) := by
  rcases k with _ | _ | k
  · exact pushBitL_valid false hl
  · exact pushBitL_valid false (pushBitL_valid false hl)
  · exact pushB0L_valid k (pushBitL_valid false (pushBitL_valid false hl))

private theorem popBitL_valid {l : List ElemL} (hl : ValidElemsL l) :
    ValidElemsL (popBitL l).2 := by
  match l with
  | [] => trivial
  | .b0 0 :: _ => exact hl.2
  | .b0 (_ + 1) :: _ => exact ⟨trivial, hl.2⟩
  | .b1 0 :: _ => exact hl.2
  | .b1 (_ + 1) :: _ => exact ⟨trivial, hl.2⟩
  | .tri 0 :: _ =>
    exact pushBitL_valid true (pushBitL_valid true (pushBitL_valid false hl.2))
  | .tri (k + 1) :: rest =>
    have ht : ValidElemsL (.tri k :: rest) := ⟨trivial, hl.2⟩
    exact pushBitL_valid true (pushBitL_valid true (pushBitL_valid false ht))
  | .bin 0 _ :: _ => exact pushBitL_valid _ (pushTriL_valid 0 hl.2)
  | .bin (m1 + 1) v :: rest =>
    have hv : v / 2 < 2 ^ (m1 + 1) := by
      have h0 : v < 2 ^ (m1 + 2) := hl.1
      rw [Nat.pow_succ] at h0; omega
    have hb : ValidElemsL (.bin m1 (v / 2) :: rest) := ⟨hv, hl.2⟩
    exact pushBitL_valid _ (pushTriL_valid 0 hb)

private theorem pushDblR_valid (k : ℕ) {r : List RNode} (hr : ValidRNodes r) :
    ValidRNodes (pushDblR k r) := by
  cases r with
  | nil => exact ⟨trivial, rfl, trivial⟩
  | cons nd rest =>
    rcases nd with ⟨e, c, b⟩
    cases e with
    | dbl _ => exact ⟨trivial, rfl, hr.2.2⟩
    | tern _ _ | b0 _ | b1 _ => exact ⟨trivial, rfl, hr⟩

private theorem pushTernR_valid {d1 x : ℕ} (hx : x < 3 ^ (d1 + 1))
    {r : List RNode} (hr : ValidRNodes r) :
    ValidRNodes (pushTernR d1 x r) := by
  cases r with
  | nil =>
    unfold pushTernR; dsimp only
    by_cases h0 : (d1 == 0 && x == 1) = true
    · simp only [h0, ↓reduceIte]; trivial
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact ⟨hx, rfl, trivial⟩
  | cons nd rest =>
    rcases nd with ⟨e, c, b⟩
    cases e with
    | tern d0 x0 =>
      refine ⟨?_, rfl, hr.2.2⟩
      have heq : d1 + d0 + 1 + 1 = (d1 + 1) + (d0 + 1) := by omega
      change x + x0 * 3 ^ (d1 + 1) < 3 ^ (d1 + d0 + 1 + 1)
      rw [heq]
      exact mul_pow_bound hx hr.1
    | dbl _ | b0 _ | b1 _ => exact ⟨hx, rfl, hr⟩

private theorem pushB1R_valid (k : ℕ) {r : List RNode} (hr : ValidRNodes r) :
    ValidRNodes (pushB1R k r) := by
  cases r with
  | nil => exact ⟨trivial, rfl, trivial⟩
  | cons nd rest =>
    rcases nd with ⟨e, c, b⟩
    cases e with
    | b1 _ => exact ⟨trivial, rfl, hr.2.2⟩
    | dbl _ | tern _ _ | b0 _ => exact ⟨trivial, rfl, hr⟩

private theorem pushZeroR_valid {r : List RNode} (hr : ValidRNodes r) :
    ValidRNodes (pushZeroR r) := by
  match r with
  | [] => trivial
  | ⟨.b0 2, _, _⟩ :: _ => exact pushTernR_valid (by decide) hr.2.2
  | ⟨.b0 0, _, _⟩ :: _ | ⟨.b0 1, _, _⟩ :: _ | ⟨.b0 (_ + 3), _, _⟩ :: _ =>
    exact ⟨trivial, rfl, hr.2.2⟩
  | ⟨.dbl _, _, _⟩ :: _ | ⟨.tern _ _, _, _⟩ :: _ | ⟨.b1 _, _, _⟩ :: _ =>
    exact ⟨trivial, rfl, hr⟩

private theorem ternTailR_valid (d1 x : ℕ) (rest : List RNode) :
    x < 3 ^ (d1 + 1) → ValidRNodes rest →
    ValidRNodes (Nat.casesOn d1 rest (fun d0 => mkRNode (.tern d0 (x / 3)) rest :: rest)) := by
  intro hx hr
  cases d1 with
  | zero => exact hr
  | succ d0 =>
    have hx' : x / 3 < 3 ^ (d0 + 1) := by rw [Nat.pow_succ] at hx; omega
    exact ⟨hx', rfl, hr⟩

private theorem push011R_valid : ∀ {r : List RNode}, ValidRNodes r → ValidRNodes (push011R r)
  | [], _ => pushTernR_valid (by decide) trivial
  | ⟨.dbl k, _, _⟩ :: _, hr => pushDblR_valid k (push011R_valid hr.2.2)
  | ⟨.b0 0, _, _⟩ :: _, hr => pushTernR_valid (by decide) hr.2.2
  | ⟨.b0 (_ + 1), _, _⟩ :: _, hr => pushTernR_valid (by decide) ⟨trivial, rfl, hr.2.2⟩
  | ⟨.b1 0, _, _⟩ :: _, hr => pushTernR_valid (by decide) hr.2.2
  | ⟨.b1 (_ + 1), _, _⟩ :: _, hr => pushTernR_valid (by decide) ⟨trivial, rfl, hr.2.2⟩
  | ⟨.tern d1 x, _, _⟩ :: rest, hr => by
    unfold push011R; dsimp only
    have htail := ternTailR_valid d1 x rest hr.1 hr.2.2
    split_ifs
    · exact pushDblR_valid 0 (pushB1R_valid 0 htail)
    · exact pushTernR_valid (by decide) (pushZeroR_valid (pushZeroR_valid (pushZeroR_valid htail)))
    · exact pushDblR_valid 0 (pushZeroR_valid htail)

private theorem pushBitR_valid (b : Bool) {r : List RNode} (hr : ValidRNodes r) :
    ValidRNodes (pushBitR b r) := by
  cases b with
  | true => exact pushB1R_valid 0 hr
  | false =>
    unfold pushBitR; simp only [Bool.false_eq_true, ↓reduceIte]
    match r with
    | [] => trivial
    | ⟨.b0 2, _, _⟩ :: _ => exact pushTernR_valid (by decide) hr.2.2
    | ⟨.b0 0, _, _⟩ :: _ | ⟨.b0 1, _, _⟩ :: _ | ⟨.b0 (_ + 3), _, _⟩ :: _ =>
      exact ⟨trivial, rfl, hr.2.2⟩
    | ⟨.b1 1, _, _⟩ :: _ => exact push011R_valid hr.2.2
    | ⟨.b1 2, _, _⟩ :: _ => exact pushTernR_valid (by decide) hr.2.2
    | ⟨.b1 (_ + 3), _, _⟩ :: _ => exact pushTernR_valid (by decide) ⟨trivial, rfl, hr.2.2⟩
    | ⟨.b1 0, _, _⟩ :: _ | ⟨.dbl _, _, _⟩ :: _ | ⟨.tern _ _, _, _⟩ :: _ =>
      exact ⟨trivial, rfl, hr⟩

private theorem popBitR_valid {r : List RNode} (hr : ValidRNodes r) :
    ValidRNodes (popBitR r).2 := by
  match r with
  | [] => trivial
  | ⟨.b0 0, _, _⟩ :: _ => exact hr.2.2
  | ⟨.b0 (_ + 1), _, _⟩ :: _ => exact ⟨trivial, rfl, hr.2.2⟩
  | ⟨.b1 0, _, _⟩ :: _ => exact hr.2.2
  | ⟨.b1 (_ + 1), _, _⟩ :: _ => exact ⟨trivial, rfl, hr.2.2⟩
  | ⟨.dbl k, _, _⟩ :: rest =>
    cases k with
    | zero => exact pushB1R_valid 1 (pushBitR_valid false (pushB1R_valid 1 hr.2.2))
    | succ k0 =>
      have htail : ValidRNodes (mkRNode (.dbl k0) rest :: rest) := ⟨trivial, rfl, hr.2.2⟩
      exact pushB1R_valid 1 (pushBitR_valid false (pushB1R_valid 1 htail))
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    unfold popBitR; dsimp only
    have htail := ternTailR_valid d1 x rest hr.1 hr.2.2
    split_ifs
    · exact pushB1R_valid 2 htail
    · exact pushZeroR_valid (pushZeroR_valid (pushZeroR_valid htail))
    · exact pushB1R_valid 1 (pushZeroR_valid htail)

private theorem pushRevElemR_valid :
    ∀ {es : List ElemR} {r : List RNode}, ValidElemsR es → ValidRNodes r →
      ValidRNodes (pushRevElemR es r)
  | [], _, _, hr => hr
  | .dbl k :: rest, _, hve, hr => pushRevElemR_valid (es := rest) hve.2 (pushDblR_valid k hr)
  | .tern _ _ :: rest, _, hve, hr =>
    pushRevElemR_valid (es := rest) hve.2 (pushTernR_valid hve.1 hr)
  | .b0 _ :: rest, _, hve, hr => pushRevElemR_valid (es := rest) hve.2 hr
  | .b1 k :: rest, _, hve, hr => pushRevElemR_valid (es := rest) hve.2 (pushB1R_valid k hr)

private theorem drainBlank_valid (cur : ℕ) : ValidRNodes (drainBlank cur) := by
  cases cur with
  | zero => trivial
  | succ c0 =>
    unfold drainBlank; dsimp only
    have ⟨hd1, _, hlt, _⟩ := balancedTernShift_top_trit_eq_two (c := c0 + 1) (by omega)
    have hsub : (balancedTernShift (c0 + 1)).1 - 1 + 1 = (balancedTernShift (c0 + 1)).1 := by omega
    exact pushTernR_valid (by rw [hsub]; exact hlt) trivial

private theorem applyCarry_valid :
    ∀ {r r' : List RNode} {cur : ℕ}, ValidRNodes r → applyCarry cur r = some r' →
      ValidRNodes r'
  | _, _, 0, hr, h => by simp only [applyCarry, Option.some.injEq] at h; subst h; exact hr
  | [], _, c + 1, _, h => by cases h; exact drainBlank_valid (c + 1)
  | ⟨.dbl k, _, _⟩ :: rest, r', c + 1, hr, h => by
    unfold applyCarry at h
    cases hs : applyCarry (2 ^ (k + 1) * (c + 1)) rest with
    | none => rw [hs] at h; cases h
    | some r1 =>
      rw [hs] at h; cases h
      exact pushDblR_valid k (applyCarry_valid hr.2.2 hs)
  | ⟨.tern d1 x, _, _⟩ :: rest, r', c + 1, hr, h => by
    unfold applyCarry at h; dsimp only at h
    cases hs : applyCarry ((x + (c + 1)) / 3 ^ (d1 + 1)) rest with
    | none => rw [hs] at h; cases h
    | some r1 =>
      rw [hs] at h; cases h
      exact pushTernR_valid (Nat.mod_lt _ (pow3_pos _)) (applyCarry_valid hr.2.2 hs)
  | ⟨.b0 _, _, _⟩ :: _, _, _ + 1, _, h => by cases h
  | ⟨.b1 _, _, _⟩ :: _, _, _ + 1, _, h => by cases h

private theorem evalLeftChain_valid : ∀ (es : List ElemL), ValidElemsR (evalLeftChain es).2
  | [] => trivial
  | .bin _ _ :: rest => ⟨trivial, evalLeftChain_valid rest⟩
  | .tri k :: rest => ⟨Nat.mod_lt _ (pow3_pos (k + 1)), evalLeftChain_valid rest⟩
  | .b0 _ :: rest => evalLeftChain_valid rest
  | .b1 _ :: rest => evalLeftChain_valid rest

private theorem fitWordLen_lt :
    ∀ (m v cap : ℕ), v < 2 ^ m → cap < v → fitWordLen v cap < m
  | 0, v, _, hv, hlt => by rw [Nat.pow_zero] at hv; omega
  | _ + 1, 0, _, _, hlt => by omega
  | m + 1, v + 1, cap, hv, hlt => by
    unfold fitWordLen
    simp only [show v + 1 ≠ 0 by omega, ↓reduceIte]
    have hv' : (v + 1) / 2 < 2 ^ m := by rw [Nat.pow_succ] at hv; omega
    split
    · split
      · omega
      · next hodd hne =>
        have hodd' : (v + 1) % 2 = 1 := by simpa [beq_iff_eq] using hodd
        have hne' : cap ≠ 0 := by simpa [beq_iff_eq] using hne
        have ih := fitWordLen_lt m ((v + 1) / 2) ((cap - 1) / 2) hv' (by omega)
        omega
    · next hev =>
      have hev' : (v + 1) % 2 = 0 := by
        have : (v + 1) % 2 ≠ 1 := by simpa [beq_iff_eq] using hev
        omega
      have ih := fitWordLen_lt m ((v + 1) / 2) (cap / 2) hv' (by omega)
      omega

private theorem takeAllL_valid :
    ∀ {es : List ElemL}, ValidElemsL es →
      ValidElemsL (takeAllL es).1 ∧ ValidElemsL (takeAllL es).2
  | [], _ => ⟨trivial, trivial⟩
  | .bin _ _ :: _, h => let ih := takeAllL_valid h.2; ⟨⟨h.1, ih.1⟩, ih.2⟩
  | .tri _ :: _, h => let ih := takeAllL_valid h.2; ⟨⟨trivial, ih.1⟩, ih.2⟩
  | .b0 _ :: _, h => ⟨trivial, h⟩
  | .b1 _ :: _, h => ⟨trivial, h⟩

private theorem takeAllL_only :
    ∀ (es : List ElemL) (e : ElemL), e ∈ (takeAllL es).1 →
      match e with | .bin _ _ | .tri _ => True | _ => False
  | [], _, he => nomatch he
  | .bin _ _ :: rest, e, he => by
    simp only [takeAllL, List.mem_cons] at he
    rcases he with rfl | hrest
    · trivial
    · exact takeAllL_only rest e hrest
  | .tri _ :: rest, e, he => by
    simp only [takeAllL, List.mem_cons] at he
    rcases he with rfl | hrest
    · trivial
    · exact takeAllL_only rest e hrest
  | .b0 _ :: _, _, he => nomatch he
  | .b1 _ :: _, _, he => nomatch he

private theorem takeFitL_valid :
    ∀ {es : List ElemL} (cap : ℕ), ValidElemsL es →
      ValidElemsL (takeFitL es cap).1 ∧ ValidElemsL (takeFitL es cap).2
  | [], _, _ => ⟨trivial, trivial⟩
  | .tri _ :: _, cap, h =>
    let ih := takeFitL_valid _ h.2; ⟨⟨trivial, ih.1⟩, ih.2⟩
  | .bin m1 v :: rest, cap, h => by
    unfold takeFitL; dsimp only
    split
    · have ih := takeFitL_valid ((cap - v) / 2 ^ (m1 + 1)) h.2
      exact ⟨⟨h.1, ih.1⟩, ih.2⟩
    · next hgt =>
      have hlt : fitWordLen v cap < m1 + 1 := fitWordLen_lt (m1 + 1) v cap h.1 (by omega)
      split
      · exact ⟨trivial, h⟩
      · next hnz =>
        have hpos : 1 ≤ fitWordLen v cap := by
          have : fitWordLen v cap ≠ 0 := by simpa [beq_iff_eq] using hnz
          omega
        have hf1 : fitWordLen v cap - 1 + 1 = fitWordLen v cap := by omega
        have hf2 : m1 + 1 - fitWordLen v cap - 1 + 1 = m1 + 1 - fitWordLen v cap := by omega
        refine ⟨⟨?_, trivial⟩, ⟨?_, h.2⟩⟩
        · change v % 2 ^ fitWordLen v cap < 2 ^ (fitWordLen v cap - 1 + 1)
          rw [hf1]; exact Nat.mod_lt v (pow2_pos _)
        · change v / 2 ^ fitWordLen v cap < 2 ^ (m1 + 1 - fitWordLen v cap - 1 + 1)
          rw [hf2, Nat.div_lt_iff_lt_mul (pow2_pos _), ← Nat.pow_add]
          have hsum : m1 + 1 - fitWordLen v cap + fitWordLen v cap = m1 + 1 := by omega
          rw [hsum]; exact h.1
  | .b0 _ :: _, _, h => ⟨trivial, h⟩
  | .b1 _ :: _, _, h => ⟨trivial, h⟩

private theorem takeFitL_only :
    ∀ (es : List ElemL) (cap : ℕ) (e : ElemL), e ∈ (takeFitL es cap).1 →
      match e with | .bin _ _ | .tri _ => True | _ => False
  | [], _, _, he => nomatch he
  | .tri _ :: rest, cap, e, he => by
    simp only [takeFitL, List.mem_cons] at he
    rcases he with rfl | hrest
    · trivial
    · exact takeFitL_only rest _ e hrest
  | .bin m1 v :: rest, cap, e, he => by
    unfold takeFitL at he; dsimp only at he
    split at he
    · simp only [List.mem_cons] at he
      rcases he with rfl | hrest
      · trivial
      · exact takeFitL_only rest _ e hrest
    · split at he
      · cases he
      · simp only [List.mem_singleton] at he; subst he; trivial
  | .b0 _ :: _, _, _, he => nomatch he
  | .b1 _ :: _, _, _, he => nomatch he

private theorem driveB_valid :
    ∀ (r : List RNode) (l : List ElemL), ValidRNodes r → ValidElemsL l →
      ValidElemsL (driveB l r).1 ∧ ValidRNodes (driveB l r).2
  | ⟨.dbl k, _, false⟩ :: rest, l, hr, hl => by
    have hv : 2 ^ (k + 1) - 1 - topCap rest % 2 ^ (k + 1) < 2 ^ (k + 1) := by
      have := pow2_pos (k + 1); omega
    exact driveB_valid rest _ hr.2.2 (pushBinL_valid hv hl)
  | ⟨.tern d1 _, _, false⟩ :: rest, l, hr, hl =>
    driveB_valid rest _ hr.2.2 (pushTriL_valid d1 hl)
  | [], l, hr, hl => ⟨hl, hr⟩
  | ⟨.dbl _, _, true⟩ :: _, l, hr, hl => ⟨hl, hr⟩
  | ⟨.tern _ _, _, true⟩ :: _, l, hr, hl => ⟨hl, hr⟩
  | ⟨.b0 _, _, _⟩ :: _, l, hr, hl => ⟨hl, hr⟩
  | ⟨.b1 _, _, _⟩ :: _, l, hr, hl => ⟨hl, hr⟩

private theorem sweepB1_valid {l : List ElemL} {r : List RNode}
    (hl : ValidElemsL l) (hr : ValidRNodes r) :
    ValidElemsL (sweepB1 l r).1 ∧ ValidRNodes (sweepB1 l r).2 := by
  cases r with
  | nil => exact ⟨hl, hr⟩
  | cons nd rest =>
    rcases nd with ⟨e, _, _⟩
    cases e with
    | b1 k => exact ⟨pushZerosL_valid k hl, hr.2.2⟩
    | dbl _ | tern _ _ | b0 _ => exact ⟨hl, hr⟩

private theorem singleStepB_valid {l : List ElemL} {r : List RNode}
    (hl : ValidElemsL l) (hr : ValidRNodes r) :
    ValidBase (singleStepB l r) := by
  unfold singleStepB; dsimp only
  obtain ⟨hl1, hr1⟩ := sweepB1_valid hl hr
  have hp0 := popBitR_valid hr1
  have hp1 := popBitR_valid hp0
  have hp2 := popBitR_valid hp1
  have hp3 := popBitR_valid hp2
  split
  · exact ⟨pushBitL_valid false hl1, hp0⟩
  · split
    · exact ⟨hl1, push011R_valid hp2⟩
    · split
      · exact ⟨hl1, hp2⟩
      · split
        · exact ⟨pushTriL_valid 0 hl1, hp3⟩
        · exact ⟨hl1, pushTernR_valid (by decide) hp3⟩

private theorem singleStepD_valid {l : List ElemL} {r : List RNode}
    (hl : ValidElemsL l) (hr : ValidRNodes r) :
    ValidBase (singleStepD l r) := by
  unfold singleStepD; dsimp only
  have hp0 := popBitL_valid hl
  have hp1 := popBitL_valid hp0
  have hp2 := popBitL_valid hp1
  have hp3 := popBitL_valid hp2
  have hpr := popBitR_valid hr
  split
  · split
    · exact ⟨pushBitL_valid false (pushBitL_valid true hp1), hr⟩
    · split
      · exact ⟨hp2, push011R_valid hr⟩
      · split
        · exact ⟨hp3, pushTernR_valid (by decide) hr⟩
        · split
          · exact ⟨pushBitL_valid true (pushBitL_valid true
              (pushBitL_valid false (pushBitL_valid false hp3))), pushBitR_valid true hpr⟩
          · exact ⟨pushBitL_valid true (pushBitL_valid false (pushBitL_valid false hp3)),
              pushBitR_valid false (pushBitR_valid false hpr)⟩
  · split
    · exact ⟨hp1, pushBitR_valid false (pushBitR_valid false hr)⟩
    · split
      · exact ⟨hp2, push011R_valid hr⟩
      · exact ⟨pushBitL_valid false hp2, push011R_valid hpr⟩

private theorem stepModeB_valid {l : List ElemL} {r : List RNode}
    (hl : ValidElemsL l) (hr : ValidRNodes r) :
    ValidBase (stepModeB l r) := by
  unfold stepModeB
  match r with
  | [] | ⟨.b0 _, _, _⟩ :: _ | ⟨.b1 _, _, _⟩ :: _ => exact singleStepB_valid hl hr
  | ⟨.dbl _, c, b⟩ :: rest =>
    dsimp only; split
    · cases ha : applyCarry 1 (⟨.dbl _, c, b⟩ :: rest) with
      | none => exact singleStepB_valid hl hr
      | some r' => exact ⟨hl, applyCarry_valid hr ha⟩
    · have ⟨hl', hr'⟩ := driveB_valid (⟨.dbl _, c, b⟩ :: rest) l hr hl
      exact singleStepB_valid hl' hr'
  | ⟨.tern _ _, c, b⟩ :: rest =>
    dsimp only; split
    · cases ha : applyCarry 1 (⟨.tern _ _, c, b⟩ :: rest) with
      | none => exact singleStepB_valid hl hr
      | some r' => exact ⟨hl, applyCarry_valid hr ha⟩
    · have ⟨hl', hr'⟩ := driveB_valid (⟨.tern _ _, c, b⟩ :: rest) l hr hl
      exact singleStepB_valid hl' hr'

private theorem runLeftDrain_valid {taken lRem : List ElemL} {r : List RNode} {bs' : BaseState}
    (hlr : ValidElemsL lRem) (hr : ValidRNodes r)
    (h : runLeftDrain taken lRem r = some bs') : ValidBase bs' := by
  cases taken with
  | nil => cases h
  | cons t ts =>
    unfold runLeftDrain at h; dsimp only at h
    cases ha : applyCarry (evalLeftChain (t :: ts)).1 r with
    | none => rw [ha] at h; cases h
    | some r1 =>
      rw [ha] at h; cases h
      exact ⟨hlr, pushRevElemR_valid (evalLeftChain_valid _) (applyCarry_valid hr ha)⟩

private theorem stepModeD_valid {l : List ElemL} {r : List RNode}
    (hl : ValidElemsL l) (hr : ValidRNodes r) :
    ValidBase (stepModeD l r) := by
  unfold stepModeD
  match l with
  | [] | .b0 _ :: _ | .b1 _ :: _ => exact singleStepD_valid hl hr
  | .bin m1 v :: rest =>
    dsimp only; split
    · cases hd : runLeftDrain (takeAllL (.bin m1 v :: rest)).1
          (takeAllL (.bin m1 v :: rest)).2 r with
      | none => exact singleStepD_valid hl hr
      | some bs' => exact runLeftDrain_valid (takeAllL_valid hl).2 hr hd
    · cases ht : (takeFitL (.bin m1 v :: rest) (topCap r)).1 with
      | cons t ts =>
        dsimp only
        cases hd : runLeftDrain (t :: ts)
            (takeFitL (.bin m1 v :: rest) (topCap r)).2 r with
        | none => exact singleStepD_valid hl hr
        | some bs' => exact runLeftDrain_valid (takeFitL_valid _ hl).2 hr hd
      | nil =>
        dsimp only; split
        · have hv' : v - 1 < 2 ^ (m1 + 1) := by have : v < 2 ^ (m1 + 1) := hl.1; omega
          have ⟨hl', hr'⟩ := driveB_valid r (.bin m1 (v - 1) :: rest) hr ⟨hv', hl.2⟩
          exact singleStepB_valid hl' hr'
        · exact singleStepD_valid hl hr
  | .tri k :: rest =>
    dsimp only
    cases hblk : topBlank r with
    | true =>
      simp only [↓reduceIte]
      cases hd : runLeftDrain (takeAllL (.tri k :: rest)).1
          (takeAllL (.tri k :: rest)).2 r with
      | none => exact singleStepD_valid hl hr
      | some bs' => exact runLeftDrain_valid (takeAllL_valid hl).2 hr hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hd : runLeftDrain (takeFitL (.tri k :: rest) (topCap r)).1
          (takeFitL (.tri k :: rest) (topCap r)).2 r with
      | none => exact singleStepD_valid hl hr
      | some bs' => exact runLeftDrain_valid (takeFitL_valid _ hl).2 hr hd

private def boolToBit : Bool → Fin 2
  | false => 0
  | true => 1

private theorem append_eq_cons_pop (xs : List (Fin 2)) :
    ListBlank.append xs default =
      ListBlank.cons (popFin xs).1 (ListBlank.append (popFin xs).2 default) := by
  cases xs with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons _ _ => rfl

private theorem step_mkCfg_R {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (popFin r).1 (b :: l) (popFin r).2) := by
  unfold mkCfg
  rw [append_eq_cons_pop r]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_L {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (popFin l).1 (popFin l).2 (b :: r)) := by
  unfold mkCfg
  rw [append_eq_cons_pop l]
  simp [step, hM, Tape.write, Tape.move]

private theorem rp_R {q q' : Fin 6} {h b : Fin 2} {l r : List (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right))
    (hrest : ReachesStar target_tm (mkCfg q' (popFin r).1 (b :: l) (popFin r).2) c') :
    ReachesPlus target_tm (mkCfg q h l r) c' :=
  (ReachesPlus.single (step_mkCfg_R hM l r)).trans_star hrest

private theorem rp_L {q q' : Fin 6} {h b : Fin 2} {l r : List (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left))
    (hrest : ReachesStar target_tm (mkCfg q' (popFin l).1 (popFin l).2 (b :: r)) c') :
    ReachesPlus target_tm (mkCfg q h l r) c' :=
  (ReachesPlus.single (step_mkCfg_L hM l r)).trans_star hrest

private theorem listBlank_append_assoc (u v : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    ListBlank.append (u ++ v) lb = ListBlank.append u (ListBlank.append v lb) := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [ListBlank.append, ih]

private def blankEq (u v : List (Fin 2)) : Prop :=
  ListBlank.append u (default : ListBlank (Fin 2)) = ListBlank.append v default

private theorem blankEq_refl (u : List (Fin 2)) : blankEq u u := rfl

private theorem blankEq_symm {u v : List (Fin 2)} (h : blankEq u v) : blankEq v u := h.symm

private theorem blankEq_trans {u v w : List (Fin 2)} (h1 : blankEq u v) (h2 : blankEq v w) :
    blankEq u w := h1.trans h2

private theorem blankEq_cons (b : Fin 2) {u v : List (Fin 2)} (h : blankEq u v) :
    blankEq (b :: u) (b :: v) := by
  unfold blankEq at *; simp [ListBlank.append, h]

private theorem blankEq_prepend (p : List (Fin 2)) {u v : List (Fin 2)} (h : blankEq u v) :
    blankEq (p ++ u) (p ++ v) := by
  unfold blankEq at *; rw [listBlank_append_assoc, listBlank_append_assoc, h]

private theorem blankEq_zero_nil : blankEq [0] [] := by
  unfold blankEq; simp [ListBlank.append]

private theorem blankEq_pop_fst {u v : List (Fin 2)} (h : blankEq u v) :
    (popFin u).1 = (popFin v).1 := by
  unfold blankEq at h; rw [append_eq_cons_pop u, append_eq_cons_pop v] at h
  simpa using congrArg ListBlank.head h

private theorem blankEq_pop_snd {u v : List (Fin 2)} (h : blankEq u v) :
    blankEq (popFin u).2 (popFin v).2 := by
  unfold blankEq at *; rw [append_eq_cons_pop u, append_eq_cons_pop v] at h
  simpa using congrArg ListBlank.tail h

private theorem mkCfg_congr (q : Fin 6) (h : Fin 2) {l1 l2 r1 r2 : List (Fin 2)}
    (hl : blankEq l1 l2) (hr : blankEq r1 r2) : mkCfg q h l1 r1 = mkCfg q h l2 r2 := by
  unfold mkCfg blankEq at *; rw [hl, hr]

private theorem encB_congr {l1 l2 r1 r2 : List (Fin 2)}
    (hl : blankEq l1 l2) (hr : blankEq r1 r2) : encB l1 r1 = encB l2 r2 := by
  unfold encB; rw [blankEq_pop_fst hr]
  exact mkCfg_congr 1 (popFin r2).1 hl (blankEq_pop_snd hr)

private theorem encD_congr {l1 l2 r1 r2 : List (Fin 2)}
    (hl : blankEq l1 l2) (hr : blankEq r1 r2) : encD l1 r1 = encD l2 r2 := by
  unfold encD; rw [blankEq_pop_fst hl]
  exact mkCfg_congr 3 (popFin l2).1 (blankEq_pop_snd hl) hr

private theorem repBits_zero (u : List (Fin 2)) : repBits u 0 = [] := rfl

private theorem repBits_succ (u : List (Fin 2)) (k : ℕ) :
    repBits u (k + 1) = u ++ repBits u k := rfl

private theorem repBits_add (u : List (Fin 2)) (m n : ℕ) :
    repBits u (m + n) = repBits u m ++ repBits u n := by
  induction m with
  | zero => simp [repBits_zero]
  | succ m ih => rw [Nat.succ_add, repBits_succ, repBits_succ, ih, List.append_assoc]

private theorem repBits_snoc (u : List (Fin 2)) (k : ℕ) :
    repBits u k ++ u = repBits u (k + 1) := by
  induction k with
  | zero => simp [repBits_zero, repBits_succ]
  | succ k ih => simp [repBits_succ, ih]

private theorem blankEq_repBits_z4 (k : ℕ) : blankEq (repBits [0, 0, 0, 0] k) [] := by
  induction k with
  | zero => exact blankEq_refl []
  | succ k ih =>
    unfold blankEq at *
    simp only [repBits_succ, List.cons_append, List.nil_append, ListBlank.append, ih,
      ListBlank.cons_zero_default]

private theorem repBits_A_comm_011 (k : ℕ) :
    repBits [0, 1, 1, 0, 1, 1] k ++ [0, 1, 1] = [0, 1, 1] ++ repBits [0, 1, 1, 0, 1, 1] k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repBits_succ, List.append_assoc, ih]; rfl

private theorem wordBits_append (m : ℕ) :
    ∀ (n lo hi : ℕ), lo < 2 ^ m →
      wordBits (m + n) (lo + hi * 2 ^ m) = wordBits m lo ++ wordBits n hi := by
  induction m with
  | zero =>
    intro n lo hi hlo
    have hl0 : lo = 0 := by rw [Nat.pow_zero] at hlo; omega
    subst hl0; simp [wordBits]
  | succ m ih =>
    intro n lo hi hlo
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : lo / 2 < 2 ^ m := by omega
    have hsum : lo + hi * 2 ^ (m + 1) = lo % 2 + 2 * (lo / 2 + hi * 2 ^ m) := by
      have hmul : hi * (2 * 2 ^ m) = 2 * (hi * 2 ^ m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm hi 2, Nat.mul_assoc]
      rw [hpow, hmul]; omega
    have hmod : (lo + hi * 2 ^ (m + 1)) % 2 = lo % 2 := by rw [hsum]; omega
    have hdiv : (lo + hi * 2 ^ (m + 1)) / 2 = lo / 2 + hi * 2 ^ m := by rw [hsum]; omega
    rw [Nat.succ_add, wordBits, wordBits, List.append_assoc]
    congr 1
    · unfold wordBitBits; simp [hmod]
    · rw [hdiv]; exact ih n (lo / 2) hi hlt

private theorem wordBits_split (m k v : ℕ) (hk : k ≤ m) :
    wordBits m v = wordBits k (v % 2 ^ k) ++ wordBits (m - k) (v / 2 ^ k) := by
  have hdm : v % 2 ^ k + v / 2 ^ k * 2 ^ k = v := by
    have := Nat.div_add_mod v (2 ^ k)
    rw [Nat.mul_comm] at this; omega
  have hm : k + (m - k) = m := by omega
  have h1 : wordBits m v = wordBits (k + (m - k)) (v % 2 ^ k + v / 2 ^ k * 2 ^ k) := by
    rw [hm, hdm]
  rw [h1]
  exact wordBits_append k (m - k) (v % 2 ^ k) (v / 2 ^ k) (Nat.mod_lt v (pow2_pos k))

private theorem ternBits_append (d : ℕ) :
    ∀ (e lo hi : ℕ), lo < 3 ^ d →
      ternBits (d + e) (lo + hi * 3 ^ d) = ternBits d lo ++ ternBits e hi := by
  induction d with
  | zero =>
    intro e lo hi hlo
    have hl0 : lo = 0 := by rw [Nat.pow_zero] at hlo; omega
    subst hl0; simp [ternBits]
  | succ d ih =>
    intro e lo hi hlo
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : lo / 3 < 3 ^ d := by omega
    have hsum : lo + hi * 3 ^ (d + 1) = lo % 3 + 3 * (lo / 3 + hi * 3 ^ d) := by
      have hmul : hi * (3 * 3 ^ d) = 3 * (hi * 3 ^ d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm hi 3, Nat.mul_assoc]
      rw [hpow, hmul]; omega
    have hmod : (lo + hi * 3 ^ (d + 1)) % 3 = lo % 3 := by rw [hsum]; omega
    have hdiv : (lo + hi * 3 ^ (d + 1)) / 3 = lo / 3 + hi * 3 ^ d := by rw [hsum]; omega
    rw [Nat.succ_add, ternBits, ternBits, List.append_assoc]
    congr 1
    · unfold digit3Bits; simp [hmod]
    · rw [hdiv]; exact ih e (lo / 3) hi hlt

private theorem ternBits_all1 (d : ℕ) :
    ternBits d ((3 ^ d - 1) / 2) = repBits [0, 0, 0, 0] d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hp := pow3_pos d
    have ho := pow3_odd d
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have heq : (3 ^ (d + 1) - 1) / 2 = 1 + 3 * ((3 ^ d - 1) / 2) := by omega
    rw [heq, ternBits, repBits_succ]
    congr 1
    · unfold digit3Bits
      have hm : (1 + 3 * ((3 ^ d - 1) / 2)) % 3 = 1 := by omega
      simp [hm]
    · have hd : (1 + 3 * ((3 ^ d - 1) / 2)) / 3 = (3 ^ d - 1) / 2 := by omega
      rw [hd, ih]

private def revElemRBits : List ElemR → List (Fin 2)
  | [] => []
  | .b0 _ :: rest => revElemRBits rest
  | e :: rest => revElemRBits rest ++ elemRBits e

private theorem reach_init : ReachesPlus target_tm (init []) (encB [1] []) := by
  change ReachesPlus target_tm (mkCfg 0 0 [] []) (encB [1] [])
  exact rp_R rfl (ReachesStar.refl target_tm _)

private theorem reach_B_1 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encB l (1 :: r)) (encB (0 :: l) r) :=
  rp_R rfl (ReachesStar.refl target_tm _)

private theorem reach_B_W (l r : List (Fin 2)) :
    ReachesPlus target_tm (encB l (0 :: 1 :: 1 :: 0 :: r)) (encB (0 :: 1 :: 1 :: 0 :: l) r) :=
  rp_R rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <| (rp_R rfl <|
    (rp_R rfl (ReachesStar.refl target_tm _)).to_star).to_star).to_star).to_star).to_star

private theorem reach_B_A (l r : List (Fin 2)) :
    ReachesPlus target_tm (encB l (0 :: 1 :: 1 :: 0 :: 1 :: 1 :: r))
      (encB (0 :: 0 :: 0 :: 1 :: 1 :: 0 :: l) r) :=
  ((reach_B_W l (1 :: 1 :: r)).trans (reach_B_1 _ (1 :: r))).trans (reach_B_1 _ r)

private theorem reach_B_000 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encB l (0 :: 0 :: 0 :: r)) (encD l (0 :: 1 :: 1 :: r)) :=
  rp_R rfl <| (rp_R rfl <| (rp_L rfl <| (rp_L rfl <|
    (rp_L rfl (ReachesStar.refl target_tm _)).to_star).to_star).to_star).to_star

private theorem reach_B_001 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encB l (0 :: 0 :: 1 :: r)) (encD l (0 :: 1 :: 1 :: r)) :=
  rp_R rfl <| (rp_R rfl <| (rp_L rfl <| (rp_L rfl <| (rp_R rfl <| (rp_R rfl <|
    (rp_L rfl <| (rp_L rfl <|
      (rp_L rfl (ReachesStar.refl target_tm _)).to_star
      ).to_star).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_B_010_halt (l r : List (Fin 2)) :
    ReachesPlus target_tm (encB l (0 :: 1 :: 0 :: r)) (mkCfg 5 0 (1 :: 0 :: l) r) :=
  rp_R rfl <| (rp_R rfl (ReachesStar.refl target_tm _)).to_star

private theorem reach_B_0111 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encB l (0 :: 1 :: 1 :: 1 :: r)) (encD l (0 :: 0 :: 0 :: 0 :: r)) :=
  rp_R rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <| (rp_L rfl <| (rp_L rfl <|
    (rp_L rfl (ReachesStar.refl target_tm _)).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_D_00 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (0 :: 0 :: l) r) (encB (0 :: 1 :: l) r) :=
  rp_L rfl <| (rp_R rfl <| (rp_R rfl (ReachesStar.refl target_tm _)).to_star).to_star

private theorem reach_D_010 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (0 :: 1 :: 0 :: l) r) (encD l (0 :: 1 :: 1 :: r)) :=
  rp_L rfl <| (rp_L rfl <| (rp_L rfl (ReachesStar.refl target_tm _)).to_star).to_star

private theorem reach_D_0110 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (0 :: 1 :: 1 :: 0 :: l) r) (encD l (0 :: 1 :: 1 :: 1 :: r)) :=
  rp_L rfl <| (rp_L rfl <| (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <|
    (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <| (rp_L rfl <|
      (rp_L rfl (ReachesStar.refl target_tm _)).to_star
      ).to_star).to_star).to_star).to_star).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_D_0111_0 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (0 :: 1 :: 1 :: 1 :: l) (0 :: r))
      (encB (1 :: 1 :: 0 :: 0 :: l) (1 :: r)) :=
  rp_L rfl <| (rp_L rfl <| (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_R rfl <|
    (rp_R rfl <| (rp_L rfl <|
      (rp_R rfl (ReachesStar.refl target_tm _)).to_star
      ).to_star).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_D_0111_1 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (0 :: 1 :: 1 :: 1 :: l) (1 :: r))
      (encD (1 :: 0 :: 0 :: l) (0 :: 0 :: r)) :=
  rp_L rfl <| (rp_L rfl <| (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_R rfl <|
    (rp_R rfl <| (rp_L rfl <|
      (rp_L rfl (ReachesStar.refl target_tm _)).to_star
      ).to_star).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_D_10 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (1 :: 0 :: l) r) (encD l (0 :: 0 :: r)) :=
  rp_L rfl <| (rp_L rfl (ReachesStar.refl target_tm _)).to_star

private theorem reach_D_110 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (1 :: 1 :: 0 :: l) r) (encD l (0 :: 1 :: 1 :: r)) :=
  rp_L rfl <| (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <| (rp_L rfl <|
    (rp_L rfl (ReachesStar.refl target_tm _)).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_D_F1 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (0 :: 1 :: 0 :: 1 :: 1 :: 0 :: l) r)
      (encD l (0 :: 1 :: 1 :: 0 :: 1 :: 1 :: r)) :=
  (reach_D_010 (1 :: 1 :: 0 :: l) r).trans (reach_D_110 l (0 :: 1 :: 1 :: r))

private theorem reach_D_111_0 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (1 :: 1 :: 1 :: l) (0 :: r)) (encD (0 :: l) (0 :: 1 :: 1 :: r)) :=
  rp_L rfl <| (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <|
    (rp_L rfl <| (rp_L rfl (ReachesStar.refl target_tm _)).to_star
    ).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_D_111_1 (l r : List (Fin 2)) :
    ReachesPlus target_tm (encD (1 :: 1 :: 1 :: l) (1 :: r)) (encD (0 :: l) (0 :: 1 :: 1 :: r)) :=
  rp_L rfl <| (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <|
    (rp_L rfl <| (rp_R rfl <| (rp_R rfl <| (rp_L rfl <| (rp_L rfl <|
      (rp_L rfl (ReachesStar.refl target_tm _)).to_star
      ).to_star).to_star).to_star).to_star).to_star).to_star).to_star).to_star).to_star).to_star

private theorem reach_B_rep1 (n : ℕ) (l r : List (Fin 2)) :
    ReachesStar target_tm (encB l (repBits [1] n ++ r)) (encB (repBits [0] n ++ l) r) := by
  induction n generalizing l with
  | zero => exact ReachesStar.refl target_tm _
  | succ n ih =>
    have h1 := (reach_B_1 l (repBits [1] n ++ r)).to_star.trans (ih (0 :: l))
    have hlist : repBits [0] n ++ (0 :: l) = repBits [0] (n + 1) ++ l := by
      rw [← repBits_snoc [0] n, List.append_assoc]; rfl
    rwa [hlist] at h1

private theorem pushBinL_bits {m1 v : ℕ} (hv : v < 2 ^ (m1 + 1)) (l : List ElemL) :
    toListL (pushBinL m1 v l) = wordBits (m1 + 1) v ++ toListL l := by
  cases l with
  | nil => rfl
  | cons e rest =>
    cases e with
    | bin m0 v0 =>
      simp only [pushBinL, toListL, elemLBits]
      have hm : m1 + m0 + 1 + 1 = (m1 + 1) + (m0 + 1) := by omega
      rw [hm, wordBits_append (m1 + 1) (m0 + 1) v v0 hv, List.append_assoc]
    | tri _ | b0 _ | b1 _ => rfl

private theorem pushTriL_bits (k : ℕ) (l : List ElemL) :
    toListL (pushTriL k l) = repBits [0, 1, 1, 0] (k + 1) ++ toListL l := by
  cases l with
  | nil => rfl
  | cons e rest =>
    cases e with
    | tri k0 =>
      simp only [pushTriL, toListL, elemLBits]
      have hk : k + k0 + 1 + 1 = (k + 1) + (k0 + 1) := by omega
      rw [hk, repBits_add, List.append_assoc]
    | bin _ _ | b0 _ | b1 _ => rfl

private theorem pushB0L_blankEq (k : ℕ) (l : List ElemL) :
    blankEq (toListL (pushB0L k l)) (repBits [0] (k + 1) ++ toListL l) := by
  cases l with
  | nil =>
    simp only [pushB0L, toListL, List.append_nil]
    apply blankEq_symm
    induction (k + 1) with
    | zero => exact blankEq_refl []
    | succ n ih => exact blankEq_trans (blankEq_cons 0 ih) blankEq_zero_nil
  | cons e rest =>
    cases e with
    | b0 k0 =>
      simp only [pushB0L, toListL, elemLBits]
      have hk : k + k0 + 1 + 1 = (k + 1) + (k0 + 1) := by omega
      rw [hk, repBits_add, List.append_assoc]; exact blankEq_refl _
    | bin _ _ | tri _ | b1 _ => exact blankEq_refl _

private theorem pushB1L_bits (k : ℕ) (l : List ElemL) :
    toListL (pushB1L k l) = repBits [1] (k + 1) ++ toListL l := by
  cases l with
  | nil => rfl
  | cons e rest =>
    cases e with
    | b1 k0 =>
      simp only [pushB1L, toListL, elemLBits]
      have hk : k + k0 + 1 + 1 = (k + 1) + (k0 + 1) := by omega
      rw [hk, repBits_add, List.append_assoc]
    | bin _ _ | tri _ | b0 _ => rfl

private theorem pushBitL_blankEq (b : Bool) (l : List ElemL) :
    blankEq (toListL (pushBitL b l)) (boolToBit b :: toListL l) := by
  cases b with
  | true => simp only [pushBitL, ↓reduceIte, boolToBit]; rw [pushB1L_bits]; rfl
  | false =>
    simp only [pushBitL, Bool.false_eq_true, ↓reduceIte, boolToBit]
    match l with
    | [] => exact blankEq_symm blankEq_zero_nil
    | .b0 0 :: .tri 0 :: rest =>
      change blankEq (toListL (pushBinL 0 1 rest)) _
      rw [pushBinL_bits (by decide)]; rfl
    | .b0 0 :: .tri (kw + 1) :: rest =>
      change blankEq (toListL (pushBinL 0 1 (.tri kw :: rest))) _
      rw [pushBinL_bits (by decide)]
      change blankEq ([0, 0, 0, 1, 1, 0] ++ (repBits [0, 1, 1, 0] (kw + 1) ++ toListL rest))
        (0 :: [0] ++ (repBits [0, 1, 1, 0] (kw + 2) ++ toListL rest))
      rw [repBits_succ]; rfl
    | .b0 (k + 1) :: rest =>
      change blankEq (repBits [0] (k + 3) ++ toListL rest)
        (0 :: (repBits [0] (k + 2) ++ toListL rest))
      rw [repBits_succ]; rfl
    | .b1 0 :: .tri 0 :: rest =>
      change blankEq (toListL (pushBinL 0 0 rest)) _
      rw [pushBinL_bits (by decide)]; rfl
    | .b1 0 :: .tri (kw + 1) :: rest =>
      change blankEq (toListL (pushBinL 0 0 (.tri kw :: rest))) _
      rw [pushBinL_bits (by decide)]
      change blankEq ([0, 1, 0, 1, 1, 0] ++ (repBits [0, 1, 1, 0] (kw + 1) ++ toListL rest))
        (0 :: [1] ++ (repBits [0, 1, 1, 0] (kw + 2) ++ toListL rest))
      rw [repBits_succ]; rfl
    | .b1 1 :: [] =>
      change blankEq (toListL (pushTriL 0 [])) _
      rw [pushTriL_bits]
      exact blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1 blankEq_zero_nil))
    | .b1 1 :: .b0 0 :: rest =>
      change blankEq (toListL (pushTriL 0 rest)) _
      rw [pushTriL_bits]; rfl
    | .b1 1 :: .b0 (kb + 1) :: rest =>
      change blankEq (toListL (pushTriL 0 (.b0 kb :: rest))) _
      rw [pushTriL_bits]
      change blankEq ([0, 1, 1, 0] ++ (repBits [0] (kb + 1) ++ toListL rest))
        (0 :: [1, 1] ++ (repBits [0] (kb + 2) ++ toListL rest))
      rw [repBits_succ]; rfl
    | .b0 0 :: [] | .b0 0 :: .bin _ _ :: _ | .b0 0 :: .b0 _ :: _ | .b0 0 :: .b1 _ :: _
    | .b1 0 :: [] | .b1 0 :: .bin _ _ :: _ | .b1 0 :: .b0 _ :: _ | .b1 0 :: .b1 _ :: _
    | .b1 1 :: .bin _ _ :: _ | .b1 1 :: .tri _ :: _ | .b1 1 :: .b1 _ :: _
    | .b1 (_ + 2) :: _ | .bin _ _ :: _ | .tri _ :: _ => exact blankEq_refl _

private theorem pushZerosL_blankEq (k : ℕ) (l : List ElemL) :
    blankEq (toListL (pushZerosL k l)) (repBits [0] (k + 1) ++ toListL l) := by
  rcases k with _ | _ | k
  · exact pushBitL_blankEq false l
  · exact blankEq_trans (pushBitL_blankEq false _) (blankEq_cons 0 (pushBitL_blankEq false l))
  · refine blankEq_trans (pushB0L_blankEq k _) ?_
    have h2 := blankEq_trans (pushBitL_blankEq false (pushBitL false l))
      (blankEq_cons 0 (pushBitL_blankEq false l))
    have h1 := blankEq_prepend (repBits [0] (k + 1)) h2
    have hr : repBits [0] (k + 1) ++ (0 :: 0 :: toListL l) =
        repBits [0] (k + 3) ++ toListL l := by
      have hs := repBits_add [0] (k + 1) 2
      have hk : k + 1 + 2 = k + 3 := by omega
      rw [← hk, hs, List.append_assoc]; rfl
    dsimp only [boolToBit] at h1
    rwa [hr] at h1

private theorem popBitL_blankEq (l : List ElemL) :
    blankEq (boolToBit (popBitL l).1 :: toListL (popBitL l).2) (toListL l) := by
  match l with
  | [] => exact blankEq_zero_nil
  | .b0 0 :: _ => exact blankEq_refl _
  | .b0 (k + 1) :: rest =>
    change blankEq (0 :: (repBits [0] (k + 1) ++ toListL rest))
      (repBits [0] (k + 2) ++ toListL rest)
    rw [repBits_succ]; exact blankEq_refl _
  | .b1 0 :: _ => exact blankEq_refl _
  | .b1 (k + 1) :: rest =>
    change blankEq (1 :: (repBits [1] (k + 1) ++ toListL rest))
      (repBits [1] (k + 2) ++ toListL rest)
    rw [repBits_succ]; exact blankEq_refl _
  | .tri 0 :: rest =>
    refine blankEq_cons 0 (blankEq_trans (pushBitL_blankEq true _)
      (blankEq_cons 1 (blankEq_trans (pushBitL_blankEq true _)
        (blankEq_cons 1 (pushBitL_blankEq false rest)))))
  | .tri (k + 1) :: rest =>
    unfold popBitL; dsimp only [boolToBit]
    refine blankEq_trans (blankEq_cons 0 (blankEq_trans (pushBitL_blankEq true _)
      (blankEq_cons 1 (blankEq_trans (pushBitL_blankEq true _)
        (blankEq_cons 1 (pushBitL_blankEq false (.tri k :: rest))))))) ?_
    change blankEq ([0, 1, 1, 0] ++ (repBits [0, 1, 1, 0] (k + 1) ++ toListL rest))
      (repBits [0, 1, 1, 0] (k + 2) ++ toListL rest)
    rw [repBits_succ]; exact blankEq_refl _
  | .bin 0 v :: rest =>
    refine blankEq_trans (blankEq_cons 0 (pushBitL_blankEq _ _)) ?_
    rw [pushTriL_bits]
    have hpar : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hpar with h | h <;>
      simp only [boolToBit, h, toListL, elemLBits, wordBits, wordBitBits, repBits_succ,
        repBits_zero, beq_self_eq_true, show (0 == 1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, List.cons_append, List.nil_append] <;>
      exact blankEq_refl _
  | .bin (m1 + 1) v :: rest =>
    unfold popBitL; dsimp only [boolToBit]
    refine blankEq_trans (blankEq_cons 0 (pushBitL_blankEq _ _)) ?_
    rw [pushTriL_bits]
    have hpar : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hpar with h | h <;>
      simp only [boolToBit, h, toListL, elemLBits, wordBits, wordBitBits, repBits_succ,
        repBits_zero, beq_self_eq_true, show (0 == 1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc] <;>
      exact blankEq_refl _

private theorem pushDblR_bits (k : ℕ) (r : List RNode) :
    toListR (pushDblR k r) = repBits [0, 1, 1, 0, 1, 1] (k + 1) ++ toListR r := by
  cases r with
  | nil => rfl
  | cons nd rest =>
    rcases nd with ⟨e, _, _⟩
    cases e with
    | dbl k0 =>
      simp only [pushDblR, mkRNode, toListR, elemRBits]
      have hk : k + k0 + 1 + 1 = (k + 1) + (k0 + 1) := by omega
      rw [hk, repBits_add, List.append_assoc]
    | tern _ _ | b0 _ | b1 _ => rfl

private theorem pushTernR_blankEq {d1 x : ℕ} (hx : x < 3 ^ (d1 + 1)) (r : List RNode) :
    blankEq (toListR (pushTernR d1 x r)) (ternBits (d1 + 1) x ++ toListR r) := by
  cases r with
  | nil =>
    unfold pushTernR; dsimp only
    by_cases h0 : (d1 == 0 && x == 1) = true
    · simp only [h0, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h0; rcases h0 with ⟨rfl, rfl⟩
      exact blankEq_symm (blankEq_repBits_z4 1)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact blankEq_refl _
  | cons nd rest =>
    rcases nd with ⟨e, _, _⟩
    cases e with
    | tern d0 x0 =>
      simp only [pushTernR, mkRNode, toListR, elemRBits]
      have hd : d1 + d0 + 1 + 1 = (d1 + 1) + (d0 + 1) := by omega
      rw [hd, ternBits_append (d1 + 1) (d0 + 1) x x0 hx, List.append_assoc]
      exact blankEq_refl _
    | dbl _ | b0 _ | b1 _ => exact blankEq_refl _

private theorem pushB1R_bits (k : ℕ) (r : List RNode) :
    toListR (pushB1R k r) = repBits [1] (k + 1) ++ toListR r := by
  cases r with
  | nil => rfl
  | cons nd rest =>
    rcases nd with ⟨e, _, _⟩
    cases e with
    | b1 k0 =>
      simp only [pushB1R, toListR, elemRBits]
      have hk : k + k0 + 1 + 1 = (k + 1) + (k0 + 1) := by omega
      rw [hk, repBits_add, List.append_assoc]
    | dbl _ | tern _ _ | b0 _ => rfl

private theorem pushZeroR_blankEq (r : List RNode) :
    blankEq (toListR (pushZeroR r)) (0 :: toListR r) := by
  match r with
  | [] => exact blankEq_symm blankEq_zero_nil
  | ⟨.b0 2, _, _⟩ :: rest =>
    simpa [pushZeroR, toListR, elemRBits, ternBits, digit3Bits, repBits_succ, repBits_zero] using
      pushTernR_blankEq (d1 := 0) (x := 1) (by decide) rest
  | ⟨.b0 0, _, _⟩ :: _ | ⟨.b0 1, _, _⟩ :: _ => exact blankEq_refl _
  | ⟨.b0 (k + 3), _, _⟩ :: rest =>
    change blankEq (repBits [0] (k + 5) ++ toListR rest)
      (0 :: (repBits [0] (k + 4) ++ toListR rest))
    rw [repBits_succ]; exact blankEq_refl _
  | ⟨.dbl _, _, _⟩ :: _ | ⟨.tern _ _, _, _⟩ :: _ | ⟨.b1 _, _, _⟩ :: _ => exact blankEq_refl _

private theorem push011R_blankEq :
    ∀ (r : List RNode), blankEq (toListR (push011R r)) ([0, 1, 1] ++ toListR r)
  | [] =>
    blankEq_trans (pushTernR_blankEq (by decide) [])
      (blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1 blankEq_zero_nil)))
  | ⟨.dbl k, _, _⟩ :: rest => by
    simp only [push011R, toListR, elemRBits]; rw [pushDblR_bits]
    have h1 := blankEq_prepend (repBits [0, 1, 1, 0, 1, 1] (k + 1)) (push011R_blankEq rest)
    rw [← List.append_assoc, repBits_A_comm_011 (k + 1), List.append_assoc] at h1
    exact h1
  | ⟨.b0 0, _, _⟩ :: rest => by
    simpa [push011R, toListR, elemRBits, ternBits, digit3Bits, repBits_succ, repBits_zero] using
      pushTernR_blankEq (d1 := 0) (x := 2) (by decide) rest
  | ⟨.b0 (k + 1), _, _⟩ :: rest => by
    refine blankEq_trans (pushTernR_blankEq (d1 := 0) (x := 2) (by decide) _) ?_
    change blankEq ([0, 1, 1, 0] ++ (repBits [0] (k + 1) ++ toListR rest))
      ([0, 1, 1] ++ (repBits [0] (k + 2) ++ toListR rest))
    rw [repBits_succ]; exact blankEq_refl _
  | ⟨.b1 0, _, _⟩ :: rest => by
    simpa [push011R, toListR, elemRBits, ternBits, digit3Bits, repBits_succ, repBits_zero] using
      pushTernR_blankEq (d1 := 0) (x := 0) (by decide) rest
  | ⟨.b1 (k + 1), _, _⟩ :: rest => by
    refine blankEq_trans (pushTernR_blankEq (d1 := 0) (x := 0) (by decide) _) ?_
    change blankEq ([0, 1, 1, 1] ++ (repBits [1] (k + 1) ++ toListR rest))
      ([0, 1, 1] ++ (repBits [1] (k + 2) ++ toListR rest))
    rw [repBits_succ]; exact blankEq_refl _
  | ⟨.tern d1 x, _, _⟩ :: rest => by
    unfold push011R; dsimp only
    cases d1 with
    | zero =>
      have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hxm with h | h | h
      · simp only [h, ↓reduceIte]; rw [pushDblR_bits, pushB1R_bits]
        simp only [toListR, elemRBits, ternBits, digit3Bits, h, repBits_succ, repBits_zero]
        exact blankEq_refl _
      · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        refine blankEq_trans (pushTernR_blankEq (d1 := 0) (x := 2) (by decide) _) ?_
        simp only [toListR, elemRBits, ternBits, digit3Bits, h, List.cons_append, List.nil_append]
        exact blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1 (blankEq_cons 0
          (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0
            (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0 (pushZeroR_blankEq _))))))))
      · simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [pushDblR_bits]
        refine blankEq_trans (blankEq_prepend [0, 1, 1, 0, 1, 1] (pushZeroR_blankEq _)) ?_
        simp only [toListR, elemRBits, ternBits, digit3Bits, h]; exact blankEq_refl _
    | succ d0 =>
      have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hxm with h | h | h
      · simp only [h, ↓reduceIte]; rw [pushDblR_bits, pushB1R_bits]
        simp only [toListR, mkRNode, elemRBits, ternBits, digit3Bits, h, repBits_succ, repBits_zero]
        exact blankEq_refl _
      · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        refine blankEq_trans (pushTernR_blankEq (d1 := 0) (x := 2) (by decide) _) ?_
        simp only [toListR, mkRNode, elemRBits, ternBits, digit3Bits, h,
          List.cons_append, List.nil_append]
        exact blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1 (blankEq_cons 0
          (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0
            (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0 (pushZeroR_blankEq _))))))))
      · simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [pushDblR_bits]
        refine blankEq_trans (blankEq_prepend [0, 1, 1, 0, 1, 1] (pushZeroR_blankEq _)) ?_
        simp only [toListR, mkRNode, elemRBits, ternBits, digit3Bits, h]; exact blankEq_refl _

private theorem pushBitR_blankEq (b : Bool) (r : List RNode) :
    blankEq (toListR (pushBitR b r)) (boolToBit b :: toListR r) := by
  cases b with
  | true => simp only [pushBitR, ↓reduceIte, boolToBit]; rw [pushB1R_bits]; rfl
  | false =>
    simp only [pushBitR, Bool.false_eq_true, ↓reduceIte, boolToBit]
    match r with
    | [] => exact blankEq_symm blankEq_zero_nil
    | ⟨.b0 2, _, _⟩ :: rest =>
      simpa [toListR, elemRBits, ternBits, digit3Bits, repBits_succ, repBits_zero] using
        pushTernR_blankEq (d1 := 0) (x := 1) (by decide) rest
    | ⟨.b0 0, _, _⟩ :: _ | ⟨.b0 1, _, _⟩ :: _ => exact blankEq_refl _
    | ⟨.b0 (k + 3), _, _⟩ :: rest =>
      change blankEq (repBits [0] (k + 5) ++ toListR rest)
        (0 :: (repBits [0] (k + 4) ++ toListR rest))
      rw [repBits_succ]; exact blankEq_refl _
    | ⟨.b1 1, _, _⟩ :: rest => exact push011R_blankEq rest
    | ⟨.b1 2, _, _⟩ :: rest =>
      simpa [toListR, elemRBits, ternBits, digit3Bits, repBits_succ, repBits_zero] using
        pushTernR_blankEq (d1 := 0) (x := 0) (by decide) rest
    | ⟨.b1 (k + 3), _, _⟩ :: rest =>
      refine blankEq_trans (pushTernR_blankEq (d1 := 0) (x := 0) (by decide) _) ?_
      change blankEq ([0, 1, 1, 1] ++ (repBits [1] (k + 1) ++ toListR rest))
        (0 :: (repBits [1] (k + 4) ++ toListR rest))
      rw [repBits_succ, repBits_succ, repBits_succ]; exact blankEq_refl _
    | ⟨.b1 0, _, _⟩ :: _ | ⟨.dbl _, _, _⟩ :: _ | ⟨.tern _ _, _, _⟩ :: _ => exact blankEq_refl _

private theorem popBitR_blankEq (r : List RNode) :
    blankEq (boolToBit (popBitR r).1 :: toListR (popBitR r).2) (toListR r) := by
  match r with
  | [] => exact blankEq_zero_nil
  | ⟨.b0 0, _, _⟩ :: _ => exact blankEq_refl _
  | ⟨.b0 (k + 1), _, _⟩ :: rest =>
    change blankEq (0 :: (repBits [0] (k + 1) ++ toListR rest))
      (repBits [0] (k + 2) ++ toListR rest)
    rw [repBits_succ]; exact blankEq_refl _
  | ⟨.b1 0, _, _⟩ :: _ => exact blankEq_refl _
  | ⟨.b1 (k + 1), _, _⟩ :: rest =>
    change blankEq (1 :: (repBits [1] (k + 1) ++ toListR rest))
      (repBits [1] (k + 2) ++ toListR rest)
    rw [repBits_succ]; exact blankEq_refl _
  | ⟨.dbl k, _, _⟩ :: rest =>
    cases k with
    | zero =>
      simp only [popBitR, boolToBit]; rw [pushB1R_bits]
      refine blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1
        (blankEq_trans (pushBitR_blankEq false _) (blankEq_cons 0 ?_))))
      rw [pushB1R_bits]; exact blankEq_refl _
    | succ k0 =>
      simp only [popBitR, boolToBit]; rw [pushB1R_bits]
      refine blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1
        (blankEq_trans (pushBitR_blankEq false _) (blankEq_cons 0 ?_))))
      rw [pushB1R_bits]; exact blankEq_refl _
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    unfold popBitR; dsimp only
    cases d1 with
    | zero =>
      have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hxm with h | h | h
      · simp only [h, ↓reduceIte, boolToBit]; rw [pushB1R_bits]
        simp only [toListR, elemRBits, ternBits, digit3Bits, h, repBits_succ, repBits_zero]
        exact blankEq_refl _
      · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, boolToBit, toListR, elemRBits,
          ternBits, digit3Bits, List.cons_append, List.nil_append]
        exact blankEq_cons 0 (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0
          (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0 (pushZeroR_blankEq rest)))))
      · simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          boolToBit]
        rw [pushB1R_bits]
        simp only [toListR, elemRBits, ternBits, digit3Bits, h, repBits_succ, repBits_zero,
          List.cons_append, List.nil_append]
        exact blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1 (pushZeroR_blankEq rest)))
    | succ d0 =>
      have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hxm with h | h | h
      · simp only [h, ↓reduceIte, boolToBit]; rw [pushB1R_bits]
        simp only [toListR, mkRNode, elemRBits, ternBits, digit3Bits, h, repBits_succ, repBits_zero]
        exact blankEq_refl _
      · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, boolToBit, toListR, mkRNode,
          elemRBits, ternBits, digit3Bits, List.cons_append, List.nil_append]
        exact blankEq_cons 0 (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0
          (blankEq_trans (pushZeroR_blankEq _) (blankEq_cons 0
            (pushZeroR_blankEq (mkRNode (.tern d0 (x / 3)) rest :: rest))))))
      · simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          boolToBit]
        rw [pushB1R_bits]
        simp only [toListR, mkRNode, elemRBits, ternBits, digit3Bits, h, repBits_succ, repBits_zero,
          List.cons_append, List.nil_append]
        exact blankEq_cons 0 (blankEq_cons 1 (blankEq_cons 1
          (pushZeroR_blankEq (mkRNode (.tern d0 (x / 3)) rest :: rest))))

private theorem pushRevElemR_blankEq :
    ∀ {es : List ElemR} (r : List RNode), ValidElemsR es →
      blankEq (toListR (pushRevElemR es r)) (revElemRBits es ++ toListR r)
  | [], _, _ => blankEq_refl _
  | .dbl k :: rest, r, hve => by
    refine blankEq_trans (pushRevElemR_blankEq (es := rest) (pushDblR k r) hve.2) ?_
    rw [pushDblR_bits]
    simp only [revElemRBits, elemRBits, List.append_assoc]
    exact blankEq_refl _
  | .tern d1 x :: rest, r, hve => by
    refine blankEq_trans (pushRevElemR_blankEq (es := rest) (pushTernR d1 x r) hve.2) ?_
    have hb := blankEq_prepend (revElemRBits rest) (pushTernR_blankEq hve.1 r)
    simpa [revElemRBits, elemRBits, List.append_assoc] using hb
  | .b0 _ :: rest, r, hve => pushRevElemR_blankEq (es := rest) r hve.2
  | .b1 k :: rest, r, hve => by
    refine blankEq_trans (pushRevElemR_blankEq (es := rest) (pushB1R k r) hve.2) ?_
    rw [pushB1R_bits]
    simp only [revElemRBits, elemRBits, List.append_assoc]
    exact blankEq_refl _

private inductive IterExc : ℕ → List (Fin 2) → List (Fin 2) → Prop
  | zero {r0 r1 : List (Fin 2)} (h : blankEq r0 r1) : IterExc 0 r0 r1
  | succ {n : ℕ} {r0 r1 r2 : List (Fin 2)}
      (h1 : ∀ l, ReachesPlus target_tm (encB l r0) (encD l r1))
      (hrest : IterExc n r1 r2) : IterExc (n + 1) r0 r2

private theorem IterExc_congr {n : ℕ} {r0 r0' r1 r1' : List (Fin 2)}
    (h : IterExc n r0 r1) (h0 : blankEq r0 r0') (h1 : blankEq r1 r1') :
    IterExc n r0' r1' := by
  induction h generalizing r0' r1' with
  | zero hb => exact IterExc.zero (blankEq_trans (blankEq_symm h0) (blankEq_trans hb h1))
  | succ hs _ ih =>
    refine IterExc.succ (fun l => ?_) (ih (blankEq_refl _) h1)
    rw [← encB_congr (blankEq_refl l) h0]; exact hs l

private theorem exc1_d2 {r0 r1 : List (Fin 2)}
    (h1 : ∀ l, ReachesPlus target_tm (encB l r0) (encD l r1)) :
    ∀ l, ReachesPlus target_tm (encB l ([0, 1, 1, 0] ++ r0)) (encD l ([0, 1, 1, 1] ++ r1)) :=
  fun l => ((reach_B_W l r0).trans (h1 ([0, 1, 1, 0] ++ l))).trans (reach_D_0110 l r1)

private theorem exc1_a {r0 r1 r2 : List (Fin 2)}
    (h1 : ∀ l, ReachesPlus target_tm (encB l r0) (encD l r1))
    (h2 : ∀ l, ReachesPlus target_tm (encB l r1) (encD l r2)) :
    ∀ l, ReachesPlus target_tm (encB l ([0, 1, 1, 0, 1, 1] ++ r0))
      (encD l ([0, 1, 1, 0, 1, 1] ++ r2)) := fun l =>
  ((((reach_B_A l r0).trans (h1 ([0, 0, 0, 1, 1, 0] ++ l))).trans
    (reach_D_00 ([0, 1, 1, 0] ++ l) r1)).trans
    (h2 ([0, 1, 0, 1, 1, 0] ++ l))).trans (reach_D_F1 l r2)

private theorem IterExc_d3_single :
    ∀ (cur dg : ℕ) {r0 r1 : List (Fin 2)}, dg < 3 →
      IterExc ((dg + cur) / 3) r0 r1 →
      IterExc cur (digit3Bits dg ++ r0) (digit3Bits (dg + cur) ++ r1)
  | 0, dg, _, _, _, hRest => by
    have hd : (dg + 0) / 3 = 0 := by omega
    rw [hd] at hRest; cases hRest with
    | zero hb => exact IterExc.zero (blankEq_prepend (digit3Bits dg) hb)
  | cur + 1, 0, r0, _, _, hRest => by
    have hq : (0 + (cur + 1)) / 3 = (1 + cur) / 3 := by omega
    rw [hq] at hRest
    have hs := IterExc.succ (fun l => reach_B_0111 l r0) (IterExc_d3_single cur 1 (by decide) hRest)
    have ha : 1 + cur = 0 + (cur + 1) := by omega
    rwa [ha] at hs
  | cur + 1, 1, r0, _, _, hRest => by
    have hq : (1 + (cur + 1)) / 3 = (2 + cur) / 3 := by omega
    rw [hq] at hRest
    have hs := IterExc.succ (fun l => reach_B_000 l (0 :: r0))
      (IterExc_d3_single cur 2 (by decide) hRest)
    have ha : 2 + cur = 1 + (cur + 1) := by omega
    rwa [ha] at hs
  | cur + 1, 2, _, _, _, hRest => by
    have hq : (2 + (cur + 1)) / 3 = (0 + cur) / 3 + 1 := by omega
    rw [hq] at hRest
    cases hRest with
    | succ h1 hsub =>
      have hs := IterExc.succ (exc1_d2 h1) (IterExc_d3_single cur 0 (by decide) hsub)
      have hm : (0 + cur) % 3 = (2 + (cur + 1)) % 3 := by omega
      have hd : digit3Bits (0 + cur) = digit3Bits (2 + (cur + 1)) := by
        unfold digit3Bits; rw [hm]
      rwa [hd] at hs
  | _ + 1, _ + 3, _, _, hdg, _ => by omega

private theorem IterExc_tern (d : ℕ) :
    ∀ (x cur : ℕ) {r0 r1 : List (Fin 2)}, x < 3 ^ d →
      IterExc ((x + cur) / 3 ^ d) r0 r1 →
      IterExc cur (ternBits d x ++ r0) (ternBits d ((x + cur) % 3 ^ d) ++ r1) := by
  induction d with
  | zero =>
    intro x cur _ _ hx hRest
    have hx0 : x = 0 := by rw [Nat.pow_zero] at hx; omega
    subst hx0; simpa [ternBits] using hRest
  | succ d ih =>
    intro x cur r0 r1 hx hRest
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hx1 : x / 3 < 3 ^ d := by omega
    let dg := x % 3
    let c1 := (dg + cur) / 3
    let r0d := (dg + cur) % 3
    have hdecomp : x + cur = r0d + 3 * (x / 3 + c1) := by omega
    have hq : (x + cur) / 3 ^ (d + 1) = (x / 3 + c1) / 3 ^ d := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have : (x + cur) / 3 = x / 3 + c1 := by rw [hdecomp]; omega
      rw [this]
    have hrem : (x + cur) % 3 ^ (d + 1) = r0d + 3 * ((x / 3 + c1) % 3 ^ d) := by
      have hdm := Nat.div_add_mod (x + cur) (3 ^ (d + 1))
      have hdm2 := Nat.div_add_mod (x / 3 + c1) (3 ^ d)
      have hmul : 3 * 3 ^ d * ((x / 3 + c1) / 3 ^ d) = 3 * (3 ^ d * ((x / 3 + c1) / 3 ^ d)) :=
        Nat.mul_assoc 3 (3 ^ d) _
      rw [hq, hpow, hmul] at hdm; rw [hpow]; omega
    rw [hq] at hRest
    have htop := IterExc_d3_single cur dg (Nat.mod_lt x (by decide)) (ih (x / 3) c1 hx1 hRest)
    have hin : digit3Bits dg ++ (ternBits d (x / 3) ++ r0) = ternBits (d + 1) x ++ r0 := by
      simp only [ternBits, List.append_assoc]; congr 1; unfold digit3Bits; simp [dg]
    have hout : digit3Bits (dg + cur) ++ (ternBits d ((x / 3 + c1) % 3 ^ d) ++ r1) =
        ternBits (d + 1) ((x + cur) % 3 ^ (d + 1)) ++ r1 := by
      rw [hrem, ternBits, List.append_assoc]; congr 1
      · unfold digit3Bits
        have : (r0d + 3 * ((x / 3 + c1) % 3 ^ d)) % 3 = (dg + cur) % 3 := by omega
        rw [this]
      · have : (r0d + 3 * ((x / 3 + c1) % 3 ^ d)) / 3 = (x / 3 + c1) % 3 ^ d := by omega
        rw [this]
    rwa [hin, hout] at htop

private theorem IterExc_a_single :
    ∀ (cur : ℕ) {r0 r1 : List (Fin 2)},
      IterExc (2 * cur) r0 r1 →
      IterExc cur ([0, 1, 1, 0, 1, 1] ++ r0) ([0, 1, 1, 0, 1, 1] ++ r1)
  | 0, _, _, hRest => by cases hRest with
    | zero hb => exact IterExc.zero (blankEq_prepend [0, 1, 1, 0, 1, 1] hb)
  | cur + 1, _, _, hRest => by
    have h2 : 2 * (cur + 1) = (2 * cur + 1) + 1 := by omega
    rw [h2] at hRest
    cases hRest with
    | succ h1 hRest1 => cases hRest1 with
      | succ h2' hRest2 => exact IterExc.succ (exc1_a h1 h2') (IterExc_a_single cur hRest2)

private theorem IterExc_a_rep (m : ℕ) :
    ∀ (cur : ℕ) {r0 r1 : List (Fin 2)},
      IterExc (2 ^ m * cur) r0 r1 →
      IterExc cur (repBits [0, 1, 1, 0, 1, 1] m ++ r0) (repBits [0, 1, 1, 0, 1, 1] m ++ r1) := by
  induction m with
  | zero => intro _ _ _ h; simpa [repBits] using h
  | succ m ih =>
    intro cur _ _ hRest
    have hm : 2 ^ (m + 1) * cur = 2 ^ m * (2 * cur) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hm] at hRest
    simpa [repBits, List.append_assoc] using IterExc_a_single cur (ih (2 * cur) hRest)

private theorem drainBlank_sound (cur : ℕ) :
    IterExc cur [] (toListR (drainBlank cur)) := by
  cases cur with
  | zero => exact IterExc.zero (blankEq_refl [])
  | succ c0 =>
    unfold drainBlank; dsimp only
    have ⟨hd1, _, hx2_lt, _⟩ := balancedTernShift_top_trit_eq_two (c := c0 + 1) (by omega)
    have hsp := ceilLog3_spec (2 * (c0 + 1))
    let res := balancedTernShift (c0 + 1)
    have hres1 : res.1 = (ceilLog3 (2 * (c0 + 1))).1 := rfl
    have hd1' : 1 ≤ res.1 := hd1
    have hx2_lt' : res.2 < 3 ^ res.1 := hx2_lt
    have hp3 : (ceilLog3 (2 * (c0 + 1))).2 = 3 ^ res.1 := hsp.1
    have hsub : res.1 - 1 + 1 = res.1 := by omega
    have hx_lt : (3 ^ res.1 - 1) / 2 < 3 ^ res.1 := by have := pow3_pos res.1; omega
    have hres2 : res.2 = (3 ^ res.1 - 1) / 2 + (c0 + 1) := by
      change ((ceilLog3 (2 * (c0 + 1))).2 - 1) / 2 + (c0 + 1) = _; rw [hp3]
    have hdiv : ((3 ^ res.1 - 1) / 2 + (c0 + 1)) / 3 ^ res.1 = 0 :=
      Nat.div_eq_of_lt (hres2 ▸ hx2_lt')
    have hmod : ((3 ^ res.1 - 1) / 2 + (c0 + 1)) % 3 ^ res.1 = res.2 := by
      rw [← hres2]; exact Nat.mod_eq_of_lt hx2_lt'
    have hex := IterExc_tern res.1 ((3 ^ res.1 - 1) / 2) (c0 + 1) hx_lt
      (by rw [hdiv]; exact IterExc.zero (blankEq_refl []))
    rw [hmod] at hex
    have hin : blankEq (ternBits res.1 ((3 ^ res.1 - 1) / 2) ++ []) [] := by
      rw [List.append_nil, ternBits_all1]; exact blankEq_repBits_z4 res.1
    have hout : blankEq (ternBits res.1 res.2 ++ [])
        (toListR (pushTernR (res.1 - 1) res.2 [])) := by
      rw [List.append_nil]
      have hb := pushTernR_blankEq (d1 := res.1 - 1) (x := res.2) (by rw [hsub]; exact hx2_lt') []
      rw [hsub] at hb
      simpa [toListR] using blankEq_symm hb
    exact IterExc_congr hex hin hout

private theorem applyCarry_sound :
    ∀ (r : List RNode) (cur : ℕ) {r' : List RNode},
      ValidRNodes r → applyCarry cur r = some r' →
      IterExc cur (toListR r) (toListR r')
  | _, 0, _, _, h => by
    simp only [applyCarry, Option.some.injEq] at h; subst h; exact IterExc.zero (blankEq_refl _)
  | [], c + 1, _, _, h => by cases h; exact drainBlank_sound (c + 1)
  | ⟨.dbl k, _, _⟩ :: rest, c + 1, r', hr, h => by
    unfold applyCarry at h
    cases hs : applyCarry (2 ^ (k + 1) * (c + 1)) rest with
    | none => rw [hs] at h; cases h
    | some r1 =>
      rw [hs] at h; cases h
      rw [pushDblR_bits]
      exact IterExc_a_rep (k + 1) (c + 1) (applyCarry_sound rest _ hr.2.2 hs)
  | ⟨.tern d1 x, _, _⟩ :: rest, c + 1, r', hr, h => by
    unfold applyCarry at h; dsimp only at h
    cases hs : applyCarry ((x + (c + 1)) / 3 ^ (d1 + 1)) rest with
    | none => rw [hs] at h; cases h
    | some r1 =>
      rw [hs] at h; cases h
      have htop := IterExc_tern (d1 + 1) x (c + 1) hr.1 (applyCarry_sound rest _ hr.2.2 hs)
      exact IterExc_congr htop (blankEq_refl _)
        (blankEq_symm (pushTernR_blankEq (Nat.mod_lt _ (pow3_pos _)) r1))
  | ⟨.b0 _, _, _⟩ :: _, _ + 1, _, _, h => by cases h
  | ⟨.b1 _, _, _⟩ :: _, _ + 1, _, _, h => by cases h

private def LeftDrainSpec (M : ℕ) (lBits pBits : List (Fin 2)) : Prop :=
  ∀ (lTail r0 r1 : List (Fin 2)),
    IterExc M r0 r1 →
    ReachesStar target_tm (encD (lBits ++ lTail) r0) (encD lTail (pBits ++ r1))

private def LeftDrainPlus (M : ℕ) (lBits pBits : List (Fin 2)) : Prop :=
  ∀ (lTail r0 r1 : List (Fin 2)),
    IterExc M r0 r1 →
    ReachesPlus target_tm (encD (lBits ++ lTail) r0) (encD lTail (pBits ++ r1))

private theorem leftDrain_wordBit (v M : ℕ) {lBits pBits : List (Fin 2)}
    (hRest : LeftDrainSpec M lBits pBits) :
    LeftDrainPlus (2 * M + v % 2) (wordBitBits v ++ lBits) (pBits ++ [0, 1, 1, 0, 1, 1]) := by
  intro lTail r0 r1 hex
  unfold wordBitBits
  by_cases hodd : v % 2 = 1
  · simp only [hodd, beq_self_eq_true, ↓reduceIte]
    rw [hodd] at hex
    cases hex with
    | @succ _ _ rmid _ h1 hRest1 =>
      have s1 := reach_D_00 ([0, 1, 1, 0] ++ lBits ++ lTail) r0
      have s2 := h1 ([0, 1, 0, 1, 1, 0] ++ lBits ++ lTail)
      have s3 := reach_D_F1 (lBits ++ lTail) rmid
      have s4 := hRest lTail ([0, 1, 1, 0, 1, 1] ++ rmid) ([0, 1, 1, 0, 1, 1] ++ r1)
        (IterExc_a_single M hRest1)
      simpa [List.append_assoc] using ((s1.trans s2).trans s3).trans_star s4
  · have hev : v % 2 = 0 := by omega
    simp only [hev, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hev, Nat.add_zero] at hex
    have s1 := reach_D_F1 (lBits ++ lTail) r0
    have s2 := hRest lTail ([0, 1, 1, 0, 1, 1] ++ r0) ([0, 1, 1, 0, 1, 1] ++ r1)
      (IterExc_a_single M hex)
    simpa [List.append_assoc] using s1.trans_star s2

private theorem leftDrain_word (n : ℕ) :
    ∀ (v M : ℕ) {lBits pBits : List (Fin 2)}, v < 2 ^ n →
      LeftDrainSpec M lBits pBits →
      LeftDrainSpec (2 ^ n * M + v) (wordBits n v ++ lBits)
        (pBits ++ repBits [0, 1, 1, 0, 1, 1] n) := by
  induction n with
  | zero =>
    intro v M _ _ hv hRest
    have hv0 : v = 0 := by rw [Nat.pow_zero] at hv; omega
    subst hv0; simpa [wordBits, repBits_succ, repBits_zero] using hRest
  | succ n ih =>
    intro v M lBits pBits hv hRest
    have hv' : v / 2 < 2 ^ n := by rw [Nat.pow_succ] at hv; omega
    have htop := leftDrain_wordBit v (2 ^ n * M + v / 2) (ih (v / 2) M hv' hRest)
    have hM : 2 * (2 ^ n * M + v / 2) + v % 2 = 2 ^ (n + 1) * M + v := by
      have : 2 ^ (n + 1) * M = 2 * (2 ^ n * M) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
      omega
    have hP : (pBits ++ repBits [0, 1, 1, 0, 1, 1] n) ++ [0, 1, 1, 0, 1, 1] =
        pBits ++ repBits [0, 1, 1, 0, 1, 1] (n + 1) := by
      rw [List.append_assoc, repBits_snoc]
    intro lt r0 r1 hex
    rw [hM, hP] at htop
    simpa [wordBits, List.append_assoc] using (htop lt r0 r1 hex).to_star

private theorem leftDrain_word_plus (m1 v M : ℕ) {lBits pBits : List (Fin 2)}
    (hv : v < 2 ^ (m1 + 1)) (hRest : LeftDrainSpec M lBits pBits) :
    LeftDrainPlus (2 ^ (m1 + 1) * M + v) (wordBits (m1 + 1) v ++ lBits)
      (pBits ++ repBits [0, 1, 1, 0, 1, 1] (m1 + 1)) := by
  have hv' : v / 2 < 2 ^ m1 := by rw [Nat.pow_succ] at hv; omega
  have htop := leftDrain_wordBit v (2 ^ m1 * M + v / 2) (leftDrain_word m1 (v / 2) M hv' hRest)
  have hM : 2 * (2 ^ m1 * M + v / 2) + v % 2 = 2 ^ (m1 + 1) * M + v := by
    have : 2 ^ (m1 + 1) * M = 2 * (2 ^ m1 * M) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m1) 2, Nat.mul_assoc]
    omega
  have hP : (pBits ++ repBits [0, 1, 1, 0, 1, 1] m1) ++ [0, 1, 1, 0, 1, 1] =
      pBits ++ repBits [0, 1, 1, 0, 1, 1] (m1 + 1) := by
    rw [List.append_assoc, repBits_snoc]
  rw [hM, hP] at htop
  simpa [wordBits, List.append_assoc] using htop

private theorem reach_D_repW (d : ℕ) (l r : List (Fin 2)) :
    ReachesStar target_tm (encD (repBits [0, 1, 1, 0] d ++ l) r) (encD l (ternBits d 0 ++ r)) := by
  induction d generalizing r with
  | zero => exact ReachesStar.refl target_tm _
  | succ d ih =>
    have s1 := (reach_D_0110 (repBits [0, 1, 1, 0] d ++ l) r).to_star.trans (ih ([0, 1, 1, 1] ++ r))
    have hb : ternBits d 0 ++ ([0, 1, 1, 1] ++ r) = ternBits (d + 1) 0 ++ r := by
      have hs := ternBits_append d 1 0 0 (pow3_pos d)
      have hsn : ternBits d 0 ++ [0, 1, 1, 1] = ternBits (d + 1) 0 := by
        simpa [ternBits, digit3Bits] using hs.symm
      rw [← List.append_assoc, hsn]
    rw [hb] at s1; simpa [repBits, List.append_assoc] using s1

private theorem leftDrain_tri_plus (k M : ℕ) {lBits pBits : List (Fin 2)}
    (hRest : LeftDrainSpec M lBits pBits) :
    LeftDrainPlus (M / 3 ^ (k + 1)) (repBits [0, 1, 1, 0] (k + 1) ++ lBits)
      (pBits ++ ternBits (k + 1) (M % 3 ^ (k + 1))) := by
  intro lTail r0 r1 hex
  have ht := IterExc_tern (k + 1) 0 M (pow3_pos _) (by simpa using hex)
  simp only [Nat.zero_add] at ht
  have s0 : ReachesPlus target_tm (encD (repBits [0, 1, 1, 0] (k + 1) ++ (lBits ++ lTail)) r0)
      (encD (lBits ++ lTail) (ternBits (k + 1) 0 ++ r0)) := by
    have h1 := reach_D_0110 (repBits [0, 1, 1, 0] k ++ (lBits ++ lTail)) r0
    have h2 := reach_D_repW k (lBits ++ lTail) ([0, 1, 1, 1] ++ r0)
    have hb : ternBits k 0 ++ ([0, 1, 1, 1] ++ r0) = ternBits (k + 1) 0 ++ r0 := by
      have hs := ternBits_append k 1 0 0 (pow3_pos k)
      have hsn : ternBits k 0 ++ [0, 1, 1, 1] = ternBits (k + 1) 0 := by
        simpa [ternBits, digit3Bits] using hs.symm
      rw [← List.append_assoc, hsn]
    rw [hb] at h2; simpa [repBits, List.append_assoc] using h1.trans_star h2
  have s2 := hRest lTail (ternBits (k + 1) 0 ++ r0)
    (ternBits (k + 1) (M % 3 ^ (k + 1)) ++ r1) ht
  simpa [List.append_assoc] using s0.trans_star s2

private theorem evalLeftChain_sound :
    ∀ (es : List ElemL), ValidElemsL es →
      (∀ e ∈ es, match e with | .bin _ _ | .tri _ => True | _ => False) →
      LeftDrainSpec (evalLeftChain es).1 (toListL es) (revElemRBits (evalLeftChain es).2) ∧
      (es ≠ [] → LeftDrainPlus (evalLeftChain es).1 (toListL es)
        (revElemRBits (evalLeftChain es).2))
  | [], _, _ =>
    ⟨fun _ _ _ hex => by cases hex with
      | zero hb => rw [encD_congr (blankEq_refl _) hb]; exact ReachesStar.refl target_tm _,
     fun h => absurd rfl h⟩
  | .bin m1 v :: rest, hv, ho => by
    have ih := (evalLeftChain_sound rest hv.2 (fun e he => ho e (List.mem_cons_of_mem _ he))).1
    have hp := leftDrain_word_plus m1 v (evalLeftChain rest).1 hv.1 ih
    exact ⟨fun lt r0 r1 hex => (hp lt r0 r1 hex).to_star, fun _ => hp⟩
  | .tri k :: rest, hv, ho => by
    have ih := (evalLeftChain_sound rest hv.2 (fun e he => ho e (List.mem_cons_of_mem _ he))).1
    have hp := leftDrain_tri_plus k (evalLeftChain rest).1 ih
    exact ⟨fun lt r0 r1 hex => (hp lt r0 r1 hex).to_star, fun _ => hp⟩
  | .b0 _ :: _, _, ho => (ho _ (List.mem_cons_self ..)).elim
  | .b1 _ :: _, _, ho => (ho _ (List.mem_cons_self ..)).elim

private theorem takeAllL_bits : ∀ (es : List ElemL),
    toListL es = toListL (takeAllL es).1 ++ toListL (takeAllL es).2
  | [] => rfl
  | .bin _ _ :: rest => by simp [takeAllL, toListL, takeAllL_bits rest, List.append_assoc]
  | .tri _ :: rest => by simp [takeAllL, toListL, takeAllL_bits rest, List.append_assoc]
  | .b0 _ :: _ => rfl
  | .b1 _ :: _ => rfl

private theorem takeFitL_bits : ∀ (es : List ElemL) (cap : ℕ), ValidElemsL es →
    toListL es = toListL (takeFitL es cap).1 ++ toListL (takeFitL es cap).2
  | [], _, _ => rfl
  | .tri k :: rest, cap, hv => by
    have ih := takeFitL_bits rest (3 ^ (k + 1) * cap + (3 ^ (k + 1) - 1)) hv.2
    simp only [takeFitL, toListL, List.append_assoc]
    exact congrArg (elemLBits (.tri k) ++ ·) ih
  | .bin m1 v :: rest, cap, hv => by
    unfold takeFitL; dsimp only; split
    · have ih := takeFitL_bits rest ((cap - v) / 2 ^ (m1 + 1)) hv.2
      simp only [toListL, List.append_assoc]
      exact congrArg (elemLBits (.bin m1 v) ++ ·) ih
    · next hgt =>
      have hlt := fitWordLen_lt (m1 + 1) v cap hv.1 (by omega)
      split
      · rfl
      · next hnz =>
        have hpos : 1 ≤ fitWordLen v cap := by
          have : fitWordLen v cap ≠ 0 := by simpa [beq_iff_eq] using hnz
          omega
        have hf1 : fitWordLen v cap - 1 + 1 = fitWordLen v cap := by omega
        have hf2 : m1 + 1 - fitWordLen v cap - 1 + 1 = m1 + 1 - fitWordLen v cap := by omega
        simp only [toListL, elemLBits, List.append_nil, hf1, hf2, ← List.append_assoc]
        congr 1; exact wordBits_split (m1 + 1) (fitWordLen v cap) v (by omega)
  | .b0 _ :: _, _, _ => rfl
  | .b1 _ :: _, _, _ => rfl

private inductive IterExcThenExit : ℕ → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop
  | zero {r0 l_out r_tail : List (Fin 2)}
      (hexit : ∀ l, ReachesStar target_tm (encB l r0) (encB (l_out ++ l) r_tail)) :
      IterExcThenExit 0 r0 l_out r_tail
  | succ {n : ℕ} {r0 r1 l_out r_tail : List (Fin 2)}
      (h1 : ∀ l, ReachesPlus target_tm (encB l r0) (encD l r1))
      (hrest : IterExcThenExit n r1 l_out r_tail) :
      IterExcThenExit (n + 1) r0 l_out r_tail

private theorem drive_d3_single :
    ∀ (co dg : ℕ) {r0 l_out r_tail : List (Fin 2)}, dg < 3 →
      IterExcThenExit co r0 l_out r_tail →
      IterExcThenExit (3 * co + (2 - dg)) (digit3Bits dg ++ r0) (l_out ++ [0, 1, 1, 0]) r_tail
  | co, 0, r0, _, _, _, hRest => by
    have hs := IterExcThenExit.succ (fun l => reach_B_0111 l r0)
      (drive_d3_single co 1 (by decide) hRest)
    have hn : 3 * co + (2 - 1) + 1 = 3 * co + (2 - 0) := by omega
    rwa [hn] at hs
  | co, 1, r0, _, _, _, hRest => by
    have hs := IterExcThenExit.succ (fun l => reach_B_000 l (0 :: r0))
      (drive_d3_single co 2 (by decide) hRest)
    have hn : 3 * co + (2 - 2) + 1 = 3 * co + (2 - 1) := by omega
    rwa [hn] at hs
  | 0, 2, r0, _, _, _, hRest => by
    cases hRest with
    | zero hexit =>
      refine IterExcThenExit.zero (fun l => ?_)
      simpa [digit3Bits, List.append_assoc] using
        (reach_B_W l r0).to_star.trans (hexit ([0, 1, 1, 0] ++ l))
  | co + 1, 2, _, _, _, _, hRest => by
    cases hRest with
    | succ h1 hsub =>
      have hs := IterExcThenExit.succ (exc1_d2 h1) (drive_d3_single co 0 (by decide) hsub)
      have hn : 3 * co + (2 - 0) + 1 = 3 * (co + 1) + (2 - 2) := by omega
      rwa [hn] at hs
  | _, _ + 3, _, _, _, hdg, _ => by omega
termination_by co dg => 3 * co + (2 - dg)
decreasing_by all_goals omega

private theorem drive_tern (d : ℕ) :
    ∀ (x co : ℕ) {r0 l_out r_tail : List (Fin 2)}, x < 3 ^ d →
      IterExcThenExit co r0 l_out r_tail →
      IterExcThenExit (3 ^ d * co + (3 ^ d - 1 - x)) (ternBits d x ++ r0)
        (l_out ++ repBits [0, 1, 1, 0] d) r_tail := by
  induction d with
  | zero =>
    intro x co _ _ _ hx hRest
    have hx0 : x = 0 := by rw [Nat.pow_zero] at hx; omega
    subst hx0; simpa [ternBits, repBits_succ, repBits_zero] using hRest
  | succ d ih =>
    intro x co r0 l_out r_tail hx hRest
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hx1 : x / 3 < 3 ^ d := by omega
    let c1 := 3 ^ d * co + (3 ^ d - 1 - x / 3)
    have htop := drive_d3_single c1 (x % 3) (Nat.mod_lt x (by decide)) (ih (x / 3) co hx1 hRest)
    have hn : 3 * c1 + (2 - x % 3) = 3 ^ (d + 1) * co + (3 ^ (d + 1) - 1 - x) := by
      have hp := pow3_pos d
      have hm : 3 * 3 ^ d * co = 3 * (3 ^ d * co) := Nat.mul_assoc 3 (3 ^ d) co
      rw [hpow, hm]; omega
    have hr : digit3Bits (x % 3) ++ (ternBits d (x / 3) ++ r0) = ternBits (d + 1) x ++ r0 := by
      simp only [ternBits, List.append_assoc]; congr 1; unfold digit3Bits; simp
    have hl : (l_out ++ repBits [0, 1, 1, 0] d) ++ [0, 1, 1, 0] =
        l_out ++ repBits [0, 1, 1, 0] (d + 1) := by rw [List.append_assoc, repBits_snoc]
    rwa [hn, hr, hl] at htop

private theorem drive_a_single :
    ∀ (co : ℕ) {r0 l_out r_tail : List (Fin 2)},
      IterExcThenExit co r0 l_out r_tail →
      IterExcThenExit (co / 2) ([0, 1, 1, 0, 1, 1] ++ r0)
        (l_out ++ wordBitBits (1 - co % 2)) r_tail
  | 0, r0, _, _, hRest => by
    cases hRest with
    | zero hexit =>
      exact IterExcThenExit.zero (fun l => by
        simpa [wordBitBits, List.append_assoc] using
          (reach_B_A l r0).to_star.trans (hexit ([0, 0, 0, 1, 1, 0] ++ l)))
  | 1, r0, _, _, hRest => by
    cases hRest with
    | succ h1 hsub => cases hsub with
      | zero hexit =>
        exact IterExcThenExit.zero (fun l => by
          simpa [wordBitBits, List.append_assoc] using
            (((reach_B_A l r0).trans (h1 ([0, 0, 0, 1, 1, 0] ++ l))).trans
              (reach_D_00 ([0, 1, 1, 0] ++ l) _)).to_star.trans
              (hexit ([0, 1, 0, 1, 1, 0] ++ l)))
  | co + 2, _, _, _, hRest => by
    cases hRest with
    | succ h1 hRest1 => cases hRest1 with
      | succ h2 hRest2 =>
        have hs := IterExcThenExit.succ (exc1_a h1 h2) (drive_a_single co hRest2)
        have hn : co / 2 + 1 = (co + 2) / 2 := by omega
        have hm : (co + 2) % 2 = co % 2 := by omega
        rw [hn, ← hm] at hs; exact hs

private theorem drive_a_rep (m : ℕ) :
    ∀ (co : ℕ) {r0 l_out r_tail : List (Fin 2)},
      IterExcThenExit co r0 l_out r_tail →
      IterExcThenExit (co / 2 ^ m) (repBits [0, 1, 1, 0, 1, 1] m ++ r0)
        (l_out ++ wordBits m (2 ^ m - 1 - co % 2 ^ m)) r_tail := by
  induction m with
  | zero => intro _ _ _ _ h; simpa [repBits, wordBits] using h
  | succ m ih =>
    intro co r0 l_out r_tail hRest
    have htop := drive_a_single (co / 2 ^ m) (ih co hRest)
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    have hdiv : co / 2 ^ m / 2 = co / 2 ^ (m + 1) := by rw [hpow, Nat.div_div_eq_div_mul]
    have hp := pow2_pos m
    have hmod_split : co % 2 ^ (m + 1) = co % 2 ^ m + (co / 2 ^ m % 2) * 2 ^ m := by
      have h1 := Nat.div_add_mod co (2 ^ (m + 1))
      have h2 := Nat.div_add_mod co (2 ^ m)
      have h3 := Nat.div_add_mod (co / 2 ^ m) 2
      have hm1 : 2 ^ (m + 1) * (co / 2 ^ (m + 1)) = 2 ^ m * (2 * (co / 2 ^ m / 2)) := by
        rw [← hdiv, hpow, Nat.mul_assoc]
      rw [hm1] at h1
      have h3' : 2 ^ m * (2 * (co / 2 ^ m / 2)) + co / 2 ^ m % 2 * 2 ^ m =
          2 ^ m * (co / 2 ^ m) := by
        rw [Nat.mul_comm (co / 2 ^ m % 2) (2 ^ m), ← Nat.mul_add, h3]
      omega
    have hcomp : 2 ^ (m + 1) - 1 - co % 2 ^ (m + 1) =
        (2 ^ m - 1 - co % 2 ^ m) + (1 - co / 2 ^ m % 2) * 2 ^ m := by
      have hlt1 : co % 2 ^ m < 2 ^ m := Nat.mod_lt co hp
      have hlt2 : co / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [hmod_split, hpow]
      rcases Nat.eq_zero_or_pos (co / 2 ^ m % 2) with h0 | h1
      · rw [h0]; simp; omega
      · have he1 : co / 2 ^ m % 2 = 1 := by omega
        rw [he1]; simp; omega
    have hl : (l_out ++ wordBits m (2 ^ m - 1 - co % 2 ^ m)) ++ wordBitBits (1 - co / 2 ^ m % 2) =
        l_out ++ wordBits (m + 1) (2 ^ (m + 1) - 1 - co % 2 ^ (m + 1)) := by
      rw [List.append_assoc, hcomp]
      have hwa := wordBits_append m 1 (2 ^ m - 1 - co % 2 ^ m) (1 - co / 2 ^ m % 2) (by omega)
      simpa [wordBits] using congrArg (l_out ++ ·) hwa.symm
    rw [hdiv, hl] at htop
    simpa [repBits, List.append_assoc] using htop

private theorem driveB_sound :
    ∀ (r : List RNode) (l : List ElemL), ValidRNodes r → ValidElemsL l → topBlank r = false →
      ∃ l_out, toListL (driveB l r).1 = l_out ++ toListL l ∧
        IterExcThenExit (topCap r) (toListR r) l_out (toListR (driveB l r).2)
  | ⟨.dbl k, ci, false⟩ :: rest, l, hr, hl, _ => by
    have hpb : topBlank rest = false := by
      have hsc := hr.2.1; unfold stepCap at hsc
      cases ht : topBlank rest with | false => rfl | true => simp [ht] at hsc
    have hci : ci = topCap rest / 2 ^ (k + 1) := by
      have hsc := hr.2.1; unfold stepCap at hsc; rw [hpb] at hsc
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsc; exact hsc.1
    have hv : 2 ^ (k + 1) - 1 - topCap rest % 2 ^ (k + 1) < 2 ^ (k + 1) := by
      have := pow2_pos (k + 1); omega
    obtain ⟨l_rest, hlb, hiter⟩ := driveB_sound rest _ hr.2.2 (pushBinL_valid hv hl) hpb
    refine ⟨l_rest ++ wordBits (k + 1) (2 ^ (k + 1) - 1 - topCap rest % 2 ^ (k + 1)), ?_, ?_⟩
    · change toListL (driveB (pushBinL k _ l) rest).1 = _
      rw [hlb, pushBinL_bits hv, List.append_assoc]
    · change IterExcThenExit ci (toListR (⟨.dbl k, ci, false⟩ :: rest)) _
        (toListR (driveB (pushBinL k (2 ^ (k + 1) - 1 - topCap rest % 2 ^ (k + 1)) l) rest).2)
      rw [hci]
      exact drive_a_rep (k + 1) (topCap rest) hiter
  | ⟨.tern d1 x, ci, false⟩ :: rest, l, hr, hl, _ => by
    have hpb : topBlank rest = false := by
      have hsc := hr.2.1; unfold stepCap at hsc
      cases ht : topBlank rest with | false => rfl | true => simp [ht] at hsc
    have hci : ci = 3 ^ (d1 + 1) * topCap rest + (3 ^ (d1 + 1) - 1 - x) := by
      have hsc := hr.2.1; unfold stepCap at hsc; rw [hpb] at hsc
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsc; exact hsc.1
    obtain ⟨l_rest, hlb, hiter⟩ := driveB_sound rest _ hr.2.2 (pushTriL_valid d1 hl) hpb
    refine ⟨l_rest ++ repBits [0, 1, 1, 0] (d1 + 1), ?_, ?_⟩
    · change toListL (driveB (pushTriL d1 l) rest).1 = _
      rw [hlb, pushTriL_bits, List.append_assoc]
    · change IterExcThenExit ci (toListR (⟨.tern d1 x, ci, false⟩ :: rest)) _
        (toListR (driveB (pushTriL d1 l) rest).2)
      rw [hci]
      exact drive_tern (d1 + 1) x (topCap rest) hr.1 hiter
  | [], _, _, _, htb => by cases htb
  | ⟨.dbl _, _, true⟩ :: _, _, _, _, htb => by cases htb
  | ⟨.tern _ _, _, true⟩ :: _, _, _, _, htb => by cases htb
  | ⟨.b0 _, c, _⟩ :: _, _, hr, _, _ => by
    have hc : c = 0 := by
      have hsc := hr.2.1
      simp only [stepCap, Prod.mk.injEq] at hsc
      exact hsc.1
    subst hc; exact ⟨[], rfl, IterExcThenExit.zero (fun _ => ReachesStar.refl target_tm _)⟩
  | ⟨.b1 _, c, _⟩ :: _, _, hr, _, _ => by
    have hc : c = 0 := by
      have hsc := hr.2.1
      simp only [stepCap, Prod.mk.injEq] at hsc
      exact hsc.1
    subst hc; exact ⟨[], rfl, IterExcThenExit.zero (fun _ => ReachesStar.refl target_tm _)⟩

private theorem sweepB1_sound (l : List ElemL) (r : List RNode) :
    ReachesStar target_tm (encB (toListL l) (toListR r))
      (encB (toListL (sweepB1 l r).1) (toListR (sweepB1 l r).2)) := by
  cases r with
  | nil => exact ReachesStar.refl target_tm _
  | cons nd rest =>
    rcases nd with ⟨e, _, _⟩
    cases e with
    | b1 k =>
      simp only [sweepB1, toListR, elemRBits]
      rw [encB_congr (pushZerosL_blankEq k l) (blankEq_refl _)]
      exact reach_B_rep1 (k + 1) (toListL l) (toListR rest)
    | dbl _ | tern _ _ | b0 _ => exact ReachesStar.refl target_tm _

private theorem singleStepB_sound (l : List ElemL) (r : List RNode) :
    ReachesPlus target_tm (encodeBase (.fwd l r)) (encodeBase (singleStepB l r)) := by
  unfold singleStepB; dsimp only
  have hsw := sweepB1_sound l r
  let l1 := (sweepB1 l r).1
  let r1 := (sweepB1 l r).2
  have hb0 := blankEq_symm (popBitR_blankEq r1)
  have hb1 := blankEq_symm (popBitR_blankEq (popBitR r1).2)
  have hb2 := blankEq_symm (popBitR_blankEq (popBitR (popBitR r1).2).2)
  have hb3 := blankEq_symm (popBitR_blankEq (popBitR (popBitR (popBitR r1).2).2).2)
  cases h0 : (popBitR r1).1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h0] at hb0
    cases h1 : (popBitR (popBitR r1).2).1
    · simp only [Bool.not_false, ↓reduceIte]
      rw [h1] at hb1
      cases h2 : (popBitR (popBitR (popBitR r1).2).2).1
      · rw [h2] at hb2
        refine hsw.trans_plus ?_
        rw [encB_congr (blankEq_refl _)
          (blankEq_trans hb0 (blankEq_cons 0 (blankEq_trans hb1 (blankEq_cons 0 hb2))))]
        dsimp [encodeBase]; rw [encD_congr (blankEq_refl _) (push011R_blankEq _)]
        exact reach_B_000 _ _
      · rw [h2] at hb2
        refine hsw.trans_plus ?_
        rw [encB_congr (blankEq_refl _)
          (blankEq_trans hb0 (blankEq_cons 0 (blankEq_trans hb1 (blankEq_cons 0 hb2))))]
        dsimp [encodeBase]; rw [encD_congr (blankEq_refl _) (push011R_blankEq _)]
        exact reach_B_001 _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h1] at hb1
      cases h2 : (popBitR (popBitR (popBitR r1).2).2).1
      · simp only [Bool.not_false, ↓reduceIte]; rw [h2] at hb2
        refine hsw.trans_plus ?_
        rw [encB_congr (blankEq_refl _)
          (blankEq_trans hb0 (blankEq_cons 0 (blankEq_trans hb1 (blankEq_cons 1 hb2))))]
        exact reach_B_010_halt _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h2] at hb2
        cases h3 : (popBitR (popBitR (popBitR (popBitR r1).2).2).2).1
        · simp only [Bool.not_false, ↓reduceIte]; rw [h3] at hb3
          refine hsw.trans_plus ?_
          rw [encB_congr (blankEq_refl _) (blankEq_trans hb0 (blankEq_cons 0
            (blankEq_trans hb1 (blankEq_cons 1 (blankEq_trans hb2 (blankEq_cons 1 hb3))))))]
          dsimp [encodeBase]; rw [pushTriL_bits]; exact reach_B_W _ _
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h3] at hb3
          refine hsw.trans_plus ?_
          rw [encB_congr (blankEq_refl _) (blankEq_trans hb0 (blankEq_cons 0
            (blankEq_trans hb1 (blankEq_cons 1 (blankEq_trans hb2 (blankEq_cons 1 hb3))))))]
          dsimp [encodeBase]
          rw [encD_congr (blankEq_refl _) (pushTernR_blankEq (d1 := 0) (x := 1) (by decide) _)]
          exact reach_B_0111 _ _
  · simp only [↓reduceIte]; rw [h0] at hb0
    refine hsw.trans_plus ?_
    rw [encB_congr (blankEq_refl _) hb0]
    dsimp [encodeBase]; rw [encB_congr (pushBitL_blankEq false _) (blankEq_refl _)]
    exact reach_B_1 _ _

private theorem singleStepD_sound (l : List ElemL) (r : List RNode) :
    ReachesPlus target_tm (encodeBase (.rev l r)) (encodeBase (singleStepD l r)) := by
  unfold singleStepD; dsimp only
  have hb0 := blankEq_symm (popBitL_blankEq l)
  have hb1 := blankEq_symm (popBitL_blankEq (popBitL l).2)
  have hb2 := blankEq_symm (popBitL_blankEq (popBitL (popBitL l).2).2)
  have hb3 := blankEq_symm (popBitL_blankEq (popBitL (popBitL (popBitL l).2).2).2)
  have hbr := blankEq_symm (popBitR_blankEq r)
  cases h0 : (popBitL l).1
  · simp only [Bool.not_false, ↓reduceIte]; rw [h0] at hb0
    cases h1 : (popBitL (popBitL l).2).1
    · simp only [Bool.not_false, ↓reduceIte]; rw [h1] at hb1
      dsimp [encodeBase]
      rw [encD_congr (blankEq_trans hb0 (blankEq_cons 0 hb1)) (blankEq_refl _)]
      rw [encB_congr
        (blankEq_trans (pushBitL_blankEq false _) (blankEq_cons 0 (pushBitL_blankEq true _)))
        (blankEq_refl _)]
      exact reach_D_00 _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h1] at hb1
      cases h2 : (popBitL (popBitL (popBitL l).2).2).1
      · simp only [Bool.not_false, ↓reduceIte]; rw [h2] at hb2
        dsimp [encodeBase]
        rw [encD_congr (blankEq_trans hb0 (blankEq_cons 0 (blankEq_trans hb1 (blankEq_cons 1 hb2))))
          (blankEq_refl _)]
        rw [encD_congr (blankEq_refl _) (push011R_blankEq _)]
        exact reach_D_010 _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h2] at hb2
        cases h3 : (popBitL (popBitL (popBitL (popBitL l).2).2).2).1
        · simp only [Bool.not_false, ↓reduceIte]; rw [h3] at hb3
          dsimp [encodeBase]
          rw [encD_congr (blankEq_trans hb0 (blankEq_cons 0
            (blankEq_trans hb1 (blankEq_cons 1 (blankEq_trans hb2 (blankEq_cons 1 hb3))))))
            (blankEq_refl _)]
          rw [encD_congr (blankEq_refl _) (pushTernR_blankEq (d1 := 0) (x := 0) (by decide) _)]
          exact reach_D_0110 _ _
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h3] at hb3
          cases hr0 : (popBitR r).1
          · simp only [Bool.not_false, ↓reduceIte]; rw [hr0] at hbr
            dsimp [encodeBase]
            rw [encD_congr (blankEq_trans hb0 (blankEq_cons 0
              (blankEq_trans hb1 (blankEq_cons 1 (blankEq_trans hb2 (blankEq_cons 1 hb3)))))) hbr]
            rw [encB_congr
              (blankEq_trans (pushBitL_blankEq true _) (blankEq_cons 1
                (blankEq_trans (pushBitL_blankEq true _) (blankEq_cons 1
                  (blankEq_trans (pushBitL_blankEq false _)
                    (blankEq_cons 0 (pushBitL_blankEq false _)))))))
              (pushBitR_blankEq true _)]
            exact reach_D_0111_0 _ _
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hr0] at hbr
            dsimp [encodeBase]
            rw [encD_congr (blankEq_trans hb0 (blankEq_cons 0
              (blankEq_trans hb1 (blankEq_cons 1 (blankEq_trans hb2 (blankEq_cons 1 hb3)))))) hbr]
            rw [encD_congr
              (blankEq_trans (pushBitL_blankEq true _) (blankEq_cons 1
                (blankEq_trans (pushBitL_blankEq false _)
                  (blankEq_cons 0 (pushBitL_blankEq false _)))))
              (blankEq_trans (pushBitR_blankEq false _)
                (blankEq_cons 0 (pushBitR_blankEq false _)))]
            exact reach_D_0111_1 _ _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h0] at hb0
    cases h1 : (popBitL (popBitL l).2).1
    · simp only [Bool.not_false, ↓reduceIte]; rw [h1] at hb1
      dsimp [encodeBase]
      rw [encD_congr (blankEq_trans hb0 (blankEq_cons 1 hb1)) (blankEq_refl _)]
      rw [encD_congr (blankEq_refl _)
        (blankEq_trans (pushBitR_blankEq false _) (blankEq_cons 0 (pushBitR_blankEq false _)))]
      exact reach_D_10 _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h1] at hb1
      cases h2 : (popBitL (popBitL (popBitL l).2).2).1
      · simp only [Bool.not_false, ↓reduceIte]; rw [h2] at hb2
        dsimp [encodeBase]
        rw [encD_congr (blankEq_trans hb0 (blankEq_cons 1 (blankEq_trans hb1 (blankEq_cons 1 hb2))))
          (blankEq_refl _)]
        rw [encD_congr (blankEq_refl _) (push011R_blankEq _)]
        exact reach_D_110 _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [h2] at hb2
        cases hr0 : (popBitR r).1
        · rw [hr0] at hbr; dsimp [encodeBase]
          rw [encD_congr
            (blankEq_trans hb0 (blankEq_cons 1 (blankEq_trans hb1 (blankEq_cons 1 hb2)))) hbr]
          rw [encD_congr (pushBitL_blankEq false _) (push011R_blankEq _)]
          exact reach_D_111_0 _ _
        · rw [hr0] at hbr; dsimp [encodeBase]
          rw [encD_congr
            (blankEq_trans hb0 (blankEq_cons 1 (blankEq_trans hb1 (blankEq_cons 1 hb2)))) hbr]
          rw [encD_congr (pushBitL_blankEq false _) (push011R_blankEq _)]
          exact reach_D_111_1 _ _

private theorem stepModeB_sound {l : List ElemL} {r : List RNode}
    (hl : ValidElemsL l) (hr : ValidRNodes r) :
    ReachesPlus target_tm (encodeBase (.fwd l r)) (encodeBase (stepModeB l r)) := by
  unfold stepModeB
  match r with
  | [] | ⟨.b0 _, _, _⟩ :: _ | ⟨.b1 _, _, _⟩ :: _ => exact singleStepB_sound l _
  | ⟨.dbl k, c, b⟩ :: rest =>
    dsimp only; split
    · cases ha : applyCarry 1 (⟨.dbl k, c, b⟩ :: rest) with
      | none => exact singleStepB_sound l _
      | some r' =>
        have hit := applyCarry_sound _ 1 hr ha
        cases hit with
        | succ h1 hsub => cases hsub with
          | zero hb =>
            dsimp [encodeBase]; rw [encD_congr (blankEq_refl _) (blankEq_symm hb)]
            exact h1 (toListL l)
    · next hnot =>
      have hb : b = false := by cases b <;> simp_all
      have hc : c = 0 := by subst hb; simp only [Bool.false_or, decide_eq_true_eq] at hnot; omega
      subst hb; subst hc
      obtain ⟨_, hlb, hit⟩ := driveB_sound (⟨.dbl k, 0, false⟩ :: rest) l hr hl rfl
      cases hit with
      | zero hexit =>
        have h1 : ReachesStar target_tm (encodeBase (.fwd l (⟨.dbl k, 0, false⟩ :: rest)))
            (encodeBase (.fwd (driveB l (⟨.dbl k, 0, false⟩ :: rest)).1
              (driveB l (⟨.dbl k, 0, false⟩ :: rest)).2)) := by
          dsimp [encodeBase]; rw [hlb]; exact hexit (toListL l)
        exact h1.trans_plus (singleStepB_sound _ _)
  | ⟨.tern d1 x, c, b⟩ :: rest =>
    dsimp only; split
    · cases ha : applyCarry 1 (⟨.tern d1 x, c, b⟩ :: rest) with
      | none => exact singleStepB_sound l _
      | some r' =>
        have hit := applyCarry_sound _ 1 hr ha
        cases hit with
        | succ h1 hsub => cases hsub with
          | zero hb =>
            dsimp [encodeBase]; rw [encD_congr (blankEq_refl _) (blankEq_symm hb)]
            exact h1 (toListL l)
    · next hnot =>
      have hb : b = false := by cases b <;> simp_all
      have hc : c = 0 := by subst hb; simp only [Bool.false_or, decide_eq_true_eq] at hnot; omega
      subst hb; subst hc
      obtain ⟨_, hlb, hit⟩ := driveB_sound (⟨.tern d1 x, 0, false⟩ :: rest) l hr hl rfl
      cases hit with
      | zero hexit =>
        have h1 : ReachesStar target_tm (encodeBase (.fwd l (⟨.tern d1 x, 0, false⟩ :: rest)))
            (encodeBase (.fwd (driveB l (⟨.tern d1 x, 0, false⟩ :: rest)).1
              (driveB l (⟨.tern d1 x, 0, false⟩ :: rest)).2)) := by
          dsimp [encodeBase]; rw [hlb]; exact hexit (toListL l)
        exact h1.trans_plus (singleStepB_sound _ _)

private theorem runLeftDrain_sound {l taken lRem : List ElemL} {r : List RNode} {bs' : BaseState}
    (hvt : ValidElemsL taken)
    (ho : ∀ e ∈ taken, match e with | .bin _ _ | .tri _ => True | _ => False)
    (hr : ValidRNodes r) (hlb : toListL l = toListL taken ++ toListL lRem)
    (h : runLeftDrain taken lRem r = some bs') :
    ReachesPlus target_tm (encodeBase (.rev l r)) (encodeBase bs') := by
  cases taken with
  | nil => cases h
  | cons t ts =>
    unfold runLeftDrain at h; dsimp only at h
    cases ha : applyCarry (evalLeftChain (t :: ts)).1 r with
    | none => rw [ha] at h; cases h
    | some r1 =>
      rw [ha] at h; cases h
      have hdp := (evalLeftChain_sound (t :: ts) hvt ho).2 (by intro hc; cases hc)
      have hit := applyCarry_sound r _ hr ha
      have hbeq := pushRevElemR_blankEq r1 (evalLeftChain_valid (t :: ts))
      dsimp [encodeBase]
      rw [hlb, encD_congr (blankEq_refl _) hbeq]
      exact hdp (toListL lRem) (toListR r) (toListR r1) hit

private theorem stepModeD_sound {l : List ElemL} {r : List RNode}
    (hl : ValidElemsL l) (hr : ValidRNodes r) :
    ReachesPlus target_tm (encodeBase (.rev l r)) (encodeBase (stepModeD l r)) := by
  unfold stepModeD
  match l with
  | [] | .b0 _ :: _ | .b1 _ :: _ => exact singleStepD_sound _ r
  | .bin m1 v :: rest =>
    dsimp only; split
    · cases hd : runLeftDrain (takeAllL (.bin m1 v :: rest)).1
          (takeAllL (.bin m1 v :: rest)).2 r with
      | none => exact singleStepD_sound _ r
      | some bs' =>
        exact runLeftDrain_sound (takeAllL_valid hl).1 (takeAllL_only _) hr
          (takeAllL_bits _) hd
    · next hnb =>
      have htb : topBlank r = false := by cases h : topBlank r <;> simp_all
      cases ht : (takeFitL (.bin m1 v :: rest) (topCap r)).1 with
      | cons t ts =>
        dsimp only
        cases hd : runLeftDrain (t :: ts)
            (takeFitL (.bin m1 v :: rest) (topCap r)).2 r with
        | none => exact singleStepD_sound _ r
        | some bs' =>
          have hvt := (takeFitL_valid (topCap r) hl).1; rw [ht] at hvt
          have ho := takeFitL_only (.bin m1 v :: rest) (topCap r); rw [ht] at ho
          have hlb := takeFitL_bits (.bin m1 v :: rest) (topCap r) hl; rw [ht] at hlb
          exact runLeftDrain_sound hvt ho hr hlb hd
      | nil =>
        dsimp only; split
        · next hfl =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hfl
          rcases hfl with ⟨hodd, hcap0⟩
          have hv1 : v - 1 < 2 ^ (m1 + 1) := by have : v < 2 ^ (m1 + 1) := hl.1; omega
          obtain ⟨_, hlb, hit⟩ := driveB_sound r (.bin m1 (v - 1) :: rest) hr ⟨hv1, hl.2⟩ htb
          rw [hcap0] at hit
          cases hit with
          | zero hexit =>
            have hdiv : (v - 1) / 2 = v / 2 := by omega
            have hmod : (v - 1) % 2 = 0 := by omega
            have h1 : ReachesPlus target_tm
                (encD (toListL (.bin m1 v :: rest)) (toListR r))
                (encB (toListL (.bin m1 (v - 1) :: rest)) (toListR r)) := by
              have s0 := reach_D_00
                ([0, 1, 1, 0] ++ wordBits m1 (v / 2) ++ toListL rest) (toListR r)
              simp only [List.cons_append, List.nil_append] at s0
              simp only [toListL, elemLBits, wordBits, wordBitBits, hodd, hmod,
                beq_self_eq_true, show (0 == 1) = false from rfl, Bool.false_eq_true,
                ↓reduceIte, hdiv, List.cons_append, List.nil_append]
              exact s0
            have h2 : ReachesStar target_tm (encB (toListL (.bin m1 (v - 1) :: rest)) (toListR r))
                (encodeBase (.fwd (driveB (.bin m1 (v - 1) :: rest) r).1
                  (driveB (.bin m1 (v - 1) :: rest) r).2)) := by
              dsimp [encodeBase]; rw [hlb]; exact hexit _
            exact (h1.trans_star h2).trans (singleStepB_sound _ _)
        · exact singleStepD_sound _ r
  | .tri k :: rest =>
    dsimp only
    cases hblk : topBlank r with
    | true =>
      simp only [↓reduceIte]
      cases hd : runLeftDrain (takeAllL (.tri k :: rest)).1
          (takeAllL (.tri k :: rest)).2 r with
      | none => exact singleStepD_sound _ r
      | some bs' =>
        exact runLeftDrain_sound (takeAllL_valid hl).1 (takeAllL_only _) hr (takeAllL_bits _) hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hd : runLeftDrain (takeFitL (.tri k :: rest) (topCap r)).1
          (takeFitL (.tri k :: rest) (topCap r)).2 r with
      | none => exact singleStepD_sound _ r
      | some bs' =>
        exact runLeftDrain_sound (takeFitL_valid (topCap r) hl).1
          (takeFitL_only _ _) hr (takeFitL_bits _ _ hl) hd

/-! ## Normalization Round-Trip and Public Theorems -/

private theorem normElemL_valid (e : ElemL) : ValidElemL (normElemL e) := by
  cases e with
  | bin m1 v => exact Nat.mod_lt v (pow2_pos (m1 + 1))
  | tri _ | b0 _ | b1 _ => trivial

private theorem validElemsL_map_normElemL : ∀ (l : List ElemL), ValidElemsL (l.map normElemL)
  | [] => trivial
  | e :: rest => ⟨normElemL_valid e, validElemsL_map_normElemL rest⟩

private theorem normElemR_valid (e : ElemR) : ValidElemR (normElemR e) := by
  cases e with
  | tern d1 x => exact Nat.mod_lt x (pow3_pos (d1 + 1))
  | dbl _ | b0 _ | b1 _ => trivial

private theorem validRNodes_buildR_map_normElemR :
    ∀ (r : List ElemR), ValidRNodes (buildR (r.map normElemR))
  | [] => trivial
  | e :: rest =>
    ⟨normElemR_valid e, rfl, validRNodes_buildR_map_normElemR rest⟩

private theorem toBaseState_valid (s : State) : ValidBase (toBaseState s) := by
  cases s with
  | init => trivial
  | fwd l r => exact ⟨validElemsL_map_normElemL l, validRNodes_buildR_map_normElemR r⟩
  | rev l r => exact ⟨validElemsL_map_normElemL l, validRNodes_buildR_map_normElemR r⟩
  | halt l r => exact ⟨validElemsL_map_normElemL l, validRNodes_buildR_map_normElemR r⟩

private theorem map_normElemL_of_valid :
    ∀ {l : List ElemL}, ValidElemsL l → l.map normElemL = l
  | [], _ => rfl
  | e :: rest, ⟨he, hr⟩ => by
    simp only [List.map_cons, map_normElemL_of_valid hr]
    cases e with
    | bin m1 v =>
      dsimp only [normElemL]
      rw [Nat.mod_eq_of_lt he]
    | tri _ | b0 _ | b1 _ => rfl

private theorem buildR_map_normElemR_of_valid :
    ∀ {r : List RNode}, ValidRNodes r → buildR ((r.map RNode.elem).map normElemR) = r
  | [], _ => rfl
  | ⟨e, c, b⟩ :: rest, ⟨he, hcb, hrest⟩ => by
    have ih := buildR_map_normElemR_of_valid hrest
    simp only [List.map_cons, buildR, ih]
    have hnorm : normElemR e = e := by
      cases e with
      | tern d1 x =>
        dsimp only [normElemR]
        rw [Nat.mod_eq_of_lt he]
      | dbl _ | b0 _ | b1 _ => rfl
    rw [hnorm]
    unfold mkRNode
    rw [← hcb]

private theorem toBaseState_fromBaseState_of_valid {bs : BaseState} (hv : ValidBase bs) :
    toBaseState (fromBaseState bs) = bs := by
  cases bs with
  | init => rfl
  | fwd l r =>
    simp only [fromBaseState, toBaseState, map_normElemL_of_valid hv.1,
      buildR_map_normElemR_of_valid hv.2]
  | rev l r =>
    simp only [fromBaseState, toBaseState, map_normElemL_of_valid hv.1,
      buildR_map_normElemR_of_valid hv.2]
  | halt l r =>
    simp only [fromBaseState, toBaseState, map_normElemL_of_valid hv.1,
      buildR_map_normElemR_of_valid hv.2]

/-- `start`, `encode`, and `next` form a valid bilateral mixed-radix acceleration of `target`. -/
theorem is_valid_acceleration : IsValidAcceleration target start encode next := by
  rw [target_eq_target_tm]
  refine ⟨ReachesStar.refl target_tm (init []), ?_, ?_⟩
  · intro s s' hnext
    cases s with
    | init =>
      simp only [next, toBaseState, stepTotBase, fromBaseState, List.map_nil,
        Option.some.injEq] at hnext
      subst hnext
      simpa [encode, toBaseState, encodeBase, normElemL, buildR, toListL, toListR,
        elemLBits, repBits_succ, repBits_zero] using reach_init
    | fwd l r =>
      simp only [next, Option.some.injEq] at hnext
      subst hnext
      have hv := toBaseState_valid (.fwd l r)
      have hv' := stepModeB_valid hv.1 hv.2
      have hrt := toBaseState_fromBaseState_of_valid hv'
      change ReachesPlus target_tm (encodeBase (toBaseState (.fwd l r)))
        (encodeBase (toBaseState (fromBaseState (stepModeB (l.map normElemL)
          (buildR (r.map normElemR))))))
      rw [hrt]
      exact stepModeB_sound hv.1 hv.2
    | rev l r =>
      simp only [next, Option.some.injEq] at hnext
      subst hnext
      have hv := toBaseState_valid (.rev l r)
      have hv' := stepModeD_valid hv.1 hv.2
      have hrt := toBaseState_fromBaseState_of_valid hv'
      change ReachesPlus target_tm (encodeBase (toBaseState (.rev l r)))
        (encodeBase (toBaseState (fromBaseState (stepModeD (l.map normElemL)
          (buildR (r.map normElemR))))))
      rw [hrt]
      exact stepModeD_sound hv.1 hv.2
    | halt _ _ =>
      simp [next] at hnext
  · intro s hnext
    cases s with
    | init | fwd _ _ | rev _ _ =>
      simp [next] at hnext
    | halt l r =>
      refine ⟨encode (.halt l r), ReachesStar.refl target_tm _, ?_⟩
      simp [encode, toBaseState, encodeBase, mkCfg, step, target_tm]

/-- `target` halts from the blank tape if and only if the mixed-radix bi-stack system `next`
halts from `start`. -/
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start :=
  is_valid_acceleration.isHalt_iff

/-- Draining an all-1s `(m + 1)`-bit binary block `2^(m + 1) - 1` into blank right tape produces
`m + 1` doubling gates above the minimal shifted balanced-ternary expansion
`(3^d - 1) / 2 + (2^(m + 1) - 1)` where `d = ⌈log_3(2 · (2^(m + 1) - 1))⌉`. -/
theorem drain_mersenne_into_blank (m : ℕ) :
    let bs := balancedTernShift (2 ^ (m + 1) - 1)
    next (.rev [.bin m (2 ^ (m + 1) - 1)] []) =
      some (.rev [] [.dbl m, .tern (bs.1 - 1) bs.2]) := by
  have hpos : 0 < 2 ^ (m + 1) - 1 := by
    have : 2 ≤ 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      have := pow2_pos m
      omega
    omega
  have hlt : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have htop := balancedTernShift_top_trit_eq_two (c := 2 ^ (m + 1) - 1) (by omega)
  have hp3 : 1 ≤ 3 ^ ((balancedTernShift (2 ^ (m + 1) - 1)).1 - 1) :=
    pow3_pos _
  have hne1 : (balancedTernShift (2 ^ (m + 1) - 1)).2 ≠ 1 := by omega
  have hcond :
      ((balancedTernShift (2 ^ (m + 1) - 1)).1 - 1 == 0 &&
        (balancedTernShift (2 ^ (m + 1) - 1)).2 == 1) = false := by
    simp [hne1]
  simp only [next, toBaseState, List.map_cons, List.map_nil, normElemL, buildR,
    Nat.mod_eq_of_lt hlt]
  unfold stepTotBase stepModeD
  simp only [topBlank, ↓reduceIte, takeAllL, runLeftDrain, evalLeftChain, Nat.mul_zero,
    Nat.zero_add, hk, applyCarry, pushRevElemR, drainBlank]
  rw [show k + 1 = 2 ^ (m + 1) - 1 from hk.symm]
  dsimp only [pushTernR]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, pushDblR, mkRNode, fromBaseState, List.map_cons,
    List.map_nil]
  rw [hk]

/-- Infinite parametric doubling-gate halting cone: any left stack paired with `k + 1` doubling
gates directly above the `010` boundary halts in two `next` steps. -/
theorem halting_dbl_cone (k : ℕ) (l : List ElemL) :
    CollatzHalts next (.fwd l [.dbl k, .b0 0, .b1 0, .b0 0]) := by
  have hstep :
      next (.fwd l [.dbl k, .b0 0, .b1 0, .b0 0]) =
        some (.halt (pushBinL k (2 ^ (k + 1) - 1) (l.map normElemL)) []) := by
    simp only [next, toBaseState, List.map_cons, List.map_nil, normElemR, buildR, mkRNode,
      stepCap, topCap, topBlank, Bool.false_eq_true, ↓reduceIte, Nat.zero_div, stepTotBase,
      stepModeB, Bool.false_or, Nat.lt_irrefl, decide_false, driveB, sweepB1, singleStepB,
      popBitR, Bool.not_false, Bool.not_true, fromBaseState, Nat.zero_mod, Nat.sub_zero]
  exact CollatzHalts.of_next_eq_some hstep (CollatzHalts.of_next_eq_none rfl)

end BusyBeaver.M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD
