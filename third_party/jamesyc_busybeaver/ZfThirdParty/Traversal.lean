/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/ProofSources/ZF192/Machine/Decoder/Traversal.lean` in James Chang's
MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.google.md`.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import ZfThirdParty.Window
public import ZfThirdParty.RegisterProtocol

/-!
# Parametric Address Traversal & Padding Accelerators (`ZfThirdParty.Traversal`)

Parametric generalization of James Chang's `ZF192` leftward address traversal (`twFollow`,
`twFollow_eq`, `twRun_leftPadding`, `twRun_rightPadding`) and fast address runner
(`LeftShiftArithHW.runAddress`, `LeftShiftArithHW.runAddress_eq`).
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

/-- Fast-path leftward address traversal (provably identical to `twRun`, avoiding `++`
re-allocation). -/
def twFollow {N : ℕ} (M : TM N) (stop : Fin N → List Bool → Bool)
    (resume : ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool))
    (padding : List Bool) :
    List Bool → ℕ → Fin N → List Bool → Option (Fin N × List Bool × List Bool)
  | bit :: path, f + 1, q, b :: right =>
    if stop q (bit :: path ++ padding) then some (q, bit :: path ++ padding, b :: right)
    else
      match M.trans q b with
      | ⟨w, .L, some next⟩ => twFollow M stop resume padding path f next (bit :: w :: right)
      | _ => resume (f + 1) q (bit :: path ++ padding) (b :: right)
  | path, f, q, right => resume f q (path ++ padding) right

theorem twFollow_eq {N : ℕ} (M : TM N) (stop : Fin N → List Bool → Bool)
    (resume : ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool))
    (hr : resume =
      twRun M stop) (padding path : List Bool) (f : ℕ) (q : Fin N) (right : List Bool) :
    twFollow M stop resume padding path f q right = twRun M stop f q (path ++ padding) right := by
  subst hr
  induction path generalizing f q right with
  | nil => rfl
  | cons bit path ih =>
    cases f with
    | zero => rfl
    | succ f =>
      cases right with
      | nil => rfl
      | cons b right =>
        by_cases hs : stop q (bit :: (path ++ padding)) = true
        · simp [twFollow, twRun, hs]
        · cases htr : M.trans q b with
          | mk w d nxt =>
            cases d with
            | R => simp [twFollow, hs, htr]
            | L =>
              cases nxt with
              | none => simp [twFollow, hs, htr]
              | some next =>
                simpa [twFollow, twRun, twStep, hs, htr] using ih f next (bit :: w :: right)

/-- Leftward padding-skipping theorem for selector states with `on1 = (true, .L, q)`. -/
theorem twRun_leftPadding {N : ℕ} (M : TM N) (q : Fin N)
    (hrow : M.trans q true = Transition.go true .L q) (n f : ℕ) (right : List Bool) :
    twRun M (fun _ l => l.isEmpty) (n + f + 1) q (List.replicate n true) (true :: right) =
      some (q, [], List.replicate (n + 1) true ++ right) := by
  induction n generalizing right with
  | zero => simp [twRun]
  | succ n ih =>
    have hstep :
        twRun M (fun _ l => l.isEmpty) (n + 1 + f + 1) q (List.replicate (n +
          1) true) (true :: right) =
          twRun M (fun _ l => l.isEmpty) (n + f +
            1) q (List.replicate n true) (true :: true :: right) := by
      have hadd : n + 1 + f + 1 = (n + f + 1) + 1 := by omega
      rw [hadd]
      simp [twRun, twStep, hrow, List.replicate_succ]
    rw [hstep, ih (true :: right)]
    have hrep : List.replicate (n + 1) true ++ (true :: right) =
        List.replicate (n + 2) true ++ right := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    rw [hrep]

/-- Rightward padding-skipping theorem for return scanners with `on1 = (true, .R, q)`. -/
theorem twRun_rightPadding {N : ℕ} (M : TM N) (q : Fin N)
    (hrow : M.trans q true = Transition.go true .R q)
    (stop : Fin N → List Bool → Bool) (hlive : ∀ l, stop q l = false) (n f : ℕ)
    (left right : List Bool) :
    twRun M stop (n + f) q left (List.replicate n true ++ right) =
      twRun M stop f q (List.replicate n true ++ left) right := by
  induction n generalizing left with
  | zero => simp
  | succ n ih =>
    have hadd : n + 1 + f = (n + f) + 1 := by omega
    rw [hadd, List.replicate_succ, List.cons_append]
    simp only [twRun, hlive, Bool.false_eq_true, ↓reduceIte, twStep, hrow]
    rw [ih (true :: left)]
    have hrep : List.replicate n true ++ (true :: left) = true :: List.replicate n true ++ left :=
      by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ]
    rw [hrep]

namespace LeftShiftArithHW

/-- Fast address-to-gate / address-to-root runner. -/
def runAddress {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (stop : Fin N → List Bool → Bool)
    (resume : ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool))
    (f : ℕ) (p : List Bool) : Option (Fin N × List Bool × List Bool) :=
  let addr := ((p.drop 1).take hw.winWidth).map (!·)
  let pad := List.replicate (hw.winWidth - (p.drop 1).length) true
  match addr, treeWinR hw.homeGuard p with
  | bit :: path, b :: right =>
    match M.trans hw.root b with
    | ⟨w, .L, some next⟩ => twFollow M stop resume pad path f next (bit :: w :: right)
    | _ => twRun1 M stop f hw.root (addr ++ pad) (b :: right)
  | _, right => twRun1 M stop f hw.root (addr ++ pad) right

theorem runAddress_eq {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (stop : Fin N → List Bool → Bool)
    (resume : ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool))
    (hr : resume = twRun M stop) (f : ℕ) (p : List Bool) :
    hw.runAddress M stop resume f p =
      twRun1 M stop f hw.root (treeWinL hw.winWidth p) (treeWinR hw.homeGuard p) := by
  unfold runAddress treeWinL
  dsimp only
  cases ((p.drop 1).take hw.winWidth).map (!·) with
  | nil => rfl
  | cons bit path =>
    cases treeWinR hw.homeGuard p with
    | nil => rfl
    | cons b right =>
      cases htr : M.trans hw.root b with
      | mk w d nxt =>
        cases d with
        | R => simp [htr]
        | L =>
          cases nxt with
          | none => simp [htr]
          | some next =>
            simp [htr, twRun1, twStep, twFollow_eq M stop resume hr]

end LeftShiftArithHW

end ZfcIndependentTm.VMCorrectness
