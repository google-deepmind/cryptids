/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/ProofSources/ZF192/Machine/FrameLayout.lean` in James Chang's
MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.google.md`.
-/
module

public import Cryptids.Zf173.Core.TuringMachine

/-!
# Parametric Unary Register File & Safe-Right Tape Layout (`ZfThirdParty.FrameLayout`)

Parametric generalization of James Chang's `ZF192` register-file layout (`fileN`,
`SafeRight`) to arbitrary register lists.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

/-- Left-going unary register file: `fileN (v :: vs) X = 1^{v+1} ++ 0 :: fileN vs X`. -/
def fileN : List ℕ → List Bool → List Bool
  | [], X => X
  | v :: vs, X => List.replicate (v + 1) true ++ false :: fileN vs X

theorem fileN_append (a b : List ℕ) (X : List Bool) :
    fileN (a ++ b) X = fileN a (fileN b X) := by
  induction a with
  | nil => rfl
  | cons v vs ih => simp [fileN, ih]

theorem fileN_cons (v : ℕ) (vs : List ℕ) (X : List Bool) :
    fileN (v :: vs) X = List.replicate (v + 1) true ++ false :: fileN vs X := rfl

theorem fileN_eq_append (vs : List ℕ) (X : List Bool) :
    fileN vs X = fileN vs [] ++ X := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [fileN, ih]

/-- Inductive characterization of `00`-free lists not ending in `false` (the exact class of
right-of-hole tape segments crossed by the 7-state leftward-shifting arithmetic core!). -/
inductive SafeRight : List Bool → Prop where
  | nil : SafeRight []
  | cons_true {xs} : SafeRight xs → SafeRight (true :: xs)
  | cons_false_true {xs} : SafeRight xs → SafeRight (false :: true :: xs)

theorem SafeRight.prepend_replicate_true {xs : List Bool} (m : ℕ) (h : SafeRight xs) :
    SafeRight (List.replicate m true ++ xs) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact .cons_true ih

theorem SafeRight.fileN_reverse (vs : List ℕ) : SafeRight (fileN vs []).reverse := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    have h1 : fileN (v :: vs) [] = (List.replicate (v + 1) true ++ [false]) ++ fileN vs [] := by
      simp [fileN, List.append_assoc]
    rw [h1, List.reverse_append, List.reverse_append, List.reverse_replicate]
    -- Need `SafeRight ((fileN vs []).reverse ++ (false :: List.replicate (v + 1) true))`
    have h_app : ∀ {a b : List Bool}, SafeRight a → SafeRight b → SafeRight (a ++ b) := by
      intro a b ha hb
      induction ha with
      | nil => exact hb
      | cons_true _ iha => exact .cons_true iha
      | cons_false_true _ iha => exact .cons_false_true iha
    refine h_app ih ?_
    rw [List.reverse_singleton, List.singleton_append, List.replicate_succ]
    simpa using SafeRight.cons_false_true (.prepend_replicate_true v .nil)

end ZfcIndependentTm.VMCorrectness
