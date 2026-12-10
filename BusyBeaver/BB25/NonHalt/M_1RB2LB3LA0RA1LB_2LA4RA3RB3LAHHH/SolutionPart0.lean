/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic


/-!
# Shared Definitions & Certificate Tables for `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---` (`SolutionPart0`)

`BB(2,5):#25 (1RB2LB3LA0RA1LB_2LA4RA3RB3LA---, m_1rb2lb3la0ra1lb_2la4ra3rb3lahhh)`.
Pure-kernel Stage-2 definitions and certificate tables.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH

namespace Solution


/-- Four head/direction modes of `BB(2,5):#25`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{0, 1, 3, 4}`. -/
inductive LTok where
  | s0
  | s1
  | s3
  | s4
deriving DecidableEq, Repr

/-- Right half-tape alphabet `{1, 2, 3}`. -/
inductive RTok where
  | s1
  | s2
  | s3
deriving DecidableEq, Repr

def pushThreesL : ℕ → List LTok → List LTok
  | 0, L => L
  | k + 1, L => .s3 :: pushThreesL k L

abbrev SegState := SegMode × ℕ × List LTok × List RTok

def s₀ : SegState := (.rB, 0, [.s1], [])

def sweepRB : ℕ → List LTok → List RTok → SegState
  | k, L, [] => (.lA, k, L, [.s2])
  | k, L, .s1 :: rs => (.rA, 0, .s4 :: pushThreesL k L, rs)
  | k, L, .s2 :: rs => sweepRB (k + 1) L rs
  | k, L, .s3 :: rs => (.lA, k, L, .s3 :: rs)

def notHeadS4 : List LTok → Bool
  | .s4 :: _ => false
  | _ => true

def safeForLB : ℕ → List LTok → Bool
  | 0, L => notHeadS4 L
  | _ + 1, _ => true

def stepMacro : SegState → Option SegState
  | (.rB, k, L, R) => some (sweepRB k L R)
  | (.rA, k, L, []) => some (.rB, 0, .s1 :: pushThreesL k L, [])
  | (.rA, k, L, .s1 :: rs) =>
      if safeForLB k L then some (.lB, k, L, .s2 :: rs) else none
  | (.rA, k, L, .s2 :: rs) => some (.lA, k, L, .s3 :: rs)
  | (.rA, k, L, .s3 :: rs) => some (.rA, 0, .s0 :: pushThreesL k L, rs)
  | (.lA, k + 1, L, R) => some (.rA, 0, .s0 :: pushThreesL k L, R)
  | (.lA, 0, [], R) => some (.rB, 0, [.s1], R)
  | (.lA, 0, .s0 :: ls, R) => some (.rB, 0, .s1 :: ls, R)
  | (.lA, 0, .s1 :: ls, R) =>
      if notHeadS4 ls then some (.lB, 0, ls, .s2 :: R) else none
  | (.lA, 0, .s3 :: ls, R) => some (.rA, 0, .s0 :: ls, R)
  | (.lA, 0, .s4 :: ls, R) =>
      if notHeadS4 ls then some (.lB, 0, ls, .s1 :: R) else none
  | (.lB, k + 1, L, R) => some (.lA, k, L, .s3 :: R)
  | (.lB, 0, [], R) => some (.lA, 0, [], .s2 :: R)
  | (.lB, 0, .s0 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, 0, .s1 :: ls, R) => some (.rA, 0, .s4 :: ls, R)
  | (.lB, 0, .s3 :: ls, R) => some (.lA, 0, ls, .s3 :: R)
  | (.lB, 0, .s4 :: _, _) => none

inductive SegPlus : SegState → SegState → Prop
  | single {s s'} : stepMacro s = some s' → SegPlus s s'
  | tail {s s₁ s₂} : SegPlus s s₁ → stepMacro s₁ = some s₂ → SegPlus s s₂

inductive SegStar : SegState → SegState → Prop
  | refl (s) : SegStar s s
  | tail {s s₁ s₂} : SegStar s s₁ → stepMacro s₁ = some s₂ → SegStar s s₂

noncomputable section

-- ============================================================================
-- Part 1: Monomorphic Boolean Equalities & Parametric Local Stepping
-- ============================================================================

def segModeBeq : SegMode → SegMode → Bool
  | .lA, .lA => true
  | .lB, .lB => true
  | .rA, .rA => true
  | .rB, .rB => true
  | _, _ => false

theorem segMode_eq_of_beq {a b : SegMode} (h : segModeBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def lTokBeq : LTok → LTok → Bool
  | .s0, .s0 => true
  | .s1, .s1 => true
  | .s3, .s3 => true
  | .s4, .s4 => true
  | _, _ => false

theorem lTok_eq_of_beq {a b : LTok} (h : lTokBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def rTokBeq : RTok → RTok → Bool
  | .s1, .s1 => true
  | .s2, .s2 => true
  | .s3, .s3 => true
  | _, _ => false

theorem rTok_eq_of_beq {a b : RTok} (h : rTokBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def listLTokBeq : List LTok → List LTok → Bool
  | [], [] => true
  | x :: xs, y :: ys => lTokBeq x y && listLTokBeq xs ys
  | _, _ => false

theorem listLTok_eq_of_beq : ∀ {xs ys : List LTok}, listLTokBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [listLTokBeq, Bool.and_eq_true] at h
      rw [lTok_eq_of_beq h.1, listLTok_eq_of_beq h.2]

def listRTokBeq : List RTok → List RTok → Bool
  | [], [] => true
  | x :: xs, y :: ys => rTokBeq x y && listRTokBeq xs ys
  | _, _ => false

theorem listRTok_eq_of_beq : ∀ {xs ys : List RTok}, listRTokBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [listRTokBeq, Bool.and_eq_true] at h
      rw [rTok_eq_of_beq h.1, listRTok_eq_of_beq h.2]

def listNatBeq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && listNatBeq xs ys
  | _, _ => false

theorem listNat_eq_of_beq : ∀ {xs ys : List ℕ}, listNatBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [listNatBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, listNat_eq_of_beq h.2]

def memNat (x : ℕ) (xs : List ℕ) : Bool :=
  List.rec false (fun y _ ih => (x == y) || ih) xs

def allNat (p : ℕ → Bool) (xs : List ℕ) : Bool :=
  List.rec true (fun x _ ih => p x && ih) xs

theorem allNat_of_memNat {p : ℕ → Bool} :
    ∀ {xs : List ℕ} {x : ℕ}, allNat p xs = true → memNat x xs = true → p x = true
  | [], _, _, hm => by simp [memNat] at hm
  | y :: ys, x, ha, hm => by
      simp only [allNat, Bool.and_eq_true] at ha
      simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm with rfl | hm'
      · exact ha.1
      · exact allNat_of_memNat ha.2 hm'

def nonEmptyNat : List ℕ → Bool
  | [] => false
  | _ :: _ => true

theorem nonEmptyNat_of_memNat {x : ℕ} {xs : List ℕ} (h : memNat x xs = true) :
    nonEmptyNat xs = true := by
  cases xs with
  | nil => simp [memNat] at h
  | cons _ _ => rfl

def segStateBeq (a b : SegState) : Bool :=
  segModeBeq a.1 b.1 && (a.2.1 == b.2.1) && listLTokBeq a.2.2.1 b.2.2.1 &&
      listRTokBeq a.2.2.2 b.2.2.2

theorem segState_eq_of_beq {a b : SegState} (h : segStateBeq a b = true) : a = b := by
  rcases a with ⟨ma, ka, La, Ra⟩
  rcases b with ⟨mb, kb, Lb, Rb⟩
  simp only [segStateBeq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hm, hk⟩, hL⟩, hR⟩
  rw [segMode_eq_of_beq hm, hk, listLTok_eq_of_beq hL, listRTok_eq_of_beq hR]

theorem segStar_trans {s₁ s₂ s₃ : SegState} (h₁ : SegStar s₁ s₂) (h₂ : SegStar s₂ s₃) :
    SegStar s₁ s₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hs ih => exact SegStar.tail ih hs

theorem segPlus_segStar_trans {s₁ s₂ s₃ : SegState} (h₁ : SegPlus s₁ s₂) (h₂ : SegStar s₂ s₃) :
    SegPlus s₁ s₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hs ih => exact SegPlus.tail ih hs

theorem step_segPlus_trans {s₁ s₂ s₃ : SegState} (hs : stepMacro s₁ = some s₂) (h₂ : SegPlus s₂ s₃)
    :
    SegPlus s₁ s₃ := by
  induction h₂ with
  | single hs' => exact SegPlus.tail (SegPlus.single hs) hs'
  | tail _ hs' ih => exact SegPlus.tail ih hs'

theorem segStar_segPlus_trans {s₁ s₂ s₃ : SegState} (h₁ : SegStar s₁ s₂) (h₂ : SegPlus s₂ s₃) :
    SegPlus s₁ s₃ := by
  induction h₁ generalizing s₃ with
  | refl => exact h₂
  | tail _ hs ih => exact ih (step_segPlus_trans hs h₂)

theorem segPlus_to_star {s₁ s₂ : SegState} (h : SegPlus s₁ s₂) : SegStar s₁ s₂ := by
  induction h with
  | single hs => exact SegStar.tail (SegStar.refl _) hs
  | tail _ hs ih => exact SegStar.tail ih hs

theorem pushThreesL_append : ∀ (k : ℕ) (L₁ L₂ : List LTok),
    pushThreesL k (L₁ ++ L₂) = pushThreesL k L₁ ++ L₂
  | 0, _, _ => rfl
  | k + 1, L₁, L₂ => congrArg (LTok.s3 :: ·) (pushThreesL_append k L₁ L₂)

theorem notHeadS4_append (L₁ L₂ : List LTok) (h₂ : notHeadS4 L₂ = true) :
    notHeadS4 (L₁ ++ L₂) = notHeadS4 L₁ := by
  cases L₁ with
  | nil => exact h₂
  | cons t ls => cases t <;> rfl

theorem safeForLB_append (k : ℕ) (L₁ L₂ : List LTok) (h₂ : notHeadS4 L₂ = true) :
    safeForLB k (L₁ ++ L₂) = safeForLB k L₁ := by
  cases k with
  | zero => exact notHeadS4_append L₁ L₂ h₂
  | succ k' => rfl

def sweepLoc (allowR : Bool) : ℕ → List LTok → List RTok → Option SegState
  | k, L, [] => if allowR then some (.lA, k, L, [.s2]) else none
  | k, L, .s1 :: rs => some (.rA, 0, .s4 :: pushThreesL k L, rs)
  | k, L, .s2 :: rs => sweepLoc allowR (k + 1) L rs
  | k, L, .s3 :: rs => some (.lA, k, L, .s3 :: rs)

theorem sweepLoc_false_sound : ∀ (R₁ : List RTok) (k : ℕ) (L₁ L₂ : List LTok) (R₂ : List RTok)
    {m' : SegMode} {k' : ℕ} {L₁' : List LTok} {R₁' : List RTok},
    sweepLoc false k L₁ R₁ = some (m', k', L₁', R₁') →
    sweepRB k (L₁ ++ L₂) (R₁ ++ R₂) = (m', k', L₁' ++ L₂, R₁' ++ R₂)
  | [], _, _, _, _, _, _, _, _, h => by simp [sweepLoc] at h
  | .s1 :: rs, k, L₁, L₂, R₂, _, _, _, _, h => by
      simp only [sweepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [sweepRB, pushThreesL_append]
  | .s2 :: rs, k, L₁, L₂, R₂, m', k', L₁', R₁', h => by
      simp only [sweepLoc] at h
      simpa [sweepRB] using sweepLoc_false_sound rs (k + 1) L₁ L₂ R₂ h
  | .s3 :: rs, k, L₁, L₂, R₂, _, _, _, _, h => by
      simp only [sweepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl

theorem sweepLoc_true_sound : ∀ (R₁ : List RTok) (k : ℕ) (L₁ L₂ : List LTok)
    {m' : SegMode} {k' : ℕ} {L₁' : List LTok} {R₁' : List RTok},
    sweepLoc true k L₁ R₁ = some (m', k', L₁', R₁') →
    sweepRB k (L₁ ++ L₂) R₁ = (m', k', L₁' ++ L₂, R₁')
  | [], k, L₁, L₂, _, _, _, _, h => by
      simp only [sweepLoc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
  | .s1 :: rs, k, L₁, L₂, _, _, _, _, h => by
      simp only [sweepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [sweepRB, pushThreesL_append]
  | .s2 :: rs, k, L₁, L₂, m', k', L₁', R₁', h => by
      simp only [sweepLoc] at h
      simpa [sweepRB] using sweepLoc_true_sound rs (k + 1) L₁ L₂ h
  | .s3 :: rs, k, L₁, L₂, _, _, _, _, h => by
      simp only [sweepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl

def stepLoc (allowL allowR : Bool) : SegState → Option SegState
  | (.rB, k, L, R) => sweepLoc allowR k L R
  | (.rA, k, L, []) => if allowR then some (.rB, 0, .s1 :: pushThreesL k L, []) else none
  | (.rA, k, L, .s1 :: rs) =>
      if safeForLB k L then some (.lB, k, L, .s2 :: rs) else none
  | (.rA, k, L, .s2 :: rs) => some (.lA, k, L, .s3 :: rs)
  | (.rA, k, L, .s3 :: rs) => some (.rA, 0, .s0 :: pushThreesL k L, rs)
  | (.lA, k + 1, L, R) => some (.rA, 0, .s0 :: pushThreesL k L, R)
  | (.lA, 0, [], R) => if allowL then some (.rB, 0, [.s1], R) else none
  | (.lA, 0, .s0 :: ls, R) => some (.rB, 0, .s1 :: ls, R)
  | (.lA, 0, .s1 :: ls, R) =>
      if notHeadS4 ls then some (.lB, 0, ls, .s2 :: R) else none
  | (.lA, 0, .s3 :: ls, R) => some (.rA, 0, .s0 :: ls, R)
  | (.lA, 0, .s4 :: ls, R) =>
      if notHeadS4 ls then some (.lB, 0, ls, .s1 :: R) else none
  | (.lB, k + 1, L, R) => some (.lA, k, L, .s3 :: R)
  | (.lB, 0, [], R) => if allowL then some (.lA, 0, [], .s2 :: R) else none
  | (.lB, 0, .s0 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, 0, .s1 :: ls, R) => some (.rA, 0, .s4 :: ls, R)
  | (.lB, 0, .s3 :: ls, R) => some (.lA, 0, ls, .s3 :: R)
  | (.lB, 0, .s4 :: _, _) => none

theorem stepLoc_ff_sound {m m' : SegMode} {k k' : ℕ} {L₁ L₁' L₂ : List LTok} {R₁ R₁' R₂ : List RTok}
    (hL₂ : notHeadS4 L₂ = true)
    (h : stepLoc false false (m, k, L₁, R₁) = some (m', k', L₁', R₁')) :
    stepMacro (m, k, L₁ ++ L₂, R₁ ++ R₂) = some (m', k', L₁' ++ L₂, R₁' ++ R₂) := by
  cases m with
  | rB =>
    simp only [stepLoc] at h
    simp only [stepMacro, sweepLoc_false_sound R₁ k L₁ L₂ R₂ h]
  | rA =>
    cases R₁ with
    | nil => simp [stepLoc] at h
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepLoc] at h
        cases hs : safeForLB k L₁ <;> rw [hs] at h
        · simp at h
        · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          simp [stepMacro, safeForLB_append k L₁ L₂ hL₂, hs]
      | s2 =>
        simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | s3 =>
        simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp [stepMacro, pushThreesL_append]
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [stepMacro, pushThreesL_append]
    | zero =>
      cases L₁ with
      | nil => simp [stepLoc] at h
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s1 =>
          simp only [stepLoc] at h
          cases hs : notHeadS4 ls <;> rw [hs] at h
          · simp at h
          · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [stepMacro, notHeadS4_append ls L₂ hL₂, hs]
        | s3 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s4 =>
          simp only [stepLoc] at h
          cases hs : notHeadS4 ls <;> rw [hs] at h
          · simp at h
          · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [stepMacro, notHeadS4_append ls L₂ hL₂, hs]
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | zero =>
      cases L₁ with
      | nil => simp [stepLoc] at h
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s1 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s3 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s4 => simp [stepLoc] at h

theorem stepLoc_tf_sound {m m' : SegMode} {k k' : ℕ} {L₁ L₁' : List LTok} {R₁ R₁' R₂ : List RTok}
    (h : stepLoc true false (m, k, L₁, R₁) = some (m', k', L₁', R₁')) :
    stepMacro (m, k, L₁, R₁ ++ R₂) = some (m', k', L₁', R₁' ++ R₂) := by
  cases m with
  | rB =>
    simp only [stepLoc] at h
    have hsw := sweepLoc_false_sound R₁ k L₁ [] R₂ h
    simpa [List.append_nil, stepMacro] using hsw
  | rA =>
    cases R₁ with
    | nil => simp [stepLoc] at h
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepLoc] at h
        cases hs : safeForLB k L₁ <;> rw [hs] at h
        · simp at h
        · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp [stepMacro, hs]
      | s2 =>
        simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | s3 =>
        simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | zero =>
      cases L₁ with
      | nil =>
        simp only [stepLoc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s1 =>
          simp only [stepLoc] at h
          cases hs : notHeadS4 ls <;> rw [hs] at h
          · simp at h
          · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp [stepMacro, hs]
        | s3 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s4 =>
          simp only [stepLoc] at h
          cases hs : notHeadS4 ls <;> rw [hs] at h
          · simp at h
          · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp [stepMacro, hs]
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | zero =>
      cases L₁ with
      | nil =>
        simp only [stepLoc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s1 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s3 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s4 => simp [stepLoc] at h

theorem stepLoc_ft_sound {m m' : SegMode} {k k' : ℕ} {L₁ L₁' L₂ : List LTok} {R₁ R₁' : List RTok}
    (hL₂ : notHeadS4 L₂ = true)
    (h : stepLoc false true (m, k, L₁, R₁) = some (m', k', L₁', R₁')) :
    stepMacro (m, k, L₁ ++ L₂, R₁) = some (m', k', L₁' ++ L₂, R₁') := by
  cases m with
  | rB =>
    simp only [stepLoc] at h
    simp only [stepMacro, sweepLoc_true_sound R₁ k L₁ L₂ h]
  | rA =>
    cases R₁ with
    | nil =>
      simp only [stepLoc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [stepMacro, pushThreesL_append]
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepLoc] at h
        cases hs : safeForLB k L₁ <;> rw [hs] at h
        · simp at h
        · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          simp [stepMacro, safeForLB_append k L₁ L₂ hL₂, hs]
      | s2 =>
        simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | s3 =>
        simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp [stepMacro, pushThreesL_append]
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [stepMacro, pushThreesL_append]
    | zero =>
      cases L₁ with
      | nil => simp [stepLoc] at h
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s1 =>
          simp only [stepLoc] at h
          cases hs : notHeadS4 ls <;> rw [hs] at h
          · simp at h
          · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [stepMacro, notHeadS4_append ls L₂ hL₂, hs]
        | s3 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s4 =>
          simp only [stepLoc] at h
          cases hs : notHeadS4 ls <;> rw [hs] at h
          · simp at h
          · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp [stepMacro, notHeadS4_append ls L₂ hL₂, hs]
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | zero =>
      cases L₁ with
      | nil => simp [stepLoc] at h
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s1 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s3 =>
          simp only [stepLoc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
        | s4 => simp [stepLoc] at h

theorem stepLoc_tt_eq (s : SegState) : stepLoc true true s = stepMacro s := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    simp only [stepLoc, stepMacro]
    induction R generalizing k with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | s1 => rfl
      | s2 => exact ih (k + 1)
      | s3 => rfl
  | rA => cases R with | nil => rfl | cons r rs => cases r <;> rfl
  | lA => cases k with | succ _ => rfl | zero => cases L with | nil => rfl | cons t _ => cases t <;>
      rfl
  | lB => cases k with | succ _ => rfl | zero => cases L with | nil => rfl | cons t _ => cases t <;>
      rfl

inductive LocRes where
  | bad
  | ok (m : SegMode) (k : ℕ) (L : List LTok) (R : List RTok)

def locToOpt : LocRes → Option SegState
  | .bad => none
  | .ok m k L R => some (m, k, L, R)

def pushThreesFast (k : ℕ) (L : List LTok) : List LTok :=
  Nat.rec (fun acc => acc) (fun _ ih acc => ih (.s3 :: acc)) k L

theorem pushThreesFast_aux : ∀ (k : ℕ) (L : List LTok),
    Nat.rec (fun acc => acc) (fun _ ih acc => ih (.s3 :: acc)) k (.s3 :: L) =
      .s3 :: Nat.rec (fun acc => acc) (fun _ ih acc => ih (.s3 :: acc)) k L
  | 0, _ => rfl
  | k + 1, L => pushThreesFast_aux k (.s3 :: L)

theorem pushThreesFast_eq : ∀ (k : ℕ) (L : List LTok),
    pushThreesFast k L = pushThreesL k L
  | 0, _ => rfl
  | k + 1, L => (pushThreesFast_aux k L).trans (congrArg (.s3 :: ·) (pushThreesFast_eq k L))

def sweepFast (aR : Bool) : List RTok → ℕ → List LTok → LocRes :=
  fun R => List.rec
    (fun k L => match aR with | true => .ok .lA k L [.s2] | false => .bad)
    (fun r rs ih k L =>
      match r with
      | .s1 =>
          match k with
          | 0 => .ok .rA 0 (.s4 :: L) rs
          | .succ k' => .ok .rA 0 (.s4 :: .s3 :: pushThreesFast k' L) rs
      | .s2 => ih (.succ k) L
      | .s3 => .ok .lA k L (.s3 :: rs))
    R

theorem sweepFast_eq (aR : Bool) : ∀ (R : List RTok) (k : ℕ) (L : List LTok),
    locToOpt (sweepFast aR R k L) = sweepLoc aR k L R
  | [], k, L => by cases aR <;> rfl
  | r :: rs, k, L => by
      cases r with
      | s1 => cases k <;> simp [sweepFast, sweepLoc, locToOpt, pushThreesFast_eq, pushThreesL]
      | s2 => exact sweepFast_eq aR rs (k + 1) L
      | s3 => rfl

def stepFast (aL aR : Bool) (m : SegMode) (k : ℕ) (L : List LTok) (R : List RTok) : LocRes :=
  match m with
  | .rB => sweepFast aR R k L
  | .rA =>
      match R with
      | [] =>
          match aR with
          | true =>
              match k with
              | 0 => .ok .rB 0 (.s1 :: L) []
              | .succ k' => .ok .rB 0 (.s1 :: .s3 :: pushThreesFast k' L) []
          | false => .bad
      | .s1 :: rs => match safeForLB k L with | true => .ok .lB k L (.s2 :: rs) | false => .bad
      | .s2 :: rs => .ok .lA k L (.s3 :: rs)
      | .s3 :: rs =>
          match k with
          | 0 => .ok .rA 0 (.s0 :: L) rs
          | .succ k' => .ok .rA 0 (.s0 :: .s3 :: pushThreesFast k' L) rs
  | .lA =>
      match k with
      | .succ k' =>
          match k' with
          | 0 => .ok .rA 0 (.s0 :: L) R
          | .succ k'' => .ok .rA 0 (.s0 :: .s3 :: pushThreesFast k'' L) R
      | 0 =>
          match L with
          | [] => match aL with | true => .ok .rB 0 [.s1] R | false => .bad
          | .s0 :: ls => .ok .rB 0 (.s1 :: ls) R
          | .s1 :: ls => match notHeadS4 ls with | true => .ok .lB 0 ls (.s2 :: R) | false => .bad
          | .s3 :: ls => .ok .rA 0 (.s0 :: ls) R
          | .s4 :: ls => match notHeadS4 ls with | true => .ok .lB 0 ls (.s1 :: R) | false => .bad
  | .lB =>
      match k with
      | .succ k' => .ok .lA k' L (.s3 :: R)
      | 0 =>
          match L with
          | [] => match aL with | true => .ok .lA 0 [] (.s2 :: R) | false => .bad
          | .s0 :: ls => .ok .lA 0 ls (.s2 :: R)
          | .s1 :: ls => .ok .rA 0 (.s4 :: ls) R
          | .s3 :: ls => .ok .lA 0 ls (.s3 :: R)
          | .s4 :: _ => .bad

theorem stepFast_eq (aL aR : Bool) (m : SegMode) (k : ℕ) (L : List LTok) (R : List RTok) :
    locToOpt (stepFast aL aR m k L R) = stepLoc aL aR (m, k, L, R) := by
  unfold stepFast stepLoc
  cases m with
  | rB => exact sweepFast_eq aR R k L
  | rA =>
    cases R with
    | nil => cases aR <;> cases k <;> simp [locToOpt, pushThreesFast_eq, pushThreesL]
    | cons r rs =>
      cases r with
      | s1 => cases hs : safeForLB k L <;> simp [hs, locToOpt]
      | s2 => rfl
      | s3 => cases k <;> simp [locToOpt, pushThreesFast_eq, pushThreesL]
  | lA =>
    cases k with
    | succ k' => cases k' <;> simp [locToOpt, pushThreesFast_eq, pushThreesL]
    | zero =>
      cases L with
      | nil => cases aL <;> rfl
      | cons t ls =>
        cases t with
        | s0 => rfl
        | s1 => cases hs : notHeadS4 ls <;> simp [hs, locToOpt]
        | s3 => rfl
        | s4 => cases hs : notHeadS4 ls <;> simp [hs, locToOpt]
  | lB =>
    cases k with
    | succ _ => rfl
    | zero =>
      cases L with
      | nil => cases aL <;> rfl
      | cons t _ => cases t <;> rfl

def execFast (aL aR : Bool) (n : ℕ) : SegMode → ℕ → List LTok → List RTok → LocRes :=
  Nat.rec
    (fun m k L R => .ok m k L R)
    (fun _ ih m k L R =>
      match stepFast aL aR m k L R with
      | .bad => .bad
      | .ok m' k' L' R' => ih m' k' L' R')
    n

def execLoc : ℕ → Bool → Bool → SegState → Option SegState
  | 0, _, _, s => some s
  | n + 1, aL, aR, s =>
      match stepLoc aL aR s with
      | none => none
      | some s' => execLoc n aL aR s'

theorem execFast_eq : ∀ (n : ℕ) (aL aR : Bool) (m : SegMode) (k : ℕ) (L : List LTok) (R : List
    RTok),
    locToOpt (execFast aL aR n m k L R) = execLoc n aL aR (m, k, L, R)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, aL, aR, m, k, L, R => by
      change locToOpt (match stepFast aL aR m k L R with
        | .bad => .bad
        | .ok m' k' L' R' => execFast aL aR n m' k' L' R') = _
      simp only [execLoc, ← stepFast_eq]
      cases stepFast aL aR m k L R with
      | bad => rfl
      | ok m' k' L' R' => exact execFast_eq n aL aR m' k' L' R'

def checkExecLoc (n : ℕ) (aL aR : Bool) (s tgt : SegState) : Bool :=
  match execFast aL aR n s.1 s.2.1 s.2.2.1 s.2.2.2 with
  | .bad => false
  | .ok m k L R =>
      segModeBeq m tgt.1 && (k == tgt.2.1) && listLTokBeq L tgt.2.2.1 && listRTokBeq R tgt.2.2.2

theorem checkExecLoc_eq_opt (n : ℕ) (aL aR : Bool) (s tgt : SegState) :
    checkExecLoc n aL aR s tgt =
      match execLoc n aL aR s with
      | none => false
      | some s' => segStateBeq s' tgt := by
  rcases s with ⟨ms, ks, Ls, Rs⟩
  unfold checkExecLoc
  rw [← execFast_eq n aL aR ms ks Ls Rs]
  cases execFast aL aR n ms ks Ls Rs <;> rfl

theorem execLoc_ff_star : ∀ (n : ℕ) {m m' : SegMode} {k k' : ℕ} {L₁ L₁' L₂ : List LTok} {R₁ R₁' R₂ :
    List RTok},
    notHeadS4 L₂ = true →
    execLoc n false false (m, k, L₁, R₁) = some (m', k', L₁', R₁') →
    SegStar (m, k, L₁ ++ L₂, R₁ ++ R₂) (m', k', L₁' ++ L₂, R₁' ++ R₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [execLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact SegStar.refl _
  | n + 1, m, m', k, k', L₁, L₁', L₂, R₁, R₁', R₂, hL₂, h => by
      simp only [execLoc] at h
      cases hs : stepLoc false false (m, k, L₁, R₁) with
      | none => rw [hs] at h; simp at h
      | some s₁ =>
        rw [hs] at h; dsimp only at h
        rcases s₁ with ⟨m₁, k₁, Lₘ, Rₘ⟩
        have hstep := stepLoc_ff_sound (R₂ := R₂) hL₂ hs
        exact segStar_trans (SegStar.tail (SegStar.refl _) hstep) (execLoc_ff_star n hL₂ h)

theorem checkExecLoc_ff_star {n : ℕ} {m m' : SegMode} {k k' : ℕ} {L₁ L₁' L₂ : List LTok} {R₁ R₁' R₂
    : List RTok}
    (hL₂ : notHeadS4 L₂ = true)
    (h : checkExecLoc n false false (m, k, L₁, R₁) (m', k', L₁', R₁') = true) :
    SegStar (m, k, L₁ ++ L₂, R₁ ++ R₂) (m', k', L₁' ++ L₂, R₁' ++ R₂) := by
  rw [checkExecLoc_eq_opt] at h
  cases he : execLoc n false false (m, k, L₁, R₁) with
  | none => rw [he] at h; simp at h
  | some s' =>
    rw [he] at h; dsimp only at h
    rw [segState_eq_of_beq h] at he
    exact execLoc_ff_star n hL₂ he

theorem execLoc_tf_star : ∀ (n : ℕ) {m m' : SegMode} {k k' : ℕ} {L₁ L₁' : List LTok} {R₁ R₁' R₂ :
    List RTok},
    execLoc n true false (m, k, L₁, R₁) = some (m', k', L₁', R₁') →
    SegStar (m, k, L₁, R₁ ++ R₂) (m', k', L₁', R₁' ++ R₂)
  | 0, _, _, _, _, _, _, _, _, _, h => by
      simp only [execLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact SegStar.refl _
  | n + 1, m, m', k, k', L₁, L₁', R₁, R₁', R₂, h => by
      simp only [execLoc] at h
      cases hs : stepLoc true false (m, k, L₁, R₁) with
      | none => rw [hs] at h; simp at h
      | some s₁ =>
        rw [hs] at h; dsimp only at h
        rcases s₁ with ⟨m₁, k₁, Lₘ, Rₘ⟩
        exact segStar_trans (SegStar.tail (SegStar.refl _) (stepLoc_tf_sound hs)) (execLoc_tf_star n
            h)

theorem checkExecLoc_tf_star {n : ℕ} {m m' : SegMode} {k k' : ℕ} {L₁ L₁' : List LTok} {R₁ R₁' R₂ :
    List RTok}
    (h : checkExecLoc n true false (m, k, L₁, R₁) (m', k', L₁', R₁') = true) :
    SegStar (m, k, L₁, R₁ ++ R₂) (m', k', L₁', R₁' ++ R₂) := by
  rw [checkExecLoc_eq_opt] at h
  cases he : execLoc n true false (m, k, L₁, R₁) with
  | none => rw [he] at h; simp at h
  | some s' =>
    rw [he] at h; dsimp only at h
    rw [segState_eq_of_beq h] at he
    exact execLoc_tf_star n he

theorem execLoc_ft_star : ∀ (n : ℕ) {m m' : SegMode} {k k' : ℕ} {L₁ L₁' L₂ : List LTok} {R₁ R₁' :
    List RTok},
    notHeadS4 L₂ = true →
    execLoc n false true (m, k, L₁, R₁) = some (m', k', L₁', R₁') →
    SegStar (m, k, L₁ ++ L₂, R₁) (m', k', L₁' ++ L₂, R₁')
  | 0, _, _, _, _, _, _, _, _, _, _, h => by
      simp only [execLoc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact SegStar.refl _
  | n + 1, m, m', k, k', L₁, L₁', L₂, R₁, R₁', hL₂, h => by
      simp only [execLoc] at h
      cases hs : stepLoc false true (m, k, L₁, R₁) with
      | none => rw [hs] at h; simp at h
      | some s₁ =>
        rw [hs] at h; dsimp only at h
        rcases s₁ with ⟨m₁, k₁, Lₘ, Rₘ⟩
        exact segStar_trans (SegStar.tail (SegStar.refl _) (stepLoc_ft_sound hL₂ hs))
            (execLoc_ft_star n hL₂ h)

theorem checkExecLoc_ft_plus {n : ℕ} {m m' : SegMode} {k k' : ℕ} {L₁ L₁' L₂ : List LTok} {R₁ R₁' :
    List RTok}
    (hL₂ : notHeadS4 L₂ = true)
    (h : checkExecLoc (n + 1) false true (m, k, L₁, R₁) (m', k', L₁', R₁') = true) :
    SegPlus (m, k, L₁ ++ L₂, R₁) (m', k', L₁' ++ L₂, R₁') := by
  rw [checkExecLoc_eq_opt] at h
  simp only [execLoc] at h
  cases hs : stepLoc false true (m, k, L₁, R₁) with
  | none => rw [hs] at h; simp at h
  | some s₁ =>
    rw [hs] at h; dsimp only at h
    rcases s₁ with ⟨m₁, k₁, Lₘ, Rₘ⟩
    cases he : execLoc n false true (m₁, k₁, Lₘ, Rₘ) with
    | none => rw [he] at h; simp at h
    | some s' =>
      rw [he] at h; dsimp only at h
      rw [segState_eq_of_beq h] at he
      exact segPlus_segStar_trans (SegPlus.single (stepLoc_ft_sound hL₂ hs)) (execLoc_ft_star n hL₂
          he)

theorem execLoc_tt_star : ∀ (n : ℕ) {s s' : SegState},
    execLoc n true true s = some s' → SegStar s s'
  | 0, _, _, h => by
      simp only [execLoc, Option.some.injEq] at h; subst h; exact SegStar.refl _
  | n + 1, s, s', h => by
      simp only [execLoc] at h
      cases hs : stepLoc true true s with
      | none => rw [hs] at h; simp at h
      | some s₁ =>
        rw [hs] at h; dsimp only at h
        rw [stepLoc_tt_eq] at hs
        exact segStar_trans (SegStar.tail (SegStar.refl _) hs) (execLoc_tt_star n h)

theorem checkExecLoc_tt_star {n : ℕ} {s tgt : SegState}
    (h : checkExecLoc n true true s tgt = true) : SegStar s tgt := by
  rw [checkExecLoc_eq_opt] at h
  cases he : execLoc n true true s with
  | none => rw [he] at h; simp at h
  | some s' =>
    rw [he] at h; dsimp only at h
    rw [segState_eq_of_beq h] at he
    exact execLoc_tt_star n he

-- ============================================================================
-- Part 2: Part-B Right Excursion & Wall Bounce Lemmas (`p : ℕ, p < 3`)
-- ============================================================================

def c5 : List LTok := [.s0, .s0, .s0, .s3, .s1]
def bL21 : List LTok :=
  [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s0, .s3, .s1, .s3, .s1,
      .s3, .s1]
def bR21 : List RTok :=
  [.s2, .s3, .s2, .s3, .s1, .s3, .s3, .s1, .s3, .s3, .s2, .s3, .s2, .s3, .s2, .s3, .s2, .s3, .s1,
      .s3, .s3]

def rWall : ℕ → List RTok
  | 0 => [.s2, .s3, .s2, .s3, .s3, .s2, .s2, .s2, .s3, .s3]
  | 1 => [.s2, .s3, .s2, .s3, .s1, .s3, .s3, .s1, .s3, .s3, .s2, .s3, .s2, .s3, .s3]
  | _ => [.s2, .s3, .s2, .s3, .s1, .s3, .s3, .s1, .s3, .s3, .s2, .s3, .s2, .s3, .s2, .s3, .s2, .s2,
      .s2, .s3, .s3, .s2, .s2, .s2, .s3, .s3]

def nextP : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ => 0

theorem nextP_lt (p : ℕ) : nextP p < 3 := by
  rcases p with _ | _ | _ <;> simp [nextP]

def repBR21 : ℕ → List RTok
  | 0 => []
  | n + 1 => bR21 ++ repBR21 n

def repBL21 : ℕ → List LTok → List LTok
  | 0, L => L
  | n + 1, L => repBL21 n (bL21 ++ L)

theorem notHeadS4_repBL21 : ∀ (m : ℕ) (L : List LTok),
    notHeadS4 L = true → notHeadS4 (repBL21 m L) = true
  | 0, _, hL => hL
  | m + 1, L, _ => notHeadS4_repBL21 m (bL21 ++ L) rfl

private theorem ok_rcopy :
    checkExecLoc 81 false false (.rA, 0, c5, bR21) (.rA, 0, c5 ++ bL21, []) = true := by
  decide +kernel

private theorem ok_lcopy :
    checkExecLoc 39 false false (.lB, 0, bL21, [.s2, .s3]) (.lB, 0, [], bR21 ++
        [.s2, .s3]) = true := by
  decide +kernel

private theorem ok_wall0 :
    checkExecLoc 56 false true (.rA, 0, c5, rWall 0) (.lB, 0, [], rWall 1) = true := by
  decide +kernel

private theorem ok_wall1 :
    checkExecLoc 144 false true (.rA, 0, c5, rWall 1) (.lB, 0, [], rWall 2) = true := by
  decide +kernel

private theorem ok_wall2 :
    checkExecLoc 116 false true (.rA, 0, c5, rWall 2) (.lB, 0, [], bR21 ++ rWall 0) = true := by
  decide +kernel

theorem right_copy_one (L : List LTok) (hL : notHeadS4 L = true) (R : List RTok) :
    SegStar (.rA, 0, c5 ++ L, bR21 ++ R) (.rA, 0, c5 ++ (bL21 ++ L), R) := by
  have h := checkExecLoc_ff_star (L₂ := L) (R₂ := R) hL ok_rcopy
  simpa only [List.append_assoc, List.nil_append] using h

theorem right_copy_iter : ∀ (m : ℕ) (L : List LTok) (_hL : notHeadS4 L = true) (R : List RTok),
    SegStar (.rA, 0, c5 ++ L, repBR21 m ++ R) (.rA, 0, c5 ++ repBL21 m L, R)
  | 0, L, _, R => SegStar.refl _
  | m + 1, L, hL, R => by
      simp only [repBR21, List.append_assoc, repBL21]
      exact segStar_trans (right_copy_one L hL (repBR21 m ++ R))
        (right_copy_iter m (bL21 ++ L) rfl R)

theorem repBR21_wall_23 (n p : ℕ) :
    ∃ R_tl, repBR21 n ++ rWall p = [.s2, .s3] ++ R_tl := by
  cases n with
  | zero =>
    rcases p with _ | _ | pv
    · exact ⟨[.s2, .s3, .s3, .s2, .s2, .s2, .s3, .s3], rfl⟩
    · exact ⟨[.s2, .s3, .s1, .s3, .s3, .s1, .s3, .s3, .s2, .s3, .s2, .s3, .s3], rfl⟩
    · exact ⟨[.s2, .s3, .s1, .s3, .s3, .s1, .s3, .s3, .s2, .s3, .s2, .s3, .s2, .s3, .s2, .s2, .s2,
        .s3, .s3, .s2, .s2, .s2, .s3, .s3], rfl⟩
  | succ n' =>
    exact ⟨[.s2, .s3, .s1, .s3, .s3, .s1, .s3, .s3, .s2, .s3, .s2, .s3, .s2, .s3, .s2, .s3, .s1,
        .s3, .s3] ++ repBR21 n' ++ rWall p, rfl⟩

theorem left_copy_one (L : List LTok) (hL : notHeadS4 L = true) (n p : ℕ) :
    SegStar (.lB, 0, bL21 ++ L, repBR21 n ++ rWall p) (.lB, 0, L, repBR21 (n + 1) ++ rWall p) := by
  rcases repBR21_wall_23 n p with ⟨R_tl, hR⟩
  have h := checkExecLoc_ff_star (L₂ := L) (R₂ := R_tl) hL ok_lcopy
  simp only [List.nil_append, List.append_assoc] at h
  rw [hR]
  simpa only [repBR21, hR, List.append_assoc, List.cons_append] using h

theorem left_copy_iter : ∀ (m : ℕ) (L : List LTok) (_hL : notHeadS4 L = true) (n p : ℕ),
    SegStar (.lB, 0, repBL21 m L, repBR21 n ++ rWall p) (.lB, 0, L, repBR21 (n + m) ++ rWall p)
  | 0, L, _, n, p => SegStar.refl _
  | m + 1, L, hL, n, p => by
      simp only [repBL21]
      have h1 := left_copy_iter m (bL21 ++ L) rfl n p
      have h2 := left_copy_one L hL (n + m) p
      simpa only [Nat.add_assoc] using segStar_trans h1 h2

theorem wall_bounce (p : ℕ) (hp : p < 3) (L : List LTok) (hL : notHeadS4 L = true) :
    SegPlus (.rA, 0, c5 ++ L, rWall p)
      (.lB, 0, L, repBR21 (if p == 2 then 1 else 0) ++ rWall (nextP p)) := by
  rcases p with _ | _ | _ | pv
  · exact checkExecLoc_ft_plus (L₂ := L) hL ok_wall0
  · exact checkExecLoc_ft_plus (L₂ := L) hL ok_wall1
  · exact checkExecLoc_ft_plus (L₂ := L) hL ok_wall2
  · omega

theorem partB_bounce (m p : ℕ) (hp : p < 3) (L : List LTok) (hL : notHeadS4 L = true) :
    SegPlus (.rA, 0, c5 ++ L, repBR21 m ++ rWall p)
      (.lB, 0, L, repBR21 ((if p == 2 then 1 else 0) + m) ++ rWall (nextP p)) := by
  have h1 := right_copy_iter m L hL (rWall p)
  have h2 := wall_bounce p hp (repBL21 m L) (notHeadS4_repBL21 m L hL)
  have h3 := left_copy_iter m L hL (if p == 2 then 1 else 0) (nextP p)
  exact segPlus_segStar_trans (segStar_segPlus_trans h1 h2) h3

-- ============================================================================
-- Part 3: Fast Prefix Reachability `s₀ → s_b397` (Strict WHNF Forcing)
-- ============================================================================

def appendLTokK (xs ys : List LTok) : List LTok :=
  List.rec ys (fun x _ ih => x :: ih) xs

def forceNat {α : Type} (z : α) (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec z (fun v _ => f v) (Nat.add x 1)

theorem forceNat_eq {α : Type} (z : α) (x : ℕ) (f : ℕ → α) : forceNat z x f = f x := rfl

def withForcedL {α : Type} (L : List LTok) (k : List LTok → Option α) : Option α :=
  List.casesOn L (k []) (fun x xs => k (x :: xs))

theorem withForcedL_eq {α : Type} (L : List LTok) (k : List LTok → Option α) :
    withForcedL L k = k L := by
  cases L <;> rfl

theorem eq_append_drop_of_take_eq {α : Type} :
    ∀ (xs gs : List α), xs.take gs.length = gs → xs = gs ++ xs.drop gs.length
  | _, [], _ => rfl
  | [], _ :: _, h => by simp at h
  | x :: xs, g :: gs, h => by
      simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      simp only [List.cons_append]
      exact congrArg (x :: ·) (eq_append_drop_of_take_eq xs gs htail)

theorem len_le_of_take_eq {α : Type} :
    ∀ (xs gs : List α), xs.take gs.length = gs → gs.length ≤ xs.length
  | _, [], _ => Nat.zero_le _
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: gs, h => by
      simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at h
      exact Nat.succ_le_succ (len_le_of_take_eq xs gs h.2)

theorem drop_append_of_le_length {α : Type} :
    ∀ (k : ℕ) (gs rs : List α), k ≤ gs.length → (gs ++ rs).drop k = gs.drop k ++ rs
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => by simp at h
  | k + 1, _ :: gs, rs, h => by
      simp only [List.length_cons] at h
      exact drop_append_of_le_length k gs rs (Nat.le_of_succ_le_succ h)

theorem rmid_split {rmid g R_tail : List RTok}
    (h : listRTokBeq (rmid.take g.length) g = true) :
    rmid ++ R_tail = g ++ (rmid.drop g.length ++ R_tail) := by
  have h1 := eq_append_drop_of_take_eq rmid g (listRTok_eq_of_beq h)
  calc rmid ++ R_tail
      = (g ++ rmid.drop g.length) ++ R_tail := congrArg (fun xs => xs ++ R_tail) h1
    _ = g ++ (rmid.drop g.length ++ R_tail) := List.append_assoc _ _ _

theorem rmid_unsplit {rmid g pop push R_tail : List RTok}
    (h_rm : listRTokBeq (rmid.take g.length) g = true)
    (h_pop : listRTokBeq (g.take pop.length) pop = true) :
    push ++ g.drop pop.length ++ (rmid.drop g.length ++ R_tail) =
      (push ++ rmid.drop pop.length) ++ R_tail := by
  have h1 := eq_append_drop_of_take_eq rmid g (listRTok_eq_of_beq h_rm)
  have hle := len_le_of_take_eq g pop (listRTok_eq_of_beq h_pop)
  have hdrop : rmid.drop pop.length = g.drop pop.length ++ rmid.drop g.length := by
    calc rmid.drop pop.length
        = (g ++ rmid.drop g.length).drop pop.length := congrArg (fun xs => xs.drop pop.length) h1
      _ = g.drop pop.length ++ rmid.drop g.length := drop_append_of_le_length pop.length g _ hle
  simp only [hdrop, List.append_assoc]

def stripBL21 (s : ℕ) : List LTok → ℕ → Option (List LTok × ℕ) :=
  Nat.rec
    (fun L n => if notHeadS4 L && decide (1 ≤ n) then some (L, n) else none)
    (fun _ ih L n =>
      if listLTokBeq (L.take 21) bL21 && notHeadS4 (L.drop 21) then
        withForcedL (L.drop 21) (fun L' =>
          forceNat none (n + 1) (fun n' => ih L' n'))
      else none)
    s

theorem stripBL21_sound : ∀ (s : ℕ) (L : List LTok) (n p : ℕ) {L' : List LTok} {n' : ℕ},
    stripBL21 s L n = some (L', n') →
    notHeadS4 L' = true ∧ 1 ≤ n' ∧
    SegStar (.lB, 0, L, repBR21 n ++ rWall p) (.lB, 0, L', repBR21 n' ++ rWall p)
  | 0, L, n, p, L', n', h => by
      change (if notHeadS4 L && decide (1 ≤ n) then some (L, n) else none) = some (L', n') at h
      cases hc : (notHeadS4 L && decide (1 ≤ n)) with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc] at h; simp only [↓reduceIte] at h
        rw [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hc.1, hc.2, SegStar.refl _⟩
  | s + 1, L, n, p, L', n', h => by
      change (if listLTokBeq (L.take 21) bL21 && notHeadS4 (L.drop 21) then
        withForcedL (L.drop 21) (fun L_1 => forceNat none (n + 1) (fun n_1 => stripBL21 s L_1 n_1))
      else none) = some (L', n') at h
      cases hc : (listLTokBeq (L.take 21) bL21 && notHeadS4 (L.drop 21)) with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc] at h; simp only [↓reduceIte] at h
        rw [withForcedL_eq, forceNat_eq] at h
        simp only [Bool.and_eq_true] at hc
        have htake : L.take bL21.length = bL21 := listLTok_eq_of_beq hc.1
        have hLeq : L = bL21 ++ L.drop 21 := eq_append_drop_of_take_eq L bL21 htake
        have hstep : SegStar (.lB, 0, L, repBR21 n ++
            rWall p) (.lB, 0, L.drop 21, repBR21 (n + 1) ++ rWall p) := by
          rw [hLeq]
          exact left_copy_one (L.drop 21) hc.2 n p
        rcases stripBL21_sound s (L.drop 21) (n + 1) p h with ⟨hL', hn', hrest⟩
        exact ⟨hL', hn', segStar_trans hstep hrest⟩

def runPrefixChunk : List ℕ → List LTok → ℕ → ℕ → Option (List LTok × ℕ × ℕ)
  | [], L, n, p => some (L, n, p)
  | w :: rest, L, n, p =>
      match stripBL21 (w &&& 15) L n with
      | none => none
      | some (L₁, n₁) =>
          match execFast true false (w >>> 5) .lB 0 L₁ bR21 with
          | .bad => none
          | .ok ms ks L_out R_out =>
              if segModeBeq ms .rA && (ks == 0) && listLTokBeq (L_out.take 5) c5 &&
                  notHeadS4 (L_out.drop 5) then
                if ((w >>> 4) &&& 1) == 1 then
                  if listRTokBeq R_out [] then
                    withForcedL (L_out.drop 5) (fun Ln =>
                      forceNat none ((if p == 2 then 1 else 0) + (n₁ - 1)) (fun nb =>
                        forceNat none (nextP p) (fun np => runPrefixChunk rest Ln nb np)))
                  else none
                else
                  if listRTokBeq R_out bR21 then
                    withForcedL (L_out.drop 5) (fun Ln =>
                      forceNat none ((if p == 2 then 1 else 0) + n₁) (fun nb =>
                        forceNat none (nextP p) (fun np => runPrefixChunk rest Ln nb np)))
                  else none
              else none

def checkPrefixChunk (sched : List ℕ) (L : List LTok) (n p : ℕ)
    (Ltgt : List LTok) (ntgt ptgt : ℕ) : Bool :=
  match runPrefixChunk sched L n p with
  | none => false
  | some (L', n', p') => listLTokBeq L' Ltgt && (n' == ntgt) && (p' == ptgt)

theorem runPrefixChunk_sound : ∀ (sched : List ℕ) (L : List LTok) (n p : ℕ)
    {L' : List LTok} {n' p' : ℕ},
    p < 3 →
    runPrefixChunk sched L n p = some (L', n', p') →
    SegStar (.lB, 0, L, repBR21 n ++ rWall p) (.lB, 0, L', repBR21 n' ++ rWall p')
  | [], L, n, p, _, _, _, _, h => by
      simp only [runPrefixChunk, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact SegStar.refl _
  | w :: rest, L, n, p, L', n', p', hp, h => by
      dsimp only [runPrefixChunk] at h
      cases hst : stripBL21 (w &&& 15) L n with
      | none => rw [hst] at h; simp at h
      | some ln₁ =>
        rw [hst] at h; dsimp only at h
        rcases ln₁ with ⟨L₁, n₁⟩
        rcases stripBL21_sound (w &&& 15) L n p hst with ⟨_, hn₁, hstar_strip⟩
        have hn₁_eq : repBR21 n₁ = bR21 ++ repBR21 (n₁ - 1) := by
          cases n₁ with
          | zero => omega
          | succ m => rfl
        cases hexF : execFast true false (w >>> 5) .lB 0 L₁ bR21 with
        | bad => rw [hexF] at h; simp at h
        | ok ms ks L_out R_out =>
          rw [hexF] at h; dsimp only at h
          have hex : execLoc (w >>>
              5) true false (.lB, 0, L₁, bR21) = some (ms, ks, L_out, R_out) := by
            rw [← execFast_eq, hexF]; rfl
          cases hc5 : (segModeBeq ms .rA && (ks == 0) && listLTokBeq (L_out.take 5) c5 &&
              notHeadS4 (L_out.drop 5)) with
          | false => rw [hc5] at h; simp at h
          | true =>
            rw [hc5] at h; simp only [↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc5
            rcases hc5 with ⟨⟨⟨hms, hks⟩, hc5_take⟩, hc5_h4⟩
            rw [segMode_eq_of_beq hms, hks] at hex
            have hLout : L_out = c5 ++ L_out.drop 5 :=
              eq_append_drop_of_take_eq L_out c5 (listLTok_eq_of_beq hc5_take)
            cases hbor : (((w >>> 4) &&& 1) == 1) with
            | true =>
              rw [hbor] at h; simp only [↓reduceIte] at h
              cases hR0 : listRTokBeq R_out [] with
              | false => rw [hR0] at h; simp at h
              | true =>
                rw [hR0] at h; simp only [↓reduceIte] at h
                rw [withForcedL_eq, forceNat_eq, forceNat_eq] at h
                have hRout : R_out = [] := listRTok_eq_of_beq hR0
                subst hRout
                have hpA := execLoc_tf_star (w >>> 5) (R₂ := repBR21 (n₁ - 1) ++ rWall p) hex
                simp only [List.nil_append] at hpA
                rw [← List.append_assoc, ← hn₁_eq, hLout] at hpA
                have hpB := segPlus_to_star (partB_bounce (n₁ - 1) p hp (L_out.drop 5) hc5_h4)
                exact segStar_trans hstar_strip
                  (segStar_trans hpA (segStar_trans hpB (runPrefixChunk_sound rest _ _ _ (nextP_lt
                      p) h)))
            | false =>
              rw [hbor] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hR1 : listRTokBeq R_out bR21 with
              | false => rw [hR1] at h; simp at h
              | true =>
                rw [hR1] at h; simp only [↓reduceIte] at h
                rw [withForcedL_eq, forceNat_eq, forceNat_eq] at h
                have hRout : R_out = bR21 := listRTok_eq_of_beq hR1
                subst hRout
                have hpA := execLoc_tf_star (w >>> 5) (R₂ := repBR21 (n₁ - 1) ++ rWall p) hex
                rw [← List.append_assoc, ← hn₁_eq, hLout] at hpA
                have hpB := segPlus_to_star (partB_bounce n₁ p hp (L_out.drop 5) hc5_h4)
                exact segStar_trans hstar_strip
                  (segStar_trans hpA (segStar_trans hpB (runPrefixChunk_sound rest _ _ _ (nextP_lt
                      p) h)))

theorem checkPrefixChunk_sound {sched : List ℕ} {L Ltgt : List LTok} {n p ntgt ptgt : ℕ}
    (hp : p < 3)
    (h : checkPrefixChunk sched L n p Ltgt ntgt ptgt = true) :
    SegStar (.lB, 0, L, repBR21 n ++ rWall p) (.lB, 0, Ltgt, repBR21 ntgt ++ rWall ptgt) := by
  simp only [checkPrefixChunk] at h
  cases hr : runPrefixChunk sched L n p with
  | none => rw [hr] at h; simp at h
  | some res =>
    rw [hr] at h; dsimp only at h
    rcases res with ⟨L', n', p'⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hL, hn⟩, hp_eq⟩
    rw [listLTok_eq_of_beq hL, hn, hp_eq] at hr
    exact runPrefixChunk_sound sched L n p hp hr

noncomputable def cpPref0L : List LTok :=
    [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s3, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
    .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s3, .s3, .s1, .s3, .s1]
noncomputable def cpPref1L : List LTok :=
    [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1,
    .s0, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3, .s3, .s3, .s1, .s3,
    .s1]
noncomputable def cpPref2L : List LTok :=
    [.s0, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3,
    .s1, .s0, .s3, .s1, .s0, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3,
    .s3, .s3, .s1, .s3, .s1]
noncomputable def cpPref3L : List LTok :=
    [.s0, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3,
    .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s0,
    .s3, .s1, .s0, .s3, .s3, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s3, .s3, .s1,
    .s3, .s1]
noncomputable def cpPref4L : List LTok :=
    [.s0, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3,
    .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s0, .s3, .s1, .s3, .s1, .s3, .s1,
    .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]

noncomputable def schedChunk0 : List ℕ :=
    [0x2380, 0x1f80, 0x2500, 0x2020, 0x10e0, 0x2200, 0x12e0, 0x1a80, 0x2000, 0x1c80, 0x2100, 0x1d20,
    0x2b80, 0xa60, 0x1b80, 0x2100, 0x1d80, 0x2300, 0x1e20, 0xee0, 0x2000, 0x10e0, 0x1880, 0x1e00,
    0x1a80, 0x1f00, 0x1b20, 0x2980, 0x860, 0x1980, 0x1f00, 0x1b80, 0x2100, 0x1c20, 0xce0, 0x1e00,
    0xee0, 0x1680, 0x1c00, 0x1880, 0x1d00, 0x1920, 0x2780, 0x1b80, 0x2ad0, 0xc60, 0x2880, 0x2e00,
    0x2920, 0x19e0, 0x2b00, 0x1be0, 0x2380, 0x2900, 0x2580, 0x2a00, 0x2620, 0x3480, 0x2820, 0x2d80,
    0xae0, 0x2680, 0x2c00, 0x2720, 0x17e0, 0x2900, 0x19e0, 0x2180, 0x2700, 0x2380, 0x2800, 0x2420,
    0x3280, 0x1160, 0x2280, 0x2800, 0x2480, 0x2a00, 0x2520, 0x15e0, 0x2700, 0x17e0, 0x1f80, 0x2500,
    0x2180, 0x2600, 0x2220, 0x3080, 0xf60, 0x2080, 0x2600, 0x2280, 0x2800, 0x2320, 0x13e0, 0x2500,
    0x15e0, 0x1d80, 0x2300, 0x1f80]
noncomputable def schedChunk1 : List ℕ :=
    [0x2400, 0x2020, 0x2e80, 0x2280, 0x2700, 0x2380, 0x2900, 0x2420, 0x14e0, 0x2600, 0x16e0, 0x1e80,
    0x2400, 0x2080, 0x2500, 0x2120, 0x2f80, 0x2320, 0x46a0, 0x2e00, 0x2920, 0x19e0, 0x2b00, 0x1be0,
    0x2380, 0x2900, 0x2580, 0x2a00, 0x2620, 0x3480, 0x1360, 0x2480, 0x2a00, 0x2680, 0x2c00, 0x2720,
    0x17e0, 0x2900, 0x19e0, 0x2180, 0x2700, 0x2380, 0x2800, 0x2420, 0x3280, 0x2680, 0x2c00, 0x2880,
    0x2d00, 0x2820, 0x18e0, 0x2a00, 0x1ae0, 0x2280, 0x2800, 0x2480, 0x2900, 0x2520, 0x3380, 0x2720,
    0xe60, 0x2900, 0x2580, 0x2b00, 0x2620, 0x16e0, 0x2800, 0x18e0, 0x2080, 0x2600, 0x2280, 0x2700,
    0x2320, 0x3180, 0x1060, 0x2180, 0x2700, 0x2380, 0x2900, 0x2420, 0x14e0, 0x2600, 0x16e0, 0x1e80,
    0x2400, 0x2080, 0x2500, 0x2120, 0x2f80, 0x2380, 0x2800, 0x2480, 0x2a00, 0x2520, 0x15e0, 0x2700,
    0x17e0, 0x1f80, 0x2500, 0x2180]
noncomputable def schedChunk2 : List ℕ :=
    [0x2600, 0x2220, 0x3080, 0x2420, 0x47a0, 0x2f00, 0x2a20, 0x1ae0, 0x2c00, 0x1ce0, 0x2480, 0x2a00,
    0x2680, 0x2b00, 0x2720, 0x3580, 0x1460, 0x2580, 0x2b00, 0x2780, 0x2d00, 0x2820, 0x18e0, 0x2a00,
    0x1ae0, 0x2280, 0x2800, 0x2480, 0x2900, 0x2520, 0x3380, 0x2780, 0x2d00, 0x2920, 0x5740, 0x1de0,
    0x2f00, 0x1fe0, 0x2780, 0x2d00, 0x2980, 0x2e00, 0x2a20, 0x3880, 0x2c20, 0x1360, 0x2e00, 0x2a80,
    0x3000, 0x2b20, 0x1be0, 0x2d00, 0x1de0, 0x2580, 0x2b00, 0x2780, 0x2c00, 0x2820, 0x3680, 0x1560,
    0x2680, 0x2c00, 0x2880, 0x2e00, 0x2920, 0x19e0, 0x2b00, 0x1be0, 0x2380, 0x2900, 0x2580, 0x2a00,
    0x2620, 0x3480, 0x2880, 0x2d00, 0x2980, 0x2f00, 0x2a20, 0x1ae0, 0x2c00, 0x1ce0, 0x2480, 0x2a00,
    0x2680, 0x2b00, 0x2720, 0x3580, 0x2920, 0x4ca0, 0x3400, 0x2f20, 0x1fe0, 0x3100, 0x21e0, 0x2980,
    0x2f00, 0x2b80, 0x3000, 0x2c20]
noncomputable def schedChunk3 : List ℕ :=
    [0x3a80, 0x1960, 0x2a80, 0x3000, 0x2c80, 0x3200, 0x2d20, 0x1de0, 0x2f00, 0x1fe0, 0x2780, 0x2d00,
    0x2980, 0x2e00, 0x2a20, 0x3880, 0x2c80, 0x3200, 0xd60, 0x2a80, 0x3000, 0x2b20, 0x1be0, 0x2d00,
    0x1de0, 0x2580, 0x2b00, 0x2780, 0x2c00, 0x2820, 0x3680, 0x2a20, 0x1160, 0x2c00, 0x2880, 0x2e00,
    0x2920, 0x19e0, 0x2b00, 0x1be0, 0x2380, 0x2900, 0x2580, 0x2a00, 0x2620, 0x3480, 0x1360, 0x2480,
    0x2a00, 0x2680, 0x2c00, 0x2720, 0x17e0, 0x2900, 0x19e0, 0x2180, 0x2700, 0x2380, 0x2800, 0x2420,
    0x3280, 0x2680, 0x2b00, 0x2780, 0x2d00, 0x2820, 0x18e0, 0x2a00, 0x1ae0, 0x2280, 0x2800, 0x2480,
    0x2900, 0x2520, 0x3380, 0x2720, 0x4aa0, 0x3200, 0x2d20, 0x1de0, 0x2f00, 0x1fe0, 0x2780, 0x2d00,
    0x2980, 0x2e00, 0x2a20, 0x3880, 0x1760, 0x2880, 0x2e00, 0x2a80, 0x3000, 0x2b20, 0x1be0, 0x2d00,
    0x1de0]


-- ============================================================================
-- Part 4: Pure Monomorphic `NatTbl` & Bit-Packed Odometer Certificate
-- ============================================================================

inductive NatTbl where
  | emp
  | node0 (l r : NatTbl)
  | node1 (v : ℕ) (l r : NatTbl)

def ntGet (t : NatTbl) : ℕ → Option ℕ :=
  NatTbl.rec
    (fun _ => none)
    (fun _ _ ihl ihr i =>
      if i == 0 then none
      else if (i &&& 1) == 1 then forceNat none (i >>> 1) ihl
      else forceNat none ((i - 1) >>> 1) ihr)
    (fun v _ _ ihl ihr i =>
      if i == 0 then some v
      else if (i &&& 1) == 1 then forceNat none (i >>> 1) ihl
      else forceNat none ((i - 1) >>> 1) ihr)
    t

def ntAll (p : ℕ → Bool) : NatTbl → Bool
  | .emp => true
  | .node0 l r => ntAll p l && ntAll p r
  | .node1 v l r => p v && ntAll p l && ntAll p r

theorem ntAll_ntGet {p : ℕ → Bool} :
    ∀ (t : NatTbl) (i : ℕ) {x : ℕ}, ntAll p t = true → ntGet t i = some x → p x = true
  | .emp, _, _, _, hget => by simp [ntGet] at hget
  | .node0 l r, i, x, hall, hget => by
      dsimp only [ntGet] at hget
      simp only [ntAll, Bool.and_eq_true] at hall
      cases h0 : (i == 0) with
      | true => rw [h0] at hget; simp only [↓reduceIte] at hget; simp at hget
      | false =>
        rw [h0] at hget; simp only [Bool.false_eq_true, ↓reduceIte] at hget
        cases h1 : ((i &&& 1) == 1) with
        | true =>
          rw [h1] at hget; simp only [↓reduceIte] at hget
          exact ntAll_ntGet l (i >>> 1) hall.1 hget
        | false =>
          rw [h1] at hget; simp only [Bool.false_eq_true, ↓reduceIte] at hget
          exact ntAll_ntGet r ((i - 1) >>> 1) hall.2 hget
  | .node1 v l r, i, x, hall, hget => by
      dsimp only [ntGet] at hget
      simp only [ntAll, Bool.and_eq_true] at hall
      cases h0 : (i == 0) with
      | true =>
        rw [h0] at hget; simp only [↓reduceIte] at hget
        rw [Option.some.injEq] at hget
        subst hget; exact hall.1.1
      | false =>
        rw [h0] at hget; simp only [Bool.false_eq_true, ↓reduceIte] at hget
        cases h1 : ((i &&& 1) == 1) with
        | true =>
          rw [h1] at hget; simp only [↓reduceIte] at hget
          exact ntAll_ntGet l (i >>> 1) hall.1.2 hget
        | false =>
          rw [h1] at hget; simp only [Bool.false_eq_true, ↓reduceIte] at hget
          exact ntAll_ntGet r ((i - 1) >>> 1) hall.2 hget

def decWordsAux (bits mask n : ℕ) : ℕ → List ℕ :=
  Nat.rec
    (fun _ => [])
    (fun _ ih w =>
      forceNat [] (w &&& mask) (fun x =>
        forceNat [] (w >>> bits) (fun w' => x :: ih w')))
    n

def decWords (bits mask w : ℕ) : List ℕ :=
  forceNat [] (w &&& 255) (fun len =>
    forceNat [] (w >>> 8) (fun w0 => decWordsAux bits mask len w0))

def decToks (w : ℕ) : List ℕ := decWords 5 31 w

def forceListNat : List ℕ → (List ℕ → Bool) → Bool
  | [], k => k []
  | x :: xs, k => forceNat false x (fun x' => forceListNat xs (fun xs' => k (x' :: xs')))

theorem forceListNat_eq : ∀ (xs : List ℕ) (k : List ℕ → Bool), forceListNat xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by simp only [forceListNat, forceNat_eq, forceListNat_eq xs]

def forceListOpt {α : Type} : List ℕ → (List ℕ → Option α) → Option α
  | [], k => k []
  | x :: xs, k => forceNat none x (fun x' => forceListOpt xs (fun xs' => k (x' :: xs')))

theorem forceListOpt_eq {α : Type} : ∀ (xs : List ℕ) (k : List ℕ → Option α), forceListOpt xs k = k
    xs
  | [], _ => rfl
  | x :: xs, k => by simp only [forceListOpt, forceNat_eq, forceListOpt_eq xs]

def decRToksAux (n : ℕ) : ℕ → List RTok :=
  Nat.rec
    (fun _ => [])
    (fun _ ih w =>
      let c := w &&& 3
      let r := if c == 1 then RTok.s1 else if c == 2 then RTok.s2 else RTok.s3
      forceNat [] (w >>> 2) (fun w' => r :: ih w'))
    n

def decRToks (w : ℕ) : List RTok :=
  forceNat [] (w &&& 255) (fun len =>
    forceNat [] (w >>> 8) (fun w0 => decRToksAux len w0))

def tokEnc : ℕ → List LTok
  | 0 => [.s0]
  | 1 => [.s0, .s3, .s1]
  | 2 => [.s0, .s3, .s1, .s3, .s1]
  | 3 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1]
  | 4 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 5 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 6 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 7 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 8 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 9 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
      .s1]
  | 10 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
      .s1, .s3, .s1]
  | 11 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
      .s1, .s3, .s1, .s3, .s1]
  | 12 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
      .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 13 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
      .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 14 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
      .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 15 => [.s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3,
      .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 16 => [.s0, .s3, .s3, .s3, .s1]
  | 17 => [.s3, .s3, .s3, .s1]
  | 18 => [.s3, .s1]
  | _ => [.s0]

theorem notHeadS4_tokEnc_append (t : ℕ) (L : List LTok) : notHeadS4 (tokEnc t ++ L) = true := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rfl

def enc19 : List ℕ → List LTok
  | [] => []
  | t :: ts => tokEnc t ++ enc19 ts

theorem enc19_append : ∀ (xs ys : List ℕ), enc19 (xs ++ ys) = enc19 xs ++ enc19 ys
  | [], _ => rfl
  | t :: xs, ys => by simp only [List.cons_append, enc19, enc19_append xs ys, List.append_assoc]

theorem notHeadS4_enc19_append (xs : List ℕ) (L : List LTok) (hL : notHeadS4 L = true) :
    notHeadS4 (enc19 xs ++ L) = true := by
  cases xs with
  | nil => exact hL
  | cons t ts =>
    simp only [enc19, List.append_assoc]
    exact notHeadS4_tokEnc_append t (enc19 ts ++ L)

theorem notHeadS4_enc19 (xs : List ℕ) : notHeadS4 (enc19 xs) = true := by
  simpa only [List.append_nil] using notHeadS4_enc19_append xs [] rfl

def nextCtx10 (ctx tok : ℕ) : ℕ :=
  if tok == 0 then
    if ctx == 3 then 7
    else if ctx == 2 || ctx == 9 then 10
    else if ctx == 5 then 8
    else 6
  else if tok == 1 then
    if ctx == 1 || ctx == 4 || ctx == 5 then 3
    else if ctx == 2 || ctx == 3 || ctx == 9 then 9
    else 2
  else if tok == 2 then
    if ctx == 1 || ctx == 2 || ctx == 3 || ctx == 9 || ctx == 4 || ctx == 5 then 5 else 4
  else if decide (tok < 16) then 1
  else 0

theorem nextCtx10_lt (c t : ℕ) : nextCtx10 c t < 11 := by
  unfold nextCtx10
  repeat' split
  all_goals decide

def endCtx10 : ℕ → List ℕ → ℕ
  | c, [] => c
  | c, t :: ts => forceNat 0 (nextCtx10 c t) (fun c' => endCtx10 c' ts)

theorem endCtx10_append : ∀ (c : ℕ) (xs ys : List ℕ),
    endCtx10 c (xs ++ ys) = endCtx10 (endCtx10 c xs) ys
  | _, [], _ => rfl
  | c, t :: xs, ys => endCtx10_append (nextCtx10 c t) xs ys

theorem endCtx10_lt : ∀ (xs : List ℕ) {c : ℕ}, c < 11 → endCtx10 c xs < 11
  | [], _, hc => hc
  | t :: xs, c, _ => endCtx10_lt xs (nextCtx10_lt c t)

def p1ModeIsLA : ℕ → Bool
  | 6 => true
  | 7 => true
  | 8 => true
  | 10 => true
  | _ => false

def p1Mode (lc : ℕ) : SegMode := if p1ModeIsLA lc then .lA else .lB

def p1Guard : ℕ → List RTok
  | 0 => []
  | 1 => [.s2, .s3, .s2, .s3]
  | 2 => [.s1, .s3, .s3]
  | 3 => [.s1, .s3, .s3, .s2]
  | 9 => [.s1, .s3, .s3]
  | 4 => [.s2, .s3]
  | 5 => [.s2, .s3, .s1, .s3, .s3]
  | 6 => [.s2, .s2, .s3, .s2]
  | 7 => [.s2, .s1, .s3, .s3, .s2]
  | 8 => [.s2, .s2, .s3, .s1, .s3, .s3]
  | 10 => [.s2, .s1, .s3, .s3]
  | _ => []

def carryLhd : ℕ → List LTok
  | 0 => [.s0, .s0, .s0, .s3, .s1]
  | 1 => [.s0, .s0, .s0, .s3, .s1, .s3, .s1]
  | 2 => [.s0, .s0, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 3 => [.s0, .s0, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 4 => [.s0, .s0, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 5 => [.s0, .s0, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 6 => [.s0, .s0, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 7 => [.s0, .s0, .s0, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1, .s3, .s1]
  | 8 => [.s0, .s0, .s0]
  | 9 => [.s0, .s0]
  | 10 => []
  | 11 => [.s0, .s0, .s3, .s3, .s3, .s1]
  | 12 => [.s0, .s0, .s3, .s3, .s3, .s1]
  | _ => []

def carryPop : ℕ → List RTok
  | 5 => [.s2, .s3, .s1, .s3, .s3]
  | 6 => [.s2, .s3, .s1, .s3, .s3]
  | 7 => [.s2, .s3, .s1, .s3, .s3]
  | 9 => [.s2, .s3, .s2]
  | 10 => [.s2, .s2, .s3, .s2]
  | 11 => [.s2, .s1, .s3, .s3, .s2]
  | 12 => [.s1, .s3, .s3, .s2]
  | _ => []

def carryPush : ℕ → List RTok
  | 10 => [.s3, .s3, .s1, .s3, .s3, .s2, .s3]
  | _ => []

def carryRemGuard (lc c : ℕ) : List RTok := (p1Guard lc).drop (carryPop c).length

def cpCarry : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 5
  | 9 => 6
  | 10 => 8
  | 11 => 9
  | 12 => 10
  | 13 => 11
  | 14 => 12
  | _ => 0

def cpPush : ℕ → List ℕ
  | 0 => []
  | 1 => [2]
  | 2 => [2, 1]
  | 3 => [3, 1]
  | 4 => [4, 1]
  | 5 => []
  | 6 => []
  | 7 => []
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => []
  | 12 => []
  | 13 => []
  | 14 => []
  | _ => []

def decNewCells : ℕ → List ℕ
  | 0 => []
  | 1 => [2]
  | 2 => [142, 335]
  | 3 => [480]
  | _ => []

noncomputable def vSegTbl : NatTbl :=
    (.node1 0x86003 (.node1 0x20102 (.node1 0x1 (.node1 0x301 (.node1 0x46203 (.node1 0x188403
    (.node1 0x86003 (.node1 0x2202 (.node1 0x44103 (.node1 0x6202 (.node1 0x800882210c220a .emp
    .emp) .emp) (.node1 0x4a038844210c230b .emp .emp)) (.node1 0xe302 (.node1 0x9406318c2308 (.node1
    0x802046406 .emp .emp) .emp) (.node1 0x940420106408 .emp .emp))) (.node1 0x8203 (.node1 0x12202
    (.node1 0x6302 (.node1 0x94071088a208 .emp .emp) .emp) (.node1 0x25018ca306 .emp .emp)) (.node1
    0x4002 (.node1 0x128084005 .emp .emp) (.node1 0x2501080506 .emp .emp)))) (.node1 0x1088204
    (.node1 0x44103 (.node1 0x242303 (.node1 0x6302 (.node1 0x4a042084207 .emp .emp) .emp) (.node1
    0x1c6008c6307 .emp .emp)) (.node1 0x146203 (.node1 0xe30088306 (.node1 0xe902 .emp .emp) .emp)
    (.node1 0x71806305 .emp .emp))) (.node1 0x502 (.node1 0x501 (.node1 0x25018c2306 (.node1
    0x1280e2110c6209 .emp .emp) .emp) (.node1 0x4a0318c6207 .emp .emp)) (.node1 0x302 (.node1
    0xe30084306 .emp .emp) (.node1 0x128108205 .emp .emp))))) (.node1 0x86003 (.node1 0x4302 (.node1
    0x1 (.node1 0x88203 (.node1 0x6302 (.node1 0x4a0430c2207 .emp .emp) .emp) (.node1 0x4a042c04307
    .emp .emp)) (.node1 0x8302 (.node1 0x80884305 (.node1 0x400ca505 .emp .emp) .emp) (.node1
    0x2501c02606 .emp .emp))) (.node1 0x2202 (.node1 0x6302 (.node1 0x71806305 (.node1 0x4a021046307
    .emp .emp) .emp) (.node1 0x206303 .emp .emp)) (.node1 0x38c2204 (.node1 0x71802205 .emp .emp)
    (.node1 0x4a0503 .emp .emp)))) (.node1 0x42203 (.node1 0x42203 (.node1 0x44103 (.node1 0xc302
    (.node1 0x200220888208 .emp .emp) .emp) (.node1 0x200231088308 .emp .emp)) (.node1 0x302 (.node1
    0x1001104a307 .emp .emp) (.node1 0x40102305 .emp .emp))) (.node1 0x1 (.node1 0x0 (.node1 0x10202
    (.node1 0x4a031844307 .emp .emp) .emp) (.node1 0x4044304 .emp .emp)) (.node1 0x8c6304 (.node1
    0x940710886308 .emp .emp) (.node1 0x4a038046307 .emp .emp)))))) (.node1 0xc2403 (.node1
    0x10c2304 (.node1 0x86003 (.node1 0x502 (.node1 0x301 (.node1 0x8846304 (.node1 0x10210c2206
    .emp .emp) .emp) (.node1 0x2501c42218c230a .emp .emp)) (.node1 0x38c2304 (.node1 0x4004410884309
    (.node1 0x940710884508 .emp .emp) .emp) (.node1 0x25018c4506 .emp .emp))) (.node1 0x148203
    (.node1 0x8502 (.node1 0x442403 (.node1 0x400d0205 .emp .emp) .emp) (.node1 0x100320c4007 .emp
    .emp)) (.node1 0xc302 (.node1 0x2501c42206 .emp .emp) (.node1 0x1280e0105 .emp .emp)))) (.node1
    0x44103 (.node1 0x301 (.node1 0x108303 (.node1 0x0 (.node1 0x2004308c6208 .emp .emp) .emp)
    (.node1 0x100408c6307 .emp .emp)) (.node1 0x46403 (.node1 0x802088306 .emp .emp) (.node1
    0x71802305 .emp .emp))) (.node1 0xa502 (.node1 0x6302 (.node1 0x800882206 (.node1 0x2502160306
    .emp .emp) .emp) (.node1 0x200220844308 .emp .emp)) (.node1 0x10c2304 (.node1 0x802084306 .emp
    .emp) (.node1 0x200231084308 .emp .emp))))) (.node1 0x86203 (.node1 0x11882205 (.node1 0x501
    (.node1 0x11882305 (.node1 0x442403 (.node1 0x4004620884209 .emp .emp) .emp) (.node1
    0x940630884308 .emp .emp)) (.node1 0x302 (.node1 0x128084108c6309 (.node1 0x40086605 .emp .emp)
    .emp) (.node1 0x940a604 .emp .emp))) (.node1 0x6202 (.node1 0x186203 (.node1 0x128084020c6209
    (.node1 0x2501c422108620a .emp .emp) .emp) (.node1 0x940631086208 .emp .emp)) (.node1 0x8202
    (.node1 0x40102205 .emp .emp) (.node1 0x10011882207 .emp .emp)))) (.node1 0x8203 (.node1 0xc2203
    (.node1 0x8c4204 (.node1 0x8846204 (.node1 0x4088204 .emp .emp) .emp) (.node1 0x2502148306 .emp
    .emp)) (.node1 0x0 (.node1 0x20a303 .emp .emp) (.node1 0x2501082206 .emp .emp))) (.node1 0x501
    (.node1 0x302 (.node1 0x1280c6210c2309 (.node1 0xe30046406 .emp .emp) .emp) (.node1
    0x940420846408 .emp .emp)) (.node1 0x1001 (.node1 0x400cc305 .emp .emp) (.node1 0x128146305 .emp
    .emp))))))) (.node1 0x20102 (.node1 0x42403 (.node1 0x82303 (.node1 0x201 (.node1 0x6202 (.node1
    0xf01 (.node1 0x4302 (.node1 0x40086210c2209 .emp .emp) .emp) (.node1 0x2008210c2308 .emp .emp))
    (.node1 0x210c2305 (.node1 0x730c2305 (.node1 0x71804505 .emp .emp) .emp) (.node1 0x4a021044507
    .emp .emp))) (.node1 0x88203 (.node1 0x1c502 (.node1 0x301 (.node1 0x4010a205 .emp .emp) .emp)
    (.node1 0x4a021010307 .emp .emp)) (.node1 0x84303 (.node1 0x1c6003 .emp .emp) (.node1 0x100303
    .emp .emp)))) (.node1 0x601 (.node1 0xf01 (.node1 0x388303 (.node1 0x0 (.node1 0x40044108c6209
    .emp .emp) .emp) (.node1 0x2501c42208c630a .emp .emp)) (.node1 0x20302 (.node1 0x1280e211088309
    .emp .emp) (.node1 0x40106305 .emp .emp))) (.node1 0x4502 (.node1 0x801 (.node1 0x4a021008307
    (.node1 0x940420186208 .emp .emp) .emp) (.node1 0x3986204 .emp .emp)) (.node1 0x6202 (.node1
    0x1280e211084309 .emp .emp) (.node1 0x940700884308 .emp .emp))))) (.node1 0x4202 (.node1 0x201
    (.node1 0x201 (.node1 0x302303 (.node1 0x301 (.node1 0x1280e010884209 .emp .emp) .emp) (.node1
    0x12808410884309 .emp .emp)) (.node1 0xe302 (.node1 0x940858846308 (.node1 0x800882606 .emp
    .emp) .emp) (.node1 0x8008c4606 .emp .emp))) (.node1 0x1e202 (.node1 0x86203 (.node1 0x40106305
    (.node1 0x1c601086207 .emp .emp) .emp) (.node1 0x12808411086209 .emp .emp)) (.node1 0x884204
    (.node1 0x940710882208 .emp .emp) (.node1 0x4a038042207 .emp .emp)))) (.node1 0xc2203 (.node1
    0x3c2203 (.node1 0x18202 (.node1 0x4202 (.node1 0x10021888207 .emp .emp) .emp) (.node1
    0x2502888306 .emp .emp)) (.node1 0x2302 (.node1 0x8010ca306 .emp .emp) (.node1 0x400c8305 .emp
    .emp))) (.node1 0x201 (.node1 0x0 (.node1 0x2501082210c230a (.node1 0x940420104308 .emp .emp)
    .emp) (.node1 0x4a042c42407 .emp .emp)) (.node1 0x10302 (.node1 0x40106305 .emp .emp) (.node1
    0x10011886307 .emp .emp)))))) (.node1 0x8403 (.node1 0x88303 (.node1 0x201 (.node1 0xc502
    (.node1 0x601 (.node1 0xa302 (.node1 0x2004318c2208 .emp .emp) .emp) (.node1 0x128084030c2309
    .emp .emp)) (.node1 0x884304 (.node1 0x200430884308 (.node1 0x40104505 .emp .emp) .emp) (.node1
    0x4a02100a507 .emp .emp))) (.node1 0x248203 (.node1 0x10502 (.node1 0x601 (.node1 0x4a042080307
    .emp .emp) .emp) (.node1 0x10011046307 .emp .emp)) (.node1 0x210c2205 (.node1 0x100403 .emp
    .emp) (.node1 0x40046205 .emp .emp)))) (.node1 0x301 (.node1 0x601 (.node1 0x208303 (.node1
    0x302 (.node1 0x808c6205 .emp .emp) .emp) (.node1 0x940700888308 .emp .emp)) (.node1 0x701
    (.node1 0x801948306 .emp .emp) (.node1 0x940710882308 .emp .emp))) (.node1 0x12502 (.node1 0x0
    (.node1 0x40086205 (.node1 0x940420844308 .emp .emp) .emp) (.node1 0x10021844307 .emp .emp))
    (.node1 0x404303 (.node1 0x71806305 .emp .emp) (.node1 0x2502884306 .emp .emp))))) (.node1
    0x4502 (.node1 0x1c2203 (.node1 0x901 (.node1 0x142303 (.node1 0x601 (.node1 0x4a050884207 .emp
    .emp) .emp) (.node1 0x12808402084309 .emp .emp)) (.node1 0x286203 (.node1 0x9406308c6308 (.node1
    0x10602 .emp .emp) .emp) (.node1 0x9408904 .emp .emp))) (.node1 0xc202 (.node1 0x44303 (.node1
    0x4a021042307 (.node1 0x10041086207 .emp .emp) .emp) (.node1 0x12808402886209 .emp .emp))
    (.node1 0xe202 (.node1 0x400c8205 .emp .emp) (.node1 0x128142205 .emp .emp)))) (.node1 0x188203
    (.node1 0x182203 (.node1 0xa202 (.node1 0xa202 (.node1 0x7180a205 .emp .emp) .emp) (.node1
    0x4a02104a307 .emp .emp)) (.node1 0x0 (.node1 0x1d0303 .emp .emp) (.node1 0x1280c6205 .emp
    .emp))) (.node1 0x901 (.node1 0x6302 (.node1 0x2501080510c230a (.node1 0x1280e211046409 .emp
    .emp) .emp) (.node1 0x4a031846407 .emp .emp)) (.node1 0x4302 (.node1 0x38c0210c2308 .emp .emp)
    (.node1 0x12810c305 .emp .emp)))))))) (.node1 0x4202 (.node1 0x86003 (.node1 0x4302 (.node1
    0x88203 (.node1 0x44103 (.node1 0x8844204 (.node1 0xb01 (.node1 0x210c2305 (.node1
    0x4a038844210c220b .emp .emp) .emp) (.node1 0x40086210c2309 .emp .emp)) (.node1 0x50c2304
    (.node1 0x100330c2307 (.node1 0x4046404 .emp .emp) .emp) (.node1 0x4a038044507 .emp .emp)))
    (.node1 0x2c8203 (.node1 0x14502 (.node1 0x1086204 (.node1 0x8010ca206 .emp .emp) .emp) (.node1
    0x12814a305 .emp .emp)) (.node1 0x14302 (.node1 0x4a0403 .emp .emp) (.node1 0x9408504 .emp
    .emp)))) (.node1 0x188203 (.node1 0xb01 (.node1 0x288303 (.node1 0x22102 (.node1 0x1c6008c6207
    .emp .emp) .emp) (.node1 0x40044108c6309 .emp .emp)) (.node1 0x1c6203 (.node1 0x200220888308
    .emp .emp) (.node1 0x10011046307 .emp .emp))) (.node1 0x16502 (.node1 0x601 (.node1 0x128142305
    (.node1 0x100218c6207 .emp .emp) .emp) (.node1 0x801986206 .emp .emp)) (.node1 0x0 (.node1
    0x200220884308 .emp .emp) (.node1 0x4a042080307 .emp .emp))))) (.node1 0x44103 (.node1 0x701
    (.node1 0xb01 (.node1 0x282303 (.node1 0x1086204 (.node1 0x4a042c04207 .emp .emp) .emp) (.node1
    0x1280e010884309 .emp .emp)) (.node1 0xa302 (.node1 0x10032084307 (.node1 0x38c0604 .emp .emp)
    .emp) (.node1 0x2501082606 .emp .emp))) (.node1 0x16202 (.node1 0xd01 (.node1 0x10011046307
    (.node1 0x128146305 .emp .emp) .emp) (.node1 0x1280e011086209 .emp .emp)) (.node1 0x4202 (.node1
    0x10011042207 .emp .emp) (.node1 0x12810b005 .emp .emp)))) (.node1 0x110882205 (.node1 0x2c2203
    (.node1 0x14202 (.node1 0x210c2205 (.node1 0x1280e211088209 .emp .emp) .emp) (.node1
    0x4a031888307 .emp .emp)) (.node1 0x0 (.node1 0x94071088a308 .emp .emp) (.node1 0x202303 .emp
    .emp))) (.node1 0xb01 (.node1 0x0 (.node1 0x2501c02210c230a (.node1 0x2502844306 .emp .emp)
    .emp) (.node1 0x801904306 .emp .emp)) (.node1 0x88303 (.node1 0x8010c6306 .emp .emp) (.node1
    0x4a021046307 .emp .emp)))))) (.node1 0x102403 (.node1 0x1c2303 (.node1 0x20102 (.node1 0x84503
    (.node1 0x401 (.node1 0x8302 (.node1 0x2501c42218c220a .emp .emp) .emp) (.node1 0x2004318c2308
    .emp .emp)) (.node1 0x4302 (.node1 0x2501c422088430a (.node1 0x8010c4506 .emp .emp) .emp)
    (.node1 0x128144505 .emp .emp))) (.node1 0x1c8203 (.node1 0xc502 (.node1 0x501 (.node1 0x1d0203
    .emp .emp) .emp) (.node1 0x71806305 .emp .emp)) (.node1 0x50c2204 (.node1 0x2004304 .emp .emp)
    (.node1 0x128084105 .emp .emp)))) (.node1 0x442203 (.node1 0x401 (.node1 0x188303 (.node1 0x2202
    (.node1 0x100408c6207 .emp .emp) .emp) (.node1 0x808c6305 .emp .emp)) (.node1 0x4502 (.node1
    0x4088304 .emp .emp) (.node1 0x10011042307 .emp .emp))) (.node1 0xe502 (.node1 0x22102 (.node1
    0x4a038844207 (.node1 0x940700844308 .emp .emp) .emp) (.node1 0x1280e211044309 .emp .emp))
    (.node1 0x30c2304 (.node1 0x4084304 .emp .emp) (.node1 0x4a031884307 .emp .emp))))) (.node1
    0xe202 (.node1 0x10c2204 (.node1 0x701 (.node1 0x10c2304 (.node1 0x501 (.node1 0x940630884208
    .emp .emp) .emp) (.node1 0x4a050884307 .emp .emp)) (.node1 0xa01 (.node1 0x40046208c6309 (.node1
    0x2008604 .emp .emp) .emp) (.node1 0x2501080906 .emp .emp))) (.node1 0x8202 (.node1 0x301
    (.node1 0x4a038042307 (.node1 0x200431086208 .emp .emp) .emp) (.node1 0x4a051086207 .emp .emp))
    (.node1 0xa202 (.node1 0x202203 .emp .emp) (.node1 0x25018c2206 .emp .emp)))) (.node1 0x1088204
    (.node1 0x102203 (.node1 0x86203 (.node1 0x8202 (.node1 0x801948206 .emp .emp) .emp) (.node1
    0x4a03804a307 .emp .emp)) (.node1 0x0 (.node1 0x400d0305 .emp .emp) (.node1 0x8008c4206 .emp
    .emp))) (.node1 0x701 (.node1 0x4302 (.node1 0x940a210c2308 (.node1 0x200220846408 .emp .emp)
    .emp) (.node1 0x200231046408 .emp .emp)) (.node1 0x4002 (.node1 0x1cc303 .emp .emp) (.node1
    0x4a02100c307 .emp .emp))))))) (.node1 0x201 (.node1 0x110882405 (.node1 0x11882305 (.node1
    0x301 (.node1 0x8202 (.node1 0x442203 (.node1 0x884304 (.node1 0x2008210c2208 .emp .emp) .emp)
    (.node1 0x10210c2306 .emp .emp)) (.node1 0x28c2304 (.node1 0x1c600884307 (.node1 0x10011044507
    .emp .emp) .emp) (.node1 0x10011884507 .emp .emp))) (.node1 0xc8203 (.node1 0x84503 (.node1
    0x44303 (.node1 0x20a203 .emp .emp) .emp) (.node1 0x128110305 .emp .emp)) (.node1 0x8302 (.node1
    0x40044105 .emp .emp) (.node1 0x701 .emp .emp)))) (.node1 0x101 (.node1 0x442203 (.node1
    0x1088304 (.node1 0x0 (.node1 0x2501c42208c620a .emp .emp) .emp) (.node1 0x2004308c6308 .emp
    .emp)) (.node1 0x401 (.node1 0x10021888307 .emp .emp) (.node1 0x206303 .emp .emp))) (.node1
    0x6502 (.node1 0x4002 (.node1 0x38c0204 (.node1 0x2502186206 .emp .emp) .emp) (.node1
    0xe30044306 .emp .emp)) (.node1 0x0 (.node1 0x10021884307 .emp .emp) (.node1 0x940420884308 .emp
    .emp))))) (.node1 0x8c4204 (.node1 0x82203 (.node1 0x301 (.node1 0x82303 (.node1 0x44303 (.node1
    0x12808410884209 .emp .emp) .emp) (.node1 0x4004620884309 .emp .emp)) (.node1 0x12302 (.node1
    0x1280e0108c6309 (.node1 0x4a038844607 .emp .emp) .emp) (.node1 0x1280c6605 .emp .emp))) (.node1
    0x8844204 (.node1 0x106203 (.node1 0x206303 (.node1 0x4004411086209 .emp .emp) .emp) (.node1
    0x4004621086209 .emp .emp)) (.node1 0x8846204 (.node1 0x8010c2206 .emp .emp) (.node1
    0x4a021042207 .emp .emp)))) (.node1 0x102203 (.node1 0x110882205 (.node1 0x4202 (.node1 0x884204
    (.node1 0x802088206 .emp .emp) .emp) (.node1 0x940420148308 .emp .emp)) (.node1 0x201 (.node1
    0x4010a305 .emp .emp) (.node1 0x2501c02206 .emp .emp))) (.node1 0x301 (.node1 0x2202 (.node1
    0x8008c4210c230a (.node1 0x2502104306 .emp .emp) .emp) (.node1 0x940700846408 .emp .emp))
    (.node1 0x0 (.node1 0x206303 .emp .emp) (.node1 0x25018c6306 .emp .emp)))))) (.node1 0x1088404
    (.node1 0xc8303 (.node1 0x46203 (.node1 0x20102 (.node1 0x801 (.node1 0x4002 (.node1
    0x128084030c2209 .emp .emp) .emp) (.node1 0x4a0430c2307 .emp .emp)) (.node1 0x8846304 (.node1
    0x10040884307 (.node1 0x204503 .emp .emp) .emp) (.node1 0x12810a505 .emp .emp))) (.node1 0x20102
    (.node1 0x4002 (.node1 0x100320c4007 (.node1 0x4a038046307 .emp .emp) .emp) (.node1 0x40106305
    .emp .emp)) (.node1 0x28c2204 (.node1 0x801 .emp .emp) (.node1 0x9406304 .emp .emp)))) (.node1
    0x401 (.node1 0x801 (.node1 0x86003 (.node1 0x84303 (.node1 0xe30088206 .emp .emp) .emp) (.node1
    0x940420888308 .emp .emp)) (.node1 0x901 (.node1 0x7180a305 .emp .emp) (.node1 0x8010c2306 .emp
    .emp))) (.node1 0x20102 (.node1 0x0 (.node1 0x2008204 (.node1 0x200231044308 .emp .emp) .emp)
    (.node1 0x802044306 .emp .emp)) (.node1 0x6302 (.node1 0x10011046307 .emp .emp) (.node1
    0x940420144308 .emp .emp))))) (.node1 0x6502 (.node1 0x8203 (.node1 0x101 (.node1 0x1c2303
    (.node1 0x4002 (.node1 0x12808402084209 .emp .emp) .emp) (.node1 0x4a042084307 .emp .emp))
    (.node1 0x1086204 (.node1 0x4a0508c6307 (.node1 0x2006904 .emp .emp) .emp) (.node1 0x100320c4007
    .emp .emp))) (.node1 0x10202 (.node1 0x442403 (.node1 0x10011882307 (.node1 0x81086205 .emp
    .emp) .emp) (.node1 0x2002310c6208 .emp .emp)) (.node1 0x12202 (.node1 0x100320c4007 .emp .emp)
    (.node1 0x4a021008207 .emp .emp)))) (.node1 0x20102 (.node1 0x202203 (.node1 0xe202 (.node1
    0x4002 (.node1 0x1001104a207 .emp .emp) .emp) (.node1 0x1001188a307 .emp .emp)) (.node1 0x1001
    (.node1 0x2006504 .emp .emp) (.node1 0x940a204 .emp .emp))) (.node1 0x101 (.node1 0xa302 (.node1
    0x40046218c2309 (.node1 0x10021846407 .emp .emp) .emp) (.node1 0x2502846406 .emp .emp)) (.node1
    0x6302 (.node1 0x800882210c230a .emp .emp) (.node1 0x38c0210c2208 .emp .emp))))))))) (.node1
    0x44103 (.node1 0x201 (.node1 0x601 (.node1 0x301 (.node1 0x701 (.node1 0x20102 (.node1 0x4202
    (.node1 0xa01 (.node1 0x10c2304 (.node1 0x2501082210c220a .emp .emp) .emp) (.node1
    0x8008c4210c230a .emp .emp)) (.node1 0x6202 (.node1 0x128084030c2309 (.node1 0x2502846406 .emp
    .emp) .emp) (.node1 0x71804505 .emp .emp))) (.node1 0x288203 (.node1 0x502 (.node1 0x86203
    (.node1 0x1001188a207 .emp .emp) .emp) (.node1 0x4010a305 .emp .emp)) (.node1 0x302 (.node1
    0x100303 .emp .emp) (.node1 0x2006504 .emp .emp)))) (.node1 0xc8203 (.node1 0xa01 (.node1 0x8303
    (.node1 0x0 (.node1 0x940858846208 .emp .emp) .emp) (.node1 0x1280e0108c6309 .emp .emp)) (.node1
    0x186203 (.node1 0x940700888308 .emp .emp) (.node1 0x4a038046307 .emp .emp))) (.node1 0x14502
    (.node1 0x4502 (.node1 0x40102305 (.node1 0x2002310c6208 .emp .emp) .emp) (.node1 0x940420186208
    .emp .emp)) (.node1 0x6302 (.node1 0x940700884308 .emp .emp) (.node1 0x100320c4007 .emp
    .emp))))) (.node1 0x20102 (.node1 0x401 (.node1 0xa01 (.node1 0x42303 (.node1 0x86203 (.node1
    0x730c2205 .emp .emp) .emp) (.node1 0x1c600884307 .emp .emp)) (.node1 0x88303 (.node1
    0x12808402084309 (.node1 0x12810a505 .emp .emp) .emp) (.node1 0x800882606 .emp .emp))) (.node1
    0x14202 (.node1 0xa01 (.node1 0x4a038046307 (.node1 0x40106305 .emp .emp) .emp) (.node1
    0x1c601086207 .emp .emp)) (.node1 0x18202 (.node1 0x4a038042207 .emp .emp) (.node1 0x801 .emp
    .emp)))) (.node1 0x82203 (.node1 0x282203 (.node1 0x2202 (.node1 0x10c2204 (.node1
    0x940420888208 .emp .emp) .emp) (.node1 0x10021888307 .emp .emp)) (.node1 0x6302 (.node1
    0x4a02104a307 .emp .emp) (.node1 0x128142305 .emp .emp))) (.node1 0xa01 (.node1 0x0 (.node1
    0x38c0210c2308 (.node1 0x802044306 .emp .emp) .emp) (.node1 0x940420104308 .emp .emp)) (.node1
    0x8302 (.node1 0x10011886307 .emp .emp) (.node1 0x10011046307 .emp .emp)))))) (.node1 0x10c2404
    (.node1 0x102303 (.node1 0x101 (.node1 0x4502 (.node1 0x4302 (.node1 0x8c6304 (.node1
    0x2501080510c220a .emp .emp) .emp) (.node1 0x40046218c2309 .emp .emp)) (.node1 0x18302 (.node1
    0x12808410884309 (.node1 0x10011884507 .emp .emp) .emp) (.node1 0x40104505 .emp .emp))) (.node1
    0x188203 (.node1 0xa502 (.node1 0x46403 (.node1 0x128110205 .emp .emp) .emp) (.node1
    0x4a042080307 .emp .emp)) (.node1 0xe302 (.node1 0x40046205 .emp .emp) (.node1 0x40044105 .emp
    .emp)))) (.node1 0x201 (.node1 0x4302 (.node1 0x148303 (.node1 0x1001 (.node1 0x9406308c6208
    .emp .emp) .emp) (.node1 0x4a0508c6307 .emp .emp)) (.node1 0x501 (.node1 0x2502888306 .emp .emp)
    (.node1 0x4a038042307 .emp .emp))) (.node1 0xc502 (.node1 0x0 (.node1 0x2501082206 (.node1
    0xe30044306 .emp .emp) .emp) (.node1 0x940420844308 .emp .emp)) (.node1 0x210c2305 (.node1
    0x2502884306 .emp .emp) (.node1 0x10021884307 .emp .emp))))) (.node1 0x8202 (.node1 0xc2203
    (.node1 0x601 (.node1 0xc2303 (.node1 0x46403 (.node1 0x200430884208 .emp .emp) .emp) (.node1
    0x10040884307 .emp .emp)) (.node1 0x6302 (.node1 0x2501c42208c630a (.node1 0x1280c6605 .emp
    .emp) .emp) (.node1 0x10602 .emp .emp))) (.node1 0x86203 (.node1 0x1c6203 (.node1 0x71802305
    (.node1 0x4004621086209 .emp .emp) .emp) (.node1 0x10041086207 .emp .emp)) (.node1 0x88203
    (.node1 0x128142205 .emp .emp) (.node1 0x8010c2206 .emp .emp)))) (.node1 0x88203 (.node1
    0x10c2204 (.node1 0x6202 (.node1 0x8c6204 (.node1 0x940420148208 .emp .emp) .emp) (.node1
    0x7180a305 .emp .emp)) (.node1 0x0 (.node1 0x4a021010307 .emp .emp) (.node1 0x4a038844207 .emp
    .emp))) (.node1 0x601 (.node1 0x14302 (.node1 0x2008210c2308 (.node1 0x940700846408 .emp .emp)
    .emp) (.node1 0x1280e211046409 .emp .emp)) (.node1 0x2202 (.node1 0x12810c305 .emp .emp) (.node1
    0x206303 .emp .emp))))))) (.node1 0x44103 (.node1 0x82403 (.node1 0x110882305 (.node1 0x4202
    (.node1 0x86203 (.node1 0x201 (.node1 0x404303 (.node1 0x1280c6210c2209 .emp .emp) .emp) (.node1
    0x940a210c2308 .emp .emp)) (.node1 0x20c2304 (.node1 0x4a042c04307 (.node1 0x4a038044507 .emp
    .emp) .emp) (.node1 0x940710884508 .emp .emp))) (.node1 0x1088204 (.node1 0x4502 (.node1 0x20302
    (.node1 0x12814a205 .emp .emp) .emp) (.node1 0x400d0305 .emp .emp)) (.node1 0x6302 (.node1
    0x1280e0105 .emp .emp) (.node1 0x4a0403 .emp .emp)))) (.node1 0x86003 (.node1 0x201 (.node1
    0x88303 (.node1 0x201 (.node1 0x128084108c6209 .emp .emp) .emp) (.node1 0x40046208c6309 .emp
    .emp)) (.node1 0x44303 (.node1 0x200231088308 .emp .emp) (.node1 0x128146305 .emp .emp)))
    (.node1 0x84503 (.node1 0x901 (.node1 0x400c8305 (.node1 0x801986206 .emp .emp) .emp) (.node1
    0x2502160306 .emp .emp)) (.node1 0x2302 (.node1 0x200231084308 .emp .emp) (.node1 0x200220884308
    .emp .emp))))) (.node1 0x8844204 (.node1 0x42203 (.node1 0x4202 (.node1 0x3c2303 (.node1 0x20302
    (.node1 0x4004410884209 .emp .emp) .emp) (.node1 0x2501c422088430a .emp .emp)) (.node1 0x10302
    (.node1 0x1c6008c6307 (.node1 0x2501082606 .emp .emp) .emp) (.node1 0x40086605 .emp .emp)))
    (.node1 0x4202 (.node1 0x1086204 (.node1 0x128146305 (.node1 0x1280e011086209 .emp .emp) .emp)
    (.node1 0x2501c422108620a .emp .emp)) (.node1 0x6202 (.node1 0x10011882207 .emp .emp) (.node1
    0x10011042207 .emp .emp)))) (.node1 0x10c2204 (.node1 0x82203 (.node1 0x1e202 (.node1 0x404203
    (.node1 0x4a031888207 .emp .emp) .emp) (.node1 0x4088304 .emp .emp)) (.node1 0x0 (.node1
    0x25018ca306 .emp .emp) (.node1 0x38c0204 .emp .emp))) (.node1 0x4202 (.node1 0x1001 (.node1
    0x4a038844210c230b (.node1 0x801904306 .emp .emp) .emp) (.node1 0xe30046406 .emp .emp)) (.node1
    0x0 (.node1 0x128146305 .emp .emp) (.node1 0x8010c6306 .emp .emp)))))) (.node1 0x88403 (.node1
    0x1088304 (.node1 0x442203 (.node1 0x86003 (.node1 0x701 (.node1 0x10302 (.node1 0x9406318c2208
    .emp .emp) .emp) (.node1 0x100330c2307 .emp .emp)) (.node1 0x6302 (.node1 0x940630884308 (.node1
    0x128144505 .emp .emp) .emp) (.node1 0x400ca505 .emp .emp))) (.node1 0x86003 (.node1 0x12502
    (.node1 0x901 (.node1 0x71806305 .emp .emp) .emp) (.node1 0x4a021046307 .emp .emp)) (.node1
    0x20c2204 (.node1 0x4a0503 .emp .emp) (.node1 0x2004304 .emp .emp)))) (.node1 0x4302 (.node1
    0x701 (.node1 0x248303 (.node1 0x4302 (.node1 0x128084020c6209 .emp .emp) .emp) (.node1
    0x200220888308 .emp .emp)) (.node1 0x801 (.node1 0x2502148306 .emp .emp) (.node1 0x10011882307
    .emp .emp))) (.node1 0x86003 (.node1 0x201 (.node1 0x1280c6205 (.node1 0x1280e211044309 .emp
    .emp) .emp) (.node1 0x4a031844307 .emp .emp)) (.node1 0x884304 (.node1 0x4a038046307 .emp .emp)
    (.node1 0x4084304 .emp .emp))))) (.node1 0x84503 (.node1 0x4202 (.node1 0x86003 (.node1 0x182303
    (.node1 0x901 (.node1 0x80884205 .emp .emp) .emp) (.node1 0x10032084307 .emp .emp)) (.node1
    0x86203 (.node1 0x100408c6307 (.node1 0x2501080906 .emp .emp) .emp) (.node1 0xe902 .emp .emp)))
    (.node1 0xe202 (.node1 0x401 (.node1 0x940710882308 (.node1 0x4a051086207 .emp .emp) .emp)
    (.node1 0x1280e2110c6209 .emp .emp)) (.node1 0x10202 (.node1 0x128108205 .emp .emp) (.node1
    0x202203 .emp .emp)))) (.node1 0x86003 (.node1 0x1c2203 (.node1 0xc202 (.node1 0x10202 (.node1
    0x4a03804a207 .emp .emp) .emp) (.node1 0x94071088a308 .emp .emp)) (.node1 0x0 (.node1
    0x2501080506 .emp .emp) (.node1 0x2008204 .emp .emp))) (.node1 0x86003 (.node1 0x8302 (.node1
    0x2501c42218c230a (.node1 0x200231046408 .emp .emp) .emp) (.node1 0x802046406 .emp .emp))
    (.node1 0x84303 (.node1 0x2501c02210c230a .emp .emp) (.node1 0x1cc303 .emp .emp)))))))) (.node1
    0x88203 (.node1 0x101 (.node1 0x401 (.node1 0x42303 (.node1 0x1 (.node1 0x8c4204 (.node1 0xc01
    (.node1 0x30c2304 (.node1 0x8008c4210c220a .emp .emp) .emp) (.node1 0x1280c6210c2309 .emp .emp))
    (.node1 0x10c2304 (.node1 0x4a0430c2307 (.node1 0x940420106408 .emp .emp) .emp) (.node1
    0x10011044507 .emp .emp))) (.node1 0x388203 (.node1 0x16502 (.node1 0x186203 (.node1
    0x25018ca206 .emp .emp) .emp) (.node1 0x20a303 .emp .emp)) (.node1 0x4302 (.node1 0x701 .emp
    .emp) (.node1 0x128084005 .emp .emp)))) (.node1 0x301 (.node1 0xc01 (.node1 0x2c8303 (.node1
    0x2302 (.node1 0x1280e0108c6209 .emp .emp) .emp) (.node1 0x128084108c6309 .emp .emp)) (.node1
    0x301 (.node1 0x940420888308 .emp .emp) (.node1 0x4a021046307 .emp .emp))) (.node1 0x1c502
    (.node1 0x701 (.node1 0x202303 (.node1 0x4a0318c6207 .emp .emp) .emp) (.node1 0x2502186206 .emp
    .emp)) (.node1 0x22102 (.node1 0x940420884308 .emp .emp) (.node1 0xe30084306 .emp .emp)))))
    (.node1 0x2202 (.node1 0x1 (.node1 0xe01 (.node1 0x2c2303 (.node1 0x186203 (.node1 0x1c600884207
    .emp .emp) .emp) (.node1 0x4004410884309 .emp .emp)) (.node1 0xc302 (.node1 0x4a042084307
    (.node1 0x2501c02606 .emp .emp) .emp) (.node1 0x4a038844607 .emp .emp))) (.node1 0x18202 (.node1
    0x286203 (.node1 0x4a021046307 (.node1 0x206303 .emp .emp) .emp) (.node1 0x4004411086209 .emp
    .emp)) (.node1 0x404203 (.node1 0x4a021042207 .emp .emp) (.node1 0x71802205 .emp .emp))))
    (.node1 0x11882205 (.node1 0x302203 (.node1 0x16202 (.node1 0x30c2204 (.node1 0x200231088208
    .emp .emp) .emp) (.node1 0x802088306 .emp .emp)) (.node1 0x22102 (.node1 0x1001188a307 .emp
    .emp) (.node1 0x4a021008307 .emp .emp))) (.node1 0xe01 (.node1 0x0 (.node1 0x800882210c230a
    (.node1 0x4044304 .emp .emp) .emp) (.node1 0x2502104306 .emp .emp)) (.node1 0xa302 (.node1
    0x25018c6306 .emp .emp) (.node1 0x940710886308 .emp .emp)))))) (.node1 0x1c2403 (.node1 0x8303
    (.node1 0x44103 (.node1 0x6502 (.node1 0x501 (.node1 0x88303 (.node1 0x40046218c2209 .emp .emp)
    .emp) (.node1 0x9406318c2308 .emp .emp)) (.node1 0x404303 (.node1 0x4004620884309 (.node1
    0x25018c4506 .emp .emp) .emp) (.node1 0x204503 .emp .emp))) (.node1 0x208203 (.node1 0xe502
    (.node1 0x4502 (.node1 0x100320c4007 .emp .emp) .emp) (.node1 0x4a038046307 .emp .emp)) (.node1
    0x10c2204 (.node1 0x9406304 .emp .emp) (.node1 0x2501c42206 .emp .emp)))) (.node1 0x46203
    (.node1 0x501 (.node1 0x1c8303 (.node1 0x4002 (.node1 0x4a0508c6207 .emp .emp) .emp) (.node1
    0xe30088306 .emp .emp)) (.node1 0x601 (.node1 0x940420148308 .emp .emp) (.node1 0x4a021042307
    .emp .emp))) (.node1 0x10502 (.node1 0x2302 (.node1 0x8008c4206 (.node1 0x200220844308 .emp
    .emp) .emp) (.node1 0x200231044308 .emp .emp)) (.node1 0x4302 (.node1 0x940420144308 .emp .emp)
    (.node1 0x802084306 .emp .emp))))) (.node1 0x502 (.node1 0x102203 (.node1 0x801 (.node1 0x102303
    (.node1 0x4502 (.node1 0x10040884207 .emp .emp) .emp) (.node1 0x80884305 .emp .emp)) (.node1
    0xd01 (.node1 0x2004308c6308 (.node1 0x940a604 .emp .emp) .emp) (.node1 0x2006904 .emp .emp)))
    (.node1 0xa202 (.node1 0x20302 (.node1 0x10011042307 (.node1 0x940631086208 .emp .emp) .emp)
    (.node1 0x81086205 .emp .emp)) (.node1 0xc202 (.node1 0x4a021008207 .emp .emp) (.node1
    0x40102205 .emp .emp)))) (.node1 0xc8203 (.node1 0x142203 (.node1 0x8202 (.node1 0x88203 (.node1
    0x2502148206 .emp .emp) .emp) (.node1 0x1001104a307 .emp .emp)) (.node1 0x0 (.node1 0x128110305
    .emp .emp) (.node1 0x40086205 .emp .emp))) (.node1 0x801 (.node1 0x84303 (.node1 0x10210c2306
    (.node1 0x940420846408 .emp .emp) .emp) (.node1 0x10021846407 .emp .emp)) (.node1 0x302 (.node1
    0x128084020c6209 .emp .emp) (.node1 0x400cc305 .emp .emp))))))) (.node1 0x442203 (.node1
    0x11882405 (.node1 0xc2303 (.node1 0x601 (.node1 0xe202 (.node1 0x46203 (.node1 0x6302 (.node1
    0x940a210c2208 .emp .emp) .emp) (.node1 0x2501080510c230a .emp .emp)) (.node1 0x30c2304 (.node1
    0x1280e010884309 (.node1 0x4a021044507 .emp .emp) .emp) (.node1 0x8010c4506 .emp .emp))) (.node1
    0x108203 (.node1 0x6502 (.node1 0x401 (.node1 0x4a021010207 .emp .emp) .emp) (.node1 0x1d0303
    .emp .emp)) (.node1 0xa302 (.node1 0x128084105 .emp .emp) (.node1 0x1c6003 .emp .emp)))) (.node1
    0x20102 (.node1 0x46203 (.node1 0xc8303 (.node1 0x0 (.node1 0x40046208c6209 .emp .emp) .emp)
    (.node1 0x9406308c6308 .emp .emp)) (.node1 0x442403 (.node1 0x4a031888307 .emp .emp) (.node1
    0x2502162106 .emp .emp))) (.node1 0x8502 (.node1 0x302 (.node1 0x2501c02206 (.node1 0x3986204
    .emp .emp) .emp) (.node1 0x940700844308 .emp .emp)) (.node1 0x201 (.node1 0x4a031884307 .emp
    .emp) (.node1 0x1280e211084309 .emp .emp))))) (.node1 0x6202 (.node1 0x110882205 (.node1 0x401
    (.node1 0x110882305 (.node1 0x401 (.node1 0x2501c422088420a .emp .emp) .emp) (.node1
    0x200430884308 .emp .emp)) (.node1 0x4002 (.node1 0x40044108c6309 (.node1 0x8008c4606 .emp .emp)
    .emp) (.node1 0x2008604 .emp .emp))) (.node1 0x8c4204 (.node1 0x146203 (.node1 0x2502162106
    (.node1 0x12808411086209 .emp .emp) .emp) (.node1 0x200431086208 .emp .emp)) (.node1 0x8c6204
    (.node1 0x25018c2206 .emp .emp) (.node1 0x940710882208 .emp .emp)))) (.node1 0x1c2203 (.node1
    0x11882205 (.node1 0x8844204 (.node1 0x6202 (.node1 0x2502888206 .emp .emp) .emp) (.node1
    0x801948306 .emp .emp)) (.node1 0x0 (.node1 0x12814a305 .emp .emp) (.node1 0x800882206 .emp
    .emp))) (.node1 0x401 (.node1 0x4002 (.node1 0x40086210c2309 (.node1 0x4a042c42407 .emp .emp)
    .emp) (.node1 0x200220846408 .emp .emp)) (.node1 0x0 (.node1 0x4a02100c307 .emp .emp) (.node1
    0x40106305 .emp .emp)))))) (.node1 0xc8403 (.node1 0x188303 (.node1 0x301 (.node1 0x44103
    (.node1 0x901 (.node1 0x302 (.node1 0x100330c2207 .emp .emp) .emp) (.node1 0x730c2305 .emp
    .emp)) (.node1 0x8c6304 (.node1 0x4a050884307 (.node1 0x4a02100a507 .emp .emp) .emp) (.node1
    0x38c0604 .emp .emp))) (.node1 0x44103 (.node1 0x302 (.node1 0x4a042080307 (.node1 0x10011046307
    .emp .emp) .emp) (.node1 0x128146305 .emp .emp)) (.node1 0x30c2204 (.node1 0x12810b005 .emp
    .emp) (.node1 0x100403 .emp .emp)))) (.node1 0x701 (.node1 0x901 (.node1 0x20102 (.node1 0x6302
    (.node1 0x940700888208 .emp .emp) .emp) (.node1 0x1280e211088309 .emp .emp)) (.node1 0x4002
    (.node1 0x4a03804a307 .emp .emp) (.node1 0x25018c2306 .emp .emp))) (.node1 0x44103 (.node1 0x0
    (.node1 0x940a204 (.node1 0x10021844307 .emp .emp) .emp) (.node1 0x2502844306 .emp .emp))
    (.node1 0x8846304 (.node1 0x4a021046307 .emp .emp) (.node1 0x71806305 .emp .emp))))) (.node1
    0xc502 (.node1 0x88203 (.node1 0x20102 (.node1 0x202303 (.node1 0x302 (.node1 0x10032084207 .emp
    .emp) .emp) (.node1 0x940858846308 .emp .emp)) (.node1 0x106203 (.node1 0x808c6305 (.node1
    0x9408904 .emp .emp) .emp) (.node1 0x4a042080307 .emp .emp))) (.node1 0x12202 (.node1 0x46403
    (.node1 0x8010c2306 (.node1 0x12808402886209 .emp .emp) .emp) (.node1 0x100218c6207 .emp .emp))
    (.node1 0x4002 (.node1 0x4a042080307 .emp .emp) (.node1 0x400c8205 .emp .emp)))) (.node1 0x44103
    (.node1 0x242203 (.node1 0x10202 (.node1 0x302 (.node1 0x4a02104a207 .emp .emp) .emp) (.node1
    0x8010ca306 .emp .emp)) (.node1 0x2202 (.node1 0x9408504 .emp .emp) (.node1 0x10202 .emp .emp)))
    (.node1 0x20102 (.node1 0xc302 (.node1 0x2004318c2308 (.node1 0x4a031846407 .emp .emp) .emp)
    (.node1 0x4046404 .emp .emp)) (.node1 0xc302 (.node1 0x2501082210c230a .emp .emp) (.node1
    0x2501c02210c220a .emp .emp))))))))))
noncomputable def soutTbl : NatTbl :=
    (.node1 0x80006b0001 (.node1 0x200000011 (.node1 0x200200021 (.node1 0x2000200025 (.node1
    0x200700081 (.node1 0x201100111 (.node1 0x202200221 (.node1 0x803200383 (.node1 0x206800681
    (.node1 0x200d200d25 (.node1 0x2001cf01cf9 .emp .emp) (.node1 0x234503461 .emp .emp)) (.node1
    0x2015b01595 (.node1 0x224e024f1 .emp .emp) (.node1 0x244404451 .emp .emp))) (.node1 0x20ad00ad1
    (.node1 0x2011601175 (.node1 0x221402151 .emp .emp) (.node1 0x23c403c51 .emp .emp)) (.node1
    0x21a0019f1 (.node1 0x22c502c61 .emp .emp) (.node1 0x2049004765 .emp .emp)))) (.node1
    0x2068b0521 (.node1 0x2008a008a5 (.node1 0x20f700f41 (.node1 0x21f301f11 .emp .emp) (.node1
    0x238403851 .emp .emp)) (.node1 0x217d017d1 (.node1 0x228502861 .emp .emp) (.node1 0x2043204385
    .emp .emp))) (.node1 0x2000b300b19 (.node1 0x213901391 (.node1 0x223a02391 .emp .emp) (.node1
    0x240004051 .emp .emp)) (.node1 0x21c601c31 (.node1 0x230003061 .emp .emp) .emp)))) (.node1
    0x203500331 (.node1 0x204d004b1 (.node1 0x2077007a1 (.node1 0x200e300e35 (.node1 0x201de01df5
    .emp .emp) (.node1 0x236403651 .emp .emp)) (.node1 0x216b016b1 (.node1 0x226502661 .emp .emp)
    (.node1 0x2041c04185 .emp .emp))) (.node1 0x80bd00be3 (.node1 0x2012701275 (.node1 0x222902271
    .emp .emp) (.node1 0x23e403e51 .emp .emp)) (.node1 0x21b101b11 (.node1 0x22e502e61 .emp .emp)
    (.node1 0x2049704985 .emp .emp)))) (.node1 0x206300631 (.node1 0x2080c3b09c1 (.node1 0x210501061
    (.node1 0x220302031 .emp .emp) (.node1 0x203a403a55 .emp .emp)) (.node1 0x2018e018e5 (.node1
    0x22a202a71 .emp .emp) (.node1 0x2045504565 .emp .emp))) (.node1 0x2000c200c29 (.node1
    0x214c01491 (.node1 0x823d023e3 .emp .emp) (.node1 0x242804251 .emp .emp)) (.node1 0x81d401d43
    (.node1 0x232503261 .emp .emp) .emp))))) (.node1 0x2001a00185 (.node1 0x202c002b1 (.node1
    0x2004100415 (.node1 0x207300711 (.node1 0x200da00da5 (.node1 0x2001db01d89 .emp .emp) (.node1
    0x235403551 .emp .emp)) (.node1 0x2016101625 (.node1 0x22be52561 .emp .emp) (.node1 0x2040204085
    .emp .emp))) (.node1 0x80b500b63 (.node1 0x2011e011f5 (.node1 0x2021d021e5 .emp .emp) (.node1
    0x23d403d51 .emp .emp)) (.node1 0x21a801a81 (.node1 0x22d502d61 .emp .emp) (.node1 0x2048704885
    .emp .emp)))) (.node1 0x205a005b1 (.node1 0x209400941 (.node1 0x20ff00fd1 (.node1 0x21f901fa1
    .emp .emp) (.node1 0x239403951 .emp .emp)) (.node1 0x2018601855 (.node1 0x229502961 .emp .emp)
    (.node1 0x2044704485 .emp .emp))) (.node1 0x2000b900ba9 (.node1 0x214301411 (.node1 0x2023402355
    .emp .emp) (.node1 0x241404151 .emp .emp)) (.node1 0x81cd01cb3 (.node1 0x231a03161 .emp .emp)
    .emp)))) (.node1 0x203e003c1 (.node1 0x2004700495 (.node1 0x2008100825 (.node1 0x200e000eb5
    (.node1 0x21e901e81 .emp .emp) (.node1 0x237403751 .emp .emp)) (.node1 0x217301731 (.node1
    0x227a02761 .emp .emp) (.node1 0x2042704285 .emp .emp))) (.node1 0x80c600c63 (.node1 0x213001301
    (.node1 0x223102301 .emp .emp) (.node1 0x23f403f51 .emp .emp)) (.node1 0x21ba01ba1 (.node1
    0x22f002f61 .emp .emp) .emp))) (.node1 0x20055005d5 (.node1 0x20a700a51 (.node1 0x210d010e1
    (.node1 0x220b020c1 .emp .emp) (.node1 0x23b403b51 .emp .emp)) (.node1 0x819601973 (.node1
    0x22b602b71 .emp .emp) (.node1 0x2046504665 .emp .emp))) (.node1 0x2000ca00ca9 (.node1
    0x2015001515 (.node1 0x2024502455 .emp .emp) (.node1 0x243004351 .emp .emp)) (.node1 0x81dc01dc3
    (.node1 0x233503361 .emp .emp) .emp)))))) (.node1 0x200c000c1 (.node1 0x2001400145 (.node1
    0x202700271 (.node1 0x803e003c3 (.node1 0x2065006d1 (.node1 0x200d600d65 (.node1 0x2001d401d49
    .emp .emp) (.node1 0x834c034d3 .emp .emp)) (.node1 0x2015d015e5 (.node1 0x2024d024e5 .emp .emp)
    (.node1 0x203ff04005 .emp .emp))) (.node1 0x80b300b13 (.node1 0x2011a011b5 (.node1 0x221902191
    .emp .emp) (.node1 0x23cc03cd1 .emp .emp)) (.node1 0x21a301a41 (.node1 0x22eaa2ce1 .emp .emp)
    (.node1 0x2047a047f5 .emp .emp)))) (.node1 0x205600571 (.node1 0x209000901 (.node1 0x20fb00f81
    (.node1 0x21f501f51 .emp .emp) (.node1 0x238c038d1 .emp .emp)) (.node1 0x2018701815 (.node1
    0x228d028e1 .emp .emp) (.node1 0x2043f04405 .emp .emp))) (.node1 0x2000b500b69 (.node1
    0x2131013d1 (.node1 0x2023102305 .emp .emp) (.node1 0x240a040d1 .emp .emp)) (.node1 0x21c701c71
    (.node1 0x230d030e1 .emp .emp) .emp)))) (.node1 0x203200381 (.node1 0x2051004f1 (.node1
    0x2108800880 (.node1 0x200e700e75 (.node1 0x101edc1e36 .emp .emp) (.node1 0x2368036d1 .emp
    .emp)) (.node1 0x2170b16f1 (.node1 0x226d026e1 .emp .emp) (.node1 0x2043a04205 .emp .emp)))
    (.node1 0x80c200c23 (.node1 0x2012b012b5 (.node1 0x222d022c1 .emp .emp) (.node1 0x23e703ed1 .emp
    .emp)) (.node1 0x21b601b61 (.node1 0x22ed02ee1 .emp .emp) .emp))) (.node1 0x2005800585 (.node1
    0x20a100a11 (.node1 0x2109010a1 (.node1 0x220702081 .emp .emp) (.node1 0x23b103ad1 .emp .emp))
    (.node1 0x2019201925 (.node1 0x22ae02af1 .emp .emp) (.node1 0x20458045e5 .emp .emp))) (.node1
    0x2000c600c69 (.node1 0x814d014e3 (.node1 0x2024102415 .emp .emp) (.node1 0x2449042d1 .emp
    .emp)) (.node1 0x81db01d83 (.node1 0x2331032e1 .emp .emp) .emp))))) (.node1 0x2001d001d5 (.node1
    0x103be02f3 (.node1 0x204500461 (.node1 0x207500751 (.node1 0x200de00de5 (.node1 0x2001dc01dc9
    .emp .emp) (.node1 0x235c035d1 .emp .emp)) (.node1 0x2016601675 (.node1 0x225e025f1 .emp .emp)
    (.node1 0x2040f04105 .emp .emp))) (.node1 0x80b900ba3 (.node1 0x2012301235 (.node1 0x222402231
    .emp .emp) (.node1 0x23d703dd1 .emp .emp)) (.node1 0x21ad01ac1 (.node1 0x22dd02de1 .emp .emp)
    (.node1 0x2048f04905 .emp .emp)))) (.node1 0x2061005f1 (.node1 0x209800981 (.node1 0x210301011
    (.node1 0x21fe01fe1 .emp .emp) (.node1 0x23b3839d5 .emp .emp)) (.node1 0x2018b01895 (.node1
    0x22bb029f1 .emp .emp) (.node1 0x844f04503 .emp .emp))) (.node1 0x2000bd00be9 (.node1
    0x214801451 (.node1 0x2023a02395 .emp .emp) (.node1 0x2417041d1 .emp .emp)) (.node1 0x81cf01cf3
    (.node1 0x2337031e1 .emp .emp) .emp)))) (.node1 0x803500333 (.node1 0x2004f004e5 (.node1
    0x2008500865 (.node1 0x20f200f01 (.node1 0x21ed01ed1 .emp .emp) (.node1 0x237c037d1 .emp .emp))
    (.node1 0x217901791 (.node1 0x834f327e1 .emp .emp) (.node1 0x2042f04305 .emp .emp))) (.node1
    0x80ca00ca3 (.node1 0x213401341 (.node1 0x223402351 .emp .emp) (.node1 0x241003fd1 .emp .emp))
    (.node1 0x21be01be1 (.node1 0x22fd02fe1 .emp .emp) .emp))) (.node1 0x2006100615 (.node1
    0x20a900a91 (.node1 0x2011401125 (.node1 0x221102101 .emp .emp) (.node1 0x23bc03bd1 .emp .emp))
    (.node1 0x21a1019b1 (.node1 0x229802994 .emp .emp) (.node1 0x20472046e5 .emp .emp))) (.node1
    0x210e400e30 (.node1 0x2016711555 (.node1 0x2024a024a5 .emp .emp) (.node1 0x243c043d1 .emp
    .emp)) (.node1 0x2001cd01cb9 (.node1 0x2342033e1 .emp .emp) .emp))))))) (.node1 0x200500051
    (.node1 0x200c000a1 (.node1 0x201200201 (.node1 0x202400251 (.node1 0x8033003a3 (.node1
    0x206c006b1 (.node1 0x200d400d45 (.node1 0x2001d301d19 .emp .emp) (.node1 0x834803493 .emp
    .emp)) (.node1 0x2015b015b5 (.node1 0x225202531 .emp .emp) (.node1 0x244804491 .emp .emp)))
    (.node1 0x80af00af3 (.node1 0x2011901195 (.node1 0x221902171 .emp .emp) (.node1 0x23c803c91 .emp
    .emp)) (.node1 0x21a101a11 (.node1 0x22c902ca1 .emp .emp) (.node1 0x20479047a5 .emp .emp))))
    (.node1 0x205400541 (.node1 0x2008c008d5 (.node1 0x20f600f61 (.node1 0x21f301f31 .emp .emp)
    (.node1 0x238803891 .emp .emp)) (.node1 0x217c017f1 (.node1 0x2289028a1 .emp .emp) (.node1
    0x2043b043c5 .emp .emp))) (.node1 0x2000b300b39 (.node1 0x213a013b1 (.node1 0x223b023b1 .emp
    .emp) (.node1 0x240c04091 .emp .emp)) (.node1 0x21c501c51 (.node1 0x2309030a1 .emp .emp)
    .emp)))) (.node1 0x203600361 (.node1 0x204d004d1 (.node1 0x1088e07c3 (.node1 0x200df00e55
    (.node1 0x21e101e11 .emp .emp) (.node1 0x236c03691 .emp .emp)) (.node1 0x216e516d1 (.node1
    0x2269026a1 .emp .emp) (.node1 0x2041b041c5 .emp .emp))) (.node1 0x80c200c03 (.node1
    0x2012c01295 (.node1 0x222902291 .emp .emp) (.node1 0x23e803e91 .emp .emp)) (.node1 0x21b501b41
    (.node1 0x22e402ea1 .emp .emp) (.node1 0x20496049c5 .emp .emp)))) (.node1 0x2005700555 (.node1
    0x209e009f1 (.node1 0x210801081 (.node1 0x220502051 .emp .emp) (.node1 0x23a803a91 .emp .emp))
    (.node1 0x2019301905 (.node1 0x22aa02ab1 .emp .emp) (.node1 0x20459045a5 .emp .emp))) (.node1
    0x2000c700c49 (.node1 0x214b014b1 (.node1 0x2124602460 .emp .emp) (.node1 0x242404291 .emp
    .emp)) (.node1 0x81d601d63 (.node1 0x2346032a1 .emp .emp) .emp))))) (.node1 0x2001a001a5 (.node1
    0x202d002d1 (.node1 0x204400441 (.node1 0x207400731 (.node1 0x200dc00dc5 (.node1 0x2001da01da9
    .emp .emp) (.node1 0x235803591 .emp .emp)) (.node1 0x2015101645 (.node1 0x225a025b1 .emp .emp)
    (.node1 0x2040b040c5 .emp .emp))) (.node1 0x80b800b83 (.node1 0x2012301215 (.node1 0x222002201
    .emp .emp) (.node1 0x23d803d91 .emp .emp)) (.node1 0x21aa01aa1 (.node1 0x22d402da1 .emp .emp)
    (.node1 0x2048b048c5 .emp .emp)))) (.node1 0x2055005d1 (.node1 0x209500961 (.node1 0x20ff00ff1
    (.node1 0x21fe01fc1 .emp .emp) (.node1 0x239303991 .emp .emp)) (.node1 0x2018701875 (.node1
    0x229a029b1 .emp .emp) (.node1 0x844b044c3 .emp .emp))) (.node1 0x2000b000bc9 (.node1
    0x214301431 (.node1 0x2023902375 .emp .emp) (.node1 0x241804191 .emp .emp)) (.node1 0x81ce01cd3
    (.node1 0x2319031a1 .emp .emp) .emp)))) (.node1 0x203e003e1 (.node1 0x2004b004b5 (.node1
    0x2008400845 (.node1 0x200ed00ee5 (.node1 0x21ec01ea1 .emp .emp) (.node1 0x237803791 .emp .emp))
    (.node1 0x40180b1761 (.node1 0x2279027a1 .emp .emp) (.node1 0x20426042c5 .emp .emp))) (.node1
    0x80cb00c83 (.node1 0x213401321 (.node1 0x223202321 .emp .emp) (.node1 0x23f303f91 .emp .emp))
    (.node1 0x21be01bc1 (.node1 0x10324c2fa6 .emp .emp) .emp))) (.node1 0x20061005f5 (.node1
    0x20a700a71 (.node1 0x2011001105 (.node1 0x820d020e3 .emp .emp) (.node1 0x23b803b91 .emp .emp))
    (.node1 0x21ab01991 (.node1 0x22ba02bb1 .emp .emp) (.node1 0x20469046a5 .emp .emp))) (.node1
    0x80cc00cd3 (.node1 0x2015301535 (.node1 0x2024702485 .emp .emp) (.node1 0x243804391 .emp .emp))
    (.node1 0x2001cf01c99 (.node1 0x2339033a1 .emp .emp) .emp)))))) (.node1 0x200e000f1 (.node1
    0x2001600165 (.node1 0x202800291 (.node1 0x803e003e3 (.node1 0x807e206f1 (.node1 0x200db00d85
    (.node1 0x2001d601d69 .emp .emp) (.node1 0x235003511 .emp .emp)) (.node1 0x2016001605 (.node1
    0x2025102525 .emp .emp) (.node1 0x2040304045 .emp .emp))) (.node1 0x80b300b33 (.node1
    0x20111011d5 (.node1 0x221b021b1 .emp .emp) (.node1 0x23eda3d11 .emp .emp)) (.node1 0x21a801a61
    (.node1 0x22d102d21 .emp .emp) (.node1 0x2048304845 .emp .emp)))) (.node1 0x205900591 (.node1
    0x209100921 (.node1 0x20fa00fa1 (.node1 0x21fba1f71 .emp .emp) (.node1 0x239003911 .emp .emp))
    (.node1 0x2018501835 (.node1 0x229102921 .emp .emp) (.node1 0x2044304445 .emp .emp))) (.node1
    0x2000b800b89 (.node1 0x213e013f1 (.node1 0x2023202325 .emp .emp) (.node1 0x240804111 .emp
    .emp)) (.node1 0x81cf01c93 (.node1 0x231103121 .emp .emp) .emp)))) (.node1 0x2033003a1 (.node1
    0x205100511 (.node1 0x2007f007f5 (.node1 0x200e600e95 (.node1 0x21f471e61 .emp .emp) (.node1
    0x237003711 .emp .emp)) (.node1 0x2172a1711 (.node1 0x227102721 .emp .emp) (.node1 0x2042304245
    .emp .emp))) (.node1 0x80c700c43 (.node1 0x812d012e3 (.node1 0x222e022e1 .emp .emp) (.node1
    0x23f003f11 .emp .emp)) (.node1 0x21b801b81 (.node1 0x22f102f21 .emp .emp) .emp))) (.node1
    0x20054005a5 (.node1 0x20a200a31 (.node1 0x2100010c1 (.node1 0x220a020a1 .emp .emp) (.node1
    0x23b003b11 .emp .emp)) (.node1 0x2019401945 (.node1 0x22b702b31 .emp .emp) (.node1 0x2046104625
    .emp .emp))) (.node1 0x2000cb00c89 (.node1 0x2115c015c0 (.node1 0x2024502435 .emp .emp) (.node1
    0x243404311 .emp .emp)) (.node1 0x81da01da3 (.node1 0x232d03321 .emp .emp) .emp))))) (.node1
    0x2001e001f5 (.node1 0x803b003b0 (.node1 0x204800481 (.node1 0x207800781 (.node1 0x200e100e15
    (.node1 0x21de01df1 .emp .emp) (.node1 0x236003611 .emp .emp)) (.node1 0x216b51691 (.node1
    0x225d02631 .emp .emp) (.node1 0x2041304145 .emp .emp))) (.node1 0x80b000bc3 (.node1
    0x2012801255 (.node1 0x222502251 .emp .emp) (.node1 0x23e003e11 .emp .emp)) (.node1 0x201ae01af5
    (.node1 0x22e102e21 .emp .emp) (.node1 0x2049304945 .emp .emp)))) (.node1 0x206100611 (.node1
    0x2099009a1 (.node1 0x210301031 (.node1 0x220102011 .emp .emp) (.node1 0x203a003a15 .emp .emp))
    (.node1 0x2018c018c5 (.node1 0x22a602a31 .emp .emp) (.node1 0x147c04820 .emp .emp))) (.node1
    0x2000c200c09 (.node1 0x214701471 (.node1 0x2023b023b5 .emp .emp) (.node1 0x242004211 .emp
    .emp)) (.node1 0x81d301d13 (.node1 0x232103221 .emp .emp) .emp)))) (.node1 0x803600363 (.node1
    0x2004800505 (.node1 0x2008900885 (.node1 0x20f200f21 (.node1 0x21ef01ef1 .emp .emp) (.node1
    0x238003811 .emp .emp)) (.node1 0x2177017b1 (.node1 0x228102821 .emp .emp) (.node1 0x2043304345
    .emp .emp))) (.node1 0x2000af00af9 (.node1 0x213601371 (.node1 0x223902371 .emp .emp) (.node1
    0x240404011 .emp .emp)) (.node1 0x21c801c11 (.node1 0x230103021 .emp .emp) .emp))) (.node1
    0x206400661 (.node1 0x20ac00ab1 (.node1 0x2011401145 (.node1 0x221202121 .emp .emp) (.node1
    0x23c003c11 .emp .emp)) (.node1 0x219f019d1 (.node1 0x22c102c21 .emp .emp) (.node1 0x2047104725
    .emp .emp))) (.node1 0x200d000d05 (.node1 0x2015201575 (.node1 0x2024b024c5 .emp .emp) (.node1
    0x244504411 .emp .emp)) (.node1 0x2001ce01cd9 (.node1 0x234103421 .emp .emp) .emp))))))))
    (.node1 0x2000000015 (.node1 0x200500041 (.node1 0x101cd0067 (.node1 0x200a00121 (.node1
    0x202500231 (.node1 0x803800393 (.node1 0x2069006a1 (.node1 0x200d200d35 (.node1 0x2001dd01d09
    .emp .emp) (.node1 0x137fe3473 .emp .emp)) (.node1 0x20153015a5 (.node1 0x225002511 .emp .emp)
    (.node1 0x244604471 .emp .emp))) (.node1 0x20ae00ae1 (.node1 0x2011801185 (.node1 0x221802161
    .emp .emp) (.node1 0x23c603c71 .emp .emp)) (.node1 0x21a001a01 (.node1 0x22c702c81 .emp .emp)
    (.node1 0x2047704785 .emp .emp)))) (.node1 0x205300531 (.node1 0x2008b008b5 (.node1 0x20f500f51
    (.node1 0x21f201f21 .emp .emp) (.node1 0x238603871 .emp .emp)) (.node1 0x2178017e1 (.node1
    0x228702881 .emp .emp) (.node1 0x20439043a5 .emp .emp))) (.node1 0x2000be00b29 (.node1
    0x2130013a1 (.node1 0x223c023a1 .emp .emp) (.node1 0x240604071 .emp .emp)) (.node1 0x21c401c41
    (.node1 0x230703081 .emp .emp) .emp)))) (.node1 0x203400351 (.node1 0x204e004c1 (.node1
    0x207a007b1 (.node1 0x200e400e45 (.node1 0x201e001e05 .emp .emp) (.node1 0x236603671 .emp .emp))
    (.node1 0x216d616c1 (.node1 0x226702681 .emp .emp) (.node1 0x20415041a5 .emp .emp))) (.node1
    0x80b400bf3 (.node1 0x2012901285 (.node1 0x222ca2281 .emp .emp) (.node1 0x23e603e71 .emp .emp))
    (.node1 0x21b201b31 (.node1 0x22e702e81 .emp .emp) (.node1 0x20499049a5 .emp .emp)))) (.node1
    0x2005400545 (.node1 0x209d009d1 (.node1 0x210801071 (.node1 0x220002041 .emp .emp) (.node1
    0x23a603a71 .emp .emp)) (.node1 0x20190018f5 (.node1 0x22a802a91 .emp .emp) (.node1 0x2045704585
    .emp .emp))) (.node1 0x2000c400c39 (.node1 0x214a014a1 (.node1 0x823f023f3 .emp .emp) (.node1
    0x242b04271 .emp .emp)) (.node1 0x81d701d53 (.node1 0x232703281 .emp .emp) .emp))))) (.node1
    0x2001900195 (.node1 0x202e002c1 (.node1 0x204400431 (.node1 0x207200721 (.node1 0x200dc00db5
    (.node1 0x2001d901d99 .emp .emp) (.node1 0x235603571 .emp .emp)) (.node1 0x2016301635 (.node1
    0x225802591 .emp .emp) (.node1 0x20409040a5 .emp .emp))) (.node1 0x80b700b73 (.node1
    0x2011501205 (.node1 0x2021f021f5 .emp .emp) (.node1 0x23d603d71 .emp .emp)) (.node1 0x21ac01a91
    (.node1 0x22d702d81 .emp .emp) (.node1 0x20489048a5 .emp .emp)))) (.node1 0x205c005c1 (.node1
    0x208f00951 (.node1 0x20fc00fe1 (.node1 0x21fc01fb1 .emp .emp) (.node1 0x239603971 .emp .emp))
    (.node1 0x2018601865 (.node1 0x229b02981 .emp .emp) (.node1 0x1482e44a3 .emp .emp))) (.node1
    0x2000bb00bb9 (.node1 0x214b01421 (.node1 0x2023602365 .emp .emp) (.node1 0x241604171 .emp
    .emp)) (.node1 0x81cc01cc3 (.node1 0x231303181 .emp .emp) .emp)))) (.node1 0x203d003d1 (.node1
    0x2004a004a5 (.node1 0x2008300835 (.node1 0x20f390ec5 (.node1 0x21e901e91 .emp .emp) (.node1
    0x237603771 .emp .emp)) (.node1 0x217401751 (.node1 0x227302781 .emp .emp) (.node1 0x20429042a5
    .emp .emp))) (.node1 0x80c800c73 (.node1 0x213201311 (.node1 0x223202311 .emp .emp) (.node1
    0x23f603f71 .emp .emp)) (.node1 0x21bb01bb1 (.node1 0x22f702f81 .emp .emp) .emp))) (.node1
    0x2005f005e5 (.node1 0x20a600a61 (.node1 0x20124c10f6 (.node1 0x220602064 .emp .emp) (.node1
    0x23b603b71 .emp .emp)) (.node1 0x819801983 (.node1 0x22b802b91 .emp .emp) (.node1 0x2046704685
    .emp .emp))) (.node1 0x2000cb00cb9 (.node1 0x2015201525 (.node1 0x2024602465 .emp .emp) (.node1
    0x243604371 .emp .emp)) (.node1 0x81dd01dd3 (.node1 0x231d03381 .emp .emp) .emp)))))) (.node1
    0x200d000d1 (.node1 0x2001700155 (.node1 0x202200281 (.node1 0x803d003d3 (.node1 0x206d006e1
    (.node1 0x200d800d75 (.node1 0x2001d701d59 .emp .emp) (.node1 0x834e034f3 .emp .emp)) (.node1
    0x20160015f5 (.node1 0x2024f02505 .emp .emp) (.node1 0x2040104025 .emp .emp))) (.node1
    0x80be00b23 (.node1 0x2011c011c5 (.node1 0x221c021a1 .emp .emp) (.node1 0x23ce03cf1 .emp .emp))
    (.node1 0x21a701a51 (.node1 0x22cf02d01 .emp .emp) (.node1 0x2048004815 .emp .emp)))) (.node1
    0x205800581 (.node1 0x209100911 (.node1 0x20f900f91 (.node1 0x21f801f61 .emp .emp) (.node1
    0x238e038f1 .emp .emp)) (.node1 0x2018301825 (.node1 0x228a02901 .emp .emp) (.node1 0x2044104425
    .emp .emp))) (.node1 0x2000b700b79 (.node1 0x213b013e1 (.node1 0x2023202315 .emp .emp) (.node1
    0x240e040f1 .emp .emp)) (.node1 0x21c801c81 (.node1 0x230f03101 .emp .emp) .emp)))) (.node1
    0x203800391 (.node1 0x205000501 (.node1 0x2008900890 (.node1 0x200e800e85 (.node1 0x21e501e51
    .emp .emp) (.node1 0x236e036f1 .emp .emp)) (.node1 0x2171b1701 (.node1 0x228302701 .emp .emp)
    (.node1 0x2042104225 .emp .emp))) (.node1 0x80c400c33 (.node1 0x2012c012c5 (.node1 0x222f022d1
    .emp .emp) (.node1 0x23ee03ef1 .emp .emp)) (.node1 0x21b701b71 (.node1 0x22ef02f01 .emp .emp)
    .emp))) (.node1 0x2005900595 (.node1 0x20a200a21 (.node1 0x210b010b1 (.node1 0x220902091 .emp
    .emp) (.node1 0x23aa03af1 .emp .emp)) (.node1 0x2019401935 (.node1 0x22b402b11 .emp .emp)
    (.node1 0x2045f04605 .emp .emp))) (.node1 0x2000c800c79 (.node1 0x814f014f3 (.node1 0x201e012425
    .emp .emp) (.node1 0x242e042f1 .emp .emp)) (.node1 0x81d901d93 (.node1 0x233403301 .emp .emp)
    .emp))))) (.node1 0x2001b001e5 (.node1 0x803000313 (.node1 0x2205eb0471 (.node1 0x207600761
    (.node1 0x200e000e05 (.node1 0x2001dd01dd9 .emp .emp) (.node1 0x235e035f1 .emp .emp)) (.node1
    0x216a01681 (.node1 0x226002611 .emp .emp) (.node1 0x2041104125 .emp .emp))) (.node1 0x80bb00bb3
    (.node1 0x2012501245 (.node1 0x222402241 .emp .emp) (.node1 0x23de03df1 .emp .emp)) (.node1
    0x21ad01ad1 (.node1 0x22df02e01 .emp .emp) (.node1 0x2049104925 .emp .emp)))) (.node1
    0x206000601 (.node1 0x209600991 (.node1 0x210e01021 (.node1 0x220002001 .emp .emp) (.node1
    0x2039e039f5 .emp .emp)) (.node1 0x2018a018b5 (.node1 0x22a002a11 .emp .emp) (.node1 0x845104523
    .emp .emp))) (.node1 0x2000b400bf9 (.node1 0x214601461 (.node1 0x2023c023a5 .emp .emp) (.node1
    0x241e041f1 .emp .emp)) (.node1 0x81dd01d03 (.node1 0x231f03201 .emp .emp) .emp)))) (.node1
    0x803400353 (.node1 0x2004f004f5 (.node1 0x2008000875 (.node1 0x20fa00f11 (.node1 0x21f001ee1
    .emp .emp) (.node1 0x2379037f1 .emp .emp)) (.node1 0x217a017a1 (.node1 0x227d02801 .emp .emp)
    (.node1 0x2043104325 .emp .emp))) (.node1 0x80cb00cb3 (.node1 0x213701351 (.node1 0x223602361
    .emp .emp) (.node1 0x23fe03ff1 .emp .emp)) (.node1 0x21bf01c01 (.node1 0x22ff03001 .emp .emp)
    .emp))) (.node1 0x206700651 (.node1 0x20aa00aa1 (.node1 0x2011f01135 (.node1 0x221202111 .emp
    .emp) (.node1 0x23b903bf1 .emp .emp)) (.node1 0x219d019c1 (.node1 0x22bf02c01 .emp .emp) (.node1
    0x2046b04705 .emp .emp))) (.node1 0x200ee10cf5 (.node1 0x2015601565 (.node1 0x20243024b5 .emp
    .emp) (.node1 0x2442043f1 .emp .emp)) (.node1 0x2001cc01cc9 (.node1 0x233b03401 .emp .emp)
    .emp))))))) (.node1 0x200300071 (.node1 0x2009000b1 (.node1 0x803140135 (.node1 0x202600261
    (.node1 0x803c003b3 (.node1 0x206c006c1 (.node1 0x200d700d55 (.node1 0x2001d201d39 .emp .emp)
    (.node1 0x834a034b3 .emp .emp)) (.node1 0x2015c015c5 (.node1 0x225402551 .emp .emp) (.node1
    0x203fd03fe5 .emp .emp))) (.node1 0x80b100b03 (.node1 0x20110011a5 (.node1 0x221802181 .emp
    .emp) (.node1 0x23ca03cb1 .emp .emp)) (.node1 0x21a201a21 (.node1 0x22cb02cc1 .emp .emp) (.node1
    0x20481047d5 .emp .emp)))) (.node1 0x205700551 (.node1 0x2008e008e5 (.node1 0x20f800f71 (.node1
    0x21f401f41 .emp .emp) (.node1 0x2385038b1 .emp .emp)) (.node1 0x2018cc1806 (.node1 0x228b028c1
    .emp .emp) (.node1 0x2043d043e5 .emp .emp))) (.node1 0x2000b600b49 (.node1 0x213c013c1 (.node1
    0x223c023c1 .emp .emp) (.node1 0x8452240b1 .emp .emp)) (.node1 0x21c701c61 (.node1 0x230b030c1
    .emp .emp) .emp)))) (.node1 0x203700371 (.node1 0x204e004e1 (.node1 0x807d007e3 (.node1
    0x200e500e65 (.node1 0x21e201e41 .emp .emp) (.node1 0x236f036b1 .emp .emp)) (.node1 0x216f716e1
    (.node1 0x226b026c1 .emp .emp) (.node1 0x2041d041e5 .emp .emp))) (.node1 0x80ca00c13 (.node1
    0x2012a012a5 (.node1 0x222a022b1 .emp .emp) (.node1 0x23ea03eb1 .emp .emp)) (.node1 0x21b501b51
    (.node1 0x22eb02ec1 .emp .emp) (.node1 0x2049d049e5 .emp .emp)))) (.node1 0x2005600575 (.node1
    0x20a000a01 (.node1 0x20fd01091 (.node1 0x220802061 .emp .emp) (.node1 0x23ae03ab1 .emp .emp))
    (.node1 0x2019101915 (.node1 0x229202ad1 .emp .emp) (.node1 0x2045b045c5 .emp .emp))) (.node1
    0x2000c500c59 (.node1 0x214c014c1 (.node1 0x2024002405 .emp .emp) (.node1 0x242a042b1 .emp
    .emp)) (.node1 0x81d801d73 (.node1 0x232b032c1 .emp .emp) .emp))))) (.node1 0x2001c001c5 (.node1
    0x202e002e1 (.node1 0x204200451 (.node1 0x207600741 (.node1 0x200dd00dd5 (.node1 0x2001dc01db9
    .emp .emp) (.node1 0x2355035b1 .emp .emp)) (.node1 0x216881655 (.node1 0x225c025d1 .emp .emp)
    (.node1 0x2040d040e5 .emp .emp))) (.node1 0x80af00b93 (.node1 0x2012b01225 (.node1 0x222102221
    .emp .emp) (.node1 0x23da03db1 .emp .emp)) (.node1 0x21ab01ab1 (.node1 0x22db02dc1 .emp .emp)
    (.node1 0x20488048e5 .emp .emp)))) (.node1 0x205f005e1 (.node1 0x209700971 (.node1 0x210101001
    (.node1 0x21fd01fd1 .emp .emp) (.node1 0x239a039b1 .emp .emp)) (.node1 0x2019501885 (.node1
    0x229c029d1 .emp .emp) (.node1 0x844d044e3 .emp .emp))) (.node1 0x2000ba00bd9 (.node1
    0x214501441 (.node1 0x2023802385 .emp .emp) (.node1 0x241a041b1 .emp .emp)) (.node1 0x81ce01ce3
    (.node1 0x231b031c1 .emp .emp) .emp)))) (.node1 0x803200323 (.node1 0x2004c004d5 (.node1
    0x2007f00855 (.node1 0x2104b0ef1 (.node1 0x21eb01ec1 .emp .emp) (.node1 0x237a037b1 .emp .emp))
    (.node1 0x217801781 (.node1 0x227f027c1 .emp .emp) (.node1 0x2042d042e5 .emp .emp))) (.node1
    0x80c900c93 (.node1 0x213f01331 (.node1 0x223502331 .emp .emp) (.node1 0x23fa03fb1 .emp .emp))
    (.node1 0x21c2a1bd1 (.node1 0x22fb02fc1 .emp .emp) .emp))) (.node1 0x2006000605 (.node1
    0x20ab00a81 (.node1 0x2011201115 (.node1 0x820f020f3 .emp .emp) (.node1 0x23ba03bb1 .emp .emp))
    (.node1 0x219a019a1 (.node1 0x22bc02bd1 .emp .emp) (.node1 0x2046f046c5 .emp .emp))) (.node1
    0x80ce00ce3 (.node1 0x2015401545 (.node1 0x2024a02495 .emp .emp) (.node1 0x241f043b1 .emp .emp))
    (.node1 0x2001cb01ca9 (.node1 0x233f033c1 .emp .emp) .emp)))))) (.node1 0x201100101 (.node1
    0x2001800175 (.node1 0x2023002a1 (.node1 0x2003f00405 (.node1 0x207000701 (.node1 0x200d900d95
    (.node1 0x2001d801d79 .emp .emp) (.node1 0x235203531 .emp .emp)) (.node1 0x2015901615 (.node1
    0x2025302545 .emp .emp) (.node1 0x2040504065 .emp .emp))) (.node1 0x80b600b43 (.node1
    0x2011b011e5 (.node1 0x221c021c1 .emp .emp) (.node1 0x23d203d31 .emp .emp)) (.node1 0x21a701a71
    (.node1 0x22d302d41 .emp .emp) (.node1 0x2048504865 .emp .emp)))) (.node1 0x2054005a1 (.node1
    0x209400931 (.node1 0x20fb00fb1 (.node1 0x21f801f81 .emp .emp) (.node1 0x239203931 .emp .emp))
    (.node1 0x2018401845 (.node1 0x229302941 .emp .emp) (.node1 0x2044004465 .emp .emp))) (.node1
    0x2000af00b99 (.node1 0x213501401 (.node1 0x2023502335 .emp .emp) (.node1 0x241204131 .emp
    .emp)) (.node1 0x81cb01ca3 (.node1 0x231703141 .emp .emp) .emp)))) (.node1 0x203c003b1 (.node1
    0x2004a00485 (.node1 0x2008200805 (.node1 0x200e900ea5 (.node1 0x21e801e71 .emp .emp) (.node1
    0x238d03731 .emp .emp)) (.node1 0x2173b1721 (.node1 0x227702741 .emp .emp) (.node1 0x2042504265
    .emp .emp))) (.node1 0x80c500c53 (.node1 0x812f012f3 (.node1 0x222f022f1 .emp .emp) (.node1
    0x23f203f31 .emp .emp)) (.node1 0x21b901b91 (.node1 0x22f302f41 .emp .emp) .emp))) (.node1
    0x2005a005b5 (.node1 0x20a600a41 (.node1 0x210a010d1 (.node1 0x2203020b1 .emp .emp) (.node1
    0x23b203b31 .emp .emp)) (.node1 0x2019501955 (.node1 0x22b002b51 .emp .emp) (.node1 0x2046304645
    .emp .emp))) (.node1 0x2000c900c99 (.node1 0x2015001505 (.node1 0x2024002445 .emp .emp) (.node1
    0x243704331 .emp .emp)) (.node1 0x81dc01db3 (.node1 0x233303341 .emp .emp) .emp))))) (.node1
    0x1002bc0216 (.node1 0x203200321 (.node1 0x2049004a1 (.node1 0x207900791 (.node1 0x200e100e25
    (.node1 0x21e001e01 .emp .emp) (.node1 0x236203631 .emp .emp)) (.node1 0x216a016a1 (.node1
    0x10299c2576 .emp .emp) (.node1 0x2041904165 .emp .emp))) (.node1 0x80ba00bd3 (.node1
    0x2012601265 (.node1 0x222602261 .emp .emp) (.node1 0x23e203e31 .emp .emp)) (.node1 0x201b001b05
    (.node1 0x22e302e41 .emp .emp) (.node1 0x2049504965 .emp .emp)))) (.node1 0x206200621 (.node1
    0x2090009b1 (.node1 0x210401041 (.node1 0x820f32021 .emp .emp) (.node1 0x203a203a35 .emp .emp))
    (.node1 0x2018f018d5 (.node1 0x22a902a51 .emp .emp) (.node1 0x2045304545 .emp .emp))) (.node1
    0x2000ca00c19 (.node1 0x214901481 (.node1 0x2023c023c5 .emp .emp) (.node1 0x242204231 .emp
    .emp)) (.node1 0x81d201d33 (.node1 0x232303241 .emp .emp) .emp)))) (.node1 0x803700373 (.node1
    0x2005000515 (.node1 0x2008b00895 (.node1 0x20f300f31 (.node1 0x21f101f01 .emp .emp) (.node1
    0x238203831 .emp .emp)) (.node1 0x217b017c1 (.node1 0x227b02841 .emp .emp) (.node1 0x2043504365
    .emp .emp))) (.node1 0x2000b100b09 (.node1 0x213801381 (.node1 0x223802381 .emp .emp) (.node1
    0x240704031 .emp .emp)) (.node1 0x21c301c21 (.node1 0x230303041 .emp .emp) .emp))) (.node1
    0x206700671 (.node1 0x20ac00ac1 (.node1 0x2011701155 (.node1 0x221302131 .emp .emp) (.node1
    0x23c203c31 .emp .emp)) (.node1 0x219e019e1 (.node1 0x22c302c41 .emp .emp) (.node1 0x2047304745
    .emp .emp))) (.node1 0x200d100d15 (.node1 0x2015501585 (.node1 0x40257b24d1 .emp .emp) (.node1
    0x243e04431 .emp .emp)) (.node1 0x2001ce01ce9 (.node1 0x234303441 .emp .emp) .emp)))))))))
    (.node1 0x200100021 (.node1 0x200490005 (.node1 0x200db0031 (.node1 0x200800081 (.node1
    0x202000111 (.node1 0x202300231 (.node1 0x803800383 (.node1 0x206b00691 (.node1 0x200de00d25
    (.node1 0x2001d001d09 .emp .emp) (.node1 0x232303244 .emp .emp)) (.node1 0x2015901595 (.node1
    0x224f02501 .emp .emp) (.node1 0x244004461 .emp .emp))) (.node1 0x20ad00ae1 (.node1 0x2011701175
    (.node1 0x221502151 .emp .emp) (.node1 0x23dfb3c61 .emp .emp)) (.node1 0x219b01a01 (.node1
    0x22ca02c71 .emp .emp) (.node1 0x2047604775 .emp .emp)))) (.node1 0x205c00531 (.node1
    0x2008a008b5 (.node1 0x20ef00f51 (.node1 0x21ea01f21 .emp .emp) (.node1 0x238a03861 .emp .emp))
    (.node1 0x217e017d1 (.node1 0x228602871 .emp .emp) (.node1 0x2043804395 .emp .emp))) (.node1
    0x2000b200b29 (.node1 0x213c01391 (.node1 0x223a023a1 .emp .emp) (.node1 0x240504061 .emp .emp))
    (.node1 0x21c001c41 (.node1 0x230a03071 .emp .emp) .emp)))) (.node1 0x203600341 (.node1
    0x204b004b1 (.node1 0x207a007a1 (.node1 0x200e400e35 (.node1 0x201df01e05 .emp .emp) (.node1
    0x236503661 .emp .emp)) (.node1 0x216c016c1 (.node1 0x226602671 .emp .emp) (.node1 0x2041804195
    .emp .emp))) (.node1 0x80be00be3 (.node1 0x2012801285 (.node1 0x222702271 .emp .emp) (.node1
    0x23e903e61 .emp .emp)) (.node1 0x21b451b21 (.node1 0x22e202e71 .emp .emp) (.node1 0x2049404995
    .emp .emp)))) (.node1 0x807e20545 (.node1 0x209f009d1 (.node1 0x210601061 (.node1 0x220502031
    .emp .emp) (.node1 0x23c153a61 .emp .emp)) (.node1 0x2018f018f5 (.node1 0x22a702a81 .emp .emp)
    (.node1 0x2045a04575 .emp .emp))) (.node1 0x2000c300c39 (.node1 0x2147014a1 (.node1 0x823e023f3
    .emp .emp) (.node1 0x242504261 .emp .emp)) (.node1 0x81d601d43 (.node1 0x232203271 .emp .emp)
    .emp))))) (.node1 0x2001300195 (.node1 0x202c002c1 (.node1 0x2204bb0421 (.node1 0x207100721
    (.node1 0x200db00db5 (.node1 0x2001d101d99 .emp .emp) (.node1 0x235a03561 .emp .emp)) (.node1
    0x2016201625 (.node1 0x225602581 .emp .emp) (.node1 0x2040c04095 .emp .emp))) (.node1
    0x80b600b63 (.node1 0x2011f011f5 (.node1 0x2021e021f5 .emp .emp) (.node1 0x23d903d61 .emp .emp))
    (.node1 0x21a901a91 (.node1 0x22d202d71 .emp .emp) (.node1 0x2048d04895 .emp .emp)))) (.node1
    0x205b005b1 (.node1 0x209700941 (.node1 0x20fd00fd1 (.node1 0x21fb01fb1 .emp .emp) (.node1
    0x239103961 .emp .emp)) (.node1 0x2018101865 (.node1 0x229602971 .emp .emp) (.node1 0x2044804495
    .emp .emp))) (.node1 0x2000ba00ba9 (.node1 0x214201421 (.node1 0x2023502355 .emp .emp) (.node1
    0x241904161 .emp .emp)) (.node1 0x814f21cc3 (.node1 0x231603171 .emp .emp) .emp)))) (.node1
    0x203a003d1 (.node1 0x20049004a5 (.node1 0x2008200825 (.node1 0x200eb00eb5 (.node1 0x820f31e91
    .emp .emp) (.node1 0x237503761 .emp .emp)) (.node1 0x2179a1741 (.node1 0x227602771 .emp .emp)
    (.node1 0x2042404295 .emp .emp))) (.node1 0x80c700c73 (.node1 0x213101311 (.node1 0x223102311
    .emp .emp) (.node1 0x23f103f61 .emp .emp)) (.node1 0x21bba1ba1 (.node1 0x22f602f71 .emp .emp)
    .emp))) (.node1 0x2005e005e5 (.node1 0x20a500a61 (.node1 0x210e010e1 (.node1 0x220c020c1 .emp
    .emp) (.node1 0x23b503b61 .emp .emp)) (.node1 0x819701983 (.node1 0x22b202b81 .emp .emp) (.node1
    0x2045e04675 .emp .emp))) (.node1 0x2000c000cb9 (.node1 0x2015101515 (.node1 0x2024802465 .emp
    .emp) (.node1 0x243504361 .emp .emp)) (.node1 0x81da01dd3 (.node1 0x233603371 .emp .emp)
    .emp)))))) (.node1 0x200f000d1 (.node1 0x2001600145 (.node1 0x202900271 (.node1 0x803a003d3
    (.node1 0x206d006d1 (.node1 0x200d700d75 (.node1 0x2001d601d49 .emp .emp) (.node1 0x834d034e3
    .emp .emp)) (.node1 0x2015e015e5 (.node1 0x2024e024f5 .emp .emp) (.node1 0x2040404015 .emp
    .emp))) (.node1 0x80b200b23 (.node1 0x2011b011b5 (.node1 0x221a021a1 .emp .emp) (.node1
    0x23c903ce1 .emp .emp)) (.node1 0x21a401a41 (.node1 0x22ce02cf1 .emp .emp) (.node1 0x2047f04805
    .emp .emp)))) (.node1 0x205700571 (.node1 0x209200901 (.node1 0x20f600f91 (.node1 0x21f6b1f51
    .emp .emp) (.node1 0x2372038e1 .emp .emp)) (.node1 0x2018201825 (.node1 0x228e028f1 .emp .emp)
    (.node1 0x2044504415 .emp .emp))) (.node1 0x2000b600b69 (.node1 0x213d013d1 (.node1 0x2023102315
    .emp .emp) (.node1 0x240d040e1 .emp .emp)) (.node1 0x21c501c81 (.node1 0x2306030f1 .emp .emp)
    .emp)))) (.node1 0x203800381 (.node1 0x204800501 (.node1 0x2108900880 (.node1 0x200e800e75
    (.node1 0x21e601e51 .emp .emp) (.node1 0x236d036e1 .emp .emp)) (.node1 0x217001701 (.node1
    0x226e026f1 .emp .emp) (.node1 0x2042004215 .emp .emp))) (.node1 0x80c300c33 (.node1
    0x20121012c5 (.node1 0x222d022d1 .emp .emp) (.node1 0x23e103ee1 .emp .emp)) (.node1 0x21b751b61
    (.node1 0x22f202ef1 .emp .emp) .emp))) (.node1 0x2005900585 (.node1 0x20a300a11 (.node1
    0x210a010a1 (.node1 0x220802081 .emp .emp) (.node1 0x23ad03ae1 .emp .emp)) (.node1 0x2019301935
    (.node1 0x22af02b01 .emp .emp) (.node1 0x20462045f5 .emp .emp))) (.node1 0x2000c700c79 (.node1
    0x814e014f3 (.node1 0x2024202415 .emp .emp) (.node1 0x242d042e1 .emp .emp)) (.node1 0x81d101d93
    (.node1 0x232e032f1 .emp .emp) .emp))))) (.node1 0x2001f001d5 (.node1 0x802f00303 (.node1
    0x204600461 (.node1 0x207500761 (.node1 0x200d400df5 (.node1 0x2001da01dd9 .emp .emp) (.node1
    0x203a5135e1 .emp .emp)) (.node1 0x2016701675 (.node1 0x225b02601 .emp .emp) (.node1
    0x2040804115 .emp .emp))) (.node1 0x80ba00ba3 (.node1 0x2012401245 (.node1 0x222302231 .emp
    .emp) (.node1 0x23dd03de1 .emp .emp)) (.node1 0x219a01ad1 (.node1 0x22f902df1 .emp .emp) (.node1
    0x2047504915 .emp .emp)))) (.node1 0x205d00601 (.node1 0x209b00981 (.node1 0x210201021 (.node1
    0x10206c1ff6 .emp .emp) (.node1 0x2039d039e5 .emp .emp)) (.node1 0x20182018a5 (.node1
    0x229f02a01 .emp .emp) (.node1 0x845004513 .emp .emp))) (.node1 0x2000be00be9 (.node1
    0x214001461 (.node1 0x2023a023a5 .emp .emp) (.node1 0x241d041e1 .emp .emp)) (.node1 0x81d001d03
    (.node1 0x231e031f1 .emp .emp) .emp)))) (.node1 0x803600343 (.node1 0x2004e004e5 (.node1
    0x2008600865 (.node1 0x20f100f11 (.node1 0x21ef01ed1 .emp .emp) (.node1 0x237d037e1 .emp .emp))
    (.node1 0x217a01791 (.node1 0x227e027f1 .emp .emp) (.node1 0x2043404315 .emp .emp))) (.node1
    0x80c000cb3 (.node1 0x213501351 (.node1 0x223502351 .emp .emp) (.node1 0x23fd03fe1 .emp .emp))
    (.node1 0x2081d4b1bf1 (.node1 0x230202ff1 .emp .emp) .emp))) (.node1 0x2078b0641 (.node1
    0x20a900aa1 (.node1 0x2011301135 (.node1 0x221102111 .emp .emp) (.node1 0x23bd03be1 .emp .emp))
    (.node1 0x219c019c1 (.node1 0x22c8b2bf1 .emp .emp) (.node1 0x2046e046f5 .emp .emp))) (.node1
    0x200e400e40 (.node1 0x2015501555 (.node1 0x2024c024a5 .emp .emp) (.node1 0x243d043e1 .emp
    .emp)) (.node1 0x814f21cc9 (.node1 0x233e033f1 .emp .emp) .emp))))))) (.node1 0x200800051
    (.node1 0x200a000a1 (.node1 0x202000201 (.node1 0x202500251 (.node1 0x803b003b3 (.node1
    0x206b006b1 (.node1 0x200d600d45 (.node1 0x2001ca01d29 .emp .emp) (.node1 0x8349034a3 .emp
    .emp)) (.node1 0x2015e015c5 (.node1 0x225302541 .emp .emp) (.node1 0x2041003fd5 .emp .emp)))
    (.node1 0x80b000b03 (.node1 0x2011c01195 (.node1 0x221702181 .emp .emp) (.node1 0x23cd03ca1 .emp
    .emp)) (.node1 0x21a401a21 (.node1 0x22c602cb1 .emp .emp) (.node1 0x2047e047b5 .emp .emp))))
    (.node1 0x205500551 (.node1 0x2008d008e5 (.node1 0x20f700f71 (.node1 0x21ed01ed4 .emp .emp)
    (.node1 0x2389038a1 .emp .emp)) (.node1 0x217f017f1 (.node1 0x228f028b1 .emp .emp) (.node1
    0x2043c043d5 .emp .emp))) (.node1 0x2000b400b49 (.node1 0x213b013b1 (.node1 0x223b023c1 .emp
    .emp) (.node1 0x2409040a1 .emp .emp)) (.node1 0x21c601c61 (.node1 0x2308030b1 .emp .emp)
    .emp)))) (.node1 0x203700361 (.node1 0x204f004e1 (.node1 0x807c007d3 (.node1 0x200e500e55
    (.node1 0x21e551e21 .emp .emp) (.node1 0x2369036a1 .emp .emp)) (.node1 0x216e016e1 (.node1
    0x226f026b1 .emp .emp) (.node1 0x20417041d5 .emp .emp))) (.node1 0x80c100c13 (.node1
    0x20127012a5 (.node1 0x22236b22a1 .emp .emp) (.node1 0x23e503ea1 .emp .emp)) (.node1 0x21b401b41
    (.node1 0x22de02eb1 .emp .emp) (.node1 0x2049c049d5 .emp .emp)))) (.node1 0x2005800565 (.node1
    0x209f009f1 (.node1 0x210b01081 (.node1 0x220602061 .emp .emp) (.node1 0x23a903aa1 .emp .emp))
    (.node1 0x2018901915 (.node1 0x22ab02ac1 .emp .emp) (.node1 0x20456045b5 .emp .emp))) (.node1
    0x2000bf00c59 (.node1 0x2141014c1 (.node1 0x2024802480 .emp .emp) (.node1 0x2429042a1 .emp
    .emp)) (.node1 0x81d701d73 (.node1 0x232a032b1 .emp .emp) .emp))))) (.node1 0x20014001b5 (.node1
    0x202d002e1 (.node1 0x204600441 (.node1 0x207400741 (.node1 0x200da00dd5 (.node1 0x2001db01db9
    .emp .emp) (.node1 0x2359035a1 .emp .emp)) (.node1 0x2016401645 (.node1 0x225f025c1 .emp .emp)
    (.node1 0x2040a040d5 .emp .emp))) (.node1 0x80bb00b83 (.node1 0x2012201225 (.node1 0x222352211
    .emp .emp) (.node1 0x23d503da1 .emp .emp)) (.node1 0x21aa01ab1 (.node1 0x22da02db1 .emp .emp)
    (.node1 0x2048c048d5 .emp .emp)))) (.node1 0x205e005e1 (.node1 0x209600961 (.node1 0x210001001
    (.node1 0x21fa01fd1 .emp .emp) (.node1 0x2399039a1 .emp .emp)) (.node1 0x2018801885 (.node1
    0x2297029c1 .emp .emp) (.node1 0x844c044d3 .emp .emp))) (.node1 0x2000bc00bc9 (.node1
    0x214401441 (.node1 0x2023702385 .emp .emp) (.node1 0x2415041a1 .emp .emp)) (.node1 0x81c901ce3
    (.node1 0x2315031b1 .emp .emp) .emp)))) (.node1 0x2004110323 (.node1 0x2004e004c5 (.node1
    0x2008600845 (.node1 0x200ee00ee5 (.node1 0x21e701eb1 .emp .emp) (.node1 0x237e037a1 .emp .emp))
    (.node1 0x217601771 (.node1 0x2275027b1 .emp .emp) (.node1 0x20449042d5 .emp .emp))) (.node1
    0x80c600c93 (.node1 0x213301331 (.node1 0x223302331 .emp .emp) (.node1 0x23f903fa1 .emp .emp))
    (.node1 0x21bc01bc1 (.node1 0x230e02fb1 .emp .emp) .emp))) (.node1 0x2005d00605 (.node1
    0x20a800a81 (.node1 0x2011101115 (.node1 0x820e020f3 .emp .emp) (.node1 0x23be03ba1 .emp .emp))
    (.node1 0x2199019a1 (.node1 0x226a02bc1 .emp .emp) (.node1 0x2046a046b5 .emp .emp))) (.node1
    0x80cd00ce3 (.node1 0x2015401535 (.node1 0x2024802485 .emp .emp) (.node1 0x2439043a1 .emp .emp))
    (.node1 0x2001ca01ca9 (.node1 0x233a033b1 .emp .emp) .emp)))))) (.node1 0x200f000f1 (.node1
    0x2001700175 (.node1 0x202900291 (.node1 0x2043903f5 (.node1 0x206f006f1 (.node1 0x200cf00d95
    (.node1 0x2001d701d79 .emp .emp) (.node1 0x235103521 .emp .emp)) (.node1 0x2016301605 (.node1
    0x2025202535 .emp .emp) (.node1 0x2040004055 .emp .emp))) (.node1 0x80b400b43 (.node1
    0x2011d011d5 (.node1 0x221b021c1 .emp .emp) (.node1 0x23d103d21 .emp .emp)) (.node1 0x21a601a71
    (.node1 0x22d602d31 .emp .emp) (.node1 0x2048404855 .emp .emp)))) (.node1 0x205b00591 (.node1
    0x209200921 (.node1 0x20f000fb1 (.node1 0x21f701f81 .emp .emp) (.node1 0x239503921 .emp .emp))
    (.node1 0x819831845 (.node1 0x22ac02931 .emp .emp) (.node1 0x2044404455 .emp .emp))) (.node1
    0x2000bb00b89 (.node1 0x213f013f1 (.node1 0x2023302335 .emp .emp) (.node1 0x241104121 .emp
    .emp)) (.node1 0x81ca01ca3 (.node1 0x231203131 .emp .emp) .emp)))) (.node1 0x203b003b1 (.node1
    0x205390475 (.node1 0x2008000805 (.node1 0x200e900e95 (.node1 0x21e701e71 .emp .emp) (.node1
    0x237103721 .emp .emp)) (.node1 0x217201721 (.node1 0x227202731 .emp .emp) (.node1 0x2042804255
    .emp .emp))) (.node1 0x80bf00c53 (.node1 0x812e012f3 (.node1 0x222e022f1 .emp .emp) (.node1
    0x23f503f21 .emp .emp)) (.node1 0x21b9b1b81 (.node1 0x22ee02f31 .emp .emp) .emp))) (.node1
    0x2005a005a5 (.node1 0x20a300a31 (.node1 0x210c010c1 (.node1 0x220c020a1 .emp .emp) (.node1
    0x23ac03b21 .emp .emp)) (.node1 0x2019201955 (.node1 0x22b302b41 .emp .emp) (.node1 0x2046004635
    .emp .emp))) (.node1 0x2000c600c99 (.node1 0x2015e015e0 (.node1 0x2024302435 .emp .emp) (.node1
    0x243104321 .emp .emp)) (.node1 0x81db01db3 (.node1 0x233203331 .emp .emp) .emp))))) (.node1
    0x2001f001f5 (.node1 0x2004110321 (.node1 0x204700491 (.node1 0x207900781 (.node1 0x200ea00e15
    (.node1 0x21df01e01 .emp .emp) (.node1 0x236103621 .emp .emp)) (.node1 0x2169016a1 (.node1
    0x226302641 .emp .emp) (.node1 0x2041404155 .emp .emp))) (.node1 0x80bc00bc3 (.node1
    0x2012001265 (.node1 0x2226b2251 .emp .emp) (.node1 0x23fc03e21 .emp .emp)) (.node1 0x201af01b05
    (.node1 0x22e602e31 .emp .emp) (.node1 0x2049804955 .emp .emp)))) (.node1 0x205200621 (.node1
    0x209a009a1 (.node1 0x210601041 (.node1 0x220202011 .emp .emp) (.node1 0x203a103a25 .emp .emp))
    (.node1 0x2018e018c5 (.node1 0x22a302a41 .emp .emp) (.node1 0x2046604535 .emp .emp))) (.node1
    0x2000c100c19 (.node1 0x214801481 (.node1 0x2023b023c5 .emp .emp) (.node1 0x242104221 .emp
    .emp)) (.node1 0x81ca01d23 (.node1 0x232603231 .emp .emp) .emp)))) (.node1 0x803700363 (.node1
    0x2005000505 (.node1 0x2008900895 (.node1 0x20f400f31 (.node1 0x21f001f01 .emp .emp) (.node1
    0x238103821 .emp .emp)) (.node1 0x217b017b1 (.node1 0x228202831 .emp .emp) (.node1 0x2043004355
    .emp .emp))) (.node1 0x2000b000b09 (.node1 0x213701371 (.node1 0x223702381 .emp .emp) (.node1
    0x240104021 .emp .emp)) (.node1 0x21c201c21 (.node1 0x22fe03031 .emp .emp) .emp))) (.node1
    0x206600671 (.node1 0x20a000ac1 (.node1 0x2011501155 (.node1 0x221502131 .emp .emp) (.node1
    0x23cbb3c21 .emp .emp)) (.node1 0x201b0119e1 (.node1 0x22dcb2c31 .emp .emp) (.node1 0x2046d04735
    .emp .emp))) (.node1 0x200d100d05 (.node1 0x2015701575 (.node1 0x2024c024c5 .emp .emp) (.node1
    0x244104421 .emp .emp)) (.node1 0x2001c901ce9 (.node1 0x233d03431 .emp .emp) .emp))))))))
    (.node1 0x2000100025 (.node1 0x200400041 (.node1 0x40021b0091 (.node1 0x201200121 (.node1
    0x202600241 (.node1 0x803900393 (.node1 0x206a006a1 (.node1 0x200d300d35 (.node1 0x2001d101d19
    .emp .emp) (.node1 0x834703483 .emp .emp)) (.node1 0x2015a015b5 (.node1 0x225102521 .emp .emp)
    (.node1 0x244704481 .emp .emp))) (.node1 0x80ce20af3 (.node1 0x2011901185 (.node1 0x221602161
    .emp .emp) (.node1 0x23c703c81 .emp .emp)) (.node1 0x219e01a11 (.node1 0x22cd02c91 .emp .emp)
    (.node1 0x2047804795 .emp .emp)))) (.node1 0x807e20541 (.node1 0x2093908c5 (.node1 0x20f500f61
    (.node1 0x21f201f31 .emp .emp) (.node1 0x238303881 .emp .emp)) (.node1 0x217e017e1 (.node1
    0x228c02891 .emp .emp) (.node1 0x2041f043b5 .emp .emp))) (.node1 0x2000b200b39 (.node1
    0x213a013a1 (.node1 0x2233023b1 .emp .emp) (.node1 0x240204081 .emp .emp)) (.node1 0x21c401c51
    (.node1 0x834f33091 .emp .emp) .emp)))) (.node1 0x203500351 (.node1 0x204c004d1 (.node1
    0x207b007b1 (.node1 0x200e700e45 (.node1 0x21e401e11 .emp .emp) (.node1 0x236703681 .emp .emp))
    (.node1 0x216d016d1 (.node1 0x226c02691 .emp .emp) (.node1 0x2041a041b5 .emp .emp))) (.node1
    0x80c000c03 (.node1 0x2012901295 (.node1 0x222802291 .emp .emp) (.node1 0x23ec03e81 .emp .emp))
    (.node1 0x21b301b31 (.node1 0x22e802e91 .emp .emp) (.node1 0x2049a049b5 .emp .emp)))) (.node1
    0x2005500555 (.node1 0x209c009e1 (.node1 0x210701071 (.node1 0x220402051 .emp .emp) (.node1
    0x23a703a81 .emp .emp)) (.node1 0x2019001905 (.node1 0x22a402aa1 .emp .emp) (.node1 0x2045d04595
    .emp .emp))) (.node1 0x2000c400c49 (.node1 0x214a014b1 (.node1 0x2124802460 .emp .emp) (.node1
    0x242704281 .emp .emp)) (.node1 0x81d501d63 (.node1 0x232803291 .emp .emp) .emp))))) (.node1
    0x20019001a5 (.node1 0x202a002d1 (.node1 0x204300431 (.node1 0x207300731 (.node1 0x200d000dc5
    (.node1 0x2001d901da9 .emp .emp) (.node1 0x235303581 .emp .emp)) (.node1 0x2016401635 (.node1
    0x2259025a1 .emp .emp) (.node1 0x8452240b5 .emp .emp))) (.node1 0x80b800b73 (.node1 0x2012101215
    (.node1 0x222202201 .emp .emp) (.node1 0x23dc03d81 .emp .emp)) (.node1 0x21a201aa1 (.node1
    0x22d802d91 .emp .emp) (.node1 0x20486048b5 .emp .emp)))) (.node1 0x2063005c1 (.node1
    0x209500951 (.node1 0x20fe00ff1 (.node1 0x21fc01fc1 .emp .emp) (.node1 0x239703981 .emp .emp))
    (.node1 0x2018401875 (.node1 0x229e029a1 .emp .emp) (.node1 0x844a044b3 .emp .emp))) (.node1
    0x2000bc00bb9 (.node1 0x214201431 (.node1 0x2023802365 .emp .emp) (.node1 0x241c04181 .emp
    .emp)) (.node1 0x81cd01cd3 (.node1 0x231803191 .emp .emp) .emp)))) (.node1 0x203d003e1 (.node1
    0x2004d004b5 (.node1 0x2008400835 (.node1 0x200ec00ed5 (.node1 0x21ea01ea1 .emp .emp) (.node1
    0x237b03781 .emp .emp)) (.node1 0x217501751 (.node1 0x227802791 .emp .emp) (.node1 0x2042a042b5
    .emp .emp))) (.node1 0x80c800c83 (.node1 0x213201321 (.node1 0x823f22321 .emp .emp) (.node1
    0x23f703f81 .emp .emp)) (.node1 0x21bcb1bb1 (.node1 0x22f802f91 .emp .emp) .emp))) (.node1
    0x2005f005f5 (.node1 0x20a800a71 (.node1 0x812f31105 (.node1 0x1216e20d3 .emp .emp) (.node1
    0x23bb03b81 .emp .emp)) (.node1 0x219901991 (.node1 0x22b902ba1 .emp .emp) (.node1 0x2046804695
    .emp .emp))) (.node1 0x10e3e0cc3 (.node1 0x2015801525 (.node1 0x2024902475 .emp .emp) (.node1
    0x243204381 .emp .emp)) (.node1 0x2001c901c99 (.node1 0x233803391 .emp .emp) .emp)))))) (.node1
    0x2010000e1 (.node1 0x2001500165 (.node1 0x202800281 (.node1 0x803d003e3 (.node1 0x206e006e1
    (.node1 0x200d800d85 (.node1 0x2001d501d69 .emp .emp) (.node1 0x236303501 .emp .emp)) (.node1
    0x2015f015f5 (.node1 0x2025002515 .emp .emp) (.node1 0x2040704035 .emp .emp))) (.node1
    0x80b200b33 (.node1 0x2011d011c5 (.node1 0x2213021b1 .emp .emp) (.node1 0x23cf03d01 .emp .emp))
    (.node1 0x21a501a51 (.node1 0x22d002d11 .emp .emp) (.node1 0x2049f04835 .emp .emp)))) (.node1
    0x205900581 (.node1 0x209a00911 (.node1 0x20f900fa1 (.node1 0x21f601f61 .emp .emp) (.node1
    0x238f03901 .emp .emp)) (.node1 0x2018301835 (.node1 0x229002911 .emp .emp) (.node1 0x2043e04435
    .emp .emp))) (.node1 0x2000b800b79 (.node1 0x213e013e1 (.node1 0x823f22325 .emp .emp) (.node1
    0x240f04101 .emp .emp)) (.node1 0x81c901c93 (.node1 0x231003111 .emp .emp) .emp)))) (.node1
    0x203900391 (.node1 0x205000511 (.node1 0x20002107f5 (.node1 0x200eb00e85 (.node1 0x21e601e61
    .emp .emp) (.node1 0x236a03701 .emp .emp)) (.node1 0x217101711 (.node1 0x227002711 .emp .emp)
    (.node1 0x2042204235 .emp .emp))) (.node1 0x80c400c43 (.node1 0x1144e12d3 (.node1 0x222b022e1
    .emp .emp) (.node1 0x23ef03f01 .emp .emp)) (.node1 0x21b871b71 (.node1 0x22f502f11 .emp .emp)
    .emp))) (.node1 0x2005b00595 (.node1 0x20ae00a21 (.node1 0x210c010b1 (.node1 0x220a02091 .emp
    .emp) (.node1 0x23af03b01 .emp .emp)) (.node1 0x2018801945 (.node1 0x22b102b21 .emp .emp)
    (.node1 0x2025514615 .emp .emp))) (.node1 0x2000c800c89 (.node1 0x2115e015c0 (.node1
    0x2024202425 .emp .emp) (.node1 0x242f04301 .emp .emp)) (.node1 0x81d901da3 (.node1 0x233003311
    .emp .emp) .emp))))) (.node1 0x2001e001e5 (.node1 0x803100313 (.node1 0x204a00481 (.node1
    0x207000771 (.node1 0x200e200e05 (.node1 0x401e3b1de1 .emp .emp) (.node1 0x235d03601 .emp .emp))
    (.node1 0x216801681 (.node1 0x226102621 .emp .emp) (.node1 0x2041204135 .emp .emp))) (.node1
    0x80bc00bb3 (.node1 0x2012501255 (.node1 0x222572241 .emp .emp) (.node1 0x2242cb3e01 .emp .emp))
    (.node1 0x21b181ae5 (.node1 0x22e002e11 .emp .emp) (.node1 0x2049204935 .emp .emp)))) (.node1
    0x206000611 (.node1 0x209900991 (.node1 0x210201031 (.node1 0x220102001 .emp .emp) (.node1
    0x2039f03a05 .emp .emp)) (.node1 0x2018b018b5 (.node1 0x22a102a21 .emp .emp) (.node1
    0x2047b047c0 .emp .emp))) (.node1 0x2000c000c09 (.node1 0x214601471 (.node1 0x20233023b5 .emp
    .emp) (.node1 0x243a04201 .emp .emp)) (.node1 0x81d101d13 (.node1 0x232003211 .emp .emp)
    .emp)))) (.node1 0x803500353 (.node1 0x20051004f5 (.node1 0x2008800885 (.node1 0x20f100f21
    (.node1 0x21ee01ef1 .emp .emp) (.node1 0x239c03801 .emp .emp)) (.node1 0x217d017a1 (.node1
    0x228002811 .emp .emp) (.node1 0x2043704335 .emp .emp))) (.node1 0x80ce20af9 (.node1 0x213801361
    (.node1 0x223802361 .emp .emp) (.node1 0x23ff04001 .emp .emp)) (.node1 0x21c101c11 (.node1
    0x230503011 .emp .emp) .emp))) (.node1 0x206500651 (.node1 0x20ab00ab1 (.node1 0x2011301145
    (.node1 0x2021f12121 .emp .emp) (.node1 0x23bf03c01 .emp .emp)) (.node1 0x219d019d1 (.node1
    0x22c002c11 .emp .emp) (.node1 0x2047004715 .emp .emp))) (.node1 0x200cf00cf5 (.node1
    0x2015701565 (.node1 0x2024b024b5 .emp .emp) (.node1 0x243f04401 .emp .emp)) (.node1
    0x2001cd01cd9 (.node1 0x234003411 .emp .emp) .emp))))))) (.node1 0x200700071 (.node1 0x200b000c1
    (.node1 0x2001300135 (.node1 0x202700261 (.node1 0x803c003c3 (.node1 0x206e006c1 (.node1
    0x200d500d65 (.node1 0x2001d301d39 .emp .emp) (.node1 0x834b034c3 .emp .emp)) (.node1
    0x2015f015d5 (.node1 0x2264824d5 .emp .emp) (.node1 0x203fe03ff5 .emp .emp))) (.node1
    0x80b100b13 (.node1 0x2011a011a5 (.node1 0x221a02191 .emp .emp) (.node1 0x23d003cc1 .emp .emp))
    (.node1 0x219c01a31 (.node1 0x22cc02cd1 .emp .emp) (.node1 0x2047d047e5 .emp .emp)))) (.node1
    0x205800561 (.node1 0x20a4b08f1 (.node1 0x20f800f81 (.node1 0x21f5b1f41 .emp .emp) (.node1
    0x238b038c1 .emp .emp)) (.node1 0x2018101815 (.node1 0x2288028d1 .emp .emp) (.node1 0x20442043f5
    .emp .emp))) (.node1 0x2000b700b59 (.node1 0x213d013c1 (.node1 0x2023002305 .emp .emp) (.node1
    0x240b040c1 .emp .emp)) (.node1 0x21c101c71 (.node1 0x230c030d1 .emp .emp) .emp)))) (.node1
    0x203900371 (.node1 0x204f004f1 (.node1 0x807e007e3 (.node1 0x200e600e65 (.node1 0x21e401e41
    .emp .emp) (.node1 0x236b036c1 .emp .emp)) (.node1 0x216f016f1 (.node1 0x2268026d1 .emp .emp)
    (.node1 0x2041e041f5 .emp .emp))) (.node1 0x80c100c23 (.node1 0x2012a012b5 (.node1 0x222c022c1
    .emp .emp) (.node1 0x23eb03ec1 .emp .emp)) (.node1 0x21b661b51 (.node1 0x22ec02ed1 .emp .emp)
    (.node1 0x2049e049f5 .emp .emp)))) (.node1 0x2005700575 (.node1 0x20a100a01 (.node1 0x210901091
    (.node1 0x220902071 .emp .emp) (.node1 0x23ab03ac1 .emp .emp)) (.node1 0x2019101925 (.node1
    0x22ad02ae1 .emp .emp) (.node1 0x2045c045d5 .emp .emp))) (.node1 0x2000c500c69 (.node1
    0x115ce14d3 (.node1 0x2024102405 .emp .emp) (.node1 0x2426042c1 .emp .emp)) (.node1 0x81d801d83
    (.node1 0x232c032d1 .emp .emp) .emp))))) (.node1 0x2001d001c5 (.node1 0x202b002b4 (.node1
    0x204500451 (.node1 0x206f00751 (.node1 0x200dd00de5 (.node1 0x2001d001dc9 .emp .emp) (.node1
    0x235f035c1 .emp .emp)) (.node1 0x2016501665 (.node1 0x2262025e1 .emp .emp) (.node1 0x2040e040f5
    .emp .emp))) (.node1 0x80b900b93 (.node1 0x2012201235 (.node1 0x222202221 .emp .emp) (.node1
    0x23db03dc1 .emp .emp)) (.node1 0x21ac01ac1 (.node1 0x402fab2dd1 .emp .emp) (.node1 0x2048e048f5
    .emp .emp)))) (.node1 0x205f005f1 (.node1 0x209800971 (.node1 0x210101011 (.node1 0x21fd01fe1
    .emp .emp) (.node1 0x239b039c1 .emp .emp)) (.node1 0x2018901895 (.node1 0x229d029e1 .emp .emp)
    (.node1 0x844e044f3 .emp .emp))) (.node1 0x2000bd00bd9 (.node1 0x214501451 (.node1 0x2023902395
    .emp .emp) (.node1 0x241b041c1 .emp .emp)) (.node1 0x81cc01cf3 (.node1 0x231c031d1 .emp .emp)
    .emp)))) (.node1 0x803300333 (.node1 0x2004d004d5 (.node1 0x2008500855 (.node1 0x20f000f01
    (.node1 0x21ec01ec1 .emp .emp) (.node1 0x2377037c1 .emp .emp)) (.node1 0x217f01781 (.node1
    0x227c027d1 .emp .emp) (.node1 0x2042e042f5 .emp .emp))) (.node1 0x80c900ca3 (.node1 0x213301341
    (.node1 0x223002341 .emp .emp) (.node1 0x23fb03fc1 .emp .emp)) (.node1 0x21bd01be1 (.node1
    0x22fc02fd1 .emp .emp) .emp))) (.node1 0x2006000615 (.node1 0x209d00a91 (.node1 0x2011201125
    (.node1 0x221002101 .emp .emp) (.node1 0x23b703bc1 .emp .emp)) (.node1 0x219b019b1 (.node1
    0x22bd02be1 .emp .emp) (.node1 0x2046c046d5 .emp .emp))) (.node1 0x210e300e30 (.node1
    0x2015601545 (.node1 0x2024902495 .emp .emp) (.node1 0x243b043c1 .emp .emp)) (.node1
    0x2001cb01cb9 (.node1 0x233c033d1 .emp .emp) .emp)))))) (.node1 0x201000101 (.node1 0x2001800185
    (.node1 0x202b002b1 (.node1 0x2004000415 (.node1 0x207200701 (.node1 0x200d900da5 (.node1
    0x2001d801d89 .emp .emp) (.node1 0x235703541 .emp .emp)) (.node1 0x2016101615 (.node1
    0x2025402555 .emp .emp) (.node1 0x2040604075 .emp .emp))) (.node1 0x80b700b53 (.node1
    0x2011e011e5 (.node1 0x2220821d5 .emp .emp) (.node1 0x23d303d41 .emp .emp)) (.node1 0x21a901a81
    (.node1 0x22d902d51 .emp .emp) (.node1 0x2048a04875 .emp .emp)))) (.node1 0x205a005a1 (.node1
    0x209300931 (.node1 0x4010fb0fc1 (.node1 0x401ffb1f91 .emp .emp) (.node1 0x239803941 .emp .emp))
    (.node1 0x2018501855 (.node1 0x229402951 .emp .emp) (.node1 0x2044604475 .emp .emp))) (.node1
    0x2000b900b99 (.node1 0x214101411 (.node1 0x2023002345 .emp .emp) (.node1 0x241304141 .emp
    .emp)) (.node1 0x81cb01cb3 (.node1 0x231403151 .emp .emp) .emp)))) (.node1 0x203c003c1 (.node1
    0x2004800485 (.node1 0x2008300815 (.node1 0x200ea00ea5 (.node1 0x21e801e81 .emp .emp) (.node1
    0x237303741 .emp .emp)) (.node1 0x217501731 (.node1 0x227402751 .emp .emp) (.node1 0x2042b04275
    .emp .emp))) (.node1 0x80c500c63 (.node1 0x2008e11301 (.node1 0x223002301 .emp .emp) (.node1
    0x23f803f41 .emp .emp)) (.node1 0x21bab1b91 (.node1 0x22f402f51 .emp .emp) .emp))) (.node1
    0x2005b005b5 (.node1 0x20a400a41 (.node1 0x210d010d1 (.node1 0x220b020b1 .emp .emp) (.node1
    0x23c573b41 .emp .emp)) (.node1 0x11a5e1963 (.node1 0x22b502b61 .emp .emp) (.node1 0x2046404655
    .emp .emp))) (.node1 0x2000c900ca9 (.node1 0x2016201505 (.node1 0x2024402455 .emp .emp) (.node1
    0x243304341 .emp .emp)) (.node1 0x81d001dc3 (.node1 0x232f03351 .emp .emp) .emp))))) (.node1
    0x803130221 (.node1 0x203300331 (.node1 0x204a004a1 (.node1 0x207b00791 (.node1 0x200e200e25
    (.node1 0x21e181de5 .emp .emp) (.node1 0x235b03641 .emp .emp)) (.node1 0x216c016b1 (.node1
    0x22c272651 .emp .emp) (.node1 0x2041604175 .emp .emp))) (.node1 0x80bd00bd3 (.node1
    0x2012601275 (.node1 0x2227b2261 .emp .emp) (.node1 0x23e303e41 .emp .emp)) (.node1 0x21b301b11
    (.node1 0x22e902e51 .emp .emp) (.node1 0x2049b04975 .emp .emp)))) (.node1 0x206200631 (.node1
    0x209b009b1 (.node1 0x210701051 (.node1 0x220202021 .emp .emp) (.node1 0x203a303a45 .emp .emp))
    (.node1 0x2018d018e5 (.node1 0x22a502a61 .emp .emp) (.node1 0x2045404555 .emp .emp))) (.node1
    0x2000c100c29 (.node1 0x214901491 (.node1 0x1246e23d3 .emp .emp) (.node1 0x242304241 .emp .emp))
    (.node1 0x81d301d33 (.node1 0x232903251 .emp .emp) .emp)))) (.node1 0x803900373 (.node1
    0x2005100515 (.node1 0x20087008a5 (.node1 0x20f400f41 (.node1 0x21f101f11 .emp .emp) (.node1
    0x238703841 .emp .emp)) (.node1 0x217c017c1 (.node1 0x228402851 .emp .emp) (.node1 0x2043604375
    .emp .emp))) (.node1 0x2000b100b19 (.node1 0x213901381 (.node1 0x223902391 .emp .emp) (.node1
    0x240304041 .emp .emp)) (.node1 0x21c301c31 (.node1 0x230403051 .emp .emp) .emp))) (.node1
    0x206a00681 (.node1 0x20aa00ad1 (.node1 0x2011801165 (.node1 0x221002141 .emp .emp) (.node1
    0x23c303c41 .emp .emp)) (.node1 0x219f019f1 (.node1 0x22c402c51 .emp .emp) (.node1 0x2047404755
    .emp .emp))) (.node1 0x200d300d15 (.node1 0x2015801585 (.node1 0x224d024e1 .emp .emp) (.node1
    0x244304441 .emp .emp)) (.node1 0x2001cc01cf9 (.node1 0x234403451 .emp .emp) .emp))))))))))

def vSeg (v : ℕ) : List ℕ :=
  match ntGet vSegTbl v with
  | some w => decToks w
  | none => []

def headVid : List ℕ → ℕ → ℕ
  | [], t => t
  | u :: _, _ => u

theorem headVid_append : ∀ (ncs cs : List ℕ) (t : ℕ),
    headVid (ncs ++ cs) t = headVid ncs (headVid cs t)
  | [], _, _ => rfl
  | _ :: _, _, _ => rfl

def encChain : List ℕ → ℕ → List LTok
  | [], t => enc19 (vSeg t)
  | u :: cs, t => enc19 (vSeg u) ++ encChain cs t

theorem notHeadS4_encChain : ∀ (cs : List ℕ) (t : ℕ), notHeadS4 (encChain cs t) = true
  | [], t => notHeadS4_enc19 (vSeg t)
  | u :: rest, t => notHeadS4_enc19_append (vSeg u) (encChain rest t) (notHeadS4_encChain rest t)

def flatVSegs : List ℕ → List ℕ
  | [] => []
  | u :: us => vSeg u ++ flatVSegs us

theorem encChain_prepend : ∀ (ncs cs : List ℕ) (t : ℕ),
    enc19 (flatVSegs ncs) ++ encChain cs t = encChain (ncs ++ cs) t
  | [], _, _ => rfl
  | u :: us, cs, t => by
      simp only [flatVSegs, enc19_append, List.append_assoc, List.cons_append, encChain]
      exact congrArg (enc19 (vSeg u) ++ ·) (encChain_prepend us cs t)

-- Packed Primitive Tables & Decoders
noncomputable def primTTbl_LL : NatTbl :=
    (.node1 0x718063050000000004a03804630700015401 (.node1 0x40106305000000000001281463050000f801
    (.node1 0x4a021046307000000000000401063050000dc05 (.node1
    0x4a021008307000000000000400c83050000dc01 (.node1 0x4a0430c2307000000000000730c230500011c01
    (.node1 0x128108205000000000000001c60030900b701 (.node1 0x940a604000000000000000106020000c801
    .emp .emp) (.node1 0x4a0508c6207000000000000808c62050000f805 .emp .emp)) (.node1
    0x128084110862090000000001004108620700010801 (.node1 0x2002310882080000000094042014820800013c01
    .emp .emp) (.node1 0x2502844306000000000000040443040000d005 .emp .emp))) (.node1
    0x1280e2110883090000000020023108830800012101 (.node1 0x40843040000000001002188430700009f01
    (.node1 0x80884205000000002004308842080000a301 .emp .emp) (.node1
    0x2002310464080000000094042010640800013c00 .emp .emp)) (.node1
    0x4a0318464070000001280e21104640900009b01 (.node1 0x818c2205000000002004318c22080000bb05 .emp
    .emp) (.node1 0x800882606000000000025010826060000fc05 .emp .emp)))) (.node1
    0x800882210c230a000002501082210c230a00014801 (.node1 0x25021483060000000094085884630800006301
    (.node1 0x25018c22060000000094071088220800005b01 (.node1
    0x8008c4210c220a000002501080510c220a00015c01 .emp .emp) (.node1
    0x4a0420842070000000000007180a20500010005 .emp .emp)) (.node1
    0x2002208443080000000094042084430800010401 (.node1 0x400d02050000000000012811020500011c01 .emp
    .emp) (.node1 0x718045050000000004a03804450700016005 .emp .emp))) (.node1
    0x8010ca306000000000025018ca30600012001 (.node1 0x100320c40070000000004a04208030700012003
    (.node1 0x2004308c6208000000009406308c620800013401 .emp .emp) (.node1
    0x100218c62070000000004a0318c620700012405 .emp .emp)) (.node1
    0x4a021044507000000000000401045050000e801 (.node1 0x100408842070000000004a05088420700010c05 .emp
    .emp) .emp)))) (.node1 0x25018c23060000000094071088230800006701 (.node1
    0x102020000000000004008620500005b01 (.node1 0x80884305000000002004308843080000af01 (.node1
    0x1280841050000000000000010040300008c01 (.node1 0x800882210c220a000002501082210c220a00013c01
    .emp .emp) (.node1 0x4088204000000000100218882070000ab05 .emp .emp)) (.node1
    0x2002310c62080000000094042018620800013c01 (.node1 0x94071088a2080000000001001188a20700010501
    .emp .emp) (.node1 0x2002208464080000000094042084640800011c05 .emp .emp))) (.node1
    0x8019483060000000000250214830600013801 (.node1 0x206303000000000008010c630600008f01 (.node1
    0x25021482060000000094085884620800005701 .emp .emp) (.node1
    0x2004310862080000000094063108620800013405 .emp .emp)) (.node1
    0xe9020000000000007180450500005701 (.node1 0x1c6008842070000001280e01088420900016805 .emp .emp)
    (.node1 0x8008c46060000000000250108090600011c05 .emp .emp)))) (.node1
    0x8008c4210c230a000002501080510c230a00016801 (.node1
    0x128084108c6309000000000100408c630700011401 (.node1 0x4a021008207000000000000400c82050000d001
    (.node1 0x4a0430c2207000000000000730c220500011001 .emp .emp) (.node1
    0x4a02104a2070000000000004010a2050000e805 .emp .emp)) (.node1
    0x2002310443080000000094042010430800012401 (.node1 0x10210c2206000000040086210c22090000cb05 .emp
    .emp) (.node1 0x401045050000000000012814450500010405 .emp .emp))) (.node1
    0x8008c4206000000000025010805060000ec01 (.node1 0x39862040000000001c60108620700007701 (.node1
    0x2002208882080000000094042088820800011c01 .emp .emp) (.node1
    0x940700844308000000002002208443080000e505 .emp .emp)) (.node1
    0x2501c02606000000000008008826060000dd01 (.node1 0x1280e0108c6209000000040044108c620900010d05
    .emp .emp) .emp))))) (.node1 0x4a042080307000000000000718063050000f405 (.node1
    0x2502162106000000000000718023050000d901 (.node1 0x2501c02206000000000008008822060000ad01
    (.node1 0x1280e0108843090000000400441088430900010101 (.node1
    0x940630400000000002501c4220600002f01 (.node1 0x94089040000000000000000e9020000e001 .emp .emp)
    (.node1 0x940700888208000000002002208882080000fd05 .emp .emp)) (.node1
    0x4a0318c62070000001280e2110c620900009b01 (.node1 0x7180a2050000000004a03804a20700016001 .emp
    .emp) (.node1 0x12810a5050000000004a042c4240700004705 .emp .emp))) (.node1
    0x8020883060000000000250288830600012001 (.node1 0x2502884306000000000000040843040000dc01 (.node1
    0x4a050884207000000000000808842050000e001 .emp .emp) (.node1
    0x40044110862090000001280841108620900012c05 .emp .emp)) (.node1
    0x940420846408000000000008020464060000f801 (.node1 0x100330c22070000000004a0430c220700013c05
    .emp .emp) (.node1 0x40086605000000000001280c660500010405 .emp .emp)))) (.node1
    0x40086210c23090000001280c6210c230900015001 (.node1 0x40044108c6309000000128084108c630900013801
    (.node1 0x4a021042207000000000000401022050000b801 (.node1
    0x2004318c2208000000009406318c220800013401 .emp .emp) (.node1
    0x25018ca2060000000094071088a20800008b05 .emp .emp)) (.node1
    0x100218443070000000004a03184430700010c01 (.node1 0x2501c02210c220a000000800882210c220a00011d05
    .emp .emp) (.node1 0x9407108845080000000001001188450700010505 .emp .emp))) (.node1
    0x1001188a3070000000004a02101030700013801 (.node1 0x100110463070000000004a02104630700010003
    (.node1 0x40046208c6209000000128084020c620900014c01 .emp .emp) (.node1
    0x25021862060000000000000398620400010005 .emp .emp)) (.node1
    0x4a02100a507000000000000400ca50500010001 (.node1 0x100320842070000000004a04208420700012405 .emp
    .emp) .emp)))) (.node1 0x4a021042307000000000000401023050000c401 (.node1
    0x940a2040000000000000001020200009801 (.node1 0x4a050884307000000000000808843050000ec01 (.node1
    0x12810b005000000000000718022050000cd01 (.node1 0x40086210c22090000001280c6210c220900014401 .emp
    .emp) (.node1 0x2502888206000000000000040882040000e805 .emp .emp)) (.node1
    0x128084028862090000000000250216030600021101 (.node1 0x4010a2050000000000012814a20500010401 .emp
    .emp) (.node1 0x940420846408000000000008020464060000f805 .emp .emp))) (.node1
    0x1001104a3070000000004a02104a30700011801 (.node1 0x400cc3050000000000012810c30500011001 (.node1
    0x40044108c6209000000128084108c620900012c01 .emp .emp) (.node1
    0x40046210862090000001280840288620900014c05 .emp .emp)) (.node1
    0x25018c45060000000094071088450800008b01 (.node1 0x2501c422088420a0000000400462088420900010d05
    .emp .emp) .emp))) (.node1 0x2004318c2308000000009406318c230800014001 (.node1
    0xe300883060000000094070088830800017c01 (.node1 0x940700884308000000002002208843080000f101
    (.node1 0x1280e010884209000000040044108842090000f501 .emp .emp) (.node1
    0x4a021010207000000000000400d020500010005 .emp .emp)) (.node1
    0x4a042c4240700000000000e3004640600010d01 (.node1 0x940a210c2208000000000010210c220600010805
    .emp .emp) (.node1 0x400ca5050000000000012810a50500011c05 .emp .emp))) (.node1
    0x40046205000000000001280840050900bf01 (.node1 0x940631086208000002501c422108620a0000ab01
    (.node1 0x100218882070000000004a03188820700012401 .emp .emp) (.node1
    0x40443040000000001002184430700009305 .emp .emp)) (.node1 0x106020000000000004008660500008b01
    (.node1 0x808c6205000000002004308c62080000bb05 .emp .emp) .emp))))))
noncomputable def primTTbl_LR : NatTbl :=
    (.node1 0x100110463070000000004a02104630700010001 (.node1 0x400c8305000000000100320c400705000c05
    (.node1 0x128146305000000000000002063030000cc05 (.node1 0x701000000000000038c020403001701
    (.node1 0x4a042c043070000000001c60088430700011101 (.node1
    0x1280e01050000000000004004410500009101 (.node1 0x2501080906000000000000020069040000f001 .emp
    .emp) (.node1 0x1d020300000000000e3008820600006705 .emp .emp)) (.node1
    0x4a051086207000000000000810862050000f801 (.node1 0x8019482060000000000250214820600012c01 .emp
    .emp) (.node1 0x940420104308000000000008019043060000f805 .emp .emp))) (.node1
    0x100218883070000000004a03188830700013001 (.node1 0x940420884308000000000008020843060000ec01
    (.node1 0x12808410884209000000000100408842070000f001 .emp .emp) (.node1
    0x1c6010862070000001280e01108620900018005 .emp .emp)) (.node1
    0x4046404000000000100218464070000ab01 (.node1 0x40046218c2209000000128084030c220900014c05 .emp
    .emp) (.node1 0x4a038844607000000000008008c46060000f505 .emp .emp)))) (.node1
    0x4a038844210c230b0000008008c4210c230a00014101 (.node1 0x1c6008c63070000001280e0108c630900018c01
    (.node1 0x202203000000000008010c220600006b01 (.node1
    0x2501c42218c220a000000040046218c220900012501 .emp .emp) (.node1
    0x4a03804a2070000000001001104a2070000ed05 .emp .emp)) (.node1
    0x1280e211044309000000002002310443080000fd01 (.node1 0x730c22050000000038c0210c220800008705 .emp
    .emp) (.node1 0x100110445070000000004a02104450700010c05 .emp .emp))) (.node1
    0x4010a3050000000000012814a30500011001 (.node1 0x718063050000000004a03804630700015403 (.node1
    0x100408c62070000000004a0508c620700012401 .emp .emp) (.node1
    0x9404201862080000000000080198620600011005 .emp .emp)) (.node1
    0x128144505000000000000002045030000d801 (.node1 0x40046208842090000001280840208420900013405 .emp
    .emp) .emp)))) (.node1 0x202303000000000008010c230600007701 (.node1
    0x2501082206000000000000020082040000a801 (.node1 0x12808410884309000000000100408843070000fc01
    (.node1 0x4a05030000000000000000080100007c01 (.node1
    0x4a038844210c220b0000008008c4210c220a00013501 .emp .emp) (.node1
    0x940420888208000000000008020882060000f805 .emp .emp)) (.node1
    0x8019862060000000000250218620600012c01 (.node1 0x8010ca206000000000025018ca20600011401 .emp
    .emp) (.node1 0x4046404000000000100218464070000ab05 .emp .emp))) (.node1
    0x7180a3050000000004a03804a30700016c01 (.node1 0x100118863070000000004a02100c30700012001 (.node1
    0x1c6008c62070000001280e0108c620900018001 .emp .emp) (.node1
    0x100410862070000000004a05108620700012405 .emp .emp)) (.node1
    0x4a038044507000000000100110445070000ed01 (.node1 0x40044108842090000001280841088420900011405
    .emp .emp) (.node1 0x20069040000000000000940890400010c05 .emp .emp)))) (.node1
    0x2501c42218c230a000000040046218c230900013101 (.node1 0x4a0508c6307000000000000808c630500010401
    (.node1 0x1cc30300000000000e3008430600005b01 (.node1 0x4a042c042070000000001c60088420700010501
    .emp .emp) (.node1 0x12814a2050000000000000020a2030000d805 .emp .emp)) (.node1
    0x8019043060000000000250210430600011401 (.node1 0x2501082210c220a000000002008210c220800011805
    .emp .emp) (.node1 0x100118845070000000004a02100a50700012c05 .emp .emp))) (.node1
    0x2006504000000000000094085040000dc01 (.node1 0x1280e0110862090000000400441108620900010d01
    (.node1 0x1280e2110882090000000020023108820800011501 .emp .emp) (.node1
    0x4a0318443070000001280e21104430900008305 .emp .emp)) (.node1
    0x1280c66050000000004a03884460700007b01 (.node1 0x9406308c6208000002501c42208c620a0000ab05 .emp
    .emp) .emp))))) (.node1 0x4a038046307000000000100110463070000e105 (.node1
    0x4a038042307000000000100110423070000c901 (.node1 0x1280c62050000000004a03884420700004b01
    (.node1 0x940630884308000002501c422088430a00009f01 (.node1 0x8010000000000000200430400003f01
    (.node1 0x38c0210c2208000002501c02210c220a00019001 .emp .emp) (.node1
    0x4a0318882070000001280e21108820900009b05 .emp .emp)) (.node1
    0x40c6204000000000100218c62070000ab01 (.node1 0x1001104a2070000000004a02104a20700010c01 .emp
    .emp) (.node1 0xe300464060000000094070084640800017005 .emp .emp))) (.node1
    0x2002310883080000000094042014830800014801 (.node1 0x25018c63060000000094071088630800007f01
    (.node1 0x128084020842090000000001003208420700010801 .emp .emp) (.node1
    0x2501c422108620a0000000400462108620900012505 .emp .emp)) (.node1
    0x2502846406000000000000040464040000e801 (.node1 0x2501080510c220a0000000004a042c0420700022105
    .emp .emp) (.node1 0x20086040000000000000940a6040000f405 .emp .emp)))) (.node1
    0x2008210c230800000000940a210c230800014001 (.node1 0x808c6305000000002004308c63080000c701
    (.node1 0x128142205000000000000002022030000a801 (.node1
    0x128084030c2209000000000100330c220700012001 .emp .emp) (.node1
    0x20a203000000000008010ca20600009b05 .emp .emp)) (.node1 0x802044306000000000025028443060000fc01
    (.node1 0x1280c6210c220900004a038844210c220b0000bb05 .emp .emp) (.node1
    0x8010c4506000000000025018c450600011405 .emp .emp))) (.node1
    0x400d03050000000000012811030500012801 (.node1 0x40106305000000000001281463050000f803 (.node1
    0xe300882060000000094070088820800017001 .emp .emp) (.node1
    0x250216030600000000000e300443060000f505 .emp .emp)) (.node1
    0x2502104306000000000000038c06040000f001 (.node1 0x9408588462080000000001c6008c620700011d05 .emp
    .emp) .emp)))) (.node1 0x128142305000000000000002023030000b401 (.node1
    0x38c0210c2308000002501c02210c230a00019c01 (.node1 0x128084020843090000000001003208430700011401
    (.node1 0x4a038042207000000000100110422070000bd01 (.node1
    0x2008210c220800000000940a210c220800013401 .emp .emp) (.node1
    0x9404201482080000000000080194820600011005 .emp .emp)) (.node1
    0xe300443060000000094070084430800015801 (.node1 0x1001188a2070000000004a02101020700012c01 .emp
    .emp) (.node1 0x2502846406000000000000040464040000e805 .emp .emp))) (.node1
    0x94071088a3080000000001001188a30700011101 (.node1 0x2501c42208c630a000000040046208c630900013101
    (.node1 0x2501c42208c620a000000040046208c620900012501 .emp .emp) (.node1
    0x1280e2110c6209000000002002310c620800011505 .emp .emp)) (.node1
    0x204503000000000008010c450600009b01 (.node1 0x2004308842080000000094063088420800011c05 .emp
    .emp) .emp))) (.node1 0x128084030c2309000000000100330c230700012c01 (.node1
    0x2002208883080000000094042088830800012801 (.node1 0x4a0318843070000001280e21108430900008f01
    (.node1 0x940630884208000002501c422088420a00009301 .emp .emp) (.node1
    0x128110205000000000000001d02030000f005 .emp .emp)) (.node1
    0x940700846408000000002002208464080000fd01 (.node1 0x9406318c2208000002501c42218c220a0000ab05
    .emp .emp) (.node1 0x38c060400000000002501c0260600015005 .emp .emp))) (.node1
    0x100303000000000000004a040300009c01 (.node1 0x81086205000000002004310862080000bb01 (.node1
    0x8020882060000000000250288820600011401 .emp .emp) (.node1
    0x940420844308000000000008020443060000e005 .emp .emp)) (.node1
    0x2501082606000000000000020086040000d801 (.node1 0x128084108c6209000000000100408c620700010805
    .emp .emp) .emp))))))
noncomputable def primTTbl_RL : NatTbl :=
    (.node1 0x4a038046307000000000100110463070000e101 (.node1
    0x128146305000000000000002063030000cc01 (.node1 0x40106305000000000001281463050000f805 (.node1
    0x40046208c6309000000128084020c62090a015706 (.node1
    0x2501080510c230a0000000004a042c0430700022d01 (.node1 0x1c6003000000000001280e010500010401
    (.node1 0x8008c46060000000000250108090600011c01 .emp .emp) (.node1
    0x40046208c6209000000128084020c620900014c05 .emp .emp)) (.node1
    0x100410862070000000004a05108620700012401 (.node1 0x9404201482080000000000080194820600011001
    .emp .emp) (.node1 0x2002310443080000000094042010430800012405 .emp .emp))) (.node1
    0x4088304000000000100218883070000b701 (.node1 0x100218843070000000004a03188430700011801 (.node1
    0x2004308842080000000094063088420800011c01 .emp .emp) (.node1
    0x39862040000000001c60108620700007705 .emp .emp)) (.node1
    0x1280e2110464090000000020023104640800011501 (.node1 0x2004318c2208000000009406318c220800013405
    .emp .emp) (.node1 0x1280c66050000000004a03884460700007b05 .emp .emp)))) (.node1
    0x1280c6210c230900004a038844210c230b0000c701 (.node1 0x9408588463080000000001c6008c630700012901
    (.node1 0x940710882208000000000100118822070000d501 (.node1
    0x9406318c2208000002501c42218c220a0000ab01 .emp .emp) (.node1
    0x7180a2050000000004a03804a20700016005 .emp .emp)) (.node1
    0x4a0318443070000001280e21104430900008301 (.node1 0x128110205000000000000001d02030000f001 .emp
    .emp) (.node1 0x4a038044507000000000100110445070000ed05 .emp .emp))) (.node1
    0x4a02104a3070000000000004010a3050000f401 (.node1 0x4a042080307000000000000718063050000f403
    (.node1 0x128084108c6209000000000100408c620700010801 .emp .emp) (.node1
    0x2002310c62080000000094042018620800013c05 .emp .emp)) (.node1
    0x401045050000000000012814450500010401 (.node1 0x4a050884207000000000000808842050000e005 .emp
    .emp) .emp)))) (.node1 0x940710882308000000000100118823070000e101 (.node1
    0x40086205000000000001280c62050000d401 (.node1 0x2004308843080000000094063088430800012801
    (.node1 0x100403000000000000004a05030000a801 (.node1
    0x1280c6210c220900004a038844210c220b0000bb01 .emp .emp) (.node1
    0x100218882070000000004a03188820700012405 .emp .emp)) (.node1
    0x9404201862080000000000080198620600011001 (.node1 0x20a203000000000008010ca20600009b01 .emp
    .emp) (.node1 0x4a0318464070000001280e21104640900009b05 .emp .emp))) (.node1
    0x4a0420843070000000000007180a30500010c01 (.node1 0x8010c6306000000000025018c630600010801
    (.node1 0x9408588462080000000001c6008c620700011d01 .emp .emp) (.node1
    0x128084110862090000000001004108620700010805 .emp .emp)) (.node1
    0x718045050000000004a03804450700016001 (.node1 0x1280e010884209000000040044108842090000f505 .emp
    .emp) (.node1 0x2501080906000000000000020069040000f005 .emp .emp)))) (.node1
    0x9406318c2308000002501c42218c230a0000b701 (.node1 0x100408c63070000000004a0508c630700013001
    (.node1 0x400c8205000000000001281082050000ec01 (.node1
    0x2501080510c220a0000000004a042c0420700022101 .emp .emp) (.node1
    0x4010a2050000000000012814a20500010405 .emp .emp)) (.node1
    0x940420104308000000000008019043060000f801 (.node1 0x40086210c22090000001280c6210c220900014405
    .emp .emp) (.node1 0x128144505000000000000002045030000d805 .emp .emp))) (.node1
    0x2501080506000000000000020065040000c001 (.node1 0x1c6010862070000001280e01108620900018001
    (.node1 0x4a0318882070000001280e21108820900009b01 .emp .emp) (.node1
    0x2002208443080000000094042084430800010405 .emp .emp)) (.node1
    0x800882606000000000025010826060000fc01 (.node1 0x40044108c6209000000128084108c620900012c05 .emp
    .emp) .emp))))) (.node1 0x718063050000000004a03804630700015405 (.node1
    0x718023050000000004a03804230700013c01 (.node1 0x800882206000000000025010822060000cc01 (.node1
    0x40044108843090000001280841088430900012001 (.node1 0x2501c42206000000000000400462050000a901
    (.node1 0x730c22050000000038c0210c220800008701 .emp .emp) (.node1
    0x2002208882080000000094042088820800011c05 .emp .emp)) (.node1
    0x1280e2110c6209000000002002310c620800011501 (.node1 0x4a03804a2070000000001001104a2070000ed01
    .emp .emp) (.node1 0x4a042c4240700000000000e3004640600010d05 .emp .emp))) (.node1
    0x2502888306000000000000040883040000f401 (.node1 0x2002310843080000000094042014430800013001
    (.node1 0x40046208842090000001280840208420900013401 .emp .emp) (.node1
    0x940631086208000002501c422108620a0000ab05 .emp .emp)) (.node1
    0x8020464060000000000250284640600011401 (.node1 0x4a0430c2207000000000000730c220500011005 .emp
    .emp) (.node1 0x2501082606000000000000020086040000d805 .emp .emp)))) (.node1
    0x2501082210c230a000000002008210c230800012401 (.node1 0x9406308c6308000002501c42208c630a0000b701
    (.node1 0x40102205000000000001281422050000d401 (.node1
    0x40046218c2209000000128084030c220900014c01 .emp .emp) (.node1
    0x94071088a2080000000001001188a20700010505 .emp .emp)) (.node1
    0x940420844308000000000008020443060000e001 (.node1 0x800882210c220a000002501082210c220a00013c05
    .emp .emp) (.node1 0x204503000000000008010c450600009b05 .emp .emp))) (.node1
    0x4a021010307000000000000400d030500010c01 (.node1 0x4a021046307000000000000401063050000dc03
    (.node1 0x1d020300000000000e3008820600006701 .emp .emp) (.node1
    0x128084028862090000000000250216030600021105 .emp .emp)) (.node1
    0x400ca5050000000000012810a50500011c01 (.node1 0x25021482060000000094085884620800005705 .emp
    .emp) .emp)))) (.node1 0x40102305000000000001281423050000e001 (.node1
    0x730c23050000000038c0210c230800009301 (.node1 0x40046208843090000001280840208430900014001
    (.node1 0x718022050000000004a03804220700013001 (.node1
    0x2501082210c220a000000002008210c220800011801 .emp .emp) (.node1
    0x2002310882080000000094042014820800013c05 .emp .emp)) (.node1
    0x250216030600000000000e300443060000f501 (.node1 0x12814a2050000000000000020a2030000d801 .emp
    .emp) (.node1 0x8020464060000000000250284640600011405 .emp .emp))) (.node1
    0x25018ca3060000000094071088a30800009701 (.node1 0x12810c305000000000000001cc3030000e401 (.node1
    0x9406308c6208000002501c42208c620a0000ab01 .emp .emp) (.node1
    0x4a0318c62070000001280e2110c620900009b05 .emp .emp)) (.node1
    0x9407108845080000000001001188450700010501 (.node1 0x80884205000000002004308842080000a305 .emp
    .emp) .emp))) (.node1 0x40046218c2309000000128084030c230900015801 (.node1
    0x9407008883080000000020022088830800010901 (.node1 0x2002208843080000000094042088430800011001
    (.node1 0x40044108842090000001280841088420900011401 .emp .emp) (.node1
    0x400d02050000000000012811020500011c05 .emp .emp)) (.node1
    0xe300464060000000094070084640800017001 (.node1 0x8008c4210c220a000002501080510c220a00015c05
    .emp .emp) (.node1 0x2502104306000000000000038c06040000f005 .emp .emp))) (.node1
    0x1280840050000000000000010030300008001 (.node1 0x2501c422108620a0000000400462108620900012501
    (.node1 0x940420888208000000000008020882060000f801 .emp .emp) (.node1
    0x100218443070000000004a03184430700010c05 .emp .emp)) (.node1
    0x40086605000000000001280c660500010401 (.node1 0x2004308c6208000000009406308c620800013405 .emp
    .emp) .emp))))))
noncomputable def primTTbl_RR : NatTbl :=
    (.node1 0x4a021046307000000000000401063050000dc01 (.node1
    0x100320c40070000000004a04208030700012005 (.node1 0x94085040000000000250216210601001301 (.node1
    0x38c020400000000002501c0220600012001 (.node1 0x1c6008843070000001280e01088430900017401 (.node1
    0x40044105000000000001280841050000b001 (.node1 0x20069040000000000000940890400010c01 .emp .emp)
    (.node1 0xe300882060000000094070088820800017005 .emp .emp)) (.node1
    0x40046210862090000001280840288620900014c01 (.node1 0x4a0420842070000000000007180a20500010001
    .emp .emp) (.node1 0x8019043060000000000250210430600011405 .emp .emp))) (.node1
    0x9404208883080000000000080208830600010401 (.node1 0x8020843060000000000250288430600010801
    (.node1 0x100408842070000000004a05088420700010c01 .emp .emp) (.node1
    0x1280e0110862090000000400441108620900010d05 .emp .emp)) (.node1
    0x100218464070000000004a03184640700012401 (.node1 0x128084030c2209000000000100330c220700012005
    .emp .emp) (.node1 0x106020000000000004008660500008b05 .emp .emp)))) (.node1
    0x10210c2306000000040086210c23090000d701 (.node1 0x1280e0108c6309000000040044108c630900011901
    (.node1 0x8010c2206000000000025018c22060000e401 (.node1 0x818c2205000000002004318c22080000bb01
    .emp .emp) (.node1 0x1001104a2070000000004a02104a20700010c05 .emp .emp)) (.node1
    0x40443040000000001002184430700009301 (.node1 0x38c0210c2208000002501c02210c220a00019005 .emp
    .emp) (.node1 0x25018c45060000000094071088450800008b05 .emp .emp))) (.node1
    0x12814a3050000000000000020a3030000e401 (.node1 0x4a038046307000000000100110463070000e103
    (.node1 0x4a0508c6207000000000000808c62050000f801 .emp .emp) (.node1
    0x8019862060000000000250218620600012c05 .emp .emp)) (.node1
    0x100118845070000000004a02100a50700012c01 (.node1 0x128084020842090000000001003208420700010805
    .emp .emp) .emp)))) (.node1 0x8010c2306000000000025018c23060000f001 (.node1
    0x20082040000000000000940a2040000c401 (.node1 0x100408843070000000004a05088430700011801 (.node1
    0x9404201443080000000000012810b0050801e901 (.node1 0x10210c2206000000040086210c22090000cb01 .emp
    .emp) (.node1 0x8020882060000000000250288820600011405 .emp .emp)) (.node1
    0x25021862060000000000000398620400010001 (.node1 0x4a02104a2070000000000004010a2050000e801 .emp
    .emp) (.node1 0x100218464070000000004a03184640700012405 .emp .emp))) (.node1
    0x4a03804a3070000000001001104a3070000f901 (.node1 0x4a02100c307000000000000400cc3050000f401
    (.node1 0x1280e0108c6209000000040044108c620900010d01 .emp .emp) (.node1
    0x4a051086207000000000000810862050000f805 .emp .emp)) (.node1
    0x100110445070000000004a02104450700010c01 (.node1 0x940630884208000002501c422088420a00009305
    .emp .emp) (.node1 0x94089040000000000000000e9020000e005 .emp .emp)))) (.node1
    0x818c2305000000002004318c23080000c701 (.node1 0x1d030300000000000e3008830600007301 (.node1
    0xe300843060000000094070088430800016401 (.node1 0x1c6008842070000001280e01088420900016801 .emp
    .emp) (.node1 0x1001188a2070000000004a02101020700012c05 .emp .emp)) (.node1
    0x12810a5050000000004a042c4240700004701 (.node1 0x2008210c220800000000940a210c220800013405 .emp
    .emp) (.node1 0x4a02100a507000000000000400ca50500010005 .emp .emp))) (.node1
    0x2501c42208c630a000000040046208c630900013104 (.node1
    0x40044110862090000001280841108620900012c01 (.node1 0x4088204000000000100218882070000ab01 .emp
    .emp) (.node1 0x1280e211044309000000002002310443080000fd05 .emp .emp)) (.node1
    0x4a038844607000000000008008c46060000f501 (.node1 0x2501c42208c620a000000040046208c620900012505
    .emp .emp) .emp))))) (.node1 0x100110463070000000004a02104630700010005 (.node1
    0x100110423070000000004a0210423070000e801 (.node1 0x4a038844207000000000008008c42060000c501
    (.node1 0x2501c422088430a0000000400462088430900011901 (.node1
    0x2004304000000000000094063040000b801 (.node1 0x2501c02210c220a000000800882210c220a00011d01 .emp
    .emp) (.node1 0x1280e2110882090000000020023108820800011505 .emp .emp)) (.node1
    0x100218c62070000000004a0318c620700012401 (.node1 0x25018ca2060000000094071088a20800008b01 .emp
    .emp) (.node1 0x940700846408000000002002208464080000fd05 .emp .emp))) (.node1
    0x9404201483080000000000080194830600011c01 (.node1 0x940710886308000000000100118863070000f901
    (.node1 0x100320842070000000004a04208420700012401 .emp .emp) (.node1
    0x81086205000000002004310862080000bb05 .emp .emp)) (.node1
    0x2002310464080000000094042010640800013c01 (.node1 0x4a042c042070000000001c60088420700010505
    .emp .emp) (.node1 0x940a604000000000000000106020000c805 .emp .emp)))) (.node1
    0x940a210c2308000000000010210c230600011401 (.node1 0x2004308c6308000000009406308c630800014001
    (.node1 0x100118822070000000004a0210082070000fc01 (.node1
    0x100330c22070000000004a0430c220700013c01 .emp .emp) (.node1
    0x8010ca206000000000025018ca20600011405 .emp .emp)) (.node1
    0x2502844306000000000000040443040000d001 (.node1 0x4a038844210c220b0000008008c4210c220a00013505
    .emp .emp) (.node1 0x4a021044507000000000000401045050000e805 .emp .emp))) (.node1
    0x128110305000000000000001d03030000fc01 (.node1 0x128146305000000000000002063030000cc03 (.node1
    0x940700888208000000002002208882080000fd01 .emp .emp) (.node1
    0xe300443060000000094070084430800015805 .emp .emp)) (.node1
    0x38c060400000000002501c0260600015001 (.node1 0x1c6008c62070000001280e0108c620900018005 .emp
    .emp) .emp)))) (.node1 0x100118823070000000004a02100830700010801 (.node1
    0x2501c02210c230a000000800882210c230a00012901 (.node1 0x100320843070000000004a04208430700013001
    (.node1 0x100110422070000000004a0210422070000dc01 (.node1
    0x940a210c2208000000000010210c220600010801 .emp .emp) (.node1
    0x8019482060000000000250214820600012c05 .emp .emp)) (.node1
    0x940700844308000000002002208443080000e501 (.node1 0x4a021010207000000000000400d020500010001
    .emp .emp) (.node1 0xe9020000000000007180450500005705 .emp .emp))) (.node1
    0x20a303000000000008010ca3060000a701 (.node1 0x940420106408000000000100320c40070c011103 (.node1
    0x808c6205000000002004308c62080000bb01 .emp .emp) (.node1 0x40c6204000000000100218c62070000ab05
    .emp .emp)) (.node1 0x8010c4506000000000025018c450600011401 (.node1
    0x12808410884209000000000100408842070000f005 .emp .emp) .emp))) (.node1
    0x100330c23070000000004a0430c230700014801 (.node1 0x4a0318883070000001280e2110883090000a701
    (.node1 0x1280e2110843090000000020023108430800010901 (.node1
    0x2501c422088420a0000000400462088420900010d01 .emp .emp) (.node1
    0x1280e2110464090000000020023104640800011500 .emp .emp)) (.node1
    0x2002208464080000000094042084640800011c01 (.node1 0x2501c42218c220a000000040046218c220900012505
    .emp .emp) (.node1 0x2501c02606000000000008008826060000dd05 .emp .emp))) (.node1
    0x4a04030000000000000000070100007001 (.node1 0x2004310862080000000094063108620800013401 (.node1
    0x2502888206000000000000040882040000e801 .emp .emp) (.node1
    0x802044306000000000025028443060000fc05 .emp .emp)) (.node1
    0x20086040000000000000940a6040000f401 (.node1 0x100408c62070000000004a0508c620700012405 .emp
    .emp) .emp))))))
noncomputable def primTTbl : NatTbl :=
    (.node1 0x128084020c6209000000000100320c400709011701 (.node1
    0x100320c40070000000004a04208030700012001 primTTbl_LL primTTbl_LR) (.node1
    0x4a042080307000000000000718063050000f401 primTTbl_RL primTTbl_RR))
noncomputable def primCTurnTbl : NatTbl :=
    (.node1 0x2010000000000000008600306000c05 (.node1 0x3010000000000000044220300002f01 (.node1
    0xc23030000000000011088230500006701 (.node1 0xc22030000000000011088220500005b01 (.node1
    0x2210201001301 .emp .emp) .emp) (.node1 0xc22030000000000011088220500005b09 (.node1
    0x82020000000000000884620400005709 .emp .emp) .emp)) (.node1 0x62020000000000000884420400004b03
    (.node1 0x62020000000000000884420400004b05 (.node1 0x5010000000000000044240300004701 .emp .emp)
    .emp) (.node1 0x5010000000000000044240300004705 (.node1 0x82020000000000000884620400005701 .emp
    .emp) .emp))) (.node1 0xc24030000000000011088240500007305 (.node1
    0x62020000000000000884420400004b01 (.node1 0xc22030000000000011088220500005b05 (.node1
    0x83020000000000000884630400006305 .emp .emp) .emp) (.node1 0xc23030000000000011088230500006705
    (.node1 0x83020000000000000884630400006301 .emp .emp) .emp)) (.node1
    0x3010000000000000044220300002f05 (.node1 0xc22030000000000011088220500005b03 (.node1
    0x82020000000000000884620400005703 .emp .emp) .emp) (.node1 0x400205000c05 (.node1
    0x82020000000000000884620400005705 .emp .emp) .emp))))
noncomputable def primP1Tbl : NatTbl :=
    (.node1 0x3ef7bbbde1100000000000000086003000000000000ee0400230a (.node1
    0xeef7ea0c00000000000000020102000000000000ee04001800 (.node1
    0x3bbdf7bd0f00000000000000044103000000000000ee04001d06 (.node1
    0xeef7bde0e00000000000000004202000000000000ee0400160a (.node1
    0xf7bdeeef7d1400000000000000042403000000000003de05002112 (.node1
    0x3bbdeef7def7bbd1d00000000000011882305000000000000ee04003706 (.node1
    0x3bbdeeeef7bde1900000000000000084503000000000000ee0400270a (.node1
    0x2f7def7deeeeeeeeeee2500000000000000302203000000000000bd04003302 (.node1
    0xf7bdeeeeeee1600000000000000000801000000000003de05001702 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeee36000000000000418862050003deeeef7dee15003f02 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdef7bde24000000000000000842030003deeeef7dee1500210a .emp .emp)) (.node1
    0x3def7bbbbdeeeeeee2100000000000000010502000000000003de05002802 (.node1
    0x3df7bdeef7bbd19000000000000008c62040000000000003d03002e06 (.node1
    0xf7bbbbdf7bbdeeeef7bbdeef7bde38000000000000210c65050003deeeef7dee1500410a .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbde1a000000000000000002010003deeeef7dee15000b0a .emp .emp))) (.node1
    0x3def7bdeeef7bde1d00000000000001088204000000000003de0500300a (.node1
    0x2f7def7bbbde1700000000000000088203000000000000bd0400250a (.node1
    0x3def7bbdeeeeeeee1f00000000000000012302000000000003de05002602 (.node1
    0x3deeeef7deef7bdeeeeeee2b000000000000000102020003deeeef7dee15002202 .emp .emp) .emp) (.node1
    0x3deeeef7deef7def7def7bbde31000000000004310441060003deeeef7dee1500400a .emp .emp)) (.node1
    0xeef7bdeeeeeeeeeee2200000000000000018202000000000000ee04002a02 (.node1
    0x3deeeef7deef7deef7bdef7bbde35000000000004310861060003deeeef7dee1500440a .emp .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeeee33000000000000000182020003deeeef7dee15002a02 .emp .emp)))) (.node1
    0xbdf7bde0e00000000000000004202000000000000bd0400160a (.node1
    0xf7bdef7de1200000000000000082203000000000003de05001f0a (.node1
    0x2f7def7deeeee1900000000000000182203000000000000bd04002702 (.node1
    0xef7bbdee1000000000000000006202000000000000ba04002203 (.node1
    0x3deeeef7deef7bdeeef7ba2b000000000000000c82040003deeeef7dee1500280c .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeef7bbdee2e000000000000000c65030003deeeef7dee15002b02 .emp .emp)) (.node1
    0xf7bdeef7deeeeeeee2200000000000000242303000000000003de05002f02 (.node1
    0xeef7bbdeef7bbd1c000000000000008c6304000000000000ee04003006 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeeeee3b00000000000e308822060003deeeef7dee15004a02 .emp .emp)))
    (.node1 0x3def7bbbbdee1700000000000000006502000000000003de05001e02 (.node1
    0x2f7def7bbbdeeeeeeee2500000000000000248203000000000000bd04003302 (.node1
    0x3df7bdf7bbdeee1b000000000000020c22040000000000003d03003002 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeeee40000000000000718845050003deeeef7dee15004902 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7bdeeeeee31000000000000038841040003deeeef7dee15003402 .emp .emp))
    (.node1 0xbdf7bbdee1200000000000000006302000000000000bd04001a02 (.node1
    0xf7bbbbdf7bbdf7bbdeee28000000000000001061030003deeeef7dee15002502 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdee2d000000000000018c42040003deeeef7dee15003002 .emp .emp))))) (.node1
    0xf7bdeeef7bbbde1c00000000000000088403000000000003de0500290a (.node1
    0xeef7bbdeeef7bde1e00000000000001088304000000000000ee0400320a (.node1
    0xf7bdef7bbd1400000000000000046203000000000003de05002106 (.node1
    0x2f7def7dee13000000000000000c2203000000000000bd04002102 (.node1
    0xeef7ba0c00000000000000000302000000000000ee04000e0c (.node1
    0xf7bbbbdf7bbdef7bbdeeef7bbd34000000000000119062050003deeeef7dee15003d06 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdef7bdeeeeeee30000000000000002042030003deeeef7dee15002d02 .emp .emp))
    (.node1 0xf7bdeef7def7bbd1e00000000000011882305000000000003de05003706 (.node1
    0x3df7bdeeeeeee19000000000000000102020000000000003d03002202 (.node1
    0x3deeeef7deef7bbbbdeeef7bd31000000000000008885040003deeeef7dee15003406 .emp .emp) .emp) (.node1
    0xf7bbbbdf7be9eee1e000000000000000801030003deeeef7dee15001a08 .emp .emp))) (.node1
    0x3def7bdee1100000000000000006202000000000003de05001802 (.node1
    0x2f7def7bbbdeeee1d00000000000000148203000000000000bd04002b02 (.node1
    0xeef7bbea1000000000000000020302000000000000ee04001c00 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7ba32000000000000018845050003deeeef7dee1500350c .emp .emp) .emp) (.node1
    0x3deeeef7deef7def7bd25000000000000008841040003deeeef7dee15002806 .emp .emp)) (.node1
    0xeef7bbbbdeeeeeeeeeeeee2c0000000000000001c502000000000000ee04003402 (.node1
    0x3deeeef7deef7deef7bdeeef7bbd37000000000002320861060003deeeef7dee15004606 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeee39000000000008308c42060003deeeef7dee15004802 .emp .emp))))
    (.node1 0xbdf7bdeee1200000000000000008202000000000000bd04001a02 (.node1
    0xf7bdef7deee1600000000000000102203000000000003de05002302 (.node1
    0x2f7def7bba1300000000000000008203000000000000bd04001b0c (.node1
    0xf7bdeef7bea1600000000000000404303000000000003de05002700 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeeee39000000000000038c82040003deeeef7dee15003c02 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bbbbbbbdeeee310000000000000000a8020003deeeef7dee15002802 .emp .emp))
    (.node1 0xf7bdeef7bbbdeee1e00000000000000108303000000000003de05002b02 (.node1
    0xeef7bdef7bd1600000000000000884204000000000000ee04002a06 .emp .emp) (.node1
    0xf7bbbbdf7bbdef7def7bbbde30000000000000220822050003deeeef7dee1500390a .emp .emp))) (.node1
    0x3bbdeeeeeeeeeee1d00000000000000000c01000000000000ee04001f02 (.node1
    0x3def7bdeeeeeee1b00000000000000010202000000000003de05002202 (.node1
    0x3df7bdeeeeeeeeeee21000000000000000182020000000000003d03002a02 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeee32000000000000001845030003deeeef7dee15002f02 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bbdef7bbd2e000000000000118861050003deeeef7dee15003706 .emp .emp)) (.node1
    0xf7bdef7bbdeeeeee20000000000000001c6203000000000003de05002d02 (.node1
    0xf7bbbbdf7bbdeeeeeeeeeee2e00000000000000000c010003deeeef7dee15001f02 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeeee39000000000000048c42040003deeeef7dee15003c02 .emp .emp))))))
    (.node1 0x3bbd0700000000000000000101000000000000ee04000906 (.node1
    0x3def7bbbdf7bbde1d000000000000010c2404000000000003de0500300a (.node1
    0x3bbdeef7deeeeee1d000000000000001c2303000000000000ee04002b02 (.node1
    0xeef7bbbbdeeeee1c0000000000000000c502000000000000ee04002402 (.node1
    0x2f7def7de1100000000000000082203000000000000bd04001f0a (.node1
    0xee0400000000000000000000000000000000ee04000002 (.node1
    0xf7bbbbdf7bbdef7bbdee28000000000000000c62030003deeeef7dee15002502 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7bbd30000000000000118c42050003deeeef7dee15003906 .emp .emp)) (.node1
    0xf7bdeef7deeeeeeeeee26000000000000002c2303000000000003de05003302 (.node1
    0xbdf7bdeeeee160000000000000000c202000000000000bd04001e02 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeee3b000000000000030c65040003deeeef7dee15003e02 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bbbbdf7ea2b000000000000080425040003deeeef7dee15003200 .emp .emp)))
    (.node1 0xf7bdef7bbbdeeeee2000000000000000188203000000000003de05002d02 (.node1
    0x2f7def7bbbdee19000000000000000c8203000000000000bd04002702 (.node1
    0x3bbdef7bbdeee1900000000000000106203000000000000ee04002702 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeeee37000000000000000165020003deeeef7dee15002e02 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bdf7bbbbde30000000000000228441050003deeeef7dee1500390a .emp .emp))
    (.node1 0xeef7bdeeeeeee1a00000000000000010202000000000000ee04002202 (.node1
    0x3deeeef7deef7deef7bdee2b000000000000018861040003deeeef7dee15002e02 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeeeeeee45000000000014308c42060003deeeef7dee15005402 .emp .emp))))
    (.node1 0xbdf7bdee1000000000000000006202000000000000bd04001802 (.node1
    0xf7bdef7dee14000000000000000c2203000000000003de05002102 (.node1
    0x2f7def7deeeeeee1d00000000000000202203000000000000bd04002b02 (.node1
    0x3def7bbdf7bbdeeee21000000000000028c2304000000000003de05003402 (.node1
    0x3deeeef7deef7bdeeef7bbdee31000000000000018c82040003deeeef7dee15003402 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeeef7bd2a000000000000000446030003deeeef7dee15002706 .emp .emp)) (.node1
    0xf7bdeef7bbbdeeeeeeeeeeeee3200000000000000388303000000000003de05003f02 (.node1
    0xeef7bdf7bbdeeeee20000000000000030c2204000000000000ee04003402 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdef7bd2f000000000002210822060003deeeef7dee15003e06 .emp .emp))) (.node1
    0x3bbdeeeeeeeeeeeee2100000000000000000e01000000000000ee04002302 (.node1
    0x3def7bdeeeeeeeeeee2300000000000000018202000000000003de05002a02 (.node1
    0x3df7bdf7bbdeeeee1f000000000000030c22040000000000003d03003402 (.node1
    0xf7bbbbdf7bbdeeeef7bdeee2e000000000000001045030003deeeef7dee15002b02 .emp .emp) .emp) (.node1
    0x3deeeef7deef7def7bbbbdee2f000000000000019441040003deeeef7dee15003202 .emp .emp)) (.node1
    0x3def7bdeef7bde1b00000000000001086204000000000003de05002e0a (.node1
    0xf7bbbbdf7bbdf7bbdeeeef7bbd34000000000000119461050003deeeef7dee15003d06 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeee31000000000000028c42040003deeeef7dee15003402 .emp .emp))))) (.node1
    0x3bbdeeeeee1300000000000000000701000000000000ee04001502 (.node1
    0xbdf7ea0c00000000000000020102000000000000bd04001800 (.node1
    0xf7bdeeeeee1400000000000000000701000000000003de05001502 (.node1
    0x2f7def7deee1500000000000000102203000000000000bd04002302 (.node1
    0xeef7bbdeee1400000000000000008302000000000000ee04001c02 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeee30000000000000001c62030003deeeef7dee15002d02 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bbbbdef7bbbd31000000000000009045040003deeeef7dee15003406 .emp .emp)) (.node1
    0xf7bdeef7deeee1a00000000000000142303000000000003de05002702 (.node1
    0xeef7bbdf7bbdeeeee22000000000000030c2304000000000000ee04003602 (.node1
    0xf7bbbbdf7bbdeeeef7bbbbbde320000000000000008c5030003deeeef7dee15002f0a .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7def7deef7bde36000000000084308822070003deeeef7dee15004b0a .emp .emp))) (.node1
    0x3def7bbba1100000000000000000502000000000003de0500120c (.node1
    0x2f7def7bbbdeeeeee21000000000000001c8203000000000000bd04002f02 (.node1
    0x3df7bdf7bbdeeeeeeeee27000000000000050c22040000000000003d03003c02 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdee38000000000000318845050003deeeef7dee15004102 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7bdef7bbd31000000000002310841060003deeeef7dee15004006 .emp .emp))
    (.node1 0xeef7bbbbdeeeeeee2000000000000000010502000000000000ee04002802 (.node1
    0x3deeeef7deef7deef7bdeeeeeeee37000000000000048861040003deeeef7dee15003a02 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeeeeeee3f000000000000060c42040003deeeef7dee15004202 .emp .emp))))
    (.node1 0xbdf7bbba1000000000000000000502000000000000bd0400120c (.node1
    0xf7bdef7bba1400000000000000008203000000000003de05001b0c (.node1
    0x2f7def7bbbdeeeeeeeeee29000000000000002c8203000000000000bd04003702 (.node1
    0x3def7bbdeeee170000000000000000a302000000000003de05001e02 (.node1
    0x3deeeef7deef7bdeeeee270000000000000000c2020003deeeef7dee15001e02 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bdf7bdf7bd30000000000044110441070003deeeef7dee15004506 .emp .emp)) (.node1
    0xf7bdeef7bbbdeeeeeee2600000000000000208303000000000003de05003302 (.node1
    0x3deeeef7deef619000000000000000001020003deeeef7dee15000a0e .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeeeeeee33000000000000040822040003deeeef7dee15003602 .emp .emp))) (.node1
    0x2f7def7deeeeeeeee2100000000000000282203000000000000bd04002f02 (.node1
    0x3def7bbbbdeeeeeeeeeeeee2d0000000000000001c502000000000003de05003402 (.node1
    0xbdf7bdef7bd1600000000000000884204000000000000bd04002a06 (.node1
    0x3deeeef7deef7bbbbdfbdee2d000000000000010065040003deeeef7dee15003408 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bbbbbde2a0000000000000008c1030003deeeef7dee1500270a .emp .emp)) (.node1
    0x3deeef7bbd13000000000000000464030000000000000000002506 (.node1
    0xf7bbbbdf7bbdef7bdf7bbde2e000000000000218442050003deeeef7dee1500370a .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeeeeeee42000000000000a18862050003deeeef7dee15004b02 .emp .emp)))))))
    (.node1 0x3ba0500000000000000000001000000000000ee0400010c (.node1
    0x3bbdee0b00000000000000000301000000000000ee04000d02 (.node1
    0xf7bdeeef7def7bbd2000000000000011882405000000000003de05003906 (.node1
    0xeef7bbdf7bbde1a000000000000010c2304000000000000ee04002e0a (.node1
    0xeef7bbbbdee1600000000000000006502000000000000ee04001e02 (.node1
    0x2f7def7deeeeeeeeeeeeee2b000000000000003c2203000000000000bd04003902 (.node1
    0x3def7ba0d00000000000000000302000000000003de05000e0c (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeee3a000000000000618862050003deeeef7dee15004302 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdef7bdef7bd2c000000000000110842050003deeeef7dee15003506 .emp .emp)) (.node1
    0xf7bdeef7d1200000000000000042303000000000003de05001f12 (.node1
    0xbdf7bdeeee140000000000000000a202000000000000bd04001c02 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeee37000000000000020c65040003deeeef7dee15003a02 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdeeefa7bbbbde30000000000000218025050003deeeef7dee1500380a .emp .emp)))
    (.node1 0xf7bdef7bbbdee1a000000000000000c8203000000000003de05002702 (.node1
    0xbdf7bdeeef7bde1c00000000000001088204000000000000bd0400300a (.node1
    0x3bbdef7bbdeeeeeeeee2500000000000000286203000000000000ee04003302 (.node1
    0x3deeeef7deef7bbef7bbdee2d000000000000018805040003deeeef7dee15003402 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bdf7bdeeeeee34000000000000710441050003deeeef7dee15003d02 .emp .emp)) (.node1
    0xeef7bdeeee140000000000000000a202000000000000ee04001c02 (.node1
    0x3deeeef7deef7deef7bdef7bbdee37000000000006310861060003deeeef7dee15004602 .emp .emp) (.node1
    0x3deeeef7deef7bdef7be9eee2f000000000004008c42060003deeeef7dee15003d08 .emp .emp)))) (.node1
    0xbdf7bdef7bbd18000000000000008c4204000000000000bd04002c06 (.node1
    0xf7bdef7def7bbd1c00000000000011882205000000000003de05003506 (.node1
    0x2f7def7deeeeee1b000000000000001c2203000000000000bd04002902 (.node1
    0xf7bdeef7deef7bde20000000000000210c2305000000000003de0500390a (.node1
    0x3deeeef7deef7bdeeef7bbde2f000000000000010c82040003deeeef7dee1500320a .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeee22000000000000000006010003deeeef7dee15001302 .emp .emp)) (.node1
    0xf7bdeef7bbbdeeeeeeeee2a00000000000000288303000000000003de05003702 (.node1
    0x3bbdef7deef7bde1d000000000000210c2205000000000000ee0400370a .emp .emp) (.node1
    0x3deeeef7deef7bdf7bde27000000000000010822040003deeeef7dee15002a0a .emp .emp))) (.node1
    0x3bbdeeeeeeeee1900000000000000000a01000000000000ee04001b02 (.node1
    0x3def7bdeeeeeeeee1f00000000000000014202000000000003de05002602 (.node1
    0x3df7bdf7bbdeeee1d000000000000028c22040000000000003d03003202 (.node1
    0x3deeeef7deef7bbbbdef7bbea31000000000000080c45040003deeeef7dee15003800 .emp .emp) .emp) (.node1
    0x3deeeef7deef7def7bbbbde2d000000000000011441040003deeeef7dee1500300a .emp .emp)) (.node1
    0xf7bdeeeeeeeeeeee2000000000000000000d01000000000003de05002102 (.node1
    0xf7bbbbdf7bbdf7bbdeeef7bd30000000000000111061050003deeeef7dee15003906 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeee2f000000000000020c42040003deeeef7dee15003202 .emp .emp))))) (.node1
    0xf7bdeeef7bbbdee1e000000000000000c8403000000000003de05002b02 (.node1
    0x3bbdeef7bbbdeeeee2100000000000000188303000000000000ee04002f02 (.node1
    0x3def7bbde1100000000000000004302000000000003de0500180a (.node1
    0xbdf7bdf7bbde18000000000000010c2204000000000000bd04002c0a (.node1
    0x3bbdeef7bde1500000000000000084303000000000000ee0400230a (.node1
    0x3deeeef7deef7bdeef7bbbbde31000000000000011462040003deeeef7dee1500340a .emp .emp) .emp) (.node1
    0x3deeeef7deef7bbbbde25000000000000000045020003deeeef7dee15001c0a .emp .emp)) (.node1
    0x3def7bbdf7bbde1b000000000000010c2304000000000003de05002e0a (.node1
    0x3df7bdeeeeeeee1b000000000000000122020000000000003d03002402 (.node1
    0x3deeeef7deef7bbbbdeeeef7bbd35000000000000008ca5040003deeeef7dee15003806 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bdf7bdf7bbdeeeeeeeee41000000000014308822060003deeeef7dee15005002 .emp
    .emp))) (.node1 0x3def7bdeee1300000000000000008202000000000003de05001a02 (.node1
    0x2f7def7bbbdeeeee1f00000000000000188203000000000000bd04002d02 (.node1
    0x3bbdeeef7bbd1700000000000000046403000000000000ee04002506 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbde36000000000000218845050003deeeef7dee15003f0a .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7bdf7bd2d000000000002208841060003deeeef7dee15003c06 .emp .emp))
    (.node1 0xeef7bbbbdeeee1a0000000000000000a502000000000000ee04002202 (.node1
    0xf7bbbbdf7bbdf7bbdef7bbbbde34000000000000228861050003deeeef7dee15003d0a .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeee3d00000000000c308c42060003deeeef7dee15004c02 .emp .emp))))
    (.node1 0xbdf7bdeeeeee180000000000000000e202000000000000bd04002002 (.node1
    0xf7bdef7deeeeee1c000000000000001c2203000000000003de05002902 (.node1
    0x2f7def7bbbdeeeeeeeee2700000000000000288203000000000000bd04003502 (.node1
    0x3def7bbdeef7bbd1d000000000000008c6304000000000003de05003006 (.node1
    0xf7bbbbdf7bbdef7bbbbea2a0000000000000040a2030003deeeef7dee15002b00 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bdf7bd28000000000000110441050003deeeef7dee15003106 .emp .emp)) (.node1
    0xf7bdeef7bbbdeeeee2200000000000000188303000000000003de05002f02 (.node1
    0xeef7bdeef7bbd1a000000000000008c6204000000000000ee04002e06 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeeeee2f000000000000030822040003deeeef7dee15003202 .emp .emp))) (.node1
    0x2f7def7d0f00000000000000042203000000000000bd04001d12 (.node1
    0x3def7bbbbdeeeeeeeee2500000000000000014502000000000003de05002c02 (.node1
    0x2f7def7bea1300000000000000404203000000000000bd04002500 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeee36000000000000002045030003deeeef7dee15003302 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7deef7bbde2b000000000000010c61040003deeeef7dee15002e0a .emp .emp)) (.node1
    0xf7bdeef7bd1400000000000000044303000000000003de05002106 (.node1
    0xf7bbbbdf7bbdef7e9eee28000000000000200442050003deeeef7dee15003008 .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeeeeeee3c000000000000003462030003deeeef7dee15003902 .emp .emp))))))
    (.node1 0xeef7bbde1000000000000000004302000000000000ee0400180a (.node1
    0xf7bdeeef7deeeeee20000000000000001c2403000000000003de05002d02 (.node1
    0x3bbdeef7bbbde1900000000000000088303000000000000ee0400270a (.node1
    0xf7bd0800000000000000000101000000000003de05000906 (.node1
    0x2f7def7def7bbd1b00000000000011882205000000000000bd04003506 (.node1
    0x3bbea0900000000000000001001000000000000ee04000f00 (.node1
    0xf7bbbbdf7bbdef7bbdeef7bd30000000000000110c62050003deeeef7dee15003906 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbbde2d000000000000011042040003deeeef7dee1500300a .emp .emp)) (.node1
    0xf7bdeef7deeeeeeeeeeeeee2e000000000000003c2303000000000003de05003b02 (.node1
    0x3df7bdeeeeee170000000000000000e2020000000000003d03002002 (.node1
    0x3deeeef7deef7bbbbdeee29000000000000000085020003deeeef7dee15002002 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeef7deee2c000000000000001025030003deeeef7dee15002902 .emp .emp))) (.node1
    0x3def7bde0f00000000000000004202000000000003de0500160a (.node1
    0x2f7def7bbbdeee1b00000000000000108203000000000000bd04002902 (.node1
    0x3bbdef7bbdeeeee1d00000000000000186203000000000000ee04002b02 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeeee3a000000000000002845030003deeeef7dee15003702 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bdf7bbbbdee32000000000000328441050003deeeef7dee15003b02 .emp .emp))
    (.node1 0xeef7bbbbdeeeeeeeee2400000000000000014502000000000000ee04002c02 (.node1
    0x3deeeef7deef7deef7bdeef7bd33000000000002218861060003deeeef7dee15004206 .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7deef7bde3a000000000084308c42070003deeeef7dee15004f0a .emp .emp))))
    (.node1 0x2f7def7bbde1500000000000000086203000000000000bd0400230a (.node1
    0x3def7bdf7bbde19000000000000010c2204000000000003de05002c0a (.node1
    0x2f7def7deeeeeeee1f00000000000000242203000000000000bd04002d02 (.node1
    0x3def7bbdf7bbdeeeeee25000000000000038c2304000000000003de05003802 (.node1
    0x3deeeef7deef7bdeeef7bbdeeee35000000000000028c82040003deeeef7dee15003802 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdeeeeeeef7de2e000000000000000828030003deeeef7dee15002b0a .emp .emp))
    (.node1 0x3def7bbdeeef7bde1f00000000000001088304000000000003de0500320a (.node1
    0x3bbdef7bea1300000000000000404203000000000000ee04002500 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeef7bbd33000000000002318822060003deeeef7dee15004206 .emp .emp))) (.node1
    0x3bbdeeeeeee1500000000000000000801000000000000ee04001702 (.node1
    0x3def7bdeeee150000000000000000a202000000000003de05001c02 (.node1
    0x3df7bdf7bbdeeeeee21000000000000038c22040000000000003d03003602 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeee30000000000000001445030003deeeef7dee15002d02 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bbd22000000000000000461030003deeeef7dee15001f06 .emp .emp)) (.node1
    0xf7bdef7bbdeeee1c00000000000000146203000000000003de05002902 (.node1
    0x3deeeef7deef7deef7bbbbbde31000000000000011861040003deeeef7dee1500340a .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeee35000000000000038c42040003deeeef7dee15003802 .emp .emp))))) (.node1
    0x3bbdeef7d1100000000000000042303000000000000ee04001f12 (.node1
    0xeef7bd0c00000000000000002202000000000000ee04001406 (.node1
    0xf7bdef7d1000000000000000042203000000000003de05001d12 (.node1
    0x2f7def7deeee1700000000000000142203000000000000bd04002502 (.node1
    0xeef7bbdeeeee180000000000000000c302000000000000ee04002002 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeee34000000000000002462030003deeeef7dee15003102 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdeeeef7bbde2c000000000000000865030003deeeef7dee1500290a .emp .emp)) (.node1
    0xf7bdeef7deeeeee1e000000000000001c2303000000000003de05002b02 (.node1
    0xeef7bbdef7bd1800000000000000884304000000000000ee04002c06 (.node1
    0x3deeeef7deef7bbbbdeeeeeee31000000000000000105020003deeeef7dee15002802 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeee3700000000000a308822060003deeeef7dee15004602 .emp .emp))) (.node1
    0x3deeeef7bde1500000000000000084503000000000000000000270a (.node1
    0x2f7def7bbbdeeeeeee2300000000000000208203000000000000bd04003102 (.node1
    0xf7def7deef7bde1c000000000000210c22050000000000003d0300370a (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeee3c000000000000518845050003deeeef7dee15004502 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bdef7bbde2e000000000000218841050003deeeef7dee1500370a .emp .emp))
    (.node1 0xe9eee0a00000000000000004002000000000000bd04001108 (.node1
    0x3deeeef7deef7deef7bbdeef7bde37000000000004218c61060003deeeef7dee1500460a .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7bea30000000000001010c42050003deeeef7dee15003d00 .emp .emp)))) (.node1
    0xeef7bbbbde1400000000000000004502000000000000ee04001c0a (.node1
    0xf7bdef7bbbde1800000000000000088203000000000003de0500250a (.node1
    0x2f7def7bbbdeeeeeeeeeeeee2f00000000000000388203000000000000bd04003d02 (.node1
    0x3def7bbdeeeeee1b0000000000000000e302000000000003de05002202 (.node1
    0x3deeeef7deef7bdeeeeee290000000000000000e2020003deeeef7dee15002002 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bdf7bdef7bbd34000000000046210441070003deeeef7dee15004906 .emp .emp)) (.node1
    0xeef7bdeeeeeeeee1e00000000000000014202000000000000ee04002602 (.node1
    0xf7bbbbdf7bbdf7bbdeeeeeeeee34000000000000002861030003deeeef7dee15003102 .emp .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeee2f000000000000000142020003deeeef7dee15002602 .emp .emp))) (.node1
    0x2f7def7deeeeeeeeee23000000000000002c2203000000000000bd04003102 (.node1
    0x3def7bbbbdeeee1b0000000000000000a502000000000003de05002202 (.node1
    0x3df7bdee0f000000000000000062020000000000003d03001802 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeeeeeee43000000000000050c65040003deeeef7dee15004602 .emp .emp)
    .emp) (.node1 0xf7bbbbdf7bbdf7bbbbbdee2c000000000000000cc1030003deeeef7dee15002902 .emp .emp))
    (.node1 0xf7bdeeee1000000000000000000501000000000003de05001102 (.node1
    0xf7bbbbdf7bbdef7bdf7bbdee30000000000000318442050003deeeef7dee15003902 .emp .emp) (.node1
    0x3deeeef7deef7bdeef7bdeef7bde37000000000004218862060003deeeef7dee1500460a .emp .emp))))))))
    (.node1 0x3def7ea0d00000000000000020102000000000003de05001800 (.node1
    0xf7bdf7bd1000000000000000044103000000000003de05001d06 (.node1
    0xe9eeef7bbbde1800000000000000088203000000000002f605002a0b (.node1
    0xf7bdeeef7de1600000000000000082403000000000003de0500230a (.node1
    0x3bbdeef7dee15000000000000000c2303000000000000ee04002302 (.node1
    0x2f7deeeef7bde1900000000000000084503000000000000bd0400270a (.node1
    0xf7def7deeeeeeeeeee24000000000000003022030000000000003d03003302 (.node1
    0xf7bdeeeeeeee1800000000000000000901000000000003de05001902 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeee38000000000000518862050003deeeef7dee15004102 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bdef7bea29000000000000080842040003deeeef7dee15003000 .emp .emp)) (.node1
    0x3def7bbbbdeeeeeeee2300000000000000012502000000000003de05002a02 (.node1
    0x3df7bdeee11000000000000000082020000000000003d03001a02 (.node1
    0x3deeeef7deef7bbbbdeef7bbdee35000000000000018c65040003deeeef7dee15003802 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdefbdf7bbbbde30000000000000011623040003deeeef7dee1500390a .emp .emp)))
    (.node1 0x3bbdef7bbbdee19000000000000000c8203000000000000ee04002702 (.node1
    0xf7def7bbbde16000000000000000882030000000000003d0300250a (.node1
    0x3bbdeeeeeeeeeeee1f00000000000000000d01000000000000ee04002102 (.node1
    0x3deeeef7deef7bdeeeeeeee2d000000000000000122020003deeeef7dee15002402 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bdf7bdeee2e000000000000410441050003deeeef7dee15003702 .emp .emp)) (.node1
    0xeef7bdeeeeeeeeeeeeee280000000000000001e202000000000000ee04003002 (.node1
    0xf7bbbbdf7bbdf7bbdef7bdeef7bde3a000000000084310861070003deeeef7dee15004f0a .emp .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeeeeeee390000000000000001e2020003deeeef7dee15003002 .emp .emp))))
    (.node1 0xeef7bdef7bbd18000000000000008c4204000000000000ee04002c06 (.node1
    0x3bbdef7def7bbd1b00000000000011882205000000000000ee04003506 (.node1
    0xf7def7deeeee18000000000000001822030000000000003d03002702 (.node1
    0x3def7bbdf7bbdeeeeeeeee2b000000000000050c2304000000000003de05003e02 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeeeeeee3f000000000000050c82040003deeeef7dee15004202 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdeeeef7bbdeeeee34000000000000001865030003deeeef7dee15003102 .emp .emp))
    (.node1 0xf7bdeef7bba1600000000000000008303000000000003de05001d0c (.node1
    0xeef7bbdeeeeeee1c00000000000000010302000000000000ee04002402 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeeeeeeeeeee3b000000000000060822040003deeeef7dee15003e02 .emp .emp)))
    (.node1 0x3def7bbbbdeeeee1d0000000000000000c502000000000003de05002402 (.node1
    0xf7def7bbbdeeeeeeee24000000000000002482030000000000003d03003302 (.node1
    0xbdf7bdf7bbdeeee1e000000000000028c2204000000000000bd04003202 (.node1
    0xf7bbbbdf7bbdeeeef7bdee2c000000000000000c45030003deeeef7dee15002902 .emp .emp) .emp) (.node1
    0x3deeeef7deef7def7bbba29000000000000001441040003deeeef7dee1500260c .emp .emp)) (.node1
    0xf7bdeeeeeeeee1a00000000000000000a01000000000003de05001b02 (.node1
    0x3deeeef7deef7deef7bbbea2d000000000000081061040003deeeef7dee15003400 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeef7bbd37000000000002318c42060003deeeef7dee15004606 .emp .emp)))))
    (.node1 0x3def7bbbdeeef7bde2100000000000001088404000000000003de0500340a (.node1
    0x3bbdeef7bbbdee1b000000000000000c8303000000000000ee04002902 (.node1
    0xf7bdee0c00000000000000000301000000000003de05000d02 (.node1
    0xf7def7dee12000000000000000c22030000000000003d03002102 (.node1
    0xeef7bbdeeeeeeeee2000000000000000014302000000000000ee04002802 (.node1
    0xf7bbbbdf7bbdef7bbdeeee2c000000000000001462030003deeeef7dee15002902 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeefbdee26000000000000000805030003deeeef7dee15002708 .emp .emp)) (.node1
    0xf7bdeef7dee16000000000000000c2303000000000003de05002302 (.node1
    0xbdf7bdeeeeeeee1c00000000000000012202000000000000bd04002402 (.node1
    0x3deeeef7deef7bbbbdeeee2b0000000000000000a5020003deeeef7dee15002202 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7ba20000000000000000061030003deeeef7dee1500170c .emp .emp))) (.node1
    0xf7bdef7bbde1600000000000000086203000000000003de0500230a (.node1
    0xf7def7bbbdeeee1c000000000000001482030000000000003d03002b02 (.node1
    0x3bbdeef7bd1300000000000000044303000000000000ee04002106 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeeeeeee46000000000000a18845050003deeeef7dee15004f02 .emp .emp)
    .emp) (.node1 0xf7bbbbdf7bbdf7bdef7ea2a000000000001008841050003deeeef7dee15003700 .emp .emp))
    (.node1 0xeef7bbbbdeee1800000000000000008502000000000000ee04002002 (.node1
    0x3deeeef7deef7deef7bdeeee2f000000000000028861040003deeeef7dee15003202 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeee3b00000000000a308c42060003deeeef7dee15004a02 .emp .emp))))
    (.node1 0xeef7bdeeeeee180000000000000000e202000000000000ee04002002 (.node1
    0x3bbdef7deeeeee1b000000000000001c2203000000000000ee04002902 (.node1
    0xf7def7bba12000000000000000082030000000000003d03001b0c (.node1
    0x3def7bbdef7bd1900000000000000884304000000000003de05002c06 (.node1
    0x3deeeef7deef7bdeeee250000000000000000a2020003deeeef7dee15001c02 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeeeeee28000000000000000009010003deeeef7dee15001902 .emp .emp)) (.node1
    0xf7bdeef7bbbdeeee2000000000000000148303000000000003de05002d02 (.node1
    0x3def7bdef7bd1700000000000000884204000000000003de05002a06 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeeee2d000000000000028822040003deeeef7dee15003002 .emp .emp))) (.node1
    0x3bbdeeeeeeeeeeeeee2300000000000000000f01000000000000ee04002502 (.node1
    0x3def7bdeeeeeeee1d00000000000000012202000000000003de05002402 (.node1
    0x3df7bde0d000000000000000042020000000000003d0300160a (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeee34000000000000001c45030003deeeef7dee15003102 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bbdee26000000000000000c61030003deeeef7dee15002302 .emp .emp)) (.node1
    0x3def7bbea1100000000000000020302000000000003de05001c00 (.node1
    0xf7bbbbdf7bbdefabdeee28000000000000001202030003deeeef7dee15002902 .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeeee36000000000000002862030003deeeef7dee15003302 .emp .emp))))))
    (.node1 0x3bbdef7bbd1300000000000000046203000000000000ee04002106 (.node1
    0xf7bdeeef7deee1a00000000000000102403000000000003de05002702 (.node1
    0x3bbdeef7bba1500000000000000008303000000000000ee04001d0c (.node1
    0xbdf7bbbbdeeeee1c0000000000000000c502000000000000bd04002402 (.node1
    0xf7def7de10000000000000000822030000000000003d03001f0a (.node1
    0xeef7bbd0e00000000000000002302000000000000ee04001606 (.node1
    0x3deeeef7deef7bdeef7bbea2d000000000000080c62040003deeeef7dee15003400 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bdeee28000000000000001042030003deeeef7dee15002502 .emp .emp)) (.node1
    0xf7bdeef7deeeeeeeeeee2800000000000000302303000000000003de05003502 (.node1
    0x3df7bdeeeee150000000000000000c2020000000000003d03001e02 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeeee3d000000000000038c65040003deeeef7dee15004002 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdeeeef7df7bd2e000000000000110425050003deeeef7dee15003706 .emp .emp)))
    (.node1 0x3def7bd0d00000000000000002202000000000003de05001406 (.node1
    0xf7def7bbbdee18000000000000000c82030000000000003d03002702 (.node1
    0x3bbdef7bbdeeee1b00000000000000146203000000000000ee04002902 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeeeeeee3d0000000000000001c5020003deeeef7dee15003402 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7deeeef7bde35000000000004228441060003deeeef7dee1500440a .emp .emp))
    (.node1 0xeef7bdeeeeeeee1c00000000000000012202000000000000ee04002402 (.node1
    0xf7bbbbdf7bbdf7bbdef7bbea30000000000001018861050003deeeef7dee15003d00 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbde35000000000004308c42060003deeeef7dee1500440a .emp .emp)))) (.node1
    0x3bbdef7bbde1500000000000000086203000000000000ee0400230a (.node1
    0xeef7bdf7bbde18000000000000010c2204000000000000ee04002c0a (.node1
    0xf7def7deeeeeee1c000000000000002022030000000000003d03002b02 (.node1
    0x3def7bbdf7bbdeeeee23000000000000030c2304000000000003de05003602 (.node1
    0x3deeeef7deef7bdeeef7bbdeee33000000000000020c82040003deeeef7dee15003602 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bbbbbbbd29000000000000000028020003deeeef7dee15002006 .emp .emp)) (.node1
    0xf7bdeef7bbbde1a00000000000000088303000000000003de0500270a (.node1
    0x3def7bdf7bbdeeeee21000000000000030c2204000000000003de05003402 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdee29000000000000018822040003deeeef7dee15002c02 .emp .emp))) (.node1
    0x3bbdeeee0f00000000000000000501000000000000ee04001102 (.node1
    0x3def7bdeeeeeeeeeeeeee290000000000000001e202000000000003de05003002 (.node1
    0xbdf7bdf7bbdeeeeee22000000000000038c2204000000000000bd04003602 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeef7bbd38000000000000119045050003deeeef7dee15004106 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7bbbbdeeeee35000000000000031441040003deeeef7dee15003802 .emp .emp))
    (.node1 0xf7bdef7bbdeee1a00000000000000106203000000000003de05002702 (.node1
    0xf7bbbbdf7bbdf7bbdeeeee2c000000000000001861030003deeeef7dee15002902 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeee33000000000000030c42040003deeeef7dee15003602 .emp .emp))))) (.node1
    0x3bdeef7bbbde1700000000000000088203000000000000ba04002f0b (.node1
    0x2f7df7bd0f00000000000000044103000000000000bd04001d06 (.node1
    0x3bbdef7d0f00000000000000042203000000000000ee04001d12 (.node1
    0xf7def7deee14000000000000001022030000000000003d03002302 (.node1
    0xeef7bbdeeee160000000000000000a302000000000000ee04001e02 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeee32000000000000002062030003deeeef7dee15002f02 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeef7ba28000000000000000065030003deeeef7dee15001f0c .emp .emp)) (.node1
    0xf7bdeef7deeeee1c00000000000000182303000000000003de05002902 (.node1
    0x3bbdeef7bea1500000000000000404303000000000000ee04002700 (.node1
    0x3deeeef7deef7bbbbdeeeeee2f0000000000000000e5020003deeeef7dee15002602 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdf7bdf7bbdeee35000000000008308822060003deeeef7dee15004402 .emp .emp))) (.node1
    0x3def7bbbbde1500000000000000004502000000000003de05001c0a (.node1
    0xf7def7bbbdeeeeee20000000000000001c82030000000000003d03002f02 (.node1
    0x2f7def7deef7bde1d000000000000210c2205000000000000bd0400370a (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeee3a000000000000418845050003deeeef7dee15004302 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7bdee29000000000000018841040003deeeef7dee15002c02 .emp .emp)) (.node1
    0xeef7bbbbdeeeeeeee2200000000000000012502000000000000ee04002a02 (.node1
    0xf7bbbbdf7bbdf7bbdeef7bbde32000000000000218c61050003deeeef7dee15003b0a .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbde2b000000000000010c42040003deeeef7dee15002e0a .emp .emp)))) (.node1
    0xf7bbbbde10000000000000000045020000000000000000001c0a (.node1
    0x3bbdef7bbbde1700000000000000088203000000000000ee0400250a (.node1
    0xf7def7bbbdeeeeeeeeee28000000000000002c82030000000000003d03003702 (.node1
    0x3def7bbdeeeee190000000000000000c302000000000003de05002002 (.node1
    0x3deeeef7deef7bdeeeeef7bbd31000000000000008cc2040003deeeef7dee15003406 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bdf7bde2a000000000000210441050003deeeef7dee1500330a .emp .emp)) (.node1
    0xf7bdeef7bbbdeeeeeeee2800000000000000248303000000000003de05003502 (.node1
    0x3deeeef7deef7dee1f000000000000000061020003deeeef7dee15001602 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeeeeeeee35000000000000048822040003deeeef7dee15003802 .emp .emp))) (.node1
    0xf7def7deeeeeeeee20000000000000002822030000000000003d03002f02 (.node1
    0x3def7bbbbdeee1900000000000000008502000000000003de05002002 (.node1
    0x3df7bdef7bd15000000000000008842040000000000003d03002a06 (.node1
    0x3deeeef7deef7bbbbdeef7ba2f000000000000000c65040003deeeef7dee15002c0c .emp .emp) .emp) (.node1
    0x3deeeef7deef7deeeeef7bde2f0000000000000108c1040003deeeef7dee1500320a .emp .emp)) (.node1
    0xf7bdeeef7bbd1800000000000000046403000000000003de05002506 (.node1
    0x3deeeef7deef7bdef7deef7bde33000000000004218442060003deeeef7dee1500420a .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bbdef7bbde32000000000000218862050003deeeef7dee15003b0a .emp .emp))))))) (.node1
    0x3bbde0900000000000000000201000000000000ee04000b0a (.node1
    0x3bbdeeeee1100000000000000000601000000000000ee04001302 (.node1
    0xf7bdeeef7dee18000000000000000c2403000000000003de05002502 (.node1
    0x3bbdeef7deee1700000000000000102303000000000000ee04002502 (.node1
    0xbdf7bbbbdee1600000000000000006502000000000000bd04001e02 (.node1
    0xf7def7deeeeeeeeeeeeee2a000000000000003c22030000000000003d03003902 (.node1
    0x3def7bbdee1300000000000000006302000000000003de05001a02 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeeee3c000000000000718862050003deeeef7dee15004502 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdef7bdee26000000000000000c42030003deeeef7dee15002302 .emp .emp)) (.node1
    0xf7bdeef7deeeeeeeee2400000000000000282303000000000003de05003102 (.node1
    0x3df7bdeeee130000000000000000a2020000000000003d03001c02 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeee39000000000000028c65040003deeeef7dee15003c02 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdeeeef7d26000000000000000425030003deeeef7dee15002312 .emp .emp))) (.node1
    0x3bbdef7bbbdeeeee1f00000000000000188203000000000000ee04002d02 (.node1
    0x3df7bdeeef7bde1b000000000000010882040000000000003d0300300a (.node1
    0xeef7bdeef7bde1a00000000000001086204000000000000ee04002e0a (.node1
    0x3deeeef7deef7bbbbdeeeeeeeee35000000000000000145020003deeeef7dee15002c02 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bdf7bbba2c000000000000028441050003deeeef7dee15002f0c .emp .emp)) (.node1
    0xeef7bdeeeee160000000000000000c202000000000000ee04001e02 (.node1
    0x3deeeef7deef7deef7bdef7bbdeeeee3d00000000000c310861060003deeeef7dee15004c02 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7ba31000000000000308c42060003deeeef7dee15003a0c .emp .emp)))) (.node1
    0xeef7bdee1000000000000000006202000000000000ee04001802 (.node1
    0x3bbdef7dee13000000000000000c2203000000000000ee04002102 (.node1
    0xf7def7deeeeee1a000000000000001c22030000000000003d03002902 (.node1
    0x3def7bbdf7bbdeee1f000000000000020c2304000000000003de05003202 (.node1
    0xf7bbbbdf7bbdef7bbbdeef7bde34000000000000210c82050003deeeef7dee15003d0a .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bbbbbea27000000000000000206020003deeeef7dee15002200 .emp .emp)) (.node1
    0xf7bdeef7bbbdeeeeeeeeee2c000000000000002c8303000000000003de05003902 (.node1
    0xf7bdef7deef7bde1e000000000000210c2205000000000003de0500370a .emp .emp) (.node1
    0xf7bbbbdf7bbdef7def7bea2c000000000001010822050003deeeef7dee15003900 .emp .emp))) (.node1
    0x3bbdeeeeeeeeee1b00000000000000000b01000000000000ee04001d02 (.node1
    0x3def7bdeeeeeeeeee2100000000000000016202000000000003de05002802 (.node1
    0xbdf7bdf7bbdeeeee20000000000000030c2204000000000000bd04003402 (.node1
    0xf7bbbbdf7bbdeeeef7bdeef7bd34000000000000110c45050003deeeef7dee15003d06 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bdeeeef7bde32000000000000211441050003deeeef7dee15003b0a .emp .emp))
    (.node1 0xf7bdef7bbdeeeeeeeee2600000000000000286203000000000003de05003302 (.node1
    0xf7bbbbdf7bbdf7bbdeeee2a000000000000001461030003deeeef7dee15002702 .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7bbbde34000000000000220c42050003deeeef7dee15003d0a .emp .emp))))) (.node1
    0xf7bdeeef7bbbdeeeee2400000000000000188403000000000003de05003102 (.node1
    0x3a7bbbbde1100000000000000086003000000000000bd04001e0a (.node1
    0xf7bdeee0e00000000000000000401000000000003de05000f02 (.node1
    0x3df7bdf7bbde17000000000000010c22040000000000003d03002c0a (.node1
    0xeef7bbdee1200000000000000006302000000000000ee04001a02 (.node1
    0xf7bbbbdf7bbdef7bbdeeeee2e000000000000001862030003deeeef7dee15002b02 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeef7bdfbd2e000000000000088845040003deeeef7dee15003700 .emp .emp)) (.node1
    0xf7bdeef7deee1800000000000000102303000000000003de05002502 (.node1
    0x3bbdeef7deef7bde1f000000000000210c2305000000000000ee0400390a (.node1
    0x3deeeef7deef7bbbbdeeeee2d0000000000000000c5020003deeeef7dee15002402 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdf7bdf7bbde31000000000004308822060003deeeef7dee1500400a .emp .emp))) (.node1
    0x3def7bdeeeeee190000000000000000e202000000000003de05002002 (.node1
    0xf7def7bbbdeeeee1e000000000000001882030000000000003d03002d02 (.node1
    0xbdf7bdf7bbdeeeeeeeee28000000000000050c2204000000000000bd04003c02 (.node1
    0x3deeeef7deef7bbbbdef7bdeef7bde3b000000000004218845060003deeeef7dee15004a0a .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7bde27000000000000010841040003deeeef7dee15002a0a .emp .emp)) (.node1
    0xeef7bbbbdeeeeee1e0000000000000000e502000000000000ee04002602 (.node1
    0x3deeeef7deef7deef7bdeeeee31000000000000030861040003deeeef7dee15003402 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeeee3f00000000000e308c42060003deeeef7dee15004e02 .emp .emp))))
    (.node1 0xeef7bbba1000000000000000000502000000000000ee0400120c (.node1
    0x3bbdef7bba1300000000000000008203000000000000ee04001b0c (.node1
    0xf7def7bbbdeeeeeeeee26000000000000002882030000000000003d03003502 (.node1
    0x3def7bbdeee1500000000000000008302000000000003de05001c02 (.node1
    0x3deeeef7deef7bdeeeef7bd2d0000000000000088a2040003deeeef7dee15003006 .emp .emp) .emp) (.node1
    0x3deeeef7deef7def7def7ea2d000000000020110441060003deeeef7dee15004000 .emp .emp)) (.node1
    0xf7bdeef7bbbdeeeeee24000000000000001c8303000000000003de05003102 (.node1
    0x3def7bdeef7bbd1b000000000000008c6204000000000003de05002e06 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeeeeee31000000000000038822040003deeeef7dee15003402 .emp .emp))) (.node1
    0xf7def7d0e000000000000000422030000000000003d03001d12 (.node1
    0x3def7bbbbdeeeeeeeeee2700000000000000016502000000000003de05002e02 (.node1
    0xf7def7bea12000000000000004042030000000000003d03002500 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeee38000000000000002445030003deeeef7dee15003502 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bbbba260000000000000000c1030003deeeef7dee15001d0c .emp .emp)) (.node1
    0x3deee09000000000000000004010000000000000000000f02 (.node1
    0xf7bbbbdf7bbdef7bdf7ba2a000000000000018442050003deeeef7dee15002d0c .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bbdef7ba2e000000000000018862050003deeeef7dee1500310c .emp .emp)))))) (.node1
    0x3bbdeee0d00000000000000000401000000000000ee04000f02 (.node1
    0xf7bdeeef7bba1800000000000000008403000000000003de05001f0c (.node1
    0x3bdeef7bbbde17000000000000000883030000000000000e0200270a (.node1
    0xf7bde0a00000000000000000201000000000003de05000b0a (.node1
    0xf7def7def7bbd1a000000000000118822050000000000003d03003506 (.node1
    0xfbdee0a00000000000000004002000000000000ee04001608 (.node1
    0xf7bbbbdf7bbdef7bbdeee2a000000000000001062030003deeeef7dee15002702 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bdeeee2a000000000000001442030003deeeef7dee15002702 .emp .emp)) (.node1
    0xf7bdeef7de1400000000000000082303000000000003de0500210a (.node1
    0xbdf7bdeeeeeee1a00000000000000010202000000000000bd04002202 (.node1
    0xf7bbbbdf7bbdeeeef7bbbea2e000000000000004085030003deeeef7dee15002f00 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdeeeef7deeeeee32000000000000001c25030003deeeef7dee15002f02 .emp .emp))) (.node1
    0x3def7bdef7bbd19000000000000008c4204000000000003de05002c06 (.node1
    0xf7def7bbbdeee1a000000000000001082030000000000003d03002902 (.node1
    0x3bbdef7bbdeeeeee1f000000000000001c6203000000000000ee04002d02 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeeeeeee40000000000000003445030003deeeef7dee15003d02 .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bdf7bbbbdeeeee38000000000000628441050003deeeef7dee15004102 .emp .emp))
    (.node1 0xeef7bbbbdeeeeeeeeee2600000000000000016502000000000000ee04002e02 (.node1
    0x3deeeef7deef7deef7bdeee2d000000000000020861040003deeeef7dee15003002 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdee37000000000006308c42060003deeeef7dee15004602 .emp .emp)))) (.node1
    0xeef7bdeee1200000000000000008202000000000000ee04001a02 (.node1
    0x3bbdef7deee1500000000000000102203000000000000ee04002302 (.node1
    0xf7def7deeeeeeee1e000000000000002422030000000000003d03002d02 (.node1
    0x3def7bbdeeeeeeeeeee2500000000000000018302000000000003de05002c02 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeee37000000000000030c82040003deeeef7dee15003a02 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bbbbbbbde2b000000000000000048020003deeeef7dee1500220a .emp .emp)) (.node1
    0xf7bdeef7bbbdee1c000000000000000c8303000000000003de05002902 (.node1
    0xf7bdef7bea1400000000000000404203000000000003de05002500 .emp .emp) (.node1
    0x3deeeef7deef7bdf7bdeee2b000000000000020822040003deeeef7dee15002e02 .emp .emp))) (.node1
    0x3bbdeeeeeeee1700000000000000000901000000000000ee04001902 (.node1
    0x3def7bdeeeee170000000000000000c202000000000003de05001e02 (.node1
    0xbdf7bdeeeeeeeeeee2200000000000000018202000000000000bd04002a02 (.node1
    0x3deeeef7deef7bbbbdef7bbbbde35000000000000011445040003deeeef7dee1500380a .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bbde24000000000000000861030003deeeef7dee1500210a .emp .emp)) (.node1
    0xf7bdef7bbdeeeee1e00000000000000186203000000000003de05002b02 (.node1
    0xf7bbbbdf7bbdf7bbdeeeeee2e000000000000001c61030003deeeef7dee15002b02 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeee37000000000000040c42040003deeeef7dee15003a02 .emp .emp)))))
    (.node1 0x3bbdeef7de1300000000000000082303000000000000ee0400210a (.node1
    0xbdf7bd0c00000000000000002202000000000000bd04001406 (.node1
    0x3bbdef7de1100000000000000082203000000000000ee04001f0a (.node1
    0xf7def7deeee16000000000000001422030000000000003d03002502 (.node1
    0xeef7bbdeeeeee1a0000000000000000e302000000000000ee04002202 (.node1
    0x3deeeef7deef7bdefbdee29000000000000010082040003deeeef7dee15003008 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bbbbdeef7bde31000000000000010865040003deeeef7dee1500340a .emp .emp)) (.node1
    0xf7bdeef7deeeeeee2000000000000000202303000000000003de05002d02 (.node1
    0xef7bbdee10000000000000000063020000000000000e02001a02 (.node1
    0x3deeeef7deef7bbbbdeeeeeeee33000000000000000125020003deeeef7dee15002a02 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7bdf7bdf7bbdeeeee3900000000000c308822060003deeeef7dee15004802 .emp .emp)))
    (.node1 0xf7bdeeeef7bde1a00000000000000084503000000000003de0500270a (.node1
    0xf7def7bbbdeeeeeee22000000000000002082030000000000003d03003102 (.node1
    0xbdf7bdf7bbdeee1c000000000000020c2204000000000000bd04003002 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeee3e000000000000618845050003deeeef7dee15004702 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7def7bdeee2b000000000000020841040003deeeef7dee15002e02 .emp .emp)) (.node1
    0xbdf7ba0c00000000000000000302000000000000bd04000e0c (.node1
    0xf7bbbbdf7bbdf7bbdeef7bbdeeeee3a000000000000618c61050003deeeef7dee15004302 .emp .emp) (.node1
    0x3deeeef7deef7bdef7bbdef7bd33000000000002210c42060003deeeef7dee15004206 .emp .emp)))) (.node1
    0xbdf7bbbbde1400000000000000004502000000000000bd04001c0a (.node1
    0xeef7bdeeef7bde1c00000000000001088204000000000000ee0400300a (.node1
    0xf7def7bbbdeeeeeeeeeeeee2e000000000000003882030000000000003d03003d02 (.node1
    0x3def7bbdeeeeeee1d00000000000000010302000000000003de05002402 (.node1
    0xf7bbbbdf7bbdef7bbbbbbde2e0000000000000008e2030003deeeef7dee15002b0a .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdf7bdf7bdee2c000000000000310441050003deeeef7dee15003502 .emp .emp)) (.node1
    0xeef7bdeeeeeeeeee2000000000000000016202000000000000ee04002802 (.node1
    0x3deeeef7deef7deef7bdef7ba31000000000000310861060003deeeef7dee15003a0c .emp .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeee31000000000000000162020003deeeef7dee15002802 .emp .emp))) (.node1
    0xf7def7deeeeeeeeee22000000000000002c22030000000000003d03003102 (.node1
    0x3def7bbbbdeeeeee1f0000000000000000e502000000000003de05002602 (.node1
    0xbdf7bdeef7bbd1a000000000000008c6204000000000000bd04002e06 (.node1
    0x3deeeef7deef7bbbbdeef7bbde33000000000000010c65040003deeeef7dee1500360a .emp .emp) .emp)
    (.node1 0xf7bbbbdf7bbdf7bbbbbdeeeee320000000000000018c1030003deeeef7dee15002f02 .emp .emp))
    (.node1 0xf7bdeeeee1200000000000000000601000000000003de05001302 (.node1
    0xf7bbbbdf7bbdef7bdf7bbdeeeee36000000000000618442050003deeeef7dee15003f02 .emp .emp) (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdee34000000000000318862050003deeeef7dee15003d02 .emp .emp)))))))))
noncomputable def primMidWTbl : NatTbl :=
    (.node1 0x3bbdfbbde1100000000000000000000000000000000eef7ea0c001800 (.node1
    0xf7bdfbbde1200000000000000000000000000000003def7ea0d001800 (.node1
    0xf7bdeefbbde16000000000000000000000000000003def7bbea11001800 (.node1
    0xbdf7bdefbbde1800000000000000000000000000002f7def7bea13001800 (.node1
    0xf7bbbbdf7bbdef7bdefbbde2e000000000000000003deeeef7deef7bdef7bea29001800 .emp .emp) (.node1
    0x3deeeef7deef7bdeeeefbbde2f00000000000000000f7bbbbdf7bbdef7bbbbea2a001800 .emp .emp)) (.node1
    0x3def7bdefbbde190000000000000000000000000000f7bdef7bea14001800 (.node1
    0xf7bbbbdf7bbdeeeef7dfbbde3000000000000000003deeeef7deef7bbbbdf7ea2b001800 .emp .emp) .emp))
    (.node1 0x3def7bbdefbbde1b000000000000000000000000000f7bdeef7bea16001800 (.node1
    0xeef7bbdefbbde1a0000000000000000000000000003bbdeef7bea15001800 (.node1
    0xf7bbbbdf7bbdf7bdf7bdfbbde320000000000000003deeeef7deef7def7def7ea2d001800 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeefbbde33000000000000000f7bbbbdf7bbdeeeef7bbbea2e001800 .emp .emp)) (.node1
    0xf7bbbbdf7bbdf7bbdeeefbbde320000000000000003deeeef7deef7deef7bbbea2d001800 (.node1
    0x3deeeef7deef7bdef7bbdefbbde3500000000000000f7bbbbdf7bbdef7bdeef7bea30001800 .emp .emp) .emp)))
    (.node1 0x2f7dfbbde1100000000000000000000000000000000bdf7ea0c001800 (.node1
    0xeefbbde0e0000000000000000000000000000000003bbea09001800 (.node1
    0x3df7bdefbbde1700000000000000000000000000000f7def7bea12001800 (.node1
    0xf7bbbbdf7bbdeeeeefbbde2c0000000000000000003deeeef7deef7bbbbbea27001800 .emp .emp) (.node1
    0xf7bbbbdf7bbdeeeef7bdeefbbde3600000000000003deeeef7deef7bbbbdef7bbea31001800 .emp .emp))
    (.node1 0x3deeeef7deef7deef7bdeefbbde3500000000000000f7bbbbdf7bbdf7bbdef7bbea30001800 (.node1
    0x3deeeef7deef7bdf7bdefbbde310000000000000000f7bbbbdf7bbdef7def7bea2c001800 .emp .emp) .emp))
    (.node1 0x3bbdeefbbde15000000000000000000000000000000eef7bbea10001800 (.node1
    0xeef7bdefbbde1800000000000000000000000000003bbdef7bea13001800 (.node1
    0x3deeeef7deef7def7bdfbbde2f00000000000000000f7bbbbdf7bbdf7bdef7ea2a001800 .emp .emp) .emp)
    (.node1 0x3deeeef7deef7beef7bdeee2d000000000000000000f7bbbbdf7bbdefabdeee28004c01 (.node1
    0xf7bbbbdf7bbdef7bbdeefbbde320000000000000003deeeef7deef7bdeef7bbea2d001800 .emp .emp) .emp))))
noncomputable def primCP2Tbl : NatTbl :=
    (.node1 0x3ef7bbbde11000000000000000882030901004000 (.node1
    0x3bbdfbbde11000000000000000860030001002d00 (.node1 0x3bbdf7bd0f000000000000000201020001000f0c
    (.node1 0x3ba0500000000000000000201090100130a (.node1
    0x3bbdeeeee11000000000000000006010001003900 (.node1
    0xf7bdeeef7deee1a000000000000001024030005005100 (.node1
    0x3bbdeef7bbbdeeeee21000000000000000c83030001006609 (.node1
    0xf7bdef7dee14000000000000000c22030005003300 (.node1
    0xf7def7deeeeeeee1e000000000000002022030009006f08 (.node1
    0x3def7bbdeef7bbd1d00000000000008846304000500480c .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeee20000000000000001883030005006f01 (.node1
    0x3def7bdf7bbdeeeee21000000000000030c22040005006c00 .emp .emp) .emp)) (.node1
    0x3bbdeeeeeeeee1900000000000000000b010001006101 (.node1
    0x3def7bdeeeeeee1b000000000000000102020005005e00 (.node1
    0x3df7bdeeeeeeeeeee21000000000000000122020009007309 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeeeee20000000000000001062030005005c09 .emp .emp))) (.node1
    0x3bbdeeeef7bde190000000000000000c5020001004006 (.node1
    0x3def7bdef7bbd19000000000000008c42040005004400 (.node1
    0xf7def7bbbdeeee1c000000000000001482030009006500 (.node1
    0x3bbdeeef7bbd1700000000000000442403000100370c .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeeeeeeee2c0000000000000001c502000100b800 .emp .emp)) (.node1
    0x2f7def7def7bbd1b000000000001108822050003003b0c (.node1
    0xf7bdeef7def7bbd1e00000000000110882305000500450c (.node1
    0xbdf7bdeeeeeeee1c0000000000000000c2020003005509 .emp .emp) .emp) (.node1
    0xeef7bbdeeeeeeeee200000000000000000e3020001006909 .emp .emp)))) (.node1
    0x3bbdeef7def7bbd1d00000000000110882305000100450c (.node1
    0x3bbdef7bbde15000000000000000862030001003d00 (.node1
    0xf7bdef7bbbde18000000000000000882030005004700 (.node1
    0x2f7def7bbbde17000000000000000882030003004700 (.node1
    0x3bbdeeeeeeeeeeee1f00000000000000000d010001007f00 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeeeeeeee280000000000000001e202000100a400 (.node1
    0xf7bdef7bbdeeeee1e000000000000000c62030005005209 .emp .emp) .emp)) (.node1
    0xf7def7deeeeeeeee20000000000000002c22030009007901 (.node1
    0x3def7bbbbdeeeeee1f000000000000000085020005005f09 (.node1
    0xf7def7bbbde160000000000000000e2020009003605 .emp .emp) .emp) (.node1
    0xf7bdeeeeeeee1800000000000000000d010005005703 .emp .emp))) (.node1
    0xf7bdee0c000000000000000003010005001b00 (.node1
    0x3def7bbbbdeeeee1d0000000000000000c5020005006800 (.node1
    0xf7def7bbbdeeeeeeee24000000000000002482030009008d00 (.node1
    0x3df7bdf7bbdeee1b000000000000020c22040009005800 .emp .emp) .emp) (.node1
    0xbdf7bbdee12000000000000000063020003003600 .emp .emp)) (.node1
    0xf7def7deeee16000000000000001422030009004700 (.node1
    0xf7bdeef7deeeeeeee22000000000000002423030005007900 (.node1
    0xeef7bbdeeee16000000000000000043020001003709 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeeeeeeee2b000000000000050c23040005009e00 .emp .emp))))) (.node1
    0xf7bdeeef7d14000000000000000424030005003300 (.node1
    0xf7bdeeef7bbbdee1e000000000000000c84030005006500 (.node1
    0xbdf7bde0e000000000000000042020003002200 (.node1 0xf7bdef7deee16000000000000001022030005003d00
    (.node1 0x2f7def7bbbdeeeeeeeeee29000000000000002082030003008e09 (.node1
    0x3def7bbdeeeeee1b0000000000000000e3020005005e00 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeeeeee28000000000000002883030005009701 (.node1
    0xeef7bdeef7bbd1a000000000000008c62040001004e00 .emp .emp) .emp)) (.node1
    0x3bbdeeeee11000000000000000007010001003901 (.node1
    0x3def7bbbbdeeeeeeeeeeeee2d00000000000000016502000500a509 (.node1
    0x3df7bdef7bd15000000000000008842040009003a00 .emp .emp) .emp) (.node1
    0xf7bdeeee10000000000000000005010005002f00 .emp .emp))) (.node1
    0xeef7bbbbdeeeee1c000000000000000065020001005509 (.node1
    0x3def7bbba11000000000000000042020005002f0a (.node1
    0xf7def7bbbdeeeeee20000000000000001082030009006609 (.node1
    0x3df7bdf7bbdeeeeeeeee27000000000000038c22040009008109 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeee1e0000000000000000e5020001007200 .emp .emp)) (.node1
    0x3df7bdf7bbde17000000000000001822030009003305 (.node1
    0xf7bdeef7deeee1a000000000000001023030005005108 (.node1
    0xeef7bbdf7bbdeeeee22000000000000030c23040001007600 .emp .emp) .emp) (.node1
    0xeef7bbdeeee160000000000000000a3020001004a00 .emp .emp)))) (.node1
    0x3bbdeef7deeeeee1d000000000000001c23030001006500 (.node1
    0xeef7bdeeeeee180000000000000000e2020001005400 (.node1
    0xf7bdef7bbbdee1a000000000000000c82030005005100 (.node1
    0xf7def7bbbdee18000000000000000082030009003e09 (.node1
    0x3bbdef7bbdeeee1b000000000000001862030001005b01 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeee1a0000000000000000a2020001004b09 .emp .emp)) (.node1
    0xf7def7deeeeeeeeeee24000000000000003022030009008d00 (.node1
    0xf7bdeef7deeeeeeeee24000000000000002823030005008300 (.node1
    0x3df7bdeeeee150000000000000000a2020009004a08 .emp .emp) .emp) (.node1
    0xee04000000000000000000000101000001 .emp .emp))) (.node1
    0xf7bdef7d10000000000000000422030005001f00 (.node1 0x3bbdeee0d000000000000000003010001002508
    (.node1 0x3def7bdeeeeeeeeeeeeee29000000000000000182020005009109 (.node1
    0x3df7bdf7bbdeeeee1f000000000000030c22040009006c00 .emp .emp) .emp) (.node1
    0x3def7bdeef7bde1b000000000000010862040005004e00 .emp .emp)) (.node1
    0xf7def7deeeeee1a000000000000001c22030009005b00 (.node1
    0xf7bdeef7bbbde1a000000000000000883030005005100 (.node1
    0x3bbdeeeeeeee17000000000000000006010001004409 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeeee23000000000000050c23040005007603 .emp .emp)))))) (.node1
    0xe9eeef7bbbde18000000000000000884030b07005a00 (.node1
    0xeef7bbde10000000000000000007010001001b06 (.node1
    0xf7bdeeef7bbbde1c000000000000000884030005005b00 (.node1
    0x2f7df7bd0f000000000000000201020003000f0c (.node1
    0x3def7bdf7bbde19000000000000010c22040005004400 (.node1
    0x2f7def7bbbdeeeeeeeee27000000000000002882030003009700 (.node1
    0x3def7bbdeeee17000000000000000043020005003709 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeeee24000000000000001c83030005008300 (.node1
    0xeef7bdef7bd16000000000000008842040001003a00 .emp .emp) .emp)) (.node1
    0x3bbdeeeeeeeeeeeeee2300000000000000000c010001008009 (.node1
    0x3def7bbbbdeeeeeeeee25000000000000000145020005009000 (.node1
    0x3df7bdefbbde17000000000000010c22040009004800 .emp .emp) .emp) (.node1
    0x3deee09000000000000000004010000002500 .emp .emp))) (.node1
    0xeef7bbbbdee16000000000000000005020001003709 (.node1
    0x3def7bdeee13000000000000000022020005002309 (.node1
    0xf7def7bbbdeeeee1e000000000000001882030009006f00 (.node1
    0x3bbdeeeeeee15000000000000000009010001004d01 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeee1a0000000000000000a5020001005e00 .emp .emp)) (.node1
    0x2f7def7dee13000000000000000c22030003003300 (.node1
    0x3def7bbdf7bbde1b000000000000010c23040005004e00 (.node1 0x3bbde09000000000000000000000301000006
    .emp .emp) .emp) (.node1 0xeef7bbdee12000000000000000003020001002309 .emp .emp)))) (.node1
    0xeef7bbdf7bbde1a000000000000010c23040001004e00 (.node1
    0xeef7bdeee12000000000000000082020001003600 (.node1
    0x3def7bdeeef7bde1d000000000000010882040005005800 (.node1
    0x3df7bdeeef7bde1b000000000000001482030009004705 (.node1
    0xeef7bdeef7bde1a000000000000010862040001004e00 .emp .emp) .emp) (.node1
    0xeef7bdeeeee160000000000000000c2020001004a00 .emp .emp)) (.node1
    0xf7def7deeeeeeeeee22000000000000003c22030009008303 (.node1
    0x3def7bbbbdeeeeeeee23000000000000000125020005008600 (.node1
    0x3df7bdeeee130000000000000000a2020009004000 .emp .emp) .emp) (.node1
    0xee04000000000000000000000001000000 .emp .emp))) (.node1
    0xf7bdeee0e000000000000000004010005002500 (.node1
    0x3bbdeeeeeeeeee1b00000000000000000b010001006b00 (.node1
    0x3def7bdeeeeeeeeee210000000000000001e2020005007c03 (.node1
    0x3df7bdf7bbdeeee1d000000000000028c22040009006200 .emp .emp) .emp) (.node1
    0xf7bdeeeeeeeeeeee2000000000000000000d010005007f00 .emp .emp)) (.node1
    0xf7def7deeeee18000000000000001822030009005100 (.node1
    0xf7bdeef7bbbdeeeeeeeeee2c000000000000002083030005009809 (.node1
    0xeef7bbdeeeee18000000000000000063020001004109 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeee1f000000000000018c23040005006208 .emp .emp))))) (.node1
    0xf7bdeeef7dee18000000000000000c24030005004700 (.node1
    0x3bbdeeeeee13000000000000000007010001004300 (.node1
    0xbdf7bdef7bbd18000000000000008c42040003004400 (.node1
    0xf7bdef7deeeeee1c000000000000001c22030005005b00 (.node1
    0x2f7def7bbbdeeeeeeeeeeeee2f000000000000002c8203000300ac09 (.node1
    0x3def7bbdeeeeeeee1f0000000000000000c3020005005f09 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeeee20000000000000000162020001007c00 (.node1
    0xf7bdef7bbbde18000000000000000102020005003606 .emp .emp) .emp)) (.node1
    0x2f7def7d0f000000000000000422030003001f00 (.node1
    0x3def7bbbbdeee19000000000000000065020005005408 (.node1
    0x3df7bdeef7bbd19000000000000088462040009003e0c .emp .emp) .emp) (.node1
    0xf7bdeeeeee14000000000000000006010005004308 .emp .emp))) (.node1
    0xf7bd08000000000000000001010005000700 (.node1 0xf7bdeeeef7bde1a000000000000000845030005005100
    (.node1 0xf7def7bbbdeeeeeee22000000000000002082030009008300 (.node1
    0xf7def7deef7bde1c000000000000028c22040009004405 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeee22000000000000000145020001008601 .emp .emp)) (.node1
    0xf7def7deee14000000000000000422030009002a09 (.node1
    0xf7bdeef7deeeeee1e000000000000002823030005006502 (.node1
    0xef7bbdee10000000000000000063020004003600 .emp .emp) .emp) (.node1
    0xeef7bbdeeeeee1a0000000000000000e3020001005e00 .emp .emp)))) (.node1
    0xeef7bbdeeef7bde1e000000000000001883030001005106 (.node1
    0xbdf7bbba10000000000000000042020003002f0a (.node1
    0xf7bdef7bbbdeeeee20000000000000001882030005006f00 (.node1
    0xf7def7bbbdeee1a000000000000001082030009005b00 (.node1
    0x3bbdef7bbdeeeeee1f000000000000001062030001005c09 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeeee240000000000000001c5020001009003 .emp .emp)) (.node1
    0xf7def7deeeeeeeeeeeeee2a000000000000003022030009009809 (.node1
    0xf7bdeef7deeeeeeeeeee28000000000000002423030005008409 (.node1
    0xbdf7bdeeeeeee1a000000000000000102020003005e00 .emp .emp) .emp) (.node1
    0xeefbbde0e000000000000000043020801002600 .emp .emp))) (.node1
    0x3bbdef7def7bbd1b000000000000118822050001004b00 (.node1
    0x3bbdeeeeeee15000000000000000008010001004d00 (.node1
    0x3def7bdeeee15000000000000000082020005004008 (.node1
    0x3df7bdf7bbdeeeeee21000000000000038c22040009007600 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeee1c000000000000001862030005005b01 .emp .emp)) (.node1
    0xf7def7deeeeeee1c000000000000002022030009006500 (.node1
    0xf7bdeef7bbbdee1c000000000000000c83030005005b00 (.node1
    0xf7bdef7deef7bde1e000000000000210c22050005005500 .emp .emp) .emp) (.node1
    0x3def7bbdeeeeeeeeeee25000000000000000183020005009000 .emp .emp))))))) (.node1
    0xf7bdf7bd10000000000000000201020005000f0c (.node1 0xeef7bde0e000000000000000006010001001106
    (.node1 0x3bbdef7bbd1300000000000000442203000100230c (.node1
    0xf7bdeeef7deeeeee20000000000000001c24030005006f00 (.node1
    0x3a7bbbbde11000000000000000045020c03003f00 (.node1
    0xeef7bdf7bbde18000000000000010c22040001004400 (.node1
    0x2f7def7bba1300000000000000082203000300360a (.node1
    0x3def7bbdeee15000000000000000083020005004000 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeee22000000000000002483030005007902 (.node1
    0x3def7bdefbbde19000000000000010c22040005004800 .emp .emp) .emp)) (.node1
    0x3bbdeeeeeeeeeee1d00000000000000000c010001007500 (.node1
    0x3def7bdeeeeeeee1d000000000000000102020005006808 (.node1
    0x3df7bde0d000000000000000042020009002200 .emp .emp) .emp) (.node1
    0xf7bdeef7bd1400000000000000020302000500230c .emp .emp))) (.node1
    0x2f7deeeef7bde190000000000000000c5020003004006 (.node1
    0xf7bdef7bbde160000000000000000e2020005002c06 (.node1
    0x2f7def7bbbdeeeee1f000000000000001882030003006f00 (.node1
    0xeef7bbbbde14000000000000000008010001002f05 .emp .emp) .emp) (.node1
    0xeef7bbbbdeee18000000000000000085020001005400 .emp .emp)) (.node1
    0xf7def7def7bbd1a000000000001108822050009003b0c (.node1
    0xf7bdeef7dee16000000000000000c23030005003d00 (.node1
    0x3df7bdeeeeeeee1b0000000000000000c2020009005509 .emp .emp) .emp) (.node1
    0x3bbdeef7bde150000000000000000a3020001002c05 .emp .emp)))) (.node1
    0x3bbdeef7dee15000000000000000c23030001003d00 (.node1
    0x2f7def7bbde15000000000000000862030003003d00 (.node1
    0xeef7bdeeef7bde1c000000000000010882040001005800 (.node1
    0xbdf7bdeeef7bde1c000000000000001482030003004705 (.node1
    0x3bbdef7bbdeeeeeeeee25000000000000002862030001008d00 .emp .emp) .emp) (.node1
    0xeef7bdeeee140000000000000000a2020001004000 (.node1
    0xf7bdeeeeeeee18000000000000000006010005004409 .emp .emp) .emp)) (.node1
    0x2f7def7deeeeeeeeee23000000000000003c22030003008303 (.node1
    0x3def7bbbbdeeeeeee21000000000000000105020005007c00 (.node1
    0xbdf7bdeeee140000000000000000a2020003004000 .emp .emp) .emp) (.node1
    0x3def7bbdee13000000000000000003020005002309 .emp .emp))) (.node1
    0x3def7bbde11000000000000000043020005002c00 (.node1
    0x3bbdeeeeeeeee1900000000000000000e010001006103 (.node1
    0x3def7bdeeeeeeeee1f000000000000000162020005007201 (.node1
    0xbdf7bdf7bbdeeee1e000000000000028c22040003006200 .emp .emp) .emp) (.node1
    0xf7bdeeeeeeeee1a00000000000000000a010005006100 .emp .emp)) (.node1
    0x2f7def7deeeee19000000000000001822030003005100 (.node1
    0xf7bdeef7bbbdeeeeeeeee2a00000000000000288303000500a100 (.node1
    0xeef7bbdeeeeeee1c000000000000000103020001006800 .emp .emp) .emp) (.node1
    0xf7bdeef7deef7bde20000000000000210c23050005005f00 .emp .emp))))) (.node1
    0xf7bdeeef7def7bbd20000000000001108824050005004f0c (.node1
    0xf7bdeeef7bbbdeeeee24000000000000001884030005008300 (.node1
    0xeef7bdef7bbd18000000000000008c42040001004400 (.node1
    0x3bbdef7deeeeee1b000000000000001c22030001005b00 (.node1
    0xf7def7bbbdeeeeeeeeee28000000000000002082030009008e09 (.node1
    0x3def7bbdeeeeeee1d000000000000000103020005006800 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeee1e000000000000000142020001007200 (.node1
    0x3def7bdeef7bbd1b000000000000008c62040005004e00 .emp .emp) .emp)) (.node1
    0x3bbdeeeeeee15000000000000000005010001003a09 (.node1
    0xf7bdeeeef7bde1a0000000000000000a5020005004005 (.node1
    0xbdf7bdeef7bbd1a000000000000088462040003003e0c .emp .emp) .emp) (.node1
    0xf7bdeeeee12000000000000000003010005002609 .emp .emp))) (.node1
    0xbdf7bbbbdeeeee1c000000000000000065020003005509 (.node1
    0x3deeeef7bde15000000000000000845030000005100 (.node1
    0x2f7def7bbbdeeeeeee23000000000000002082030003008300 (.node1
    0x2f7def7deef7bde1d000000000000028c22040003004405 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeee200000000000000000e5020001007c08 .emp .emp)) (.node1
    0x2f7def7deee15000000000000000422030003002a09 (.node1
    0xf7bdeef7deeeee1c000000000000001c23030005005b01 (.node1
    0xeef7bbdef7bd1800000000000000404303000100340c .emp .emp) .emp) (.node1
    0xeef7bbdeeeee180000000000000000c3020001005400 .emp .emp)))) (.node1
    0x3bbdeef7bbbde19000000000000000883030001005100 (.node1
    0xbdf7bdeeeeee180000000000000000e2020003005400 (.node1
    0x3bbdef7bbbdeeeee1f000000000000001882030001006f00 (.node1
    0x2f7def7bbbdeee1b000000000000001082030003005b00 (.node1
    0x3bbdef7bbdeeeee1d000000000000002862030001006503 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeee1c000000000000000122020001006800 .emp .emp)) (.node1
    0x2f7def7deeeeeeeeeeeeee2b000000000000003022030003009809 (.node1
    0xf7bdeef7deeeeeeeeee26000000000000002c23030005008d00 (.node1
    0x3df7bdeeeeee170000000000000000e2020009005400 .emp .emp) .emp) (.node1
    0xee04000000000000000000000901000009 .emp .emp))) (.node1
    0xf7bdef7de12000000000000000822030005002900 (.node1 0x3bbdeeee0f000000000000000006010001002f01
    (.node1 0xf7bdef7bbde160000000000000000c2020005002c05 (.node1
    0xbdf7bdf7bbdeeeeee22000000000000038c22040003007600 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeee1a000000000000000c62030005005108 .emp .emp)) (.node1
    0x2f7def7deeeeeee1d000000000000002022030003006500 (.node1
    0x3def7bbdeeef7bde1f000000000000010883040005006200 (.node1
    0x3bbdef7deef7bde1d000000000000210c22050001005500 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeeeee25000000000000020c23040005006d09 .emp .emp)))))) (.node1
    0x3bbdee0b000000000000000003010001001b00 (.node1 0x3bbdeee0d000000000000000001010001001209
    (.node1 0x3def7bbbdeeef7bde21000000000000010884040005006c00 (.node1
    0xeef7bd0c000000000000000022020001001800 (.node1 0x3bbdef7deee15000000000000001022030001003d00
    (.node1 0xf7def7bbbdeeeeeeeee26000000000000002882030009009700 (.node1
    0x3def7bbdeeeee190000000000000000c3020005005400 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeeeee26000000000000001c83030005008d08 (.node1
    0x3def7bdef7bd17000000000000008842040005003a00 .emp .emp) .emp)) (.node1
    0xeef7bbde10000000000000000006010001001b05 (.node1
    0x3def7bbbbdeeeeeeeeee27000000000000000105020005008709 (.node1
    0xbdf7bdef7bd16000000000000008842040003003a00 .emp .emp) .emp) (.node1
    0xf7bdeeef7bbd1800000000000000442403000500370c .emp .emp))) (.node1
    0xbdf7bbbbdee16000000000000000005020003003709 (.node1
    0x3def7bdeeeeee19000000000000000082020005004109 (.node1
    0x2f7def7bbbdeeeeee21000000000000001082030003006609 (.node1
    0xbdf7bdf7bbdeeeeeeeee28000000000000038c22040003008109 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeee1c000000000000000125020001006802 .emp .emp)) (.node1
    0xbdf7bdf7bbde18000000000000001822030003003305 (.node1
    0xf7bdeef7deee18000000000000001023030005004700 (.node1
    0x3bbdeef7deef7bde1f000000000000210c23050001005f00 .emp .emp) .emp) (.node1
    0xeef7bbdeee14000000000000000083020001004000 .emp .emp)))) (.node1
    0x3bbdeef7deee17000000000000001023030001004700 (.node1
    0xbdf7bdeee12000000000000000082020003003600 (.node1
    0x3bbdef7bbbdee19000000000000000c82030001005100 (.node1
    0x2f7def7bbbdee19000000000000000082030003003e09 (.node1
    0x3bbdef7bbdeee19000000000000000c62030001005108 .emp .emp) .emp) (.node1
    0xeef7bdeeeeee18000000000000000142020001005402 .emp .emp)) (.node1
    0x2f7def7deeeeeeeeeee25000000000000003022030003008d00 (.node1
    0xf7bdeef7d12000000000000000423030005002900 (.node1
    0xbdf7bdeeeee160000000000000000a2020003004a08 .emp .emp) .emp) (.node1
    0xeef7bbd0e000000000000000023020001002200 .emp .emp))) (.node1
    0xf7bdeeeeee14000000000000000007010005004300 (.node1
    0x3bbdeeeeeeeeeeeee2100000000000000000e010001008900 (.node1
    0x3def7bdeeeeeeeeeee23000000000000000182020005008600 (.node1
    0xbdf7bdf7bbdeeeee20000000000000030c22040003006c00 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeeeeeeee26000000000000002862030005008d00 .emp .emp)) (.node1
    0x2f7def7deeeeee1b000000000000001c22030003005b00 (.node1
    0xf7bdeef7bbbdeeeeeeeeeeeee32000000000000002c8303000500b609 (.node1
    0x3bbdef7bbdeeeee1d000000000000000c62030001005209 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeee21000000000000030c23040005006c01 .emp .emp))))) (.node1
    0x3def7bbbdf7bbde1d000000000000010c24040005005800 (.node1
    0x3bbdeef7d11000000000000000423030001002900 (.node1 0xbdf7bdee10000000000000000062020003002c00
    (.node1 0xf7bdef7bba1400000000000000082203000500360a (.node1
    0xf7def7bbbdeeeeeeeeeeeee2e000000000000002c8203000900ac09 (.node1
    0x3bbdeeeeeeeee19000000000000000007010001004e09 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeeeee22000000000000000122020001007309 (.node1
    0x3def7bdeeee15000000000000000042020005002d09 .emp .emp) .emp)) (.node1
    0x2f7def7deeeeeeeee21000000000000002c22030003007901 (.node1
    0x3def7bbbbdeeee1b0000000000000000c5020005005e01 (.node1
    0x3df7bdeee11000000000000000082020009003600 .emp .emp) .emp) (.node1
    0xf7bdeeeeeee16000000000000000009010005004d01 .emp .emp))) (.node1
    0xf7bdef7bbd1400000000000000442203000500230c (.node1
    0x3def7bbbbdee17000000000000000065020005004a00 (.node1
    0x2f7def7bbbdeeeeeeee25000000000000002482030003008d00 (.node1
    0xbdf7bdf7bbdeee1c000000000000020c22040003005800 .emp .emp) .emp) (.node1
    0xbdf7ba0c000000000000000040020003001b0a .emp .emp)) (.node1
    0x2f7def7deeee17000000000000001422030003004700 (.node1
    0xf7bdeef7deeeeeee20000000000000001423030005005c09 (.node1
    0xeef7bbdeef7bbd1c000000000000008c63040001005800 .emp .emp) .emp) (.node1
    0xef7bbdee10000000000000000063020a06002d00 .emp .emp)))) (.node1
    0x3bbdeef7bbbdee1b000000000000000083030001004809 (.node1
    0xeef7bbbbde14000000000000000045020001004000 (.node1 0x3def7bde0f000000000000000042020005002200
    (.node1 0x2f7def7bbbdeeee1d000000000000001482030003006500 (.node1
    0x3bbdeef7bd1300000000000000020302000100230c .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeeeee26000000000000000165020001009a00 .emp .emp)) (.node1
    0x2f7def7de11000000000000000822030003002900 (.node1
    0xf7bdeef7deeeeeeeeeeeeee2e000000000000003c2303000500b500 (.node1
    0x3df7bdeeeeeee19000000000000000102020009005e00 .emp .emp) .emp) (.node1
    0xfbdee0a000000000000000062020901002500 .emp .emp))) (.node1
    0xf7bdef7def7bbd1c000000000000118822050005004b00 (.node1
    0x3bbdeeeeeeee17000000000000000009010001005700 (.node1
    0x3def7bdeeeee170000000000000000e2020005004a01 (.node1
    0xbdf7bdeeeeeeeeeee22000000000000000122020003007309 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeeee1e000000000000002862030005006503 .emp .emp)) (.node1
    0x2f7def7deeeeeeee1f000000000000002022030003006f08 (.node1
    0xf7bdeef7bbbdeee1e000000000000000c83030005006508 (.node1
    0xeef7bdf7bbdeeeee20000000000000030c22040001006c00 .emp .emp) .emp) (.node1
    0x3def7bbdef7bd1900000000000000404303000500340c .emp .emp)))))))) (.node1
    0xf7bdfbbde12000000000000000860030005002d00 (.node1 0x3bbdf7bd0f000000000000000441030001001f00
    (.node1 0x3bbde09000000000000000002010001001100 (.node1 0x3bbd07000000000000000001010001000700
    (.node1 0xf7bdeeef7deeeeee20000000000000001024030005005c09 (.node1
    0x3bbdeef7bbbdeeeee21000000000000001883030001007900 (.node1
    0xeef7bdf7bbde18000000000000001c22030001003306 (.node1
    0xf7def7deeeeeeee1e000000000000002422030009006f00 (.node1
    0x3def7bbdeef7bbd1d000000000000008c63040005005800 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeee22000000000000001883030005007900 (.node1
    0xeef7bdefbbde18000000000000010c22040001004800 .emp .emp) .emp)) (.node1
    0x3bbdeeeeeeeeee1b00000000000000000f010001006b03 (.node1
    0x3def7bdeeeeeee1b0000000000000000a2020005004b09 (.node1
    0x3df7bdeeeeeeeeeee21000000000000000182020009008600 .emp .emp) .emp) (.node1
    0xf7bdeefbbde16000000000000000862030005004100 .emp .emp))) (.node1
    0x3bbdeeeef7bde19000000000000000845030001005100 (.node1
    0x3def7bdee11000000000000000062020005002c00 (.node1
    0xf7def7bbbdeeee1c000000000000001882030009006501 (.node1
    0x3bbdeeef7bbd17000000000000000464030001004700 .emp .emp) .emp) (.node1
    0x3bbdeeeef7bde190000000000000000a5020001004005 .emp .emp)) (.node1
    0x2f7def7def7bbd1b000000000000118822050003004b00 (.node1
    0xf7bdeef7def7bbd1e000000000000118823050005005500 (.node1
    0xbdf7bdeeeeeeee1c000000000000000122020003006800 .emp .emp) .emp) (.node1
    0xeef7bbdeeeeeeeee20000000000000000143020001007c00 .emp .emp)))) (.node1
    0x3bbdeef7def7bbd1d000000000000118823050001005500 (.node1
    0x2f7def7bbde150000000000000000e2020003002c06 (.node1
    0xeef7bdeeef7bde1c000000000000001882030001004706 (.node1
    0xf7def7bbbde16000000000000000882030009004700 (.node1
    0x3bbdef7bbdeeeeeeeee25000000000000001c62030001007a09 .emp .emp) .emp) (.node1
    0x3bbdef7bbde150000000000000000c2020001002c05 (.node1
    0x3def7bbbbde15000000000000000009010005002f06 .emp .emp) .emp)) (.node1
    0xf7def7deeeeeeeee20000000000000002822030009007900 (.node1
    0x3def7bbbbdeeeeee1f0000000000000000e5020005007200 (.node1
    0xbdf7bdeeee14000000000000000042020003002d09 .emp .emp) .emp) (.node1
    0x3def7ba0d000000000000000040020005001b0a .emp .emp))) (.node1
    0x3def7bbde11000000000000000007010005001b06 (.node1
    0x3bbdeeeeeeeee1900000000000000000a010001006100 (.node1
    0xf7def7bbbdeeeeeeee24000000000000002882030009008d01 (.node1
    0x3df7bdf7bbdeee1b000000000000018c22040009005808 .emp .emp) .emp) (.node1
    0xf7bdeeeeeeeee1a000000000000000007010005004e09 .emp .emp)) (.node1
    0xf7def7deeee16000000000000001022030009004708 (.node1
    0xf7bdeef7bba1600000000000000082303000500400a (.node1
    0xeef7bbdeeeeeee1c0000000000000000a3020001005509 .emp .emp) .emp) (.node1
    0xf7bdeef7deef7bde20000000000000028c23040005004e05 .emp .emp))))) (.node1
    0xf7bdeeef7de16000000000000000824030005003d00 (.node1
    0xf7bdeeef7bbbdeeeee24000000000000000c84030005007009 (.node1
    0xeef7bdef7bbd1800000000000008844204000100340c (.node1
    0x3bbdef7deeeeee1b000000000000001022030001004809 (.node1
    0x2f7def7bbbdeeeeeeeeee29000000000000002c8203000300a100 (.node1
    0x3def7bbdeeeeee1b000000000000000103020005005e01 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeee1e000000000000000162020001007201 (.node1
    0x3def7bdeef7bbd1b000000000000088462040005003e0c .emp .emp) .emp)) (.node1
    0x3bbdeeeeee1300000000000000000a010001004302 (.node1
    0x3def7bbbbdeeeeeeeeeeeee2d0000000000000001c502000500b800 (.node1
    0x3df7bdee0f000000000000000062020009002c00 .emp .emp) .emp) (.node1
    0x3def7bbbbde15000000000000000008010005002f05 .emp .emp))) (.node1
    0xeef7bbbbdeeeee1c0000000000000000c5020001006800 (.node1
    0x3def7bbbbde15000000000000000045020005004000 (.node1
    0xf7def7bbbdeeeeee20000000000000001c82030009007900 (.node1
    0x3df7bdf7bbdeeeeeeeee27000000000000050c22040009009400 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeee20000000000000000105020001007c00 .emp .emp)) (.node1
    0x3df7bdf7bbde17000000000000010c22040009004400 (.node1
    0xf7bdeef7deeeee1c000000000000001823030005005b00 (.node1
    0xeef7bbdefbbde1a000000000000010c23040001005200 .emp .emp) .emp) (.node1
    0xeef7bbdeeee160000000000000000c3020001004a01 .emp .emp)))) (.node1
    0x3bbdeef7bba1500000000000000082303000100400a (.node1
    0xbdf7bdeeeeee18000000000000000082020003004109 (.node1
    0x3bbdef7bbbdeeeee1f000000000000000c82030001005c09 (.node1
    0xf7def7bbbdee18000000000000000c82030009005100 (.node1
    0x3bbdef7bbdeeeee1d000000000000001862030001006500 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeee1c000000000000000102020001006808 .emp .emp)) (.node1
    0xf7def7deeeeeeeeeee24000000000000002422030009007a09 (.node1
    0xf7bdeef7deeeeeeeeee26000000000000003c23030005008d03 (.node1
    0xbdf7bdeeeeee18000000000000000102020003005401 .emp .emp) .emp) (.node1
    0xee04000000000000000000000301000003 .emp .emp))) (.node1
    0x3bbdef7de11000000000000000822030001002900 (.node1 0x3bbdeeee0f000000000000000005010001002f00
    (.node1 0x3def7bdeeeeeeeeeeeeee290000000000000001e202000500a400 (.node1
    0x3df7bdf7bbdeeeee1f000000000000050c22040009006c03 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeee1a000000000000001062030005005100 .emp .emp)) (.node1
    0xf7def7deeeeee1a000000000000002822030009005b02 (.node1
    0x3def7bbdeeef7bde1f000000000000001483030005005105 (.node1
    0x3bbdef7deef7bde1d000000000000030c22040001004406 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeeeee25000000000000038c23040005008000 .emp .emp)))))) (.node1
    0x3bbdee0b000000000000000000010001000809 (.node1 0xeef7bbde10000000000000000043020001002c00
    (.node1 0x3def7bbbdeeef7bde21000000000000001884030005005b06 (.node1
    0x2f7df7bd0f000000000000000441030003001f00 (.node1 0x3bbdef7deee15000000000000000422030001002a09
    (.node1 0x2f7def7bbbdeeeeeeeee27000000000000003882030003009703 (.node1
    0x3def7bbdeeee170000000000000000a3020005004a00 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeeeee26000000000000002083030005008d00 (.node1
    0x3def7bdef7bd17000000000000004042030005002a0c .emp .emp) .emp)) (.node1
    0x3bbdeeeeeeeeeeeeee2300000000000000000f010001009300 (.node1
    0x3def7bbbbdeeeeeeeee250000000000000001c5020005009003 (.node1
    0xbdf7bdef7bd16000000000000004042030003002a0c .emp .emp) .emp) (.node1
    0x3deeef7bbd13000000000000000464030000004700 .emp .emp))) (.node1
    0xeef7bbbbdee16000000000000000065020001004a00 (.node1
    0x3def7bdeee13000000000000000082020005003600 (.node1
    0xf7def7bbbdeeeee1e000000000000002482030009006f02 (.node1
    0x3bbdeeeeeeee1700000000000000000d010001005703 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeee1a0000000000000000c5020001005e01 .emp .emp)) (.node1
    0xf7def7dee12000000000000000c22030009003300 (.node1
    0xf7bdeef7deee18000000000000000423030005003409 (.node1
    0x3bbdeef7deef7bde1f000000000000030c23040001004e06 .emp .emp) .emp) (.node1
    0xeef7bbdee12000000000000000063020001003600 .emp .emp)))) (.node1
    0x3bbdeef7deee17000000000000000423030001003409 (.node1
    0xbdf7bdeee12000000000000000022020003002309 (.node1
    0x3bbdef7bbbdee19000000000000000082030001003e09 (.node1
    0x3df7bdeeef7bde1b000000000000010882040009005800 (.node1
    0x3bbdef7bbdeee19000000000000001062030001005100 .emp .emp) .emp) (.node1
    0xeef7bdeeeee160000000000000000e2020001004a01 .emp .emp)) (.node1
    0xf7def7deeeeeeeeee22000000000000002c22030009008300 (.node1
    0x3def7bbbbdeeeeeeee23000000000000000145020005008601 (.node1
    0xbdf7bdeeeee160000000000000000c2020003004a00 .emp .emp) .emp) (.node1
    0xeef7bbd0e00000000000000022102000100120c .emp .emp))) (.node1
    0xf7bdeeeeee14000000000000000004010005003009 (.node1
    0x3bbdeeeeeeeeeeeee2100000000000000000b010001007609 (.node1
    0x3def7bdeeeeeeeeee21000000000000000162020005007c00 (.node1
    0x3df7bdf7bbdeeee1d000000000000030c22040009006201 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeeeeeeee26000000000000001c62030005007a09 .emp .emp)) (.node1
    0xf7def7deeeee18000000000000001c22030009005101 (.node1
    0xf7bdeef7bbbdeeeeeeeeee2c000000000000002c8303000500ab00 (.node1
    0xeef7bdeef7bde1a000000000000001862030001003d06 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeee21000000000000028c23040005006c00 .emp .emp))))) (.node1
    0x3def7bbbdf7bbde1d000000000000001c24030005004706 (.node1
    0x3bdeef7bbbde17000000000000000883030a06004800 (.node1
    0xeef7bdee10000000000000000062020001002c00 (.node1 0x3bbdef7bba1300000000000000082203000100360a
    (.node1 0x2f7def7bbbdeeeeeeeeeeeee2f00000000000000388203000300bf00 (.node1
    0x3def7bbdeeeeeeee1f000000000000000123020005007200 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeeeee22000000000000000182020001008600 (.node1
    0xeef7bdeeee14000000000000000042020001002d09 .emp .emp) .emp)) (.node1
    0xf7def7d0e000000000000000422030009001f00 (.node1
    0x3def7bbbbdeeee1b0000000000000000a5020005005e00 (.node1
    0x3df7bdeef7bbd19000000000000008c62040009004e00 .emp .emp) .emp) (.node1
    0xf7bdeeeeeee16000000000000000008010005004d00 .emp .emp))) (.node1
    0xf7bde0a000000000000000002010005001100 (.node1 0x3def7bbbbdee17000000000000000005020005003709
    (.node1 0xf7def7bbbdeeeeeee22000000000000001c82030009008308 (.node1
    0xf7def7deef7bde1c000000000000210c22050009005500 .emp .emp) .emp) (.node1
    0xe9eee0a000000000000000004010c03002400 .emp .emp)) (.node1
    0xf7def7deee14000000000000001022030009003d00 (.node1
    0xf7bdeef7deeeeeee20000000000000002023030005006f00 (.node1
    0xeef7bbdeef7bbd1c00000000000008846304000100480c .emp .emp) .emp) (.node1
    0xeef7bbdeeeeee1a000000000000000083020001004b09 .emp .emp)))) (.node1
    0xeef7bbdeeef7bde1e000000000000010883040001006200 (.node1
    0xf7bbbbde10000000000000000045020000004000 (.node1 0x3def7bd0d000000000000000022020005001800
    (.node1 0xf7def7bbbdeee1a000000000000000c82030009005b08 (.node1
    0x3bbdeefbbde15000000000000000862030001004100 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeeeee26000000000000000105020001008709 .emp .emp)) (.node1
    0xf7def7deeeeeeeeeeeeee2a000000000000003c2203000900ab00 (.node1
    0xf7bdeef7deeeeeeeeeeeeee2e00000000000000302303000500a209 (.node1
    0xbdf7bdeeeeeee1a000000000000000182020003005e03 .emp .emp) .emp) (.node1
    0xeef7bd0c00000000000000001001000100080c .emp .emp))) (.node1
    0xf7bdef7def7bbd1c000000000001108822050005003b0c (.node1
    0x3bbdeeeeeee15000000000000000007010001004d08 (.node1
    0x3def7bdeeeee170000000000000000c2020005004a00 (.node1
    0x3df7bdf7bbdeeeeee21000000000000020c22040009006309 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeeee1e000000000000001862030005006500 .emp .emp)) (.node1
    0xf7def7deeeeeee1c000000000000001422030009005209 (.node1
    0xf7bdeef7bbbdeee1e000000000000001083030005006500 (.node1
    0xeef7bdf7bbdeeeee20000000000000018c22040001005909 .emp .emp) .emp) (.node1
    0x3def7bbdefbbde1b000000000000010c23040005005200 .emp .emp))))))) (.node1
    0xf7bdf7bd10000000000000000441030005001f00 (.node1 0xeef7bde0e000000000000000042020001002200
    (.node1 0x3bbdef7bbd13000000000000000462030001003300 (.node1
    0xf7bdeeef7bba18000000000000000824030005004a0a (.node1
    0x2f7dfbbde11000000000000000860030003002d00 (.node1
    0x3def7bdf7bbde19000000000000001c22030005003306 (.node1
    0xf7def7bba1200000000000000082203000900360a (.node1
    0xf7bdeef7bbbde1a0000000000000000e3020005004005 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeeee24000000000000001083030005007009 (.node1
    0xeef7bdef7bd16000000000000004042030001002a0c .emp .emp) .emp)) (.node1
    0x3bbdeeeeeeeeeee1d000000000000000009010001006209 (.node1
    0x3def7bdeeeeeeee1d000000000000000122020005006800 (.node1
    0xbdf7bdefbbde18000000000000010c22040003004800 .emp .emp) .emp) (.node1
    0xf7bdeef7bd14000000000000000443030005003300 .emp .emp))) (.node1
    0x2f7deeeef7bde19000000000000000845030003005100 (.node1
    0xf7bdef7bbde16000000000000000862030005003d00 (.node1
    0x2f7def7bbbdeeeee1f000000000000002482030003006f02 (.node1
    0x3bbdeeeeee13000000000000000006010001004308 .emp .emp) .emp) (.node1
    0xeef7bbbbdeee18000000000000000065020001005408 .emp .emp)) (.node1
    0xf7def7def7bbd1a000000000000118822050009004b00 (.node1
    0x3def7bbdf7bbde1b000000000000001823030005003d05 (.node1
    0x3df7bdeeeeeeee1b000000000000000122020009006800 .emp .emp) .emp) (.node1
    0x3bbdeef7bde15000000000000000843030001003d00 .emp .emp)))) (.node1
    0xeef7bbdf7bbde1a000000000000001c23030001003d06 (.node1
    0xeef7bdeee12000000000000000022020001002309 (.node1
    0x3def7bdeeef7bde1d000000000000001882030005004706 (.node1
    0xbdf7bdeeef7bde1c000000000000010882040003005800 (.node1
    0xeef7bdeef7bde1a000000000000001462030001003d05 .emp .emp) .emp) (.node1
    0xeef7bdeeee14000000000000000082020001004008 .emp .emp)) (.node1
    0x2f7def7deeeeeeeeee23000000000000002c22030003008300 (.node1
    0x3def7bbbbdeeeeeee210000000000000000e5020005007c08 (.node1
    0x3df7bdeeee13000000000000000042020009002d09 .emp .emp) .emp) (.node1
    0x3def7bbdee13000000000000000063020005003600 .emp .emp))) (.node1
    0xf7bdeee0e000000000000000001010005001209 (.node1
    0x3bbdeeeeeeeeee1b000000000000000008010001005809 (.node1
    0x3def7bdeeeeeeeee1f000000000000000142020005007200 (.node1
    0xbdf7bdf7bbdeeee1e000000000000030c22040003006201 .emp .emp) .emp) (.node1
    0xf7bdeeeeeeeeeeee2000000000000000000a010005006c09 .emp .emp)) (.node1
    0x2f7def7deeeee19000000000000001c22030003005101 (.node1
    0xf7bdeef7bbbdeeeeeeeee2a00000000000000388303000500a103 (.node1
    0x3bbdeef7bde150000000000000000c3020001002c06 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeee1f000000000000020c23040005006200 .emp .emp))))) (.node1
    0xf7bdeeef7def7bbd20000000000000118824050005005f00 (.node1
    0x3bbdeeeeee13000000000000000004010001003009 (.node1
    0xbdf7bdef7bbd1800000000000008844204000300340c (.node1
    0xf7bdef7deeeeee1c000000000000001022030005004809 (.node1
    0xf7def7bbbdeeeeeeeeee28000000000000002c8203000900a100 (.node1
    0x3def7bbdeeeeeee1d000000000000000183020005006803 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeeee200000000000000001e2020001007c03 (.node1
    0x3bbdef7bbbde17000000000000000102020001003606 .emp .emp) .emp)) (.node1
    0x3bbdeeeeeeee17000000000000000008010001005708 (.node1
    0x3def7bbbbdeee19000000000000000085020005005400 (.node1
    0xbdf7bdeef7bbd1a000000000000008c62040003004e00 .emp .emp) .emp) (.node1
    0xf7bdeeeee12000000000000000006010005003900 .emp .emp))) (.node1
    0xbdf7bbbbdeeeee1c0000000000000000c5020003006800 (.node1
    0xf7bdeeeef7bde1a0000000000000000c5020005004006 (.node1
    0x2f7def7bbbdeeeeeee23000000000000001c82030003008308 (.node1
    0x2f7def7deef7bde1d000000000000210c22050003005500 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeee22000000000000000125020001008600 .emp .emp)) (.node1
    0x2f7def7deee15000000000000001022030003003d00 (.node1
    0xf7bdeef7deeeeee1e000000000000001c23030005006500 (.node1
    0xeef7bbdef7bd18000000000000008843040001004400 .emp .emp) .emp) (.node1
    0xeef7bbdeeeee18000000000000000143020001005403 .emp .emp)))) (.node1
    0x3bdeef7bbbde17000000000000000883030004005100 (.node1
    0xeef7bbba10000000000000000042020001002f0a (.node1
    0xf7bdef7bbbdeeeee20000000000000000c82030005005c09 (.node1
    0x2f7def7bbbdeee1b000000000000000c82030003005b08 (.node1
    0x3bbdef7bbdeeeeee1f000000000000001c62030001006f00 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeeee24000000000000000145020001009000 .emp .emp)) (.node1
    0x2f7def7deeeeeeeeeeeeee2b000000000000003c2203000300ab00 (.node1
    0xf7bdeef7deeeeeeeeeee28000000000000003023030005009700 (.node1
    0x3df7bdeeeeee17000000000000000102020009005401 .emp .emp) .emp) (.node1
    0xee04000000000000000000000801000008 .emp .emp))) (.node1
    0x3bbdef7def7bbd1b000000000001108822050001003b0c (.node1
    0x3bbdeeeee11000000000000000009010001003902 (.node1
    0x3def7bdeeee150000000000000000a2020005004000 (.node1
    0xbdf7bdf7bbdeeeeee22000000000000020c22040003006309 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeee1c000000000000001462030005005b00 .emp .emp)) (.node1
    0x2f7def7deeeeeee1d000000000000001422030003005209 (.node1
    0xf7bdeef7bbbdee1c000000000000000083030005004809 (.node1
    0xf7bdef7deef7bde1e000000000000030c22040005004406 .emp .emp) .emp) (.node1
    0x3def7bbdeeeeeeeeeee25000000000000000123020005007d09 .emp .emp)))))) (.node1
    0x3bbdeeeee11000000000000000003010001002609 (.node1 0x3bbdeee0d000000000000000004010001002500
    (.node1 0xf7bdeeef7bbbdee1e000000000000000084030005005209 (.node1
    0xbdf7bd0c000000000000000022020003001800 (.node1 0xf7bdef7deee16000000000000000422030005002a09
    (.node1 0xf7def7bbbdeeeeeeeee26000000000000003882030009009703 (.node1
    0x3def7bbdeeeee190000000000000000a3020005005408 .emp .emp) .emp) (.node1
    0xf7bdeef7bbbdeeeeeeee28000000000000002483030005009700 (.node1
    0xeef7bdeef7bbd1a000000000000088462040001003e0c .emp .emp) .emp)) (.node1
    0x3bbdeeee0f000000000000000004010001002f08 (.node1
    0x3def7bbbbdeeeeeeeeee27000000000000000165020005009a00 (.node1
    0x3df7bdef7bd15000000000000004042030009002a0c .emp .emp) .emp) (.node1
    0xf7bdeeef7bbd18000000000000000464030005004700 .emp .emp))) (.node1
    0xbdf7bbbbdee16000000000000000065020003004a00 (.node1
    0x3def7bdeeeeee190000000000000000e2020005005400 (.node1
    0x2f7def7bbbdeeeeee21000000000000001c82030003007900 (.node1
    0xbdf7bdf7bbdeeeeeeeee28000000000000050c22040003009400 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeee1e000000000000000085020001005f09 .emp .emp)) (.node1
    0xbdf7bdf7bbde18000000000000010c22040003004400 (.node1
    0xf7bdeef7deeee1a000000000000001423030005005100 (.node1
    0xeef7bbdf7bbdeeeee22000000000000018c23040001006309 .emp .emp) .emp) (.node1
    0xeef7bbdeee14000000000000000063020001004008 .emp .emp)))) (.node1
    0x3bbdeef7deeeeee1d000000000000001023030001005209 (.node1
    0xeef7bdeeeeee18000000000000000082020001004109 (.node1
    0xf7bdef7bbbdee1a000000000000000082030005003e09 (.node1
    0x2f7def7bbbdee19000000000000000c82030003005100 (.node1
    0x3bbdef7bbdeeee1b000000000000001462030001005b00 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeee1a000000000000000102020001005e00 .emp .emp)) (.node1
    0x2f7def7deeeeeeeeeee25000000000000002422030003007a09 (.node1
    0xf7bdeef7deeeeeeeee24000000000000002c23030005008301 (.node1
    0x3df7bdeeeee150000000000000000c2020009004a00 .emp .emp) .emp) (.node1
    0x3bbde09000000000000000000000201000005 .emp .emp))) (.node1
    0x3bbdef7d0f000000000000000422030001001f00 (.node1 0xeef7bde0e000000000000000005010001001105
    (.node1 0x3def7bdeeeeeeeeeee23000000000000000122020005007309 (.node1
    0xbdf7bdf7bbdeeeee20000000000000050c22040003006c03 .emp .emp) .emp) (.node1
    0x3def7bdeef7bde1b000000000000001462030005003d05 .emp .emp)) (.node1
    0x2f7def7deeeeee1b000000000000002822030003005b02 (.node1
    0xf7bdeef7bbbdeeeeeeeeeeeee3200000000000000388303000500c900 (.node1
    0xeef7bbbbde14000000000000000009010001002f06 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeeee23000000000000030c23040005007600 .emp .emp))))) (.node1
    0xf7bdeeef7deee1a000000000000000424030005003e09 (.node1
    0x3bbdeef7de13000000000000000823030001003300 (.node1
    0x3bbdef7bbde150000000000000000e2020001002c06 (.node1
    0x3bbdef7bbbde17000000000000000882030001004700 (.node1
    0xf7def7bbbdeeeeeeeeeeeee2e00000000000000388203000900bf00 (.node1
    0x3bbdeeeeeeeeeeee1f00000000000000000a010001006c09 .emp .emp) .emp) (.node1
    0xeef7bdeeeeeeeeeeeeee28000000000000000182020001009109 (.node1
    0x3def7bdeef7bde1b000000000000001862030005003d06 .emp .emp) .emp)) (.node1
    0x2f7def7deeeeeeeee21000000000000002822030003007900 (.node1
    0x3def7bbbbdeeeee1d000000000000000125020005006802 (.node1
    0x2f7def7bbbde170000000000000000e2020003003605 .emp .emp) .emp) (.node1
    0xf7bdeeeeeeee18000000000000000009010005005700 .emp .emp))) (.node1
    0xf7bdef7bbd14000000000000000462030005003300 (.node1
    0x3def7bbbbdeeeee1d000000000000000065020005005509 (.node1
    0x2f7def7bbbdeeeeeeee25000000000000002882030003008d01 (.node1
    0xbdf7bdf7bbdeee1c000000000000018c22040003005808 .emp .emp) .emp) (.node1
    0xbdf7bbdee12000000000000000003020003002309 .emp .emp)) (.node1
    0x2f7def7deeee17000000000000001022030003004708 (.node1
    0xf7bdeef7deeeeeeee22000000000000002023030005007908 (.node1
    0x3bbdeef7bbbde19000000000000000103020001004006 .emp .emp) .emp) (.node1
    0x3def7bbdf7bbdeeeeeeeee2b000000000000038c23040005008b09 .emp .emp)))) (.node1
    0x3bbdeef7bbbdee1b000000000000000c83030001005b00 (.node1
    0xbdf7bbbbde14000000000000000045020003004000 (.node1
    0x3def7bdef7bbd1900000000000008844204000500340c (.node1
    0x2f7def7bbbdeeee1d000000000000001882030003006501 (.node1
    0x3bbdeef7bd13000000000000000443030001003300 .emp .emp) .emp) (.node1
    0xeef7bbbbdeeeeeeeeeeeee2c00000000000000016502000100a509 .emp .emp)) (.node1
    0xf7def7de10000000000000000822030009002900 (.node1 0xf7bdeef7de14000000000000000823030005003300
    (.node1 0x3df7bdeeeeeee19000000000000000182020009005e03 .emp .emp) .emp) (.node1
    0xeef7ba0c000000000000000040020001001b0a .emp .emp))) (.node1
    0x3bbdef7dee13000000000000000c22030001003300 (.node1
    0x3bbdeeeeeeee1700000000000000000a010001005701 (.node1
    0x3def7bdeeeeee19000000000000000142020005005402 (.node1
    0xbdf7bdeeeeeeeeeee22000000000000000182020003008600 .emp .emp) .emp) (.node1
    0xf7bdef7bbdeeeeee20000000000000001c62030005006f00 .emp .emp)) (.node1
    0x2f7def7deeeeeeee1f000000000000002422030003006f00 (.node1
    0xf7bdeef7bbbdeeee20000000000000001483030005006f00 (.node1
    0x3def7bdf7bbdeeeee21000000000000018c22040005005909 .emp .emp) .emp) (.node1
    0x3def7bbdef7bd19000000000000008843040005004400 .emp .emp)))))))))
noncomputable def primHTurnTbl : NatTbl :=
    (.node1 0x1461030000000000040108610600d6 (.node1 0x2886104000000000022120861060136 (.node1
    0x104203000000000001108c420500e6 (.node1 0x3104410500000000044221044107010e (.node1
    0x146203000000000001109062050116 .emp .emp) .emp) (.node1 0x2082204000000000022118822060106
    (.node1 0x144503000000000001109045050146 .emp .emp) .emp)) (.node1
    0x28020000000000001100450500ae (.node1 0x18841040000000000221108410600ee (.node1
    0x1045030000000000004884250500c6 .emp .emp) .emp) (.node1 0x20c4204000000000022118c42060136 .emp
    .emp))) (.node1 0x186103000000000001109461050116 (.node1 0x45020000000000000884250400c6 (.node1
    0x8c103000000000004300841060086 (.node1 0xe2020000000000000884c20400f6 .emp .emp) .emp) (.node1
    0x106203000000000000488442050096 (.node1 0xc5020000000000000884a5040126 .emp .emp) .emp))
    (.node1 0x11441040000000000860104410700a6 (.node1 0xc61030000000000011088610500ce (.node1
    0xa5020000000000002008450500e6 .emp .emp) .emp) (.node1 0xc2020000000000002008620500b6 .emp
    .emp))))
noncomputable def primHP2Tbl : NatTbl :=
    (.node1 0x3deeeef7deef61900000000000008842504004817 (.node1
    0x3deeeef7deef7dee1f00000000000000000102000f12 (.node1
    0xf7bbbbdf7bbdf7bbdeeeeeeeee34000000000000001c6103007012 (.node1
    0xf7bbbbdf7bbdf7bbdef7bdeef7bde3a00000000000c3108610600700c (.node1
    0x3deeeef7deef7deef7bdeef7bd3300000000000101886105005618 (.node1
    0xf7bbbbdf7bbdf7bbdeef7bbdeeeee3a000000000000618c6105009100 (.node1
    0xf7bbbbdf7bbdef7bdeee2800000000000000104203004700 (.node1
    0xf7bbbbdf7bbdf7bdef7bbde2e00000000000021884105005500 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeeeeeee3c0000000000000034620300ab00 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeeee3d000000000000020c6504009512 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeef7bbd3300000000002211882206005618 (.node1
    0x3deeeef7deef7bdeeeeeee2b00000000000000010202005e00 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdeeeeeeee2800000000000000000901005700 (.node1
    0xf7bbbbdf7bbdeeefa7bbbbde3000000000000001162304006500 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeee3200000000000000206203007900 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeee39000000000008308c4206008400 (.node1
    0xf7bbbbdf7bbdeeeef7bdeef7bd34000000000000080c4504006318 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7e9eee2800000000000000120203003d00 (.node1
    0xf7bbbbdf7bbdeeeef7bbdee2e00000000000000006503005212 (.node1
    0xf7bbbbdf7bbdf7bbdef7bbd2e00000000000011886105005500 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeeee3c00000000000071886205009b00 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeeeeee3300000000000000014502008602 .emp .emp)) (.node1
    0x3deeeef7deef7bdeeeeeeeee2f00000000000000016202007202 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeeeeeee460000000000007188450500ba12 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bbbbde3000000000000022844105005f00 (.node1
    0xf7bbbbdf7bbdef7def7deef7bde3600000000008430882207006d00 (.node1
    0x3deeeef7deef7bdeeef7bbdeeee35000000000000030c8204008002 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeef7bbd37000000000002318c4206007a00 (.node1
    0x3deeeef7deef7bbbbdfbdee2d00000000000001880504005c00 .emp .emp) .emp)))) (.node1
    0x3deeeef7deef7deef7bdeeeee3100000000000001886104005912 (.node1
    0xf7bbbbdf7bbdf7bbdeeeee2c00000000000000186103005b00 (.node1
    0x3deeeef7deef7bbbbde2500000000000000004502004000 (.node1
    0xf7bbbbdf7bbdf7bdeeeef7bde3200000000000021144105006900 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdee3400000000000001886205006012 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeee2d0000000000000000c502006800 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeee2f00000000000002882204006210 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeeeeeee3d0000000000000001c50200b800 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdee2c00000000000031044105004b00 (.node1
    0xf7bbbbdf7bbdeeeef7deeeeee32000000000000001c2503007900 (.node1
    0x3deeeef7deef7bdeeef7bbde2f000000000000010c8204006200 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeeeeeee3f000000000000060c420400b200 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeee32000000000000000c4503006612 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdf7bbdeeeee3600000000000061844205007d00 (.node1
    0x3deeeef7deef7bbbbbbbd2900000000000000002802005400 (.node1
    0x3deeeef7deef7deeeeef7bde2f0000000000000108c104006200 (.node1
    0xf7bbbbdf7bbdef7bbdeeef7bbd3400000000000011906205007300 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7ba31000000000004008c4206005f14 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeee3c00000000000051884505009b00 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bdfbbde2f00000000000430084106005600 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeeeee3b00000000000830882206007b12 (.node1
    0x3deeeef7deef7bdeeeef7bd2d0000000000000088a204005800 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeee35000000000000038c4204008000 (.node1
    0x3deeeef7deef7bbbbdeef7bbdee35000000000000018c6504008000 .emp .emp) .emp))))) (.node1
    0x3deeeef7deef7deef7bdef7bbdeeeee3d00000000000631086106008512 (.node1
    0x3deeeef7deef7deef7bdeeef7bbd3700000000000232086106007a00 (.node1
    0xf7bbbbdf7bbdf7bbdeeef7bd3000000000000011106105005f00 (.node1
    0xf7bbbbdf7bbdef7bdeeee2a00000000000000144203005100 (.node1
    0x3deeeef7deef7def7bdeeeeee3100000000000003884104006c00 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeeeeeee420000000000007188620500a612 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeef7bd3100000000000000888504006c00 .emp .emp)) (.node1
    0xf7bbbbdf7bbdef7def7bbbde3000000000000022082205005f00 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeee3500000000000000014502009000 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdf7bd3000000000004411044107004f00 (.node1
    0xf7bbbbdf7bbdeeeef7df7bd2e00000000000011042505005500 (.node1
    0x3deeeef7deef7bdefbdee2900000000000001882204004800 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeee3d00000000000c308c4206009800 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeef7bbd3800000000000011904505008700 .emp .emp) .emp))) (.node1
    0x3deeeef7deef7bdef7deef7bde3300000000000421844206006600 (.node1
    0xf7bbbbdf7bbdeeeee2200000000000000000601003900 (.node1
    0xf7bbbbdf7bbdf7bbdeee2800000000000000046103003412 (.node1
    0xf7bbbbdf7bbdef7bbdeef7bd30000000000000080c6204004f18 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeeee3300000000000000012202007312 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdee3800000000000001884505007412 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bbbbdee3200000000000032844105006900 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeee3700000000000c30882206007a02 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeeee39000000000000020c8204008112 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeee31000000000000010c4204005912 (.node1
    0x3deeeef7deef7bbbbdeef7bbde33000000000000010c6504007600 .emp .emp) .emp)))) (.node1
    0xf7bbbbdf7bbdf7bbdeef7bbde32000000000000218c6105006900 (.node1
    0xf7bbbbdf7bbdf7bbdeeeeee2e000000000000001c6103006500 (.node1
    0xf7bbbbdf7bbdeeeef7ba2800000000000000080503004a14 (.node1
    0x3deeeef7deef7def7bbbbdeeeee3500000000000003144104008000 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeee3800000000000051886205008700 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeeee2f0000000000000000e502007200 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeeeee3300000000000006082204007606 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeeeeeee400000000000000034450300bf00 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdeee2e00000000000041044105005500 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeeeeeeee410000000000143088220600ac00 (.node1
    0x3deeeef7deef7bdeeef7bbdee31000000000000018c8204006c00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdef7bd33000000000001010c4205005618 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeee3600000000000000204503008d00 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdef7bd2c00000000000011084205004b00 (.node1
    0x3deeeef7deef7bbbbbbbde2b00000000000000004802005e00 (.node1
    0xf7bbbbdf7bbdf7bbbbbdeeeee320000000000000018c103007900 (.node1
    0xf7bbbbdf7bbdef7bbdeeeee2e000000000000000c6203005212 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7deef7bde3a00000000000a308c420600700a (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeeee400000000000007188450500af00 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bdef7bbd3100000000002211084106004c18 (.node1
    0x3deeeef7deef7bdf7bdefbbde3100000000000430882206006000 (.node1
    0x3deeeef7deef7bdeeeeee290000000000000000e202005400 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeeee39000000000000048c4204009400 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeee39000000000000030c6504009402 .emp .emp) .emp)))))) (.node1
    0x3deeeef7deef7deef7bdef7ba3100000000000401086106005f14 (.node1
    0x3deeeef7deef7deef7bdef7bbdee3700000000000031086106006712 (.node1
    0x3deeeef7deef7deef7bdeee2d00000000000002086104005800 (.node1
    0xf7bbbbdf7bbdf7bbdeeefbbde32000000000000218c6105006d00 (.node1
    0x3deeeef7deef7bdef7bbbde2d00000000000001104204005800 (.node1
    0x3deeeef7deef7def7bdeee2b00000000000002084104004e00 (.node1
    0xf7bbbbdf7bbdef7bbdef7ba2e00000000000020086205005814 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeefbbde33000000000000010c6504007a00 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeee2b00000000000002082204004e00 (.node1
    0x3deeeef7deef7bdeeeeeeee2d00000000000000010202006810 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdfbbde3200000000008601044107005d00 (.node1
    0xf7bbbbdf7bbdeeeef7dfbbde3000000000000021802505006300 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeee3400000000000000246203008300 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeee3b00000000000a308c4206008e00 (.node1
    0xf7bbbbdf7bbdeeeef7bdeee2e00000000000000104503006500 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdf7bbde2e00000000000021844205005500 (.node1
    0xf7bbbbdf7bbdeeeef7bbdeeeee34000000000000000c6503007012 (.node1
    0x3deeeef7deef7deef7bbde2b000000000000001c6103003d0c (.node1
    0xf7bbbbdf7bbdef7bbdee28000000000000000c6203004700 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeee310000000000000001e202007c06 (.node1
    0x3deeeef7deef7bbbbdef7bdeef7bde3b00000000000051884505007d0a .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7deeeef7bde3500000000000422844106007000 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeee3500000000000630882206007010 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeee37000000000000050c8204008a06 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7bbbde34000000000000038c420400620a (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeeeeeee43000000000000050c650400c600 .emp .emp) .emp)))) (.node1
    0x3deeeef7deef7deef7bdeeeeeeee3700000000000003086104007712 (.node1
    0x3deeeef7deef7deef7bbbbbde3100000000000001186104006c00 (.node1
    0x3deeeef7deef7bbbbdef7bbbd3100000000000008884504005c18 (.node1
    0x3deeeef7deef7def7bbbbdee2f00000000000001944104006200 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeee3600000000000041886205007d00 .emp .emp) (.node1
    0xf7bbbbdf7bbdeeeef7bbbbbde320000000000000008c503007900 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeeee3100000000000004082204006c02 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeeee3a0000000000000028450300a100 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7def7bbde3100000000000431044106005c00 (.node1
    0xf7bbbbdf7bbdf7ba2000000000000000080103002214 (.node1
    0xf7bbbbdf7bbdef7bbbdeef7bde34000000000000210c8205007300 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbde2b000000000000010c4204004e00 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeee34000000000000001c4503008300 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdefbbde2e00000000000021844205005900 (.node1
    0xf7bbbbdf7bbdeeeeeeef7de2e00000000000000082803006500 (.node1
    0xf7bbbbdf7bbdf7bbbbbdee2c000000000000000cc103005b00 (.node1
    0x3deeeef7deef7bdeef7bbbbde3100000000000000206203005b0a .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeeeeeee4500000000000e308c420600ad12 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeee3e0000000000006188450500a500 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bdf7bd2d00000000000220884106004800 (.node1
    0x3deeeef7deef7bdf7bdeeeeeeeeeee3b00000000000004882204008b12 (.node1
    0x3deeeef7deef7bdeeeeef7bbd310000000000000884c204005c18 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeee37000000000000040c4204008a00 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeee37000000000000018c6504008a10 .emp .emp) .emp))))) (.node1
    0x3deeeef7deef7deef7bdee2b00000000000001886104004e00 (.node1
    0xf7bbbbdf7bbdf7bbdef7bbbbde340000000000000488610400620c (.node1
    0xf7bbbbdf7bbdf7bbdeeeef7bbd3400000000000110946105006318 (.node1
    0xf7bbbbdf7bbdef7bdeeeeeee3000000000000000204203006f00 (.node1
    0x3deeeef7deef7def7bbbbde2d00000000000001144104005800 (.node1
    0x3deeeef7deef7bdeef7bdeef7bde370000000000005188620500690a .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeef7bbd350000000000000884a504007018 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeee2d00000000000002882204005800 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeeee3700000000000000016502009a00 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdef7bbd3400000000044221044107005318 (.node1
    0xf7bbbbdf7bbdeeeef7deee2c00000000000000102503005b00 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeeeeeee3f000000000000050c820400b200 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeeee3f00000000000e308c420600a200 (.node1
    0x3deeeef7deef7bbbbdef7bbbbde3500000000000000204503006f0a .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdf7bbdee3000000000000031844205005f00 (.node1
    0xf7bbbbdf7bbdeeeeef7bd2a00000000000000020602004118 (.node1
    0xf7bbbbdf7bbdf7bbbbbde2a0000000000000008c103005100 (.node1
    0xf7bbbbdf7bbdef7bbdeee2a00000000000000106203005100 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeeeeeee3900000000000000018202009112 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeee3a00000000000041884505009100 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bbbbdeeeee3800000000000062844105008700 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeeee3900000000001430882206008406 (.node1
    0x3deeeef7deef7bdeeeefbbde2f000000000000010c8204006600 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeee33000000000000030c4204007600 (.node1
    0xf7bbbbdf7bbdeeeef7bbdeef7bde38000000000000210c6505008700 .emp .emp) .emp)))) (.node1
    0x3deeeef7deef7deef7bbdeef7bde37000000000004218c6106007a00 (.node1
    0xf7bbbbdf7bbdeeeeeeeeeee2e00000000000000000c01007500 (.node1
    0x3deeeef7deef7bbbbdeef7bde3100000000000000186503005b0c (.node1
    0xf7bbbbdf7bbdf7bbde2400000000000000086103003300 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeee3a00000000000061886205009100 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeeeee310000000000000000e502007c10 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeeeeee3500000000000003082204006d12 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7ba3200000000000020084505006c14 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdeeeeee3400000000000071044105007300 (.node1
    0x3deeeef7deef7bdf7bdf7bbde3100000000000430882206005c00 (.node1
    0x3deeeef7deef7bdeeef7bbdeee33000000000000018c8204007610 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdee2d000000000000018c4204005800 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeee3800000000000000244503009700 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdeef7bbd30000000000001108c4205004f18 (.node1
    0x3deeeef7deef7bbbbbbbdeeee310000000000000000a802007c00 (.node1
    0xf7bbbbdf7bbde1a00000000000000000201001100 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeee30000000000000001c6203006f00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdee37000000000000308c4206006712 (.node1
    0xf7bbbbdf7bbdeeeef7bdee2c000000000000000c4503005b00 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bdee2900000000000001884104004400 (.node1
    0x3deeeef7deef7bdf7bdef7bd2f00000000000221082206005200 (.node1
    0xf7bbbbdf7bbdef7bbbbbbde2e0000000000000008e203006500 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeeee3600000000000000286203008d00 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeee3b000000000000050c6504009e06 .emp .emp) .emp))))))) (.node1
    0x3deeeef7deef7dee1f00000000000000006102002200 (.node1
    0xf7bbbbdf7bbdf7bbdeeeeeeeee3400000000000000286103008300 (.node1
    0xf7bbbbdf7bbdf7bbdef7bdeef7bde3a00000000008431086107008100 (.node1
    0x3deeeef7deef7deef7bdeef7bd3300000000000221886106006600 (.node1
    0xf7bbbbdf7bbdf7bbdeee2800000000000000106103004700 (.node1
    0x3deeeef7deef7bdef7bbbde2d0000000000000020420300470c (.node1
    0x3deeeef7deef7def7bdeee2b00000000000000884104003b12 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeeeeeee3c00000000000000286203009812 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeee2900000000000000008502005400 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeef7bbd3300000000000231882206006600 (.node1
    0x3deeeef7deef7bdeeeeeeee2d00000000000000012202006800 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bd2800000000000011044105003700 (.node1
    0xf7bbbbdf7bbdeeeef7d2600000000000000042503003d00 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeee3200000000000000246203007902 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeee39000000000006308c4206008410 (.node1
    0xf7bbbbdf7bbdeeeef7bdeef7bd34000000000000110c4505007300 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdf7ba2a00000000000020044205004414 (.node1
    0xf7bbbbdf7bbdeeeef7bbdee2e000000000000000c6503006500 (.node1
    0xf7bbbbdf7bbdf7bbdee26000000000000000c6103003d00 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeeee3c00000000000041886205008812 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeee3100000000000000016202007c00 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbde3600000000000021884505007d00 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7deeeef7bde3500000000000062844105005f0c (.node1
    0x3deeeef7deef7bdf7bdf7bbdeee3500000000000830882206007000 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeee37000000000000030c8204008a00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeee2f000000000000020c4204006200 (.node1
    0x3deeeef7deef7bbbbdeef7ba2f00000000000001006504006514 .emp .emp) .emp)))) (.node1
    0x3deeeef7deef7deef7bdeeeee3100000000000003086104006c00 (.node1
    0x3deeeef7deef7deef7bbbbbde3100000000000000286103005b0c (.node1
    0xf7bbbbdf7bbdeeeef7bdfbd2e00000000000011004505005900 (.node1
    0x3deeeef7deef7def7bbbbdee2f00000000000000144104004f12 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdee3400000000000031886205007300 .emp .emp) (.node1
    0xf7bbbbdf7bbdeeeef7bbbbbde320000000000000001250200680a .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeeee3100000000000003882204006c00 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeeeeeee3d0000000000000001650200a512 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7def7bbde3100000000000071044105004b0c (.node1
    0xf7bbbbdf7be9eee1e00000000000048842505006c01 (.node1
    0xf7bbbbdf7bbdef7bbbdeef7bde34000000000000028c820400620a .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeeeeeee3f000000000000048c4204009f12 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeee3200000000000000184503007900 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bde2400000000000000084203003300 (.node1
    0xf7bbbbdf7bbdeeeeeeef7de2e0000000000000000a80200540c (.node1
    0xf7bbbbdf7bbdf7bbbbbdee2c0000000000000000c103004812 (.node1
    0xf7bbbbdf7bbdef7bbdeeee2c00000000000000146203005b00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeeeeeee45000000000014308c420600c000 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeee3c00000000000061884505009b02 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bdf7bd2d00000000000100884105003818 (.node1
    0x3deeeef7deef7bdf7bdeeeeeeeeeee3b00000000000006082204009e00 (.node1
    0x3deeeef7deef7bdeeeee270000000000000000c202004a00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeee35000000000000040c4204008002 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeee37000000000000020c6504008a00 .emp .emp) .emp))))) (.node1
    0x3deeeef7deef7deef7bdef7bbdeeeee3d00000000000c31086106009800 (.node1
    0x3deeeef7deef7deef7bdeeee2f00000000000002886104006200 (.node1
    0xf7bbbbdf7bbdf7bbdeeee2a00000000000000146103005100 (.node1
    0xf7bbbbdf7bbdef7bdeeeeeee3000000000000000144203005c12 (.node1
    0x3deeeef7deef7def7bbba2900000000000001084104004714 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbde3200000000000021886205006900 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeee2b0000000000000000a502005e00 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeee2d00000000000001082204004512 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeee350000000000000001c502009006 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bde2a00000000000021044105004100 (.node1
    0xf7bbbbdf7bbdeeeef7deee2c00000000000000042503004812 (.node1
    0x3deeeef7deef7bdeeef7ba2b00000000000001008204005114 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeee3d000000000014308c4206009806 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeee3000000000000000144503006f00 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdf7bbdee3000000000000001844205004c12 (.node1
    0xf7bbbbdf7bbdeeeeefbbde2c00000000000000086503005f00 (.node1
    0xf7bbbbdf7bbdf7bbbba2600000000000000086103004014 (.node1
    0xf7bbbbdf7bbdef7bbdeef7bd30000000000000110c6205005f00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeeeeeee390000000000000001e20200a400 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdee3800000000000031884505008700 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bbbbdeeeee3800000000000032844105007412 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeeee3900000000000c30882206008400 (.node1
    0x3deeeef7deef7bdeeee250000000000000000a202004000 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeee31000000000000028c4204006c00 (.node1
    0xf7bbbbdf7bbdeeeef7bbdeef7bde38000000000000028c650400760a .emp .emp) .emp)))) (.node1
    0x3deeeef7deef7deef7bbdeef7bde37000000000000618c610500690c (.node1
    0xf7bbbbdf7bbdeeeeeeeeeee2e00000000000000000901006212 (.node1
    0xf7bbbbdf7bbdeeeef7bbde2c00000000000000086503005b00 (.node1
    0xf7bbbbdf7bbdf7bbd2200000000000000046103002900 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeee3800000000000061886205008702 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeeeee3100000000000000010502007c00 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeeeeee3500000000000004882204008000 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeeeeeee400000000000000028450300ac12 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdeeeeee3400000000000041044105006012 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeeeeeeee4100000000000e30882206009912 (.node1
    0x3deeeef7deef7bdeeef7bbdeee33000000000000020c8204007600 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdef7bd33000000000002210c4206006600 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeee3600000000000000244503008d02 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdee26000000000000000c4203003d00 (.node1
    0x3deeeef7deef7bbbbbbbdeeee3100000000000000004802006912 (.node1
    0xf7bbbbdf7bbde1a000000000000001c250300510d (.node1
    0xf7bbbbdf7bbdef7bbdeeeee2e00000000000000186203006500 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7deef7bde3a000000000084308c4207008100 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeeee4000000000000041884505009c12 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bdef7bbd3100000000000231084106005c00 (.node1
    0x3deeeef7deef7bdf7bdef7bd2f00000000000101082205004218 (.node1
    0xf7bbbbdf7bbdef7bbbbbbde2e0000000000000001420200540a .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeeee39000000000000030c4204008112 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeee3b000000000000030c6504009e00 .emp .emp) .emp)))))) (.node1
    0x3deeeef7deef7deef7bdef7bbde3500000000000431086106007000 (.node1
    0x3deeeef7deef7deef7bdef7bbdee3700000000000631086106007a00 (.node1
    0x3deeeef7deef7deef7bdeeef7bbd3700000000002212086106006a18 (.node1
    0xf7bbbbdf7bbdf7bbdeeef7bd3000000000000008106104004f18 (.node1
    0xf7bbbbdf7bbdef7bdeeee2a00000000000000084203003e12 (.node1
    0x3deeeef7deef7def7bdeeeeee3100000000000002084104005912 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeeeeeee42000000000000a188620500b900 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeef7bd3100000000000000408503005c18 .emp .emp)) (.node1
    0xf7bbbbdf7bbdef7def7bbbde3000000000000003882204004e0a (.node1
    0x3deeeef7deef7bbef7bbdee2d000000000000018c4204005c00 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdf7bd3000000000002011044106003f18 (.node1
    0xf7bbbbdf7bbdeeeef7df7bd2e00000000000008042504004518 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeee3400000000000000346203008306 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeee3b00000000000c308c4206008e02 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeef7bbd3800000000000110904505007718 .emp .emp) .emp))) (.node1
    0x3deeeef7deef7bdef7deef7bde330000000000006184420500550c (.node1
    0xf7bbbbdf7bbdeeeef7bbdeeeee3400000000000000186503008300 (.node1
    0x3deeeef7deef7deef7bbde2b000000000000010c6104004e00 (.node1
    0xf7bbbbdf7bbdef7bbdeefbbde3200000000000021886205006d00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdeeeeeeeeeee3300000000000000018202008600 (.node1
    0x3deeeef7deef7bbbbdef7bdeef7bde3b00000000000421884506008e00 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bbbbdee3200000000000002844105005612 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeee3700000000000a30882206007a00 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeeee39000000000000038c8204009400 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bdeef7bbbde34000000000000220c4205007300 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeeeeeee43000000000000038c650400b312 .emp .emp) .emp)))) (.node1
    0x3deeeef7deef7deef7bdeeeeeeee3700000000000004886104008a00 (.node1
    0xf7bbbbdf7bbdf7bbdeeeeee2e00000000000000106103005212 (.node1
    0x3deeeef7deef7bbbbdef7bbbd3100000000000000904504006c00 (.node1
    0x3deeeef7deef7def7bbbbdeeeee3500000000000001944104006d12 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeee3600000000000031886205007d10 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeeee2f00000000000000008502005f12 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeeeee3300000000000004082204007600 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeeee3a000000000000001c4503008e12 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdeee2e00000000000011044105004212 (.node1
    0xf7bbbbdf7bbdf7bbdee2600000000000000006103002a12 (.node1
    0x3deeeef7deef7bdeeef7bbdee31000000000000000c8204005912 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdefbbde35000000000004308c4206007400 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeee3400000000000000184503008310 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdef7bd2c00000000000008084204003b18 (.node1
    0x3deeeef7deef7bbbbbbbde2b00000000000000000c01004d0c (.node1
    0xf7bbbbdf7bbdf7bbbbbdeeeee32000000000000000cc103006612 (.node1
    0x3deeeef7deef7bdeef7bbbbde3100000000000001146204006c00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbde35000000000004308c4206007000 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeee3e000000000000a188450500a506 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bde2700000000000001084104003a00 (.node1
    0x3deeeef7deef7bdf7bde2700000000000001082204003a00 (.node1
    0x3deeeef7deef7bdeeeeef7bbd31000000000000008cc204006c00 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeeeee37000000000000060c4204008a06 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeee39000000000000028c6504009400 .emp .emp) .emp))))) (.node1
    0x3deeeef7deef7deef7bdeefbbde3500000000000431086106007400 (.node1
    0xf7bbbbdf7bbdf7bbdef7bbbbde3400000000000022886105007300 (.node1
    0xf7bbbbdf7bbdf7bbdeeeef7bbd3400000000000011946105007300 (.node1
    0xf7bbbbdf7bbdeefbdee26000000000000000c4203004100 (.node1
    0xf7bbbbdf7bbdf7bdeeeef7bde320000000000000314410400580c (.node1
    0x3deeeef7deef7bdeef7bdeef7bde3700000000000421886206007a00 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeef7bbd35000000000000008ca504008000 .emp .emp)) (.node1
    0x3deeeef7deef7bdf7bdeeeee2f00000000000003082204006200 (.node1
    0x3deeeef7deef7bbbbdeeeeeeeeee3700000000000000010502008712 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bdef7bbd3400000000004621044107006300 (.node1
    0xf7bbbbdf7bbdeeeef7deeeeee3200000000000000102503006612 (.node1
    0x3deeeef7deef7bdeeef7bbdeeeeeeeee3f000000000000038c8204009f12 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdeeeeee3f000000000008308c4206008f12 (.node1
    0x3deeeef7deef7bbbbdef7bbbbde3500000000000001144504008000 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdf7bbdeeeee3600000000000031844205006a12 (.node1
    0xf7bbbbdf7bbdeeeeef7bd2a00000000000000044603005100 (.node1
    0x3deeeef7deef7deeeeef7bde2f0000000000000018c10300510c (.node1
    0xf7bbbbdf7bbdef7bbdeeef7bbd3400000000000110906205006318 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7be9eee2f00000000000048844205005800 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeee3a00000000000031884505009110 .emp .emp) .emp)) (.node1
    0x3deeeef7deef7def7bd2500000000000000884104003000 (.node1
    0x3deeeef7deef7bdf7bdf7bbdeeeeee3b00000000000e30882206008e00 (.node1
    0x3deeeef7deef7bdeeeef7bd2d0000000000000040a203004818 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeeeee33000000000000028c4204007610 (.node1
    0x3deeeef7deef7bbbbdeef7bbdee35000000000000000c6504006d12 .emp .emp) .emp)))) (.node1
    0xf7bbbbdf7bbdf7bbdeef7bbdeeeee3a000000000000318c6105007e12 (.node1
    0x3deeeef7deef7beef7bdeee2d00000000000002086104005c00 (.node1
    0x3deeeef7deef7bbbbdeef7bde3100000000000001086504006c00 (.node1
    0xf7bbbbdf7bbdf7bbdef7bbd2e00000000000110886105004518 (.node1
    0xf7bbbbdf7bbdef7bbdef7bbdeeeee3a000000000000a1886205009106 .emp .emp) (.node1
    0x3deeeef7deef7bbbbdeeeeeeee3300000000000000012502008600 .emp .emp)) (.node1
    0x3deeeef7deef7bdeeeeeeeee2f00000000000000014202007200 (.node1
    0xf7bbbbdf7bbdeeeef7bdef7bbdeeeeeeeee46000000000000a188450500cd00 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdf7bbba2c00000000000021044105004e14 (.node1
    0xf7bbbbdf7bbdef7def7deef7bde3600000000000a30882206005c0a (.node1
    0x3deeeef7deef7bdeeef7bbdeeee35000000000000028c8204008000 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdeef7bbd37000000000022118c4206006a18 (.node1
    0xf7bbbbdf7bbdeeeef7bdeeeeeeee3800000000000000344503009706 .emp .emp) .emp))) (.node1
    0xf7bbbbdf7bbdef7bdeef7bbd30000000000000118c4205005f00 (.node1
    0xf7bbbbdf7bbdeeeeeeee2800000000000000000601004412 (.node1
    0xf7bbbbdf7bbdefbdf7bbbbde3000000000000022844105006300 (.node1
    0xf7bbbbdf7bbdef7bbdeeeeee3000000000000000186203006f10 .emp .emp) .emp) (.node1
    0x3deeeef7deef7bdef7bbdf7bbdee37000000000006308c4206007a00 (.node1
    0xf7bbbbdf7bbdeeeef7bdeefbbde3600000000000021884505008100 .emp .emp) .emp)) (.node1
    0xf7bbbbdf7bbdf7bdef7bbde2e0000000000000388410400440c (.node1
    0x3deeeef7deef7bdf7bdee2900000000000001882204004400 (.node1
    0x3deeeef7deef7bdeeeeeee2b0000000000000000a202004b12 .emp .emp) .emp) (.node1
    0xf7bbbbdf7bbdef7bbdeeeeeeeee36000000000000001c6203007a12 (.node1
    0x3deeeef7deef7bbbbdeef7bbdeeeeee3d000000000000038c650400a800 .emp .emp) .emp))))))))

def m80 : ℕ := 0xffffffffffffffffffff
def m64 : ℕ := 0xffffffffffffffff
def m160 : ℕ := 0xffffffffffffffffffffffffffffffffffffffff

def ptLc (w : ℕ) : ℕ := w &&& 0xff
def ptSt (w : ℕ) : ℕ := (w >>> 8) &&& 0xffff
def ptCOut (w : ℕ) : ℕ := (w >>> 24) &&& 0xff
def ptSegW (w : ℕ) : ℕ := (w >>> 32) &&& m80
def ptRawW (w : ℕ) : ℕ := w >>> 112

def p1IsLA (w : ℕ) : Bool := (w &&& 1) == 1
def p1LcOut (w : ℕ) : ℕ := (w >>> 1) &&& 0x7f
def p1St (w : ℕ) : ℕ := (w >>> 8) &&& 0xffff
def p1RinW (w : ℕ) : ℕ := (w >>> 24) &&& m64
def p1SegW (w : ℕ) : ℕ := (w >>> 88) &&& m80
def p1RmidW (w : ℕ) : ℕ := w >>> 168

def mwLcMid (w : ℕ) : ℕ := w &&& 0xff
def mwSt (w : ℕ) : ℕ := (w >>> 8) &&& 0xffff
def mwRmW (w : ℕ) : ℕ := (w >>> 24) &&& m160
def mwRm2W (w : ℕ) : ℕ := w >>> 184

def cp2CIn (w : ℕ) : ℕ := w &&& 0xff
def cp2St (w : ℕ) : ℕ := (w >>> 8) &&& 0xffff
def cp2LcOrig (w : ℕ) : ℕ := (w >>> 24) &&& 0xff
def cp2COut (w : ℕ) : ℕ := (w >>> 32) &&& 0xff
def cp2NsW (w : ℕ) : ℕ := (w >>> 40) &&& m80
def cp2RmW (w : ℕ) : ℕ := w >>> 120

def htIb (w : ℕ) : Bool := (w &&& 1) == 1
def htSt (w : ℕ) : ℕ := (w >>> 1) &&& 0x7fff
def htHd3W (w : ℕ) : ℕ := (w >>> 16) &&& m80
def htRhtW (w : ℕ) : ℕ := w >>> 96

def hp2Ib (w : ℕ) : Bool := (w &&& 1) == 1
def hp2CIn (w : ℕ) : ℕ := (w >>> 1) &&& 0x7f
def hp2St (w : ℕ) : ℕ := (w >>> 8) &&& 0xffff
def hp2NhtW (w : ℕ) : ℕ := (w >>> 24) &&& m80
def hp2RmW (w : ℕ) : ℕ := w >>> 104

def checkPrimTEntry (w : ℕ) : Bool :=
  let lc := ptLc w; let cOut := ptCOut w
  listRTokBeq ((p1Guard lc).take (carryPop cOut).length) (carryPop cOut) &&
  checkExecLoc (ptSt w) true false
    (p1Mode lc, 0, enc19 (decToks (ptSegW w)), p1Guard lc)
    (.rA, 0, carryLhd cOut ++ enc19 (decToks (ptRawW w)), carryPush cOut ++ carryRemGuard lc cOut)

def checkPrimCTurnEntry (w : ℕ) : Bool :=
  let lc := ptLc w; let cOut := ptCOut w
  listRTokBeq ((p1Guard lc).take (carryPop cOut).length) (carryPop cOut) &&
  checkExecLoc (ptSt w) false false
    (p1Mode lc, 0, enc19 (decToks (ptSegW w)), p1Guard lc)
    (.rA, 0, carryLhd cOut ++ enc19 (decToks (ptRawW w)), carryPush cOut ++ carryRemGuard lc cOut)

def checkPrimP1Entry (w : ℕ) : Bool :=
  let lcOut := p1LcOut w
  let rmid := decRToks (p1RmidW w)
  listRTokBeq (rmid.take (p1Guard lcOut).length) (p1Guard lcOut) &&
  checkExecLoc (p1St w) false false
    (if p1IsLA w then .lA else .lB, 0, enc19 (decToks (p1SegW w)), decRToks (p1RinW w))
    (p1Mode lcOut, 0, [], rmid)

def checkPrimMidWEntry (w : ℕ) : Bool :=
  let lcMid := mwLcMid w
  let rm2 := decRToks (mwRm2W w)
  listRTokBeq (rm2.take (p1Guard lcMid).length) (p1Guard lcMid) &&
  checkExecLoc (mwSt w) false false (.rA, 0, c5, decRToks (mwRmW w)) (p1Mode lcMid, 0, [], rm2)

def checkPrimCP2Entry (w : ℕ) : Bool :=
  let cIn := cp2CIn w; let lcOrig := cp2LcOrig w; let cOut := cp2COut w
  let rm := decRToks (cp2RmW w)
  listRTokBeq (rm.take (carryPop cIn).length) (carryPop cIn) &&
  listRTokBeq ((p1Guard lcOrig).take (carryPop cOut).length) (carryPop cOut) &&
  checkExecLoc (cp2St w) false false
    (.rA, 0, carryLhd cIn, carryPush cIn ++ rm.drop (carryPop cIn).length)
    (.rA, 0, carryLhd cOut ++ enc19 (decToks (cp2NsW w)), carryPush cOut ++
        carryRemGuard lcOrig cOut)

def checkPrimHTurnEntry (w : ℕ) : Bool :=
  checkExecLoc (htSt w) false false
    (.lB, 0, enc19 (decToks (htHd3W w)), bR21)
    (.rA, 0, c5 ++ enc19 (decToks (htRhtW w)), if htIb w then [] else bR21)

def checkPrimHP2Entry (w : ℕ) : Bool :=
  let cIn := hp2CIn w
  let rm := decRToks (hp2RmW w)
  listRTokBeq (rm.take (carryPop cIn).length) (carryPop cIn) &&
  checkExecLoc (hp2St w) false false
    (.rA, 0, carryLhd cIn, carryPush cIn ++ rm.drop (carryPop cIn).length)
    (.rA, 0, c5 ++ enc19 (decToks (hp2NhtW w)), if hp2Ib w then [] else bR21)


-- Slot & Sout Decoders
def seLc (w : ℕ) : ℕ := w &&& 15
def seV (w : ℕ) : ℕ := (w >>> 4) &&& 4095
def seCp (w : ℕ) : ℕ := (w >>> 16) &&& 15
def seVNew (w : ℕ) : ℕ := (w >>> 20) &&& 4095
def sePost (w : ℕ) : ℕ := (w >>> 32) &&& 4095
def seHasPost (w lnew : ℕ) : Bool := decide (lnew < 11) && (((sePost w >>> lnew) &&& 1) == 1)

def slLc (w : ℕ) : ℕ := w &&& 15
def slV (w : ℕ) : ℕ := (w >>> 4) &&& 4095
def slIsT (w : ℕ) : Bool := ((w >>> 16) &&& 1) == 1
def slAct (w : ℕ) : Bool := ((w >>> 17) &&& 1) == 1
def slRelMask (w : ℕ) : ℕ := (w >>> 18) &&& 0x3fff
def slSoutIds (w : ℕ) : List ℕ := decWords 12 4095 ((w >>> 32) &&& 0xffffffffff)
def slRTag (w : ℕ) : ℕ := (w >>> 72) &&& 0xf
def slRIds (w : ℕ) : ℕ := (w >>> 76) &&& 0xfffffffff
def slRCasesW (w : ℕ) : ℕ := (w >>> 112) &&& m80

def orBits : List ℕ → ℕ
  | [] => 0
  | v :: vs => forceNat 0 (orBits vs) (fun acc => (1 <<< v) ||| acc)

theorem memNat_of_orBits_testBit : ∀ (vs : List ℕ) (k : ℕ),
    (orBits vs).testBit k = true → memNat k vs = true
  | [], k, h => by simp [orBits] at h
  | v :: vs, k, h => by
      simp only [orBits, forceNat_eq, Nat.testBit_or, Bool.or_eq_true] at h
      simp only [memNat, Bool.or_eq_true]
      rcases h with hv | hrest
      · left
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hv
        simp only [beq_iff_eq]
        exact hv.symm
      · exact Or.inr (memNat_of_orBits_testBit vs k hrest)

noncomputable def slotTbl_LL : NatTbl :=
    (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node0 .emp
    (.node1 0x57207510000057201000b2ba1 (.node1 0x73518210000073501008342e5 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x67402710000067401000b3ba1 .emp .emp) .emp)) .emp)
    (.node0 (.node0 (.node1 0x3b01daa3af1d30020000001033003b03af02000a1ba1 .emp .emp) .emp) .emp)))
    (.node0 (.node1 0x6b05ac0100000003a30000006b01000a03a1 (.node0 (.node0 .emp (.node1
    0x4c128a94c008e00200000005c3004c14c002000a23a1 .emp .emp)) .emp) (.node0 (.node0 (.node1
    0x39a00e20000039a0100821ae5 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6f41411000006f401000b43a1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2c1052b2c20530020000000363002c22c102000a13a1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f306a1000005f301000b33a1 .emp .emp) .emp) .emp) .emp)))) (.node0 (.node0 (.node1
    0x780052000000780100220343 (.node0 (.node0 (.node1
    0x33a1e183391e200200000010930033a33902000a17a1 .emp .emp) .emp) .emp) (.node0 (.node1
    0x233005e2340060020000000043002342330200820ee5 .emp .emp) (.node0 (.node0 (.node1
    0x6340e110000063401000b37a1 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x11f094b12009500200000006030012011f02000a07a1 .emp .emp) (.node0 (.node0 .emp (.node1
    0x53303610000053301000b27a1 .emp .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x7771bb10000077701008346e5 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x24a0bca24b0bb00200000007530024b24a02000a0fa1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x44f1dec0100000010730000044f01000a1fa1 .emp .emp) .emp)) (.node1
    0x18d0dd318c0dd00200000008330018d18c0200220b43 (.node0 .emp (.node0 (.node1
    0x6b40aa1000006b401000b3fa1 .emp .emp) .emp)) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0
    .emp (.node0 (.node1 0x3e004d33df04d0020000000333003e03df0200221d43 .emp .emp) .emp)) (.node1
    0x144005e14500600200000000430014514402008208e5 (.node0 (.node0 (.node1
    0x5d304b1000005d301000b31a1 .emp .emp) (.node1 0x7951d910000079501008348e5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x35e1ffe35f20000200000011930035f35e02008218e5 .emp .emp)
    .emp) (.node0 .emp (.node0 (.node1 0x6d41211000006d401000b41a1 .emp .emp) .emp))) (.node0 .emp
    (.node0 (.node1 0x489276948805d00200000003d30048948802000a21a1 .emp .emp) .emp)))) (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x55205510000055201000b29a1 (.node1
    0x71516210000071501008340e5 .emp .emp) .emp))) (.node1
    0x15b0bca15c0bb00200000007530015c15b02000a09a1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x37420eb37520f00200000012030037537402000a19a1 .emp .emp) .emp) .emp) (.node0 .emp (.node0
    (.node0 (.node1 0x65410110000065401000b39a1 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x1de10db1df10e00200000009e3001df1de0208020c29 .emp .emp) .emp) (.node0 (.node0
    .emp (.node0 (.node1 0x69409310000069401000b3da1 .emp .emp) .emp)) .emp)) (.node1
    0xb706f10b806f0020000000483000b80b702008204e5 (.node0 (.node0 .emp (.node1
    0x50700a10000050701008324e5 .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node1
    0x59309610000059301000b2da1 .emp .emp))))) (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1
    0x6140c110000061401000b35a1 .emp .emp) .emp) .emp)) .emp) (.node1
    0xcd084b0ce0850020000000563000ce0cd02000a05a1 (.node0 (.node0 .emp (.node1
    0x51201510000051201000b25a1 .emp .emp)) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0
    (.node1 0xf108f10f008f00200000005d3000f10f002008205e5 (.node0 (.node0 (.node1
    0x5a30a41000005a301000b2ea1 .emp .emp) (.node1 0x7671ab10000076701008345e5 .emp .emp)) .emp)
    (.node0 (.node1 0x40400124300813a4000004040108021d29 .emp .emp) .emp)) .emp) (.node0 (.node0
    .emp (.node0 (.node1 0x433014243201400200000000d30043343202000a1ea1 .emp .emp) .emp)) (.node0
    (.node0 .emp (.node0 (.node1 0x6a40a11000006a401000b3ea1 .emp .emp) .emp)) (.node1
    0x3071c5e3081c60020000000fc30030830702008215e5 .emp .emp)))) (.node0 (.node0 (.node1
    0x101011e10201200200000000c30010210102000a06a1 .emp (.node0 (.node1 0x41e00e20000041e0100821de5
    .emp .emp) .emp)) (.node0 (.node0 .emp (.node1 0x52302610000052301000b26a1 .emp .emp)) .emp))
    (.node0 (.node0 (.node1 0x216141a2171420020000000b83002172160200820de5 .emp .emp) (.node0
    (.node0 (.node1 0x6240d110000062401000b36a1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x31c1d4e31d1d500200000010430031d31c02000a16a1 .emp .emp))))) (.node0 (.node1
    0x39026b03a02700200000001930003a03902008201e5 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x66401610000066401000b3aa1 .emp .emp) .emp)) (.node1
    0x28d16db28e16c0020000000ce30028e28d02008211e5 .emp .emp)) (.node0 (.node0 (.node1
    0x39200eb39300f00200000000a30039339202000a1aa1 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56206510000056201000b2aa1 (.node1 0x72517210000072501008341e5 .emp .emp)
    .emp))) (.node1 0x1780c6a1790b800200000007430017917802000a0aa1 .emp (.node0 (.node1
    0x48f1d0c0100000010130000048f01008221e5 .emp .emp) .emp)))) (.node1
    0x4d038c0100000002430000004d01000a02a1 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5e305a1000005e301000b32a1 .emp .emp) (.node1 0x7a51e91000007a501008349e5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6e41311000006e401000b42a1 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x4a41dd0010000001063000004a401000a22a1 (.node1
    0x65800a10000065801008339e5 .emp .emp) .emp) .emp)))))) (.node1
    0x13010201401000200000000b30001401302000a00a1 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1
    0x2e01a6b2e11a70020000000ea3002e12e002000a14a1 .emp .emp))) (.node1
    0x9d003e09e00400200000000330009e09d02000a04a1 .emp .emp)) (.node0 (.node0 .emp (.node0 .emp
    (.node0 .emp (.node1 0x58308610000058301000b2ca1 (.node1 0x74519210000074501008343e5 .emp .emp)
    .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68408310000068401000b3ca1 .emp .emp)
    .emp)) .emp) (.node1 0x1c10d8b1c00d70020000000803001c11c00208020b29 .emp .emp)))) (.node0
    (.node0 (.node0 (.node0 (.node1 0x1ab11181aa1120020000000a13001ab1aa0200220c43 .emp .emp)
    (.node0 .emp (.node0 (.node1 0x6c41111000006c401000b40a1 .emp .emp) .emp))) (.node0 .emp (.node0
    (.node1 0x46c26e946b03900200000002530046c46b02000a20a1 .emp .emp) .emp))) (.node0 (.node0
    (.node0 (.node0 (.node1 0x5c303b1000005c301000b30a1 .emp .emp) (.node1
    0x7861ca10000078601008347e5 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x2670c6a2680b800200000007430026826702000a10a1 .emp .emp) .emp))) (.node0 (.node0 .emp (.node0
    .emp (.node0 (.node0 (.node1 0x6440f110000064401000b38a1 .emp .emp) .emp) .emp))) (.node0 .emp
    (.node0 (.node0 .emp (.node1 0x54304610000054301000b28a1 (.node1 0x7051521000007050100833fe5
    .emp .emp) .emp)) .emp))))))) (.node1 0x2003e00300400200000000330000300202000a0021 (.node0
    (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1cf0f0a1d00ef00200000008e3001d01cf0208020ba9
    .emp .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x68c08b10000068c01000b3d21 .emp .emp)
    .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1
    0x4f007334f107300200000004a3004f14f00200822465 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x58b08e10000058b01000b2d21 (.node1 0x74d19a10000074d0100834465 .emp .emp) .emp)))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1 0x60c0b910000060c01000b3521 .emp .emp)
    .emp) .emp)) .emp) (.node1 0xbf007c010000000053000000bf01000a0521 (.node0 (.node0 .emp (.node1
    0x50200510000050201000b2521 .emp .emp)) .emp) .emp))) (.node1
    0x21015b02201600200000000e30002202102000a0121 (.node0 (.node0 (.node0 .emp (.node0 (.node0
    (.node1 0x6060b310000060601002334c3 .emp .emp) .emp) (.node1 0x54b04e10000054b01000b2921 (.node1
    0x70d15a10000070d0100834065 .emp .emp) .emp))) (.node1
    0x14b0b4b14c0b500200000007330014c14b02000a0921 .emp .emp)) (.node0 .emp (.node0 .emp (.node0
    (.node0 (.node1 0x64c0f910000064c01000b3921 .emp .emp) .emp) (.node0 (.node1
    0x7530b010000075301002344c3 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1
    0x1f204100100000002a3000001f20100220cc3 (.node1 0x3501f773511f60020000001143003513500200821865
    .emp .emp) .emp) (.node0 (.node1 0x4271ed00100000010f3000004270101021e36 .emp .emp) (.node0
    (.node1 0x6cc1191000006cc01000b4121 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x47a275b47b21800200000012530047b47a02000a2121 .emp .emp) .emp))) (.node0 (.node1
    0x1370a5b1380a600200000006a3001381370200820865 (.node0 (.node0 (.node1
    0x5cb0431000005cb01000b3121 .emp .emp) (.node1 0x78d1d110000078d0100834865 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3d022ea3d122d00200000012e3003d13d00200221cc3 .emp .emp) .emp)
    .emp))))) (.node0 (.node0 (.node0 (.node1 0x5c045205d04500200000002d30005d05c02000a0321 (.node0
    (.node0 .emp (.node1 0x4b227cb4b327d0020000001533004b34b202000a2321 .emp .emp)) .emp) (.node0
    .emp (.node0 .emp (.node0 (.node1 0x6ec1391000006ec01000b4321 .emp .emp) .emp)))) (.node0
    (.node0 .emp (.node1 0x2b318a72b218b0020000000de3002b32b202000a1321 .emp .emp)) (.node0 (.node0
    (.node0 (.node1 0x5eb0621000005eb01000b3321 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0
    (.node0 (.node0 .emp (.node0 (.node1 0x66c01e10000066c01000b3b21 .emp .emp) .emp)) (.node1
    0x29c17ab29d17b0020000000d630029d29c0200821265 .emp .emp)) (.node0 (.node0 (.node1
    0x3a000f2000003a001000a1b21 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node1
    0x56a06d10000056a01000b2b21 (.node1 0x72d17a10000072d0100834265 .emp .emp) .emp))) .emp)))
    (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x5ab0a81000005ab01000b2f21 .emp .emp)
    (.node1 0x76f1b310000076f0100834665 .emp .emp)) .emp) (.node0 (.node1
    0x412257a4132560020000001443004134120208021da9 .emp .emp) .emp)) (.node0 (.node1
    0x23a0b4b23b0b500200000007330023b23a02000a0f21 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x44026fb4411e700200000010c30044144002000a1f21 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x6ac0a51000006ac01000b3f21 .emp .emp) .emp)) (.node1
    0x3161d0c010000001013000003160100821665 .emp .emp)))) (.node0 (.node0 (.node1
    0x11007ae11107b00200000005030011111002000a0721 .emp .emp) (.node0 (.node0 .emp (.node1
    0x52b02e10000052b01000b2721 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x22514ba22614a0020000000bc3002262250200820e65 .emp .emp) (.node0 (.node0 (.node1
    0x62c0d910000062c01000b3721 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x32d1d9b32c1d300200000010330032d32c02000a1721 .emp .emp))))))) (.node0 (.node0 (.node0 (.node0
    (.node0 (.node0 (.node1 0x19b0f6619c0f500200000009130019c19b0200220bc3 .emp .emp) (.node0 .emp
    (.node0 (.node1 0x6bc1091000006bc01000b4021 .emp .emp) .emp))) (.node0 (.node0 (.node1 0xc1a50
    .emp .emp) .emp) (.node0 (.node1 0x45d266b45e26700200000014b30045e45d02000a2021 .emp .emp)
    .emp))) (.node0 (.node0 (.node0 (.node0 (.node1 0x5bb0331000005bb01000b3021 .emp .emp) (.node1
    0x77f1c310000077f0100834765 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x2590c2b2580c100200000007730025925802000a1021 .emp .emp) .emp))) (.node0 (.node1
    0x87061908606200200000004030008708602002203c3 (.node0 .emp (.node0 .emp (.node1
    0x57707a1000005770100432994 .emp .emp))) (.node0 .emp (.node0 (.node0 (.node1
    0x63c0e910000063c01000b3821 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp (.node1
    0x53b03e10000053b01000b2821 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x4d20a034d10a00020000000673004d24d10200822365 .emp .emp)) .emp) (.node0 .emp (.node0
    .emp (.node1 0x57b07e10000057b01000b2c21 (.node1 0x73d18a10000073d0100834365 .emp .emp) .emp))))
    (.node0 (.node1 0x12304100100000002a30000012301002207c3 (.node0 .emp (.node0 (.node1
    0x67c07b10000067c01000b3c21 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3bd01413bc01400200000000d3003bd3bc02000a1c21 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x90007c0100000000530000009001000a0421 .emp (.node0 .emp (.node0 .emp (.node0 (.node1
    0x6fc1491000006fc01000b4421 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2d119cb2d019d0020000000e63002d12d002000a1421 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5fb0721000005fb01000b3421 .emp .emp) .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0
    (.node1 0xdc00cb0dd00d0020000000093000dd0dc02000a0621 .emp .emp) (.node0 (.node0 .emp (.node1
    0x51a01d10000051a01000b2621 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x20609ee20709f0020000000663002072060200820d65 .emp .emp) (.node0 (.node0 (.node1
    0x61c0c910000061c01000b3621 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node1
    0x1ee12ca1ef12b0020000000ae3001ef1ee0208020ca9 .emp .emp) (.node0 (.node1
    0x42400f20000042401000a1e21 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1
    0x69c09910000069c01000b3e21 .emp .emp) .emp)) (.node1
    0x2fa1bb52f91ba0020000000f53002fa2f90200821565 .emp .emp))) (.node1 0xe40082000000e40100820565
    .emp (.node0 (.node0 (.node1 0x3f50e813f40e800200000008a3003f53f40208021ca9 .emp .emp) .emp)
    (.node0 .emp (.node1 0x59b09c10000059b01000b2e21 (.node1 0x75f1a310000075f0100834565 .emp .emp)
    .emp)))))) (.node1 0x2a019e02b01a00200000001130002b02a0200820165 (.node1
    0x3e02d203f02d00200000001d30003f03e02000a0221 (.node0 (.node0 .emp (.node0 (.node1
    0x3ee25c73ef25b0020000001463003ef3ee0200221dc3 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5db0531000005db01000b3221 .emp .emp) (.node1 0x79d1e110000079d0100834965 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6dc1291000006dc01000b4221 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x4951d4e4961d500200000010430049649502000a2221 .emp .emp)
    .emp)))) (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x55a05d10000055a01000b2a21 (.node1
    0x71d16a10000071d0100834165 .emp .emp) .emp))) (.node1
    0x16a0c2b1690c100200000007730016a16902000a0a21 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x38400d238500d00200000000930038538402000a1a21 .emp .emp) .emp) .emp) (.node0 (.node1
    0x27e00c20000027e0100821165 .emp .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0
    (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1 0x5ff0761000005ff01000b3461 .emp .emp)
    .emp) .emp)) (.node0 .emp (.node1 0x2d8063b2d90640020000000413002d92d802000a1461 .emp .emp)))
    (.node1 0x9700eb09800f00200000000a30009809702000a0461 .emp (.node0 .emp (.node0 .emp (.node0
    (.node1 0x70014d10000070001000b4461 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x4d928b94d808f00200000005d3004d94d802008223a5 .emp .emp)) .emp) (.node0 .emp (.node0
    .emp (.node1 0x57f08210000057f01000b2c61 (.node1 0x74118e10000074101008343a5 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68007f10000068001000b3c61 .emp .emp) .emp)) .emp)
    (.node0 (.node0 (.node1 0x3c51e853c41e700200000010c3003c53c402000a1c61 .emp .emp) .emp) .emp))))
    (.node0 (.node0 (.node0 (.node0 (.node1 0x1a310471a21030020000000993001a31a20200220c03 .emp
    .emp) (.node0 .emp (.node0 (.node1 0x6c010d1000006c001000b4061 .emp .emp) .emp))) (.node0 .emp
    (.node0 (.node1 0x4651e434641e400200000010a30046546402000a2061 .emp .emp) .emp))) (.node0
    (.node0 (.node0 (.node0 (.node1 0x5bf0371000005bf01000b3061 .emp .emp) (.node1
    0x7831c710000078301008347a5 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x25f011e26001200200000000c30026025f02000a1061 .emp .emp) .emp))) (.node0 (.node0 .emp (.node0
    .emp (.node0 (.node0 (.node1 0x6400ed10000064001000b3861 .emp .emp) .emp) .emp))) (.node0
    (.node0 (.node0 .emp (.node1 0x51d02010000051d0101032576 .emp .emp)) .emp) (.node0 (.node0 .emp
    (.node1 0x53f04210000053f01000b2861 .emp .emp)) .emp))))) (.node0 (.node0 (.node1
    0x32020b03302100200000001530003303202008201a5 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x66001210000066001000b3a61 .emp .emp) .emp)) (.node1
    0x285164b2861650020000000ca30028628502008211a5 .emp .emp)) (.node0 (.node0 (.node1
    0x38b01120000038b01000a1a61 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node1
    0x55e06110000055e01000b2a61 (.node1 0x72116e10000072101008341a5 .emp .emp) .emp))) (.node1
    0x170011e17101200200000000c30017117002000a0a61 .emp .emp))) (.node1
    0x46031104503100200000002030004604502000a0261 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5df0561000005df01000b3261 .emp .emp) (.node1 0x7a11e51000007a101008349a5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6e012d1000006e001000b4261 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x49e1d9b49d1d300200000010330049e49d02000a2261 .emp .emp)
    .emp))))) (.node0 (.node0 (.node0 (.node1 0xfb0010010000014000000fb01000a0661 .emp .emp) (.node0
    (.node0 .emp (.node1 0x51f02210000051f01000b2661 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x20e13ba20f13a0020000000b530020f20e0200820da5 .emp .emp) (.node0 (.node0 (.node1
    0x6200cd10000062001000b3661 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node0
    (.node1 0x42b263942a00800200000000630042b42a02000a1e61 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x6a009d1000006a001000b3e61 .emp .emp) .emp)) (.node1
    0x3010011c00030f840000030101008215a5 .emp .emp))) (.node1
    0xeb086b0ec0870020000000573000ec0eb02008205a5 (.node1 0x1290a900100000006d3000001290100060890
    .emp .emp) (.node0 (.node0 (.node1 0x3fc23873fd2370020000001333003fd3fc0208021ce9 .emp .emp)
    .emp) (.node0 .emp (.node1 0x59f0a010000059f01000b2e61 (.node1 0x7631a710000076301008345a5 .emp
    .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node1 0x5800104200202b4000000580100220303
    (.node0 (.node0 (.node1 0x3331dd00100000010630000033301000a1761 .emp .emp) .emp) .emp) (.node0
    (.node1 0x22d152a22e1510020000000bf30022e22d0200820ea5 .emp .emp) (.node0 (.node0 (.node1
    0x6300dd10000063001000b3761 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x118088b11908900200000005830011911802000a0761 .emp .emp) (.node0 (.node0 .emp (.node1
    0x52f03210000052f01000b2761 .emp .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5af0a91000005af01000b2f61 .emp .emp) (.node1 0x7731b710000077301008346a5 .emp .emp)) .emp)
    .emp) (.node0 (.node1 0x2420b7a24301600200000000e30024324202000a0f61 .emp .emp) .emp)) (.node0
    (.node0 .emp (.node0 (.node1 0x4491d3244a1d300200000010330044a44902000a1f61 .emp .emp) .emp))
    (.node1 0x1850cd51840ce00200000007b3001851840200220b03 (.node0 .emp (.node0 (.node1
    0x6b00061000006b001000b3f61 .emp .emp) .emp)) .emp)))) (.node0 (.node0 (.node1
    0x6404c106304c00200000003230006406302000a0361 (.node0 (.node0 .emp (.node1
    0x4ba04c34b904c0020000000323004ba4b902000a2361 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6f013d1000006f001000b4361 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2ba0042000002ba01000a1361 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5ef0661000005ef01000b3361 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x67002310000067001000b3b61 .emp .emp) .emp)) (.node1
    0x2a4182b2a51830020000000da3002a52a402008212a5 .emp .emp)) (.node0 (.node0 (.node1
    0x3a81d753a71d30020000001033003a83a702000a1b61 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56e07110000056e01000b2b61 (.node1 0x73117e10000073101008342a5 .emp .emp)
    .emp))) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x1d70ffa1d81000020000000963001d81d70208020be9 .emp .emp) .emp) (.node0 (.node0 .emp (.node0
    (.node1 0x69008f10000069001000b3d61 .emp .emp) .emp)) .emp)) (.node1
    0xb0005e0b10060020000000043000b10b002008204a5 (.node0 (.node0 .emp (.node1
    0x4f829094f70a800200000006c3004f84f702008224a5 .emp .emp)) (.node0 (.node1
    0x44426b00100000014e3000004440100421ed4 .emp .emp) .emp)) (.node0 .emp (.node0 .emp (.node1
    0x58f09210000058f01000b2d61 .emp .emp))))) (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1
    0x6100bd10000061001000b3561 .emp .emp) .emp) .emp)) .emp) (.node1 0xc60072000000c601000a0561
    (.node0 (.node0 .emp (.node1 0x50f01210000050f01000b2561 .emp .emp)) .emp) .emp))) (.node0
    (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x54f05210000054f01000b2961 (.node1
    0x71115e10000071101008340a5 .emp .emp) .emp))) (.node1
    0x1530b7a15401600200000000e30015415302000a0961 .emp .emp)) (.node0 .emp (.node0 .emp (.node0
    (.node0 (.node1 0x6500fd10000065001000b3961 .emp .emp) .emp) (.node0 (.node1
    0x7570b41000007570100234503 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1
    0x3580011fc00511740000035801008218a5 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6d011d1000006d001000b4161 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x481016348201600200000000e30048248102000a2161 .emp .emp) .emp))) (.node0 (.node1
    0x13e0acb13f0ad00200000006f30013f13e02008208a5 (.node0 (.node0 (.node1
    0x5cf0471000005cf01000b3161 .emp .emp) (.node1 0x7911d510000079101008348a5 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3d923db3d823e0020000001363003d93d80200221d03 .emp .emp) .emp)
    .emp))))))) (.node1 0x6005e0070060020000000043000070060200820025 (.node0 (.node0 (.node0 (.node0
    (.node0 (.node1 0xd508e10d408e00200000005c3000d50d402000a05e1 .emp .emp) (.node0 (.node0 .emp
    (.node1 0x51601910000051601000b25e1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x200136b1ff1350020000000b33002001ff0200820d25 .emp .emp) (.node0 (.node0 (.node1
    0x6180c510000061801000b35e1 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node1
    0x1e611ca1e711b0020000000a63001e71e60208020c69 .emp .emp) (.node0 (.node1
    0x41a1dd00100000010630000041a01000a1de1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1
    0x69809710000069801000b3de1 .emp .emp) .emp)) (.node1
    0x2f21b4b2f11b50020000000f23002f22f10200821525 .emp .emp))) (.node0 (.node0 (.node0 (.node1
    0x3701aeb3711af0020000000ef3003713700200221983 .emp .emp) (.node1 0x50b00e10000050b0100832525
    .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node1 0x59700110000059701000b2de1 .emp .emp))))))
    (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x3e724e83e610f00200000009f3003e73e60200221d83 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5d704f1000005d701000b31e1 .emp .emp) (.node1 0x7991dd1000007990100834925 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x366206a36720500200000011c3003673660200821925 .emp .emp)
    .emp) (.node0 .emp (.node0 (.node1 0x6d81251000006d801000b41e1 .emp .emp) .emp))) .emp)) (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x55605910000055601000b29e1 (.node1
    0x7191661000007190100834125 .emp .emp) .emp))) (.node1 0x16200100100000140000016201000a09e1 .emp
    .emp)) (.node0 (.node0 (.node0 (.node1 0x37c215a37d21400200000012330037d37c02000a19e1 .emp .emp)
    .emp) .emp) (.node0 (.node1 0x27715872761590020000000c33002772760200821125 .emp .emp) .emp)))))
    (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1
    0x4ca27eb4cb27f0020000001543004cb4ca0200822325 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x57607910000057601000b2be1 (.node1 0x7391861000007390100834325 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x67802b10000067801000b3be1 .emp .emp) .emp)) .emp)
    (.node0 (.node0 (.node1 0x3b61dce3b704500200000002d3003b73b602000a1be1 .emp .emp) .emp) .emp)))
    (.node0 (.node1 0x72067b07306800200000004330007307202000a03e1 .emp (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6f81451000006f801000b43e1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2c9197b2ca1960020000000e33002ca2c902000a13e1 .emp .emp)) (.node0 (.node1
    0x27102c00100000001c30000027101010210f6 (.node0 (.node1 0x5f706e1000005f701000b33e1 .emp .emp)
    .emp) .emp) .emp)))) (.node0 (.node0 (.node1 0x7f054b08005500200000003730008007f0200220383
    (.node0 (.node0 (.node1 0x3411ea73421e900200000010d30034234102000a17e1 .emp .emp) .emp) .emp)
    (.node0 .emp (.node0 (.node0 (.node1 0x6380e510000063801000b37e1 .emp .emp) .emp) .emp)))
    (.node0 .emp (.node0 (.node0 .emp (.node1 0x53703a10000053701000b27e1 .emp .emp)) .emp)))
    (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x5b702f1000005b701000b2fe1 .emp .emp) (.node1
    0x77b1bf10000077b0100834725 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x25100100100000140000025101000a0fe1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1
    0x456273b4571e900200000010d30045745602000a1fe1 .emp .emp) .emp)) (.node1
    0x1940e581930e60020000000893001941930200220b83 (.node0 .emp (.node0 (.node1
    0x6b81051000006b801000b3fe1 .emp .emp) .emp)) .emp)))))) (.node0 (.node0 (.node1
    0x1a00120000001a01000a00e1 (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1
    0x6020af1000006020100233483 .emp .emp) .emp) (.node1 0x54704a10000054701000b28e1 (.node1
    0x7091561000007090100834025 .emp .emp) .emp))) .emp) (.node0 .emp (.node0 .emp (.node0 (.node0
    (.node1 0x6480f510000064801000b38e1 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node1
    0x1b312261b21210020000000a93001b31b20200220c83 (.node1
    0x34916313481630020000000c93003493480200821825 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6c81151000006c801000b40e1 .emp .emp) .emp))) .emp) (.node0 (.node1
    0x12f09ee13009f00200000006630013012f0200820825 (.node0 (.node0 (.node1
    0x5c703f1000005c701000b30e1 .emp .emp) .emp) .emp) .emp) (.node0 (.node1
    0x26f0caa2700bd00200000007630027026f02000a10e1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0xa400d10a500d0020000000093000a50a402000a04e1 (.node0 (.node0 .emp (.node1
    0x4fe0011000004fe01000b24e1 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x4e928fb4ea1bc0020000000f63004ea4e90200822425 .emp .emp)) .emp) (.node0 .emp (.node0
    .emp (.node1 0x58708a10000058701000b2ce1 (.node1 0x7491961000007490100834425 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68808710000068801000b3ce1 .emp .emp) .emp)) .emp)
    (.node1 0x1c70e1e1c80e20020000000863001c81c70208020b69 .emp .emp))))) (.node0 (.node0 (.node0
    (.node0 (.node0 (.node0 (.node0 (.node1 0x5a70051000005a701000b2ee1 .emp .emp) (.node1
    0x76b1af10000076b0100834625 .emp .emp)) .emp) (.node0 (.node1
    0x40a24be40b24c00200000013f30040b40a0208021d69 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp
    (.node0 (.node1 0x43901420000043901000a1ee1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x6a80021000006a801000b3ee1 .emp .emp) .emp)) (.node1
    0x30f1cba31007500200000004b30031030f0200821625 .emp .emp)))) (.node0 (.node0 (.node1
    0x10902ab10a02b00200000001b30010a10902000a06e1 .emp .emp) (.node0 (.node0 .emp (.node1
    0x52702a10000052701000b26e1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x21d147b21e1480020000000bb30021e21d0200820e25 .emp .emp) (.node0 (.node0 (.node1
    0x6280d510000062801000b36e1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x3251d873241d300200000010330032532402000a16e1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0
    (.node0 .emp (.node0 (.node1 0x66801a10000066801000b3ae1 .emp .emp) .emp)) (.node1
    0x295173b2941740020000000d23002952940200821225 .emp .emp)) .emp) (.node0 (.node0 .emp (.node0
    .emp (.node1 0x56606910000056601000b2ae1 (.node1 0x7291761000007290100834225 .emp .emp) .emp)))
    (.node1 0x1800caa1810bd00200000007630018118002000a0ae1 .emp .emp))) (.node1
    0x5403fb05504000200000002930005505402000a02e1 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5e705e1000005e701000b32e1 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1
    0x4581ed00100000010f3000004580101021ff6 .emp .emp) (.node0 (.node1 0x6e81351000006e801000b42e1
    .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x4aa1e3b4ab1e400200000010a3004ab4aa02000a22e1
    (.node1 0x65c00e10000065c0100833a25 .emp .emp) .emp) .emp))))))))))
noncomputable def slotTbl_LR : NatTbl :=
    (.node1 0x40002000000040100820005 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0
    (.node0 (.node1 0x1970eea1980ed00200000008d3001981970200220ba3 .emp .emp) (.node0 .emp (.node0
    (.node1 0x6ba1071000006ba01000b4001 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x45a033145903300200000002130045a45902000a2001 .emp .emp) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x5b90311000005b901000b3001 .emp .emp) (.node1 0x77d1c110000077d0100834745 .emp
    .emp)) .emp) .emp) (.node0 (.node1 0x2550bf52540b000200000007130025525402000a1001 .emp .emp)
    .emp))) (.node0 (.node1 0x8305bc0100000003b30000008301002203a3 .emp (.node0 .emp (.node0 (.node0
    (.node1 0x63a0e710000063a01000b3801 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp
    (.node1 0x53903c10000053901000b2801 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0
    .emp (.node1 0x4ce00128100b1564000004ce0100822345 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x57907c10000057901000b2c01 (.node1 0x73b18810000073b0100834345 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x67a07810000067a01000b3c01 .emp .emp) .emp)) .emp)
    (.node0 (.node0 (.node1 0x3b91dec010000001073000003b901000a1c01 .emp .emp) .emp) .emp))) (.node0
    (.node0 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x6fa1471000006fa01000b4401 .emp .emp)
    .emp)))) (.node0 (.node0 (.node1 0x1f705c11f605c00200000003c3001f71f60200060e30 .emp .emp)
    (.node1 0x2cd05ac0100000003a3000002cd01000a1401 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f90701000005f901000b3401 .emp .emp) .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0
    (.node1 0xd8094b0d90950020000000603000d90d802000a0601 .emp .emp) (.node0 (.node0 .emp (.node1
    0x51801b10000051801000b2601 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x20409d320309d0020000000653002042030200820d45 .emp .emp) (.node0 (.node0 (.node1
    0x61a0c710000061a01000b3601 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node1
    0x1eb12461ea1230020000000aa3001eb1ea0208020c89 .emp .emp) (.node0 (.node1
    0x41c1e3b41d1e400200000010a30041d41c02000a1e01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x69a00010000069a01000b3e01 .emp .emp) .emp)) (.node1
    0x2f61b682f51b70020000000f33002f62f50200821545 .emp .emp))) (.node1
    0xe007720e107700200000004d3000e10e00200820545 (.node0 (.node0 .emp (.node1
    0x50d01010000050d0100832545 .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node1
    0x59909a10000059901000b2e01 (.node1 0x75d1a110000075d0100834545 .emp .emp) .emp)))))) (.node1
    0x2801830270180020000000103000280270200820145 (.node1
    0x2302ab02402b00200000001b30002402302000a0201 (.node0 (.node0 .emp (.node0 (.node1
    0x3ea255a3eb2540020000001433003eb3ea0200221da3 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5d90511000005d901000b3201 .emp .emp) (.node1 0x79b1df10000079b0100834945 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x36a20a736b20900200000011e30036b36a0200821945 .emp .emp)
    .emp) (.node0 .emp (.node0 (.node1 0x6da1271000006da01000b4201 .emp .emp) .emp))) (.node0 .emp
    (.node0 (.node1 0x4921d334931d300200000010330049349202000a2201 .emp .emp) .emp)))) (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x55805b10000055801000b2a01 (.node1
    0x71b16810000071b0100834145 .emp .emp) .emp))) (.node1
    0x1660bf51650b000200000007130016616502000a0a01 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x380219738121800200000012530038138002000a1a01 .emp .emp) .emp) .emp) (.node0 (.node1
    0x27a15cb27b15d0020000000c530027b27a0200821145 .emp .emp) .emp)))))) (.node0 (.node0 (.node0
    (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x4af08114ae0810020000000543004af4ae02000a2301
    (.node1 0x65e01010000065e0100833a45 .emp .emp) .emp)) .emp) (.node0 .emp (.node0 .emp (.node0
    (.node1 0x6ea1371000006ea01000b4301 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2ae04522af04500200000002d3002af2ae02000a1301 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5e90601000005e901000b3301 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x66a01c10000066a01000b3b01 .emp .emp) .emp)) (.node1
    0x29917712981770020000000d43002992980200821245 .emp .emp)) .emp) (.node0 (.node0 .emp (.node0
    .emp (.node1 0x56806b10000056801000b2b01 (.node1 0x72b17810000072b0100834245 .emp .emp) .emp)))
    .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x5a90a61000005a901000b2f01 .emp
    .emp) (.node1 0x76d1b110000076d0100834645 .emp .emp)) .emp) (.node0 (.node1
    0x40f24f840e1100020000000a030040f40e0208021d89 .emp .emp) .emp)) (.node0 (.node1
    0x2370b172360b000200000007130023723602000a0f01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x43d1e5143c1e500200000010b30043d43c02000a1f01 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x6aa0041000006aa01000b3f01 .emp .emp) .emp)) (.node1
    0x3131cf73141ce0020000001003003143130200821645 .emp .emp)))) (.node0 (.node0 (.node1
    0x10e078310d07800200000004e30010e10d02000a0701 .emp .emp) (.node0 (.node0 .emp (.node1
    0x52902c10000052901000b2701 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x22214982210ab00200000006e3002222210200820e45 .emp .emp) (.node0 (.node0 (.node1
    0x62a0d710000062a01000b3701 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x3291d9b3281d300200000010330032932802000a1701 .emp .emp)))))) (.node0 (.node1
    0x1d00d101e00d00200000000930001e01d02000a0101 (.node0 (.node0 (.node0 .emp (.node0 (.node0
    (.node1 0x6040b110000060401002334a3 .emp .emp) .emp) (.node1 0x54904c10000054901000b2901 (.node1
    0x70b15810000070b0100834045 .emp .emp) .emp))) (.node1
    0x1480b171470b000200000007130014814702000a0901 .emp .emp)) (.node0 .emp (.node0 .emp (.node0
    (.node0 (.node1 0x64a0f710000064a01000b3901 .emp .emp) .emp) (.node0 (.node1
    0x7510ae10000075101002344a3 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1
    0x1b612aa1b71290020000000ad3001b71b60200220ca3 (.node1
    0x34c1f3a34d1f200200000011230034d34c0200821845 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6ca1171000006ca01000b4101 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x47704f147604f00200000003430047747602000a2101 .emp .emp) .emp))) (.node0 (.node1
    0x1340a191330a20020000000683001341330200820845 (.node0 (.node0 (.node1
    0x5c90411000005c901000b3101 .emp .emp) (.node1 0x78b1cf10000078b0100834845 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3cd0e613cc0e60020000000893003cd3cc0200221ca3 .emp .emp) .emp)
    .emp)))) (.node0 (.node1 0x3d02c00100000001c30000003d0101020216 (.node0 (.node0 .emp (.node0
    (.node0 (.node1 0x60a0b710000060a01000b3501 .emp .emp) .emp) .emp)) .emp) (.node1
    0xa8015b0a901600200000000e3000a90a802000a0501 (.node0 (.node0 .emp (.node1
    0x50000310000050001000b2501 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x4ed0011c00030f84000004ed0100822445 .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node1
    0x58908c10000058901000b2d01 (.node1 0x74b19810000074b0100834445 .emp .emp) .emp)))) (.node0
    (.node0 (.node0 .emp (.node0 (.node1 0x68a08910000068a01000b3d01 .emp .emp) .emp)) .emp) (.node1
    0x1cc0e781cb0e800200000008a3001cc1cb0208020b89 .emp .emp))))))) (.node0 (.node0 (.node1
    0x1100b0010000000083000000110102020067 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x3dc0012420071394000003dc0100221d23 .emp .emp) .emp)) (.node1 0x14200020000014201008208c5
    (.node0 (.node0 (.node1 0x5d10491000005d101000b3181 .emp .emp) (.node1
    0x7931d710000079301008348c5 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x35c1d2335b1d200200000010230035c35b02008218c5 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6d211f1000006d201000b4181 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x48421fe48522000200000012930048548402000a2181 .emp .emp) .emp)))) (.node0 (.node1
    0x5b05c00100000003c30000005b01000e03b0 (.node0 .emp (.node0 .emp (.node1
    0x55105410000055101000b2981 (.node1 0x71316010000071301008340c5 .emp .emp) .emp))) (.node1
    0x1580ba615700f00200000000a30015815702000a0981 .emp .emp)) (.node0 .emp (.node0 .emp (.node0
    (.node0 (.node1 0x6520ff10000065201000b3981 .emp .emp) .emp) (.node0 (.node1
    0x7590b61000007590100234523 .emp .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node1
    0x1db10671da10500200000009a3001db1da0208020c09 .emp .emp) .emp) (.node0 (.node0 .emp (.node0
    (.node1 0x69209110000069201000b3d81 .emp .emp) .emp)) .emp)) (.node1 0xb40062000000b401008204c5
    (.node0 (.node0 .emp (.node1 0x4fb291b4fc1ce0020000001003004fc4fb02008224c5 .emp .emp)) .emp)
    (.node0 .emp (.node0 .emp (.node1 0x59109410000059101000b2d81 .emp .emp))))) (.node0 (.node0
    (.node0 .emp (.node0 (.node0 (.node1 0x6120bf10000061201000b3581 .emp .emp) .emp) .emp)) .emp)
    (.node1 0xca07e10c907e0020000000523000ca0c902000a0581 (.node0 (.node0 .emp (.node1
    0x51001310000051001000b2581 .emp .emp)) .emp) .emp)))) (.node0 (.node0 (.node0 (.node1
    0x74046207504600200000002e3000750740200220323 (.node0 (.node0 (.node1
    0x3361dfb3351e000200000010830033633502000a1781 .emp .emp) .emp) .emp) (.node0 (.node1
    0x2310002000002310100820ec5 .emp .emp) (.node0 (.node0 (.node1 0x6320df10000063201000b3781 .emp
    .emp) .emp) .emp))) (.node0 (.node1 0x11c08e111b08e00200000005c30011c11b02000a0781 .emp .emp)
    (.node0 (.node0 .emp (.node1 0x53103410000053101000b2781 .emp .emp)) .emp))) (.node0 (.node0
    (.node0 (.node0 (.node0 (.node1 0x5b10ab1000005b101000b2f81 .emp .emp) (.node1
    0x7751b910000077501008346c5 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x2470ba624600f00200000000a30024724602000a0f81 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x44c1dce44d04500200000002d30044d44c02000a1f81 .emp .emp) .emp)) (.node1
    0x1890d6b1880d500200000007f3001891880200220b23 (.node0 .emp (.node0 (.node1
    0x6b20081000006b201000b3f81 .emp .emp) .emp)) .emp)))) (.node0 (.node0 (.node1
    0x67052b06805300200000003630006806702000a0381 (.node0 (.node0 .emp (.node1
    0x4bc286e4bd2870020000001593004bd4bc02000a2381 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6f213f1000006f201000b4381 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2be04c12bd04c0020000000323002be2bd02000a1381 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f10681000005f101000b3381 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x67202510000067201000b3b81 .emp .emp) .emp)) (.node1
    0x2a818752a91860020000000dc3002a92a802008212c5 .emp .emp)) (.node0 (.node0 (.node1
    0x3ac1d9b3ab1d30020000001033003ac3ab02000a1b81 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x57007310000057001000b2b81 (.node1 0x73318010000073301008342c5 .emp .emp)
    .emp))) .emp))))) (.node0 (.node1 0xf00eb01000f00200000000a30001000f02000a0081 (.node0 (.node0
    (.node0 .emp (.node0 .emp (.node1 0x2dd1a452dc1a30020000000e93002dd2dc02000a1481 .emp .emp)))
    (.node1 0x9a010209b01000200000000b30009b09a02000a0481 .emp (.node0 .emp (.node0 .emp (.node0
    (.node1 0x70214f10000070201000b4481 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x4dc140b4dd13f0020000000b73004dd4dc02008223c5 .emp .emp)) .emp) (.node0 .emp (.node0
    .emp (.node1 0x58108410000058101000b2c81 (.node1 0x74319010000074301008343c5 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68208110000068201000b3c81 .emp .emp) .emp)) .emp)
    (.node1 0x1bd0cf51bc0d000200000007c3001bd1bc0208020b09 (.node0 (.node1
    0x3c81ecb3c91eb00200000010e3003c93c802000a1c81 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x1a610bb1a710c00200000009d3001a71a60200220c23 .emp .emp) (.node0 .emp (.node0
    (.node1 0x6c210f1000006c201000b4081 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x46726ce46826d00200000014f30046846702000a2081 .emp .emp) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x5c10391000005c101000b3081 .emp .emp) .emp) .emp) .emp) (.node0 (.node1
    0x2640c5826301400200000000d30026426302000a1081 .emp .emp) .emp))) (.node0 (.node0 .emp (.node0
    .emp (.node0 (.node0 (.node1 0x6420ef10000064201000b3881 .emp .emp) .emp) .emp))) (.node0 .emp
    (.node0 (.node0 .emp (.node1 0x54104410000054101000b2881 .emp .emp)) .emp))))) (.node0 (.node0
    (.node1 0x36023103502300200000001730003603502008201c5 (.node0 (.node0 (.node0 .emp (.node0
    (.node1 0x66201410000066201000b3a81 .emp .emp) .emp)) (.node1
    0x28a16952891680020000000cc30028a28902008211c5 .emp .emp)) (.node0 (.node0 (.node1
    0x38e0b8138f0b800200000007430038f38e02000a1a81 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56006310000056001000b2a81 (.node1 0x72317010000072301008341c5 .emp .emp)
    .emp))) (.node1 0x1750c5817401400200000000d30017517402000a0a81 .emp .emp))) (.node1
    0x49034b04a03500200000002230004a04902000a0281 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5e10581000005e101000b3281 .emp .emp) (.node1 0x7a31e71000007a301008349c5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6e212f1000006e201000b4281 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x4a10011db0041054000004a101000a2281 .emp .emp) .emp)))))
    (.node0 (.node0 (.node0 (.node1 0xfe00830ff0080020000000063000ff0fe02000a0681 .emp .emp) (.node0
    (.node0 .emp (.node1 0x52102410000052101000b2681 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x21213e62130a600200000006a3002132120200820dc5 .emp .emp) (.node0 (.node0 (.node1
    0x6220cf10000062201000b3681 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x3191d3331a1d300200000010330031a31902000a1681 .emp .emp)))) (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x42f264942e26500200000014a30042f42e02000a1e81 .emp .emp) .emp)) (.node0 (.node0
    .emp (.node0 (.node1 0x6a209f1000006a201000b3e81 .emp .emp) .emp)) (.node1
    0x304073330507300200000004a30030530402008215c5 .emp .emp))) (.node0 .emp (.node0 (.node0 (.node1
    0x40123fb4002400020000001373004014000208021d09 .emp .emp) .emp) (.node0 .emp (.node1
    0x5a10a21000005a101000b2e81 (.node1 0x7651a910000076501008345c5 .emp .emp) .emp))))))))))
    (.node0 (.node0 (.node0 (.node0 (.node1 0x16003e01700400200000000330001701602000a00c1 (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x54504810000054501000b28c1 (.node1
    0x7071541000007070100834005 .emp .emp) .emp))) .emp) (.node0 .emp (.node0 .emp (.node0 (.node0
    (.node1 0x6460f310000064601000b38c1 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node1
    0x1ae11aa1af1190020000000a53001af1ae0200220c63 .emp .emp) (.node0 .emp (.node0 (.node1
    0x6c61131000006c601000b40c1 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x46f270b47027100200000015030047046f02000a20c1 .emp .emp) .emp))) (.node0 (.node1
    0x12d09d312c09d00200000006530012d12c0200820805 (.node0 (.node0 (.node1
    0x5c503d1000005c501000b30c1 .emp .emp) (.node1 0x7881cc1000007880100834805 .emp .emp)) .emp)
    .emp) (.node0 (.node1 0x26b0c8626c02b00200000001b30026c26b02000a10c1 .emp .emp) .emp)))) (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x2e41ab52e51aa0020000000ec3002e52e402000a14c1 .emp
    .emp))) (.node1 0xa10012000000a101000a04c1 .emp .emp)) (.node0 (.node1
    0x8d00100200100240000008d0100820405 (.node0 (.node0 .emp (.node1
    0x4e60a214e50a20020000000683004e64e50200822405 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x58508810000058501000b2cc1 (.node1 0x7471941000007470100834405 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68608510000068601000b3cc1 .emp .emp) .emp)) .emp)
    (.node1 0x1c50de31c40de0020000000843001c51c40208020b49 .emp .emp))))) (.node0 (.node0 (.node0
    (.node0 (.node1 0xf4096b0f50970020000000613000f50f40200820605 (.node0 (.node0 (.node1
    0x5a50031000005a501000b2ec1 .emp .emp) (.node1 0x7691ad1000007690100834605 .emp .emp)) .emp)
    (.node0 (.node1 0x408248340724800200000013d3004084070208021d49 .emp .emp) .emp)) .emp) (.node0
    (.node0 .emp (.node0 (.node1 0x435269e43626a00200000014d30043643502000a1ec1 .emp .emp) .emp))
    (.node0 (.node0 .emp (.node0 (.node1 0x6a60a31000006a601000b3ec1 .emp .emp) .emp)) (.node1
    0x30c1c8830b0a800200000006c30030c30b0200821605 .emp .emp)))) (.node0 (.node0 (.node1
    0x106013910501400200000000d30010610502000a06c1 .emp (.node0 (.node1
    0x4201d1b4211d20020000001023004214200200821e05 .emp .emp) .emp)) (.node0 (.node0 .emp (.node1
    0x52502810000052501000b26c1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x21a14472191430020000000b930021a2190200820e05 .emp .emp) (.node0 (.node0 (.node1
    0x6260d310000062601000b36c1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x3211d6832000800200000000630032132002000a16c1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0
    (.node0 .emp (.node0 (.node1 0x66601810000066601000b3ac1 .emp .emp) .emp)) (.node1
    0x291170c010000000d03000002910100821205 .emp .emp)) (.node0 (.node0 (.node1
    0x39722353960bb00200000007530039739602000a1ac1 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56406710000056401000b2ac1 (.node1 0x7271741000007270100834205 .emp .emp)
    .emp))) (.node1 0x17c0c8617d02b00200000001b30017d17c02000a0ac1 .emp .emp))) (.node1
    0x5103b905003c00200000002730005105002000a02c1 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5e505c1000005e501000b32c1 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6e61331000006e601000b42c1 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x4a701414a601400200000000d3004a74a602000a22c1 (.node1 0x65a00c10000065a0100833a05 .emp .emp)
    .emp) .emp))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1
    0x4c708314c60830020000000553004c74c60200822305 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x57407710000057401000b2bc1 (.node1 0x7371841000007370100834305 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x67602910000067601000b3bc1 .emp .emp) .emp)) .emp)
    (.node0 (.node0 (.node1 0x3b31d323b41d30020000001033003b43b302000a1bc1 .emp .emp) .emp) .emp)))
    (.node0 (.node1 0x6f05f906e06000200000003f30006f06e02000a03c1 (.node0 (.node0 .emp (.node1
    0x4c4197b4c51960020000000e33004c54c402000a23c1 .emp .emp)) .emp) (.node0 (.node0 (.node1
    0x39c1d1b39d1d200200000010230039d39c0200821b05 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6f61431000006f601000b43c1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2c619452c51930020000000e23002c62c502000a13c1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f506c1000005f501000b33c1 .emp .emp) .emp) .emp) .emp)))) (.node0 (.node0 (.node1
    0x7c04d107b04d00200000003330007c07b0200220363 (.node0 (.node0 (.node1
    0x33d1e6a33e1e500200000010b30033e33d02000a17c1 .emp .emp) .emp) .emp) (.node0 .emp (.node0
    (.node0 (.node1 0x6360e310000063601000b37c1 .emp .emp) .emp) .emp))) (.node0 .emp (.node0
    (.node0 .emp (.node1 0x53503810000053501000b27c1 .emp .emp)) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node0 (.node1 0x5b502d1000005b501000b2fc1 .emp .emp) (.node1
    0x7791bd1000007790100834705 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x24e00000100000000030000024e01000a0fc1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1
    0x45327294521e200200000010930045345202000a1fc1 .emp .emp) .emp)) (.node1
    0x18f0dfe1900e000200000008530019018f0200220b63 (.node0 .emp (.node0 (.node1
    0x6b60ac1000006b601000b3fc1 .emp .emp) .emp)) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0
    .emp (.node0 (.node1 0x3e2249e3e324a00200000013e3003e33e20200221d63 .emp .emp) .emp)) (.node0
    (.node0 (.node0 (.node1 0x5d504d1000005d501000b31c1 .emp .emp) (.node1
    0x7971db1000007970100834905 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x36320283621770020000000d43003633620200821905 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6d61231000006d601000b41c1 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x48c277b48d0bd00200000007630048d48c02000a21c1 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x55405710000055401000b29c1 (.node1 0x7171641000007170100834105 .emp .emp)
    .emp))) (.node1 0x15f00000100000000030000015f01000a09c1 .emp .emp)) (.node0 (.node0 (.node0
    (.node1 0x37904f137804f00200000003430037937802000a19c1 .emp .emp) .emp) .emp) (.node0 (.node1
    0x27215522731550020000000c13002732720200821105 .emp .emp) (.node0 (.node0 (.node1
    0x65610310000065601000b39c1 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1
    0x1e311381e21140020000000a23001e31e20208020c49 .emp .emp) .emp) (.node0 (.node0 .emp (.node0
    (.node1 0x69609510000069601000b3dc1 .emp .emp) .emp)) (.node1
    0x2ee1b0b2ed1b10020000000f03002ee2ed0200821505 (.node0 (.node1 0xd37f0 .emp .emp) .emp) .emp)))
    (.node1 0xbb072b0bc07300200000004a3000bc0bb0200820505 (.node0 (.node0 (.node1
    0x36e1ac0010000000ed30000036e0100221963 .emp .emp) (.node1 0x50900c1000005090100832505 .emp
    .emp)) .emp) (.node0 .emp (.node0 .emp (.node1 0x59509810000059501000b2dc1 .emp .emp)))))
    (.node0 (.node0 (.node0 (.node1 0x1fc13151fb1320020000000b13001fc1fb0200820d05 .emp .emp)
    (.node0 (.node0 (.node1 0x6160c310000061601000b35c1 .emp .emp) .emp) .emp)) .emp) (.node1
    0xd200990d100a0020000000073000d20d102000a05c1 (.node0 (.node0 .emp (.node1
    0x51401710000051401000b25c1 .emp .emp)) .emp) .emp)))))) (.node0 (.node1
    0x9008100a00800200000000630000a00902000a0041 (.node0 (.node0 (.node1
    0x2f01c902e01d00200000001330002f02e0200820185 (.node0 (.node0 .emp (.node1
    0x28216112811610020000000c83002822810200821185 .emp .emp)) (.node0 (.node0 (.node1
    0x38721de38821e00200000012830038838702000a1a41 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x55c05f10000055c01000b2a41 (.node1 0x71f16c10000071f0100834185 .emp .emp)
    .emp))) (.node1 0x16d008316e00800200000000630016e16d02000a0a41 .emp .emp))) (.node1
    0x4200320000004201000a0241 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5dd0ad1000005dd01000b3241 .emp .emp) (.node1 0x79f1e310000079f0100834985 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6de12b1000006de01000b4241 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x49a263949900800200000000630049a49902000a2241 .emp .emp)
    .emp))))) (.node0 (.node0 (.node0 (.node1 0xf80000010000000003000000f801000a0641 .emp .emp)
    (.node0 (.node0 .emp (.node1 0x51c01f10000051c01000b2641 .emp .emp)) .emp)) (.node0 (.node0
    (.node1 0x20b139820a0a200200000006830020b20a0200820d85 .emp .emp) (.node0 (.node0 (.node1
    0x61e0cb10000061e01000b3641 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node0
    (.node1 0x4251d4e4261d500200000010430042642502000a1e41 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x69e09b10000069e01000b3e41 .emp .emp) .emp)) (.node1
    0x2fd1bfb2fe1be0020000000f73002fe2fd0200821585 .emp .emp))) (.node1
    0xe807f10e707f0020000000533000e80e70200820585 .emp (.node0 (.node0 (.node1
    0x3f8230a3f922f00200000012f3003f93f80208021cc9 .emp .emp) .emp) (.node0 .emp (.node1
    0x59d09e10000059d01000b2e41 (.node1 0x7611a51000007610100834585 .emp .emp) .emp))))))) (.node0
    (.node0 (.node0 (.node0 (.node0 (.node1 0x19f0fda1a00fe0020000000953001a019f0200220be3 .emp
    .emp) (.node0 .emp (.node0 (.node1 0x6be10b1000006be01000b4041 .emp .emp) .emp))) (.node0 .emp
    (.node0 (.node1 0x46100126800914c40000046101000a2041 .emp .emp) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x5bd0351000005bd01000b3041 .emp .emp) (.node1 0x7811c51000007810100834785 .emp
    .emp)) .emp) .emp) (.node0 (.node1 0x25c008325d00800200000000630025d25c02000a1041 .emp .emp)
    .emp))) (.node0 (.node1 0x8a069b08b06a00200000004430008b08a02002203e3 (.node0 (.node0 .emp
    (.node1 0x4df1adc010000000ee3000004df01002223e3 .emp .emp)) .emp) (.node0 .emp (.node0 (.node0
    (.node1 0x63e0eb10000063e01000b3841 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp
    (.node1 0x53d04010000053d01000b2841 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0
    .emp (.node1 0x4d4288e4d528900200000015a3004d54d40200822385 .emp .emp)) .emp) (.node0 .emp
    (.node0 .emp (.node1 0x57d08010000057d01000b2c41 (.node1 0x73f18c10000073f0100834385 .emp .emp)
    .emp)))) (.node0 (.node1 0x125043e12604400200000002c30012612502002207e3 (.node0 .emp (.node0
    (.node1 0x67e07d10000067e01000b3c41 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3c01e3b3c11e400200000010a3003c13c002000a1c41 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x94009909300a00200000000730009409302000a0441 .emp (.node0 .emp (.node0 .emp (.node0 (.node1
    0x6fe14b1000006fe01000b4441 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2d505d12d405d00200000003d3002d52d402000a1441 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5fd0741000005fd01000b3441 .emp .emp) .emp) .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0
    (.node0 (.node0 (.node1 0x1d30f861d40f70020000000923001d41d30208020bc9 .emp .emp) .emp) (.node0
    (.node0 .emp (.node0 (.node1 0x68e08d10000068e01000b3d41 .emp .emp) .emp)) .emp)) (.node1
    0xad06b20ae06b0020000000453000ae0ad0200820485 (.node0 (.node0 .emp (.node1
    0x4f31c5e4f41c60020000000fc3004f44f30200822485 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x58d09010000058d01000b2d41 (.node1 0x74f19c10000074f0100834485 .emp .emp) .emp)))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1 0x60e0bb10000060e01000b3541 .emp .emp)
    .emp) .emp)) (.node0 .emp (.node0 (.node1 0x4731adc010000000ee30000047301002220e3 .emp .emp)
    .emp))) (.node1 0xc207620c307600200000004c3000c30c202000a0541 (.node0 (.node0 .emp (.node1
    0x50400710000050401000b2541 .emp .emp)) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node0 (.node1 0x6080b510000060801002334e3 .emp .emp) .emp) (.node1
    0x54d05010000054d01000b2941 (.node1 0x70f15c10000070f0100834085 .emp .emp) .emp))) (.node1
    0x1500b6814f00a00200000000730015014f02000a0941 .emp (.node1
    0x2e71adc010000000ee3000002e701002214e3 .emp .emp))) (.node0 .emp (.node0 .emp (.node0 (.node0
    (.node1 0x64e0fb10000064e01000b3941 .emp .emp) .emp) (.node0 (.node1 0x7550b210000075501002344e3
    .emp .emp) .emp))))) (.node1 0x5603a00100000002630000005601004a02b4 (.node0 (.node0 (.node1
    0x1f4043e1f504400200000002c3001f51f40200220ce3 (.node1
    0x3551fab3541fb0020000001163003553540200821885 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6ce11b1000006ce01000b4141 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x47e00121c00612740000047e01000a2141 .emp .emp) .emp))) (.node0 (.node1
    0x13b0a8113a0a800200000006c30013b13a0200820885 (.node0 (.node0 (.node1
    0x5cd0451000005cd01000b3141 .emp .emp) (.node1 0x78f1d310000078f0100834885 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3d423673d52350020000001323003d53d40200221ce3 .emp .emp) .emp)
    .emp))))) (.node0 (.node0 (.node0 (.node1 0x6000420000006001000a0341 (.node0 (.node0 .emp
    (.node1 0x4b600128000a1554000004b601000a2341 .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node0
    (.node1 0x6ee13b1000006ee01000b4341 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2b618eb2b718f0020000000e03002b72b602000a1341 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5ed0641000005ed01000b3341 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x66e02110000066e01000b3b41 .emp .emp) .emp)) (.node1
    0x2a117f52a017e0020000000d83002a12a00200821285 .emp .emp)) (.node0 (.node0 (.node1
    0x3a31d313a41d30020000001033003a43a302000a1b41 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56c06f10000056c01000b2b41 (.node1 0x72f17c10000072f0100834285 .emp .emp)
    .emp))) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5ad0071000005ad01000b2f41 .emp .emp) (.node1 0x7711b51000007710100834685 .emp .emp)) .emp)
    (.node0 (.node1 0x41625e741725d0020000001473004174160208021dc9 .emp .emp) .emp)) (.node0 (.node1
    0x23f0b6823e00a00200000000730023f23e02000a0f41 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x4461d9b4451d300200000010330044644502000a1f41 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x6ae0a71000006ae01000b3f41 .emp .emp) .emp)) .emp))) (.node0 (.node0 (.node1
    0x115080911408100200000005430011511402000a0741 .emp (.node1 0x2ab00104200202b4000002ab01002212e3
    .emp .emp)) (.node0 (.node0 .emp (.node1 0x52d03010000052d01000b2741 .emp .emp)) .emp)) (.node0
    (.node0 (.node1 0x22a14e62290af00200000007030022a2290200820e85 .emp .emp) (.node0 (.node0
    (.node1 0x62e0db10000062e01000b3741 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x3300011db00410540000033001000a1741 .emp .emp))))))))))
noncomputable def slotTbl_RL : NatTbl :=
    (.node0 (.node0 (.node1 0x50010020010024000000050100820015 (.node0 (.node0 (.node0 (.node0
    (.node0 (.node1 0xd308cc0100000005a3000000d301000a05d1 .emp .emp) (.node0 (.node0 .emp (.node1
    0x51501810000051501000b25d1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x1fe13371fd1340020000000b23001fe1fd0200820d15 .emp .emp) (.node0 (.node0 (.node1
    0x6170c410000061701000b35d1 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node1
    0x1e4117b1e51180020000000a43001e51e40208020c59 .emp .emp) .emp) (.node0 (.node0 .emp (.node0
    (.node1 0x69709610000069701000b3dd1 .emp .emp) .emp)) (.node1
    0x2ef1b2b2f01b30020000000f13002f02ef0200821515 .emp .emp))) (.node1
    0xbd074b0be07500200000004b3000be0bd0200820515 (.node0 (.node0 (.node1
    0x36f1adc010000000ee30000036f0100221973 .emp .emp) (.node1 0x50a00d10000050a0100832515 .emp
    .emp)) .emp) (.node0 .emp (.node0 .emp (.node1 0x59600010000059601000b2dd1 .emp .emp))))))
    (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x3e505513e40550020000000373003e53e40200221d73 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5d604e1000005d601000b31d1 .emp .emp) (.node1 0x7981dc1000007980100834915 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x364203b36520400200000011b3003653640200821915 .emp .emp)
    .emp) (.node0 .emp (.node0 (.node1 0x6d71241000006d701000b41d1 .emp .emp) .emp))) .emp)) (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x55505810000055501000b29d1 (.node1
    0x7181651000007180100834115 .emp .emp) .emp))) (.node1
    0x160010216101000200000000b30016116002000a09d1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x37b212837a21300200000012230037b37a02000a19d1 .emp .emp) .emp) .emp) (.node0 (.node1
    0x27515652741570020000000c23002752740200821115 .emp .emp) .emp))))) (.node0 (.node0 (.node0
    (.node0 (.node0 (.node0 .emp (.node1 0x4c927a94c827b0020000001523004c94c80200822315 .emp .emp))
    .emp) (.node0 .emp (.node0 .emp (.node1 0x57507810000057501000b2bd1 (.node1
    0x7381851000007380100834315 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x67702a10000067701000b3bd1 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3b50011db0041054000003b501000a1bd1 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x70063b07106400200000004130007107002000a03d1 .emp (.node0 .emp (.node0 .emp (.node0 (.node1
    0x6f71441000006f701000b43d1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2c719562c80570020000000383002c82c702000a13d1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f606d1000005f601000b33d1 .emp .emp) .emp) .emp) .emp)))) (.node0 (.node0 (.node1
    0x7e050907d05100200000003530007e07d0200220373 (.node0 (.node0 (.node1
    0x3401e8533f1e700200000010c30034033f02000a17d1 .emp .emp) .emp) .emp) (.node0 .emp (.node0
    (.node0 (.node1 0x6370e410000063701000b37d1 .emp .emp) .emp) .emp))) (.node0 .emp (.node0
    (.node0 .emp (.node1 0x53603910000053601000b27d1 .emp .emp)) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node0 (.node1 0x5b602e1000005b601000b2fd1 .emp .emp) (.node1
    0x77a1be10000077a0100834715 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x24f010225001000200000000b30025024f02000a0fd1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x4541e3b4551e400200000010a30045545402000a1fd1 .emp .emp) .emp)) (.node1
    0x1920e311910e30020000000873001921910200220b73 (.node0 .emp (.node0 (.node1
    0x6b71041000006b701000b3fd1 .emp .emp) .emp)) .emp)))))) (.node0 (.node0 (.node1
    0x18008301900800200000000630001901802000a00d1 (.node0 (.node0 (.node0 .emp (.node0 (.node0
    (.node1 0x6010ae1000006010100233473 .emp .emp) .emp) (.node1 0x54604910000054601000b28d1 (.node1
    0x7081551000007080100834015 .emp .emp) .emp))) .emp) (.node0 .emp (.node0 .emp (.node0 (.node0
    (.node1 0x6470f410000064701000b38d1 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node1
    0x1b111e51b011d0020000000a73001b11b00200220c73 (.node1
    0x3471eeb3461ef0020000001103003473460200821815 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6c71141000006c701000b40d1 .emp .emp) .emp))) (.node0 (.node0 (.node0 (.node1
    0x60007a10000060001004b3244 .emp .emp) .emp) .emp) .emp)) (.node0 (.node1
    0x12e00920000012e0100820815 (.node0 (.node0 (.node1 0x5c603e1000005c601000b30d1 .emp .emp)
    (.node1 0x7891cd1000007890100834815 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x26d0c9b26e0bb00200000007530026e26d02000a10d1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0xa2011e0a301200200000000c3000a30a202000a04d1 (.node0 (.node0 .emp (.node1
    0x4fd0001000004fd01000b24d1 .emp .emp)) .emp) .emp)) (.node0 (.node1
    0x8e005e08f00600200000000430008f08e0200820415 (.node0 (.node0 .emp (.node1
    0x4e828e94e71b70020000000f33004e84e70200822415 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x58608910000058601000b2cd1 (.node1 0x7481951000007480100834415 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68708610000068701000b3cd1 .emp .emp) .emp)) .emp)
    (.node1 0x1c600b2000001c60108020b59 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1
    0xf609ab0f709b0020000000633000f70f60200820615 (.node0 (.node0 (.node1
    0x5a60041000005a601000b2ed1 .emp .emp) (.node1 0x76a1ae10000076a0100834615 .emp .emp)) .emp)
    (.node0 (.node1 0x4090132000004090108021d59 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0
    (.node1 0x4381e434371e400200000010a30043843702000a1ed1 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x6a70a41000006a701000b3ed1 .emp .emp) .emp)) (.node1
    0x30d1c9b30e1ca0020000000fe30030e30d0200821615 .emp .emp)))) (.node0 (.node0 (.node1
    0x107015b10801600200000000e30010810702000a06d1 .emp .emp) (.node0 (.node0 .emp (.node1
    0x52602910000052601000b26d1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x21c145b21b1460020000000ba30021c21b0200820e15 .emp .emp) (.node0 (.node0 (.node1
    0x6270d410000062701000b36d1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x3231d753221d300200000010330032332202000a16d1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0
    (.node0 .emp (.node0 (.node1 0x66701910000066701000b3ad1 .emp .emp) .emp)) (.node1
    0x29317272921710020000000d13002932920200821215 .emp .emp)) (.node0 (.node0 (.node1
    0x39822473990bd00200000007630039939802000a1ad1 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56506810000056501000b2ad1 (.node1 0x7281751000007280100834215 .emp .emp)
    .emp))) (.node1 0x17e0c9b17f0bb00200000007530017f17e02000a0ad1 .emp .emp))) (.node1
    0x5203db05303e00200000002830005305202000a02d1 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5e605d1000005e601000b32d1 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6e71341000006e701000b42d1 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x4a927294a81e20020000001093004a94a802000a22d1 (.node1 0x65b00d10000065b0100833a15 .emp .emp)
    .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5704100100000002a30000005701002202f3 (.node0 (.node0 (.node1
    0x3311dce33204500200000002d30033233102000a1751 .emp .emp) .emp) .emp) (.node0 (.node1
    0x22b14fb22c1500020000000be30022c22b0200820e95 .emp .emp) (.node0 (.node0 (.node1
    0x62f0dc10000062f01000b3751 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x116084b11708500200000005630011711602000a0751 .emp (.node1
    0x2ac043e2ad04400200000002c3002ad2ac02002212f3 .emp .emp)) (.node0 (.node0 .emp (.node1
    0x52e03110000052e01000b2751 .emp .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5ae0081000005ae01000b2f51 .emp .emp) (.node1 0x7721b61000007720100834695 .emp .emp)) .emp)
    (.node0 (.node1 0x418261b4192620020000001493004194180208021dd9 .emp .emp) .emp)) (.node0 (.node1
    0x24000cb24100d00200000000930024124002000a0f51 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x4481d9b4471d300200000010330044844702000a1f51 .emp .emp) .emp)) (.node1
    0x1820cb21830cb0020000000793001831820200220af3 (.node0 .emp (.node0 (.node1
    0x6af0a81000006af01000b3f51 .emp .emp) .emp)) .emp)))) (.node0 (.node0 (.node1
    0x61048e06204900200000003030006206102000a0351 (.node0 (.node0 .emp (.node1
    0x4b7282e4b82830020000001573004b84b702000a2351 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6ef13c1000006ef01000b4351 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2b900a32b800a0020000000073002b92b802000a1351 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5ee0651000005ee01000b3351 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x66f02210000066f01000b3b51 .emp .emp) .emp)) (.node1
    0x2a318162a21800020000000d93002a32a20200821295 .emp .emp)) (.node0 (.node0 (.node1
    0x3a61d683a50080020000000063003a63a502000a1b51 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56d07010000056d01000b2b51 (.node1 0x73017d1000007300100834295 .emp .emp)
    .emp))) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x1d50fcb1d60fb0020000000943001d61d50208020bd9 .emp .emp) .emp) (.node0 (.node0 .emp (.node0
    (.node1 0x68f08e10000068f01000b3d51 .emp .emp) .emp)) .emp)) (.node1
    0xaf0010020010024000000af0100820495 (.node0 (.node0 .emp (.node1
    0x4f51c714f61c70020000000fd3004f64f50200822495 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x58e09110000058e01000b2d51 (.node1 0x75019d1000007500100834495 .emp .emp) .emp)))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1 0x60f0bc10000060f01000b3551 .emp .emp)
    .emp) .emp)) (.node0 .emp (.node0 (.node1 0x4741aeb4751af0020000000ef30047547402002220f3 .emp
    .emp) .emp))) (.node1 0xc507830c407800200000004e3000c50c402000a0551 (.node0 (.node0 .emp (.node1
    0x50500810000050501000b2551 .emp .emp)) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node0 (.node1 0x6090b610000060901002334f3 .emp .emp) .emp) (.node1
    0x54e05110000054e01000b2951 (.node1 0x71015d1000007100100834095 .emp .emp) .emp))) (.node1
    0x15100cb15200d00200000000930015215102000a0951 .emp (.node1
    0x2e81aeb2e91af0020000000ef3002e92e802002214f3 .emp .emp))) (.node0 .emp (.node0 .emp (.node0
    (.node0 (.node1 0x64f0fc10000064f01000b3951 .emp .emp) .emp) (.node0 (.node1
    0x7560b310000075601002344f3 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1
    0x35707123560710020000000493003573560200821895 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6cf11c1000006cf01000b4151 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x47f21de48021e00200000012830048047f02000a2151 .emp .emp) .emp))) (.node0 (.node1
    0x13d0aa913c0ab00200000006e30013d13c0200820895 (.node0 (.node0 (.node1
    0x5ce0461000005ce01000b3151 .emp .emp) (.node1 0x7901d41000007900100834895 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3d623ab3d72390020000001343003d73d60200221cf3 .emp .emp) .emp)
    .emp)))))) (.node1 0xc009900b00a00200000000730000c00b02000a0051 (.node0 (.node0 (.node1
    0x3001eb03101f0020000000143000310300200820195 (.node0 (.node0 .emp (.node1
    0x28416282831630020000000c93002842830200821195 .emp .emp)) (.node0 (.node0 (.node1
    0x389016338a01600200000000e30038a38902000a1a51 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0
    .emp (.node1 0x4e41c40010000000fb3000004e40100062480 .emp .emp)) (.node0 .emp (.node1
    0x55d06010000055d01000b2a51 (.node1 0x72016d1000007200100834195 .emp .emp) .emp))) (.node1
    0x16f00120000016f01000a0a51 .emp .emp))) (.node1 0x4302fe04403000200000001f30004404302000a0251
    (.node0 .emp (.node0 (.node0 (.node0 (.node1 0x5de0551000005de01000b3251 .emp .emp) (.node1
    0x7a01e41000007a00100834995 .emp .emp)) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0
    (.node1 0x6df12c1000006df01000b4251 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x49c1d9b49b1d300200000010330049c49b02000a2251 .emp .emp) .emp))))) (.node0 (.node0 (.node0
    (.node1 0xf901020fa01000200000000b3000fa0f902000a0651 .emp .emp) (.node0 (.node0 .emp (.node1
    0x51e02110000051e01000b2651 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x20c0a3b20d0a400200000006930020d20c0200820d95 .emp .emp) (.node0 (.node0 (.node1
    0x61f0cc10000061f01000b3651 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node0
    (.node1 0x4281d314291d300200000010330042942802000a1e51 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x69f09c10000069f01000b3e51 .emp .emp) .emp)) (.node1
    0x2ff06f230006f0020000000483003002ff0200821595 .emp .emp))) (.node1
    0xea08290e90830020000000553000ea0e90200820595 (.node1
    0x12805c112705c00200000003c3001281270200060880 .emp .emp) (.node0 (.node0 (.node1
    0x3fb23453fa2330020000001313003fb3fa0208021cd9 .emp .emp) .emp) (.node0 .emp (.node1
    0x59e09f10000059e01000b2e51 (.node1 0x7621a61000007620100834595 .emp .emp) .emp))))))) (.node0
    (.node0 (.node0 (.node0 (.node0 (.node1 0x1a1101c010000000973000001a10100220bf3 .emp .emp)
    (.node0 .emp (.node0 (.node1 0x6bf10c1000006bf01000b4051 .emp .emp) .emp))) (.node0 .emp (.node0
    (.node1 0x462269e46326a00200000014d30046346202000a2051 .emp .emp) .emp))) (.node0 (.node0
    (.node0 (.node0 (.node1 0x5be0361000005be01000b3051 .emp .emp) (.node1
    0x7821c61000007820100834795 .emp .emp)) .emp) .emp) (.node0 (.node1 0x25e00120000025e01000a1051
    .emp .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp (.node1
    0x4e01aeb4e11af0020000000ef3004e14e002002223f3 .emp .emp)) .emp) (.node0 .emp (.node0 (.node0
    (.node1 0x63f0ec10000063f01000b3851 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp
    (.node1 0x53e04110000053e01000b2851 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0
    .emp (.node1 0x4d70a414d60a40020000000693004d74d60200822395 .emp .emp)) .emp) (.node0 .emp
    (.node0 .emp (.node1 0x57e08110000057e01000b2c51 (.node1 0x74018d1000007400100834395 .emp .emp)
    .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x67f07e10000067f01000b3c51 .emp .emp)
    .emp)) .emp) (.node0 (.node0 (.node1 0x3c21e6a3c31e500200000010b3003c33c202000a1c51 .emp .emp)
    .emp) .emp))) (.node0 (.node1 0x9500cb09600d00200000000930009609502000a0451 .emp (.node0 .emp
    (.node0 .emp (.node0 (.node1 0x6ff14c1000006ff01000b4451 .emp .emp) .emp)))) (.node0 (.node0
    .emp (.node1 0x2d71a082d606000200000003f3002d72d602000a1451 .emp .emp)) (.node0 (.node0 (.node0
    (.node1 0x5fe0751000005fe01000b3451 .emp .emp) .emp) .emp) .emp)))))))) (.node1
    0x100100100000140000000101000a0011 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0xef08dc0100000005b3000000ef01008205d5 (.node0 (.node0 (.node1 0x5a20a31000005a201000b2e91 .emp
    .emp) (.node1 0x7661aa10000076601008345d5 .emp .emp)) .emp) (.node0 (.node1
    0x40324124022410020000001383004034020208021d19 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp
    (.node0 (.node1 0x430266b43126700200000014b30043143002000a1e91 .emp .emp) .emp)) (.node0 (.node0
    .emp (.node0 (.node1 0x6a30a01000006a301000b3e91 .emp .emp) .emp)) (.node1
    0x30600d20000030601008215d5 .emp .emp)))) (.node0 (.node0 (.node1 0x10000120000010001000a0691
    .emp .emp) (.node0 (.node0 .emp (.node1 0x52202510000052201000b2691 .emp .emp)) .emp)) (.node0
    (.node0 (.node1 0x214140b21513f0020000000b73002152140200820dd5 .emp .emp) (.node0 (.node0
    (.node1 0x6230d010000062301000b3691 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x31b00f20000031b01000a1691 .emp .emp))))) (.node0 (.node1
    0x38024903702500200000001830003803702008201d5 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x66301510000066301000b3a91 .emp .emp) .emp)) (.node1
    0x28b16b628c16a0020000000cd30028c28b02008211d5 .emp .emp)) (.node0 (.node0 (.node1
    0x391221839005d00200000003d30039139002000a1a91 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56106410000056101000b2a91 (.node1 0x72417110000072401008341d5 .emp .emp)
    .emp))) (.node1 0x176015b17701600200000000e30017717602000a0a91 .emp (.node0 (.node1
    0x48e00e20000048e01008221d5 .emp .emp) .emp)))) (.node1
    0x4b036b04c03700200000002330004c04b02000a0291 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5b30201000005b30101032fa6 .emp .emp) .emp) .emp) .emp) (.node0 (.node0 (.node0 (.node1
    0x5e20591000005e201000b3291 .emp .emp) (.node1 0x7a41e81000007a401008349d5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6e31301000006e301000b4291 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x4a21dce4a304500200000002d3004a34a202000a2291 (.node1
    0x65700910000065701008339d5 .emp .emp) .emp) .emp)))))) (.node1
    0x1200000100000000030000001201000a0091 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1
    0x2df1a562de0680020000000433002df2de02000a1491 .emp .emp))) (.node1
    0x9c00100100000140000009c01000a0491 .emp (.node0 .emp (.node0 .emp (.node0 (.node1
    0x70315010000070301000b4491 .emp .emp) .emp))))) (.node0 (.node0 .emp (.node0 .emp (.node0 .emp
    (.node1 0x58208510000058201000b2c91 (.node1 0x74419110000074401008343d5 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68308210000068301000b3c91 .emp .emp) .emp)) .emp)
    (.node1 0x1bf0d371be0d400200000007e3001bf1be0208020b19 .emp .emp)))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x1a910f11a810f00200000009f3001a91a80200220c33 .emp .emp) (.node0 .emp (.node0
    (.node1 0x6c31101000006c301000b4091 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x46a1e514691e500200000010b30046a46902000a2091 .emp .emp) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x5c203a1000005c201000b3091 .emp .emp) (.node1 0x7851c910000078501008347d5 .emp
    .emp)) .emp) .emp) (.node0 (.node1 0x265015b26601600200000000e30026626502000a1091 .emp .emp)
    .emp))) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node0 (.node1 0x6430f010000064301000b3891
    .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp (.node1 0x54204510000054201000b2891
    (.node1 0x7041511000007040100833fd5 .emp .emp) .emp)) .emp)))))) (.node0 (.node0 (.node0 (.node0
    (.node0 (.node0 .emp (.node0 (.node1 0x3dd244e3de24500200000013b3003de3dd0200221d33 .emp .emp)
    .emp)) (.node1 0x14300100200100240000014301008208d5 (.node0 (.node0 (.node1
    0x5d204a1000005d201000b3191 .emp .emp) (.node1 0x7941d810000079401008348d5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x35d01020000035d01008218d5 .emp .emp) .emp) (.node0 .emp
    (.node0 (.node1 0x6d31201000006d301000b4191 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x4860b814870b800200000007430048748602000a2191 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp
    (.node0 .emp (.node0 (.node1 0x71416110000071401008340d5 .emp .emp) .emp))) (.node1
    0x15902ab15a02b00200000001b30015a15902000a0991 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x37320db3720b000200000007130037337202000a1991 .emp .emp) .emp) .emp) (.node0 .emp (.node0
    (.node0 (.node1 0x65310010000065301000b3991 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x1dd109b1dc10a00200000009c3001dd1dc0208020c19 .emp .emp) .emp) (.node0 (.node0
    .emp (.node0 (.node1 0x69309210000069301000b3d91 .emp .emp) .emp)) .emp)) (.node1
    0xb506de0b606e0020000000473000b60b502008204d5 (.node0 (.node0 (.node0 .emp (.node1
    0x75a19e10000075a01000747c0 .emp .emp)) (.node1 0x50600910000050601008324d5 .emp .emp)) .emp)
    (.node0 .emp (.node0 .emp (.node1 0x59209510000059201000b2d91 .emp .emp))))) (.node0 (.node0
    (.node0 .emp (.node0 (.node0 (.node1 0x6130c010000061301000b3591 .emp .emp) .emp) .emp)) .emp)
    (.node1 0xcc08090cb0810020000000543000cc0cb02000a0591 (.node0 (.node0 .emp (.node1
    0x51101410000051101000b2591 .emp .emp)) .emp) .emp)))) (.node0 (.node0 (.node1 0x8401c0 (.node1
    0x77047307604700200000002f3000770760200220333 (.node0 (.node0 (.node1
    0x338014133701400200000000d30033833702000a1791 .emp .emp) .emp) .emp) (.node0 (.node1
    0x2320010020010024000002320100820ed5 .emp .emp) (.node0 (.node0 (.node1
    0x6330e010000063301000b3791 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x11e090911d09100200000005e30011e11d02000a0791 .emp .emp) (.node0 (.node0 .emp (.node1
    0x53203510000053201000b2791 .emp .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5b20ac1000005b201000b2f91 .emp .emp) (.node1 0x7761ba10000077601008346d5 .emp .emp)) .emp)
    .emp) (.node0 (.node1 0x24802ab24902b00200000001b30024924802000a0f91 .emp .emp) .emp)) (.node0
    (.node0 .emp (.node0 (.node1 0x44e1dd00100000010630000044e01000a1f91 .emp .emp) .emp)) (.node1
    0x18a0d9b18b0da00200000008130018b18a0200220b33 (.node0 .emp (.node0 (.node1
    0x6b30a91000006b301000b3f91 .emp .emp) .emp)) .emp)))) (.node0 (.node0 (.node1
    0x69056b06a05700200000003830006a06902000a0391 (.node0 (.node0 .emp (.node1
    0x4bf05314be0530020000000363004bf4be02000a2391 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6f31401000006f301000b4391 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2c019082bf04f0020000000343002c02bf02000a1391 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f20691000005f201000b3391 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x67302610000067301000b3b91 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3ae1d9b3ad1d30020000001033003ae3ad02000a1b91 .emp .emp) .emp) (.node1
    0x2ea1c332eb1c30020000000fa3002eb2ea02000615c0 .emp .emp))) (.node0 (.node0 .emp (.node0 .emp
    (.node1 0x57107410000057101000b2b91 (.node1 0x73418110000073401008342d5 .emp .emp) .emp)))
    .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x19a0f251990f100200000008f30019a1990200220bb3 .emp .emp) (.node0 .emp (.node0 (.node1
    0x6bb1081000006bb01000b4011 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x45c264945b26500200000014a30045c45b02000a2011 .emp .emp) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x5ba0321000005ba01000b3011 .emp .emp) (.node1 0x77e1c210000077e0100834755 .emp
    .emp)) .emp) .emp) (.node0 (.node1 0x2570c072560b300200000007230025725602000a1011 .emp .emp)
    .emp))) (.node0 (.node1 0x8505e108405e00200000003e30008508402002203b3 .emp (.node0 .emp (.node0
    (.node0 (.node1 0x63b0e810000063b01000b3811 .emp .emp) .emp) .emp))) (.node0 .emp (.node0
    (.node0 .emp (.node1 0x53a03d10000053a01000b2811 .emp .emp)) .emp)))) (.node0 (.node0 (.node0
    (.node0 (.node0 .emp (.node1 0x4cf284e4d02850020000001583004d04cf0200822355 .emp .emp)) .emp)
    (.node0 .emp (.node0 .emp (.node1 0x57a07d10000057a01000b2c11 (.node1
    0x73c18910000073c0100834355 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x67b07910000067b01000b3c11 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3bb1dfb3ba1e00020000001083003bb3ba02000a1c11 .emp .emp) .emp) .emp))) (.node0 (.node0 .emp
    (.node0 .emp (.node0 .emp (.node0 (.node1 0x6fb1481000006fb01000b4411 .emp .emp) .emp))))
    (.node0 (.node0 (.node1 0x1f80a900100000006d3000001f80100060e40 .emp .emp) (.node1
    0x2cf19b72ce19a0020000000e53002cf2ce02000a1411 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5fa0711000005fa01000b3411 .emp .emp) .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0
    (.node1 0xda098b0db0990020000000623000db0da02000a0611 .emp .emp) (.node0 (.node0 .emp (.node1
    0x51901c10000051901000b2611 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x2050092000002050100820d55 .emp .emp) (.node0 (.node0 (.node1 0x61b0c810000061b01000b3611 .emp
    .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node1
    0x1ec127b1ed1280020000000ac3001ed1ec0208020c99 .emp .emp) (.node0 (.node1
    0x4221d334231d300200000010330042342202000a1e11 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x69b00110000069b01000b3e11 .emp .emp) .emp)) (.node1
    0x2f71b9a2f81b80020000000f43002f82f70200821555 .emp .emp))) (.node1
    0xe307930e207900200000004f3000e30e20200820555 (.node0 (.node0 .emp (.node1
    0x50e01110000050e0100832555 .emp .emp)) .emp) (.node0 (.node0 (.node1
    0x3f3227b3f222800200000012b3003f33f20208021c99 .emp .emp) .emp) (.node0 .emp (.node1
    0x59a09b10000059a01000b2e11 (.node1 0x75e1a210000075e0100834555 .emp .emp) .emp)))))) (.node1
    0x290022000000290100820155 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x3ed25853ec0590020000000393003ed3ec0200221db3 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5da0521000005da01000b3211 .emp .emp) (.node1 0x79c1e010000079c0100834955 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x36c20bb36d20c00200000011f30036d36c0200821955 .emp .emp)
    .emp) (.node0 .emp (.node0 (.node1 0x6db1281000006db01000b4211 .emp .emp) .emp))) (.node0 .emp
    (.node0 (.node1 0x49400f20000049401000a2211 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x55905c10000055901000b2a11 (.node1 0x71c16910000071c0100834155 .emp .emp)
    .emp))) (.node1 0x1680c071670b300200000007230016816702000a0a11 .emp .emp)) (.node0 (.node0
    (.node0 (.node1 0x38221bb38321a00200000012630038338202000a1a11 .emp .emp) .emp) (.node1 0xc1440
    .emp .emp)) (.node0 (.node1 0x27d15e327c15e0020000000c630027d27c0200821155 .emp .emp) .emp))))))
    (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1
    0x4b127894b02790020000001513004b14b002000a2311 (.node1 0x65f01110000065f0100833a55 .emp .emp)
    .emp)) .emp) (.node0 .emp (.node0 .emp (.node0 (.node1 0x6eb1381000006eb01000b4311 .emp .emp)
    .emp)))) (.node0 (.node0 .emp (.node1 0x2b118852b01890020000000dd3002b12b002000a1311 .emp .emp))
    (.node0 (.node0 (.node0 (.node1 0x5ea0611000005ea01000b3311 .emp .emp) .emp) .emp) .emp)))
    (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x66b01d10000066b01000b3b11 .emp .emp)
    .emp)) (.node1 0x29b178829a1790020000000d530029b29a0200821255 .emp .emp)) (.node0 (.node0
    (.node1 0x39e1d3339f1d300200000010330039f39e02000a1b11 .emp .emp) .emp) .emp)) (.node0 (.node0
    .emp (.node0 .emp (.node1 0x56906c10000056901000b2b11 (.node1 0x72c17910000072c0100834255 .emp
    .emp) .emp))) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5aa0a71000005aa01000b2f11 .emp .emp) (.node1 0x76e1b210000076e0100834655 .emp .emp)) .emp)
    (.node0 (.node1 0x410252b4112530020000001423004114100208021d99 .emp .emp) .emp)) (.node0 (.node1
    0x2390b2b2380b300200000007230023923802000a0f11 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x43f26e943e03900200000002530043f43e02000a1f11 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x6ab0051000006ab01000b3f11 .emp .emp) .emp)) (.node1
    0x31500e2000003150100821655 .emp .emp)))) (.node0 (.node0 (.node1 0x10f00720000010f01000a0711
    .emp .emp) (.node0 (.node0 .emp (.node1 0x52a02d10000052a01000b2711 .emp .emp)) .emp)) (.node0
    (.node0 (.node1 0x2230acb2240ad00200000006f3002242230200820e55 .emp .emp) (.node0 (.node0
    (.node1 0x62b0d810000062b01000b3711 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x32b1daa32a1d300200000010330032b32a02000a1711 .emp .emp)))))) (.node0 (.node1
    0x20013901f01400200000000d30002001f02000a0111 (.node0 (.node0 (.node0 .emp (.node0 (.node0
    (.node1 0x6050b210000060501002334b3 .emp .emp) .emp) (.node1 0x54a04d10000054a01000b2911 (.node1
    0x70c15910000070c0100834055 .emp .emp) .emp))) (.node1
    0x14a0b2b1490b300200000007230014a14902000a0911 .emp .emp)) (.node0 .emp (.node0 .emp (.node0
    (.node0 (.node1 0x64b0f810000064b01000b3911 .emp .emp) .emp) (.node0 (.node1
    0x7520af10000075201002344b3 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1
    0x1b812e51b912d0020000000af3001b91b80200220cb3 (.node1
    0x34f1f5534e1f400200000011330034f34e0200821855 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6cb1181000006cb01000b4111 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x479274947821300200000012230047947802000a2111 .emp .emp) .emp))) (.node0 (.node1
    0x1350a3b1360a40020000000693001361350200820855 (.node0 (.node0 (.node1
    0x5ca0421000005ca01000b3111 .emp .emp) (.node1 0x78c1d010000078c0100834855 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3cf22983ce22a00200000012c3003cf3ce0200221cb3 .emp .emp) .emp)
    .emp)))) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node0 (.node1
    0x60b0b810000060b01000b3511 .emp .emp) .emp) .emp)) .emp) (.node1
    0xaa02ab0ab02b00200000001b3000ab0aa02000a0511 (.node0 (.node0 .emp (.node1
    0x50100410000050101000b2511 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x4ee1c1e4ef1c20020000000f93004ef4ee0200822455 .emp .emp)) .emp) (.node0 .emp (.node0
    .emp (.node1 0x58a08d10000058a01000b2d11 (.node1 0x74c19910000074c0100834455 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68b08a10000068b01000b3d11 .emp .emp) .emp)) .emp)
    (.node1 0x1cd0ebb1ce0ec00200000008c3001ce1cd0208020b99 .emp .emp)))))))))
noncomputable def slotTbl_RR : NatTbl :=
    (.node0 (.node0 (.node0 (.node1 0x8007c0100000000530000000801000a0031 (.node0 (.node0 (.node1
    0x2d01b102c01b00200000001230002d02c0200820175 (.node0 (.node0 .emp (.node1
    0x27f15fe2801600020000000c730028027f0200821175 .emp .emp)) (.node0 (.node0 (.node1
    0x38600121c00612740000038601000a1a31 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp
    (.node1 0x4e21c334e31c30020000000fa3004e34e20200062460 .emp .emp)) (.node0 .emp (.node1
    0x55b05e10000055b01000b2a31 (.node1 0x71e16b10000071e0100834175 .emp .emp) .emp))) (.node1
    0x16b0c3b16c0c400200000007830016c16b02000a0a31 .emp .emp))) (.node1
    0x4102e304002e00200000001e30004104002000a0231 (.node0 (.node0 .emp (.node0 (.node1
    0x3f025fb3f12600020000001483003f13f00200221dd3 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5dc0541000005dc01000b3231 .emp .emp) (.node1 0x79e1e210000079e0100834975 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6dd12a1000006dd01000b4231 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x4971d314981d300200000010330049849702000a2231 .emp .emp)
    .emp))))) (.node0 (.node0 (.node0 (.node1 0xde00eb0df00f00200000000a3000df0de02000a0631 .emp
    .emp) (.node0 (.node0 .emp (.node1 0x51b01e10000051b01000b2631 .emp .emp)) .emp)) (.node0
    (.node0 (.node1 0x2090a012080a00020000000673002092080200820d75 .emp .emp) (.node0 (.node0
    (.node1 0x61d0ca10000061d01000b3631 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0
    (.node1 0x1f013051f112f0020000000b03001f11f00208020cb9 .emp .emp) .emp) (.node0 (.node0 .emp
    (.node0 (.node1 0x69d09a10000069d01000b3e31 .emp .emp) .emp)) (.node1
    0x2fb1bd72fc1bc0020000000f63002fc2fb0200821575 .emp .emp))) (.node1
    0xe507ce0e607d0020000000513000e60e50200820575 .emp (.node0 (.node0 (.node1
    0x3f722b83f622c00200000012d3003f73f60208021cb9 .emp .emp) .emp) (.node0 .emp (.node1
    0x59c09d10000059c01000b2e31 (.node1 0x7601a41000007600100834575 .emp .emp) .emp))))))) (.node0
    (.node0 (.node0 (.node0 (.node0 (.node1 0x19d0fab19e0f900200000009330019e19d0200220bd3 .emp
    .emp) (.node0 .emp (.node0 (.node1 0x6bd10a1000006bd01000b4031 .emp .emp) .emp))) (.node0 .emp
    (.node0 (.node1 0x460014245f01400200000000d30046045f02000a2031 .emp .emp) .emp))) (.node0
    (.node0 (.node0 (.node0 (.node1 0x5bc0341000005bc01000b3031 .emp .emp) (.node1
    0x7801c41000007800100834775 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x25a0c3b25b0c400200000007830025b25a02000a1031 .emp .emp) .emp))) (.node0 (.node1
    0x88065b08906600200000004230008908802002203d3 (.node0 (.node0 .emp (.node1
    0x4de1ac0010000000ed3000004de01002223d3 .emp .emp)) .emp) (.node0 .emp (.node0 (.node0 (.node1
    0x63d0ea10000063d01000b3831 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp (.node1
    0x53c03f10000053c01000b2831 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x4d30162000004d30100822375 .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node1
    0x57c07f10000057c01000b2c31 (.node1 0x73e18b10000073e0100834375 .emp .emp) .emp)))) (.node0
    (.node1 0x12400104200202b40000012401002207d3 (.node0 .emp (.node0 (.node1
    0x67d07c10000067d01000b3c31 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3bf1e183be1e20020000001093003bf3be02000a1c31 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x91008109200800200000000630009209102000a0431 .emp (.node0 .emp (.node0 .emp (.node0 (.node1
    0x6fd14a1000006fd01000b4431 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2d219eb2d319f0020000000e73002d32d202000a1431 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5fc0731000005fc01000b3431 .emp .emp) .emp) .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0
    (.node0 (.node0 (.node1 0x1d20f451d10f30020000000903001d21d10208020bb9 .emp .emp) .emp) (.node0
    (.node0 .emp (.node0 (.node1 0x68d08c10000068d01000b3d31 .emp .emp) .emp)) .emp)) (.node1
    0xac0002000000ac0100820475 (.node0 (.node0 .emp (.node1 0x4f200d2000004f20100822475 .emp .emp))
    .emp) (.node0 .emp (.node0 .emp (.node1 0x58c08f10000058c01000b2d31 (.node1
    0x74e19b10000074e0100834475 .emp .emp) .emp))))) (.node0 (.node0 (.node0 .emp (.node0 (.node0
    (.node1 0x60d0ba10000060d01000b3531 .emp .emp) .emp) .emp)) (.node0 .emp (.node0 (.node1
    0x4721ac0010000000ed30000047201002220d3 .emp .emp) .emp))) (.node1
    0xc000810c10080020000000063000c10c002000a0531 (.node0 (.node0 .emp (.node1
    0x50300610000050301000b2531 .emp .emp)) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node0 (.node1 0x6070b410000060701002334d3 .emp .emp) .emp) (.node1
    0x54c04f10000054c01000b2931 (.node1 0x70e15b10000070e0100834075 .emp .emp) .emp))) (.node1
    0x14d008114e00800200000000630014e14d02000a0931 .emp (.node1
    0x2e61ac0010000000ed3000002e601002214d3 .emp .emp))) (.node0 .emp (.node0 .emp (.node0 (.node0
    (.node1 0x64d0fa10000064d01000b3931 .emp .emp) .emp) (.node0 (.node1 0x7540b110000075401002344d3
    .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x1f300104200202b4000001f30100220cd3
    (.node1 0x3521f9b3531f80020000001153003533520200821875 .emp .emp) .emp) (.node0 .emp (.node0
    (.node1 0x6cd11a1000006cd01000b4131 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x47c00d247d00d00200000000930047d47c02000a2131 .emp .emp) .emp))) (.node0 (.node1
    0x1390a7c0100000006b3000001390100820875 (.node0 (.node0 (.node1 0x5cc0441000005cc01000b3131 .emp
    .emp) (.node1 0x78e1d210000078e0100834875 .emp .emp)) .emp) .emp) (.node0 (.node0 (.node1
    0x3d323253d22310020000001303003d33d20200221cd3 .emp .emp) .emp) .emp))))) (.node0 (.node0
    (.node0 (.node1 0x5f00a305e00a00200000000730005f05e02000a0331 (.node0 (.node0 .emp (.node1
    0x4b500a24b400a0020000000073004b54b402000a2331 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node0 (.node1 0x6ed13a1000006ed01000b4331 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2b518db2b418c0020000000df3002b52b402000a1331 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5ec0631000005ec01000b3331 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x66d01f10000066d01000b3b31 .emp .emp) .emp)) (.node1
    0x29e17da29f17c0020000000d730029f29e0200821275 .emp .emp)) (.node0 (.node0 (.node1
    0x3a11d4e3a21d50020000001043003a23a102000a1b31 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56b06e10000056b01000b2b31 (.node1 0x72e17b10000072e0100834275 .emp .emp)
    .emp))) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5ac0061000005ac01000b2f31 .emp .emp) (.node1 0x7701b41000007700100834675 .emp .emp)) .emp)
    (.node0 (.node1 0x41525a54142590020000001453004154140208021db9 .emp .emp) .emp)) (.node0 (.node1
    0x23c008123d00800200000000630023d23c02000a0f31 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x442270b44327100200000015030044344202000a1f31 .emp .emp) .emp)) (.node0 (.node0 .emp
    (.node0 (.node1 0x6ad0a61000006ad01000b3f31 .emp .emp) .emp)) (.node1
    0x3171d1b3181d20020000001023003183170200821675 .emp .emp)))) (.node0 (.node0 (.node1
    0x11307e111207e00200000005230011311202000a0731 .emp (.node1
    0x2aa04100100000002a3000002aa01002212d3 .emp .emp)) (.node0 (.node0 .emp (.node1
    0x52c02f10000052c01000b2731 .emp .emp)) (.node0 (.node1 0xc2160 .emp .emp) .emp))) (.node0
    (.node0 (.node1 0x22814d522714c0020000000bd3002282270200820e75 .emp .emp) (.node0 (.node0
    (.node1 0x62d0da10000062d01000b3731 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x32e1d3232f1d300200000010330032f32e02000a1731 .emp .emp)))))))) (.node0 (.node0 (.node0 (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node0 .emp (.node1 0x57307610000057301000b2bb1 (.node1
    0x73618310000073601008342f5 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x67502810000067501000b3bb1 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3b21d9b3b11d30020000001033003b23b102000a1bb1 .emp .emp) .emp) (.node1
    0x2ec1c40010000000fb3000002ec01000615e0 .emp .emp)))) (.node0 (.node1
    0x6d05d106c05d00200000003d30006d06c02000a03b1 (.node0 (.node0 .emp (.node1
    0x4c228cb4c31910020000000e13004c34c202000a23b1 .emp .emp)) .emp) (.node0 (.node0 (.node1
    0x39b1d0c0100000010130000039b0100821af5 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6f51421000006f501000b43b1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2c3192a2c41910020000000e13002c42c302000a13b1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f406b1000005f401000b33b1 .emp .emp) .emp) .emp) .emp)))) (.node0 (.node0 (.node1
    0x7904ae07a04b00200000003130007a0790200220353 (.node0 (.node0 (.node1
    0x33b1e3b33c1e400200000010a30033c33b02000a17b1 .emp .emp) .emp) .emp) (.node0 .emp (.node0
    (.node0 (.node1 0x6350e210000063501000b37b1 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x121098b12209900200000006230012212102000a07b1 .emp .emp) (.node0 (.node0 .emp (.node1
    0x53403710000053401000b27b1 .emp .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5b402c1000005b401000b2fb1 .emp .emp) (.node1 0x7781bc10000077801008346f5 .emp .emp)) .emp)
    .emp) (.node0 (.node1 0x24c0be524d0bd00200000007630024d24c02000a0fb1 .emp .emp) .emp)) (.node0
    (.node0 .emp (.node0 (.node1 0x451014145001400200000000d30045145002000a1fb1 .emp .emp) .emp))
    (.node1 0x18e00a20000018e0100220b53 (.node0 .emp (.node0 (.node1 0x6b50ab1000006b501000b3fb1
    .emp .emp) .emp)) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x3e10122000003e10100221d53 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5d404c1000005d401000b31b1 .emp .emp) (.node1 0x7961da10000079601008348f5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x361201136020100200000011a30036136002008218f5 .emp .emp)
    .emp) (.node0 .emp (.node0 (.node1 0x6d51221000006d501000b41b1 .emp .emp) .emp))) (.node0 .emp
    (.node0 (.node1 0x48a00eb48b00f00200000000a30048b48a02000a21b1 .emp .emp) .emp)))) (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x55305610000055301000b29b1 (.node1
    0x71616310000071601008340f5 .emp .emp) .emp))) (.node1
    0x15d0be515e0bd00200000007630015e15d02000a09b1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x377210b37621100200000012130037737602000a19b1 .emp .emp) .emp) .emp) (.node0 .emp (.node0
    (.node0 (.node1 0x65510210000065501000b39b1 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x1e111011e01100020000000a03001e11e00208020c39 .emp .emp) .emp) (.node0 (.node0
    .emp (.node0 (.node1 0x69509410000069501000b3db1 .emp .emp) .emp)) .emp)) (.node1
    0xba07090b90710020000000493000ba0b902008204f5 (.node0 (.node0 .emp (.node1
    0x50800b10000050801008324f5 .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node1
    0x59409710000059401000b2db1 .emp .emp))))) (.node0 (.node0 (.node0 (.node1
    0x1f909c21fa09c0020000000643001fa1f90200820cf5 .emp .emp) (.node0 (.node0 (.node1
    0x6150c210000061501000b35b1 .emp .emp) .emp) .emp)) .emp) (.node1
    0xcf088b0d00890020000000583000d00cf02000a05b1 (.node0 (.node0 .emp (.node1
    0x51301610000051301000b25b1 .emp .emp)) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0
    (.node1 0xf309290f209300200000005f3000f30f202008205f5 (.node0 (.node0 (.node1
    0x5a40021000005a401000b2eb1 .emp .emp) (.node1 0x7681ac10000076801008345f5 .emp .emp)) .emp)
    (.node0 (.node1 0x405246e40624700200000013c3004064050208021d39 .emp .emp) .emp)) .emp) (.node0
    (.node0 .emp (.node0 (.node1 0x43400126800914c40000043401000a1eb1 .emp .emp) .emp)) (.node0
    (.node0 .emp (.node0 (.node1 0x6a50a21000006a501000b3eb1 .emp .emp) .emp)) (.node1
    0x3091c7130a1c70020000000fd30030a30902008215f5 .emp .emp)))) (.node0 (.node0 (.node1
    0x10300d110400d00200000000930010410302000a06b1 .emp (.node0 (.node1
    0x41f1d0c0100000010130000041f0100821df5 .emp .emp) .emp)) (.node0 (.node0 .emp (.node1
    0x52402710000052401000b26b1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x2180a7c0100000006b3000002180100820df5 .emp .emp) (.node0 (.node0 (.node1
    0x6250d210000062501000b36b1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x31e1d3131f1d300200000010330031f31e02000a16b1 .emp .emp))))) (.node0 (.node1
    0x3b028b03c02900200000001a30003c03b02008201f5 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x66501710000066501000b3ab1 .emp .emp) .emp)) (.node1
    0x28f16ea29016f0020000000cf30029028f02008211f5 .emp .emp)) (.node0 (.node0 (.node1
    0x394222a39502b00200000001b30039539402000a1ab1 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56306610000056301000b2ab1 (.node1 0x72617310000072601008341f5 .emp .emp)
    .emp))) (.node1 0x17b0c7517a00f00200000000a30017b17a02000a0ab1 .emp (.node0 (.node1
    0x4901d1b4911d200200000010230049149002008221f5 .emp .emp) .emp)))) (.node1
    0x4f039104e03900200000002530004f04e02000a02b1 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5e405b1000005e401000b32b1 .emp .emp) (.node1 0x7a61ea1000007a601008349f5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6e51321000006e501000b42b1 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x4a51dec010000001073000004a501000a22b1 (.node1
    0x65900b10000065901008339f5 .emp .emp) .emp) .emp)))))) (.node1
    0x1500100100000140000001501000a00b1 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1
    0x2e21a9a2e31a80020000000eb3002e32e202000a14b1 .emp .emp))) (.node1
    0x9f00830a00080020000000063000a009f02000a04b1 .emp .emp)) (.node0 (.node1
    0x8c00020000008c01008203f5 .emp (.node0 .emp (.node0 .emp (.node1 0x58408710000058401000b2cb1
    (.node1 0x74619310000074601008343f5 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0
    (.node1 0x68508410000068501000b3cb1 .emp .emp) .emp)) .emp) (.node1
    0x1c20dbb1c30dc0020000000823001c31c20208020b39 .emp .emp)))) (.node0 (.node0 (.node0 (.node0
    (.node1 0x1ac115b1ad1160020000000a33001ad1ac0200220c53 .emp .emp) (.node0 .emp (.node0 (.node1
    0x6c51121000006c501000b40b1 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x46d26fb46e1e700200000010c30046e46d02000a20b1 .emp .emp) .emp))) (.node0 (.node1
    0x12a09c212b09c00200000006430012b12a02008207f5 (.node0 (.node0 (.node1
    0x5c403c1000005c401000b30b1 .emp .emp) (.node1 0x7871cb10000078701008347f5 .emp .emp)) .emp)
    .emp) (.node0 (.node1 0x26a0c7526900f00200000000a30026a26902000a10b1 .emp .emp) .emp))) (.node0
    (.node0 .emp (.node0 .emp (.node0 (.node0 (.node1 0x6450f210000064501000b38b1 .emp .emp) .emp)
    .emp))) (.node0 .emp (.node0 (.node0 .emp (.node1 0x54404710000054401000b28b1 (.node1
    0x7061531000007060100833ff5 .emp .emp) .emp)) .emp)))))))) (.node0 (.node0 (.node0 (.node0
    (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1
    0x4ac273b4ad1e900200000010d3004ad4ac02000a22f1 (.node1 0x65d00f10000065d0100833a35 .emp .emp)
    .emp)) .emp) (.node0 .emp (.node0 .emp (.node0 (.node1 0x6e91361000006e901000b42f1 .emp .emp)
    .emp)))) (.node0 .emp (.node0 (.node0 (.node0 (.node1 0x5e805f1000005e801000b32f1 .emp .emp)
    .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1
    0x3451ed00100000010f3000003450101021806 .emp .emp) (.node0 (.node1 0x66901b10000066901000b3af1
    .emp .emp) .emp)) (.node1 0x296175b2971760020000000d33002972960200821235 .emp .emp)) .emp)
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x56706a10000056701000b2af1 (.node1
    0x72a17710000072a0100834235 .emp .emp) .emp))) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0
    (.node0 (.node1 0x5a80a51000005a801000b2ef1 .emp .emp) (.node1 0x76c1b010000076c0100834635 .emp
    .emp)) .emp) (.node0 (.node1 0x40d24d140c24d00200000014030040d40c0208021d79 .emp .emp) .emp))
    (.node0 (.node1 0x235007c0100000000530000023501000a0ef1 .emp .emp) (.node0 (.node1
    0x47126b00100000014e30000047101004a2064 .emp .emp) .emp))) (.node0 (.node0 .emp (.node0 (.node1
    0x43a26ce43b26d00200000014f30043b43a02000a1ef1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0
    (.node1 0x6a90031000006a901000b3ef1 .emp .emp) .emp)) (.node1
    0x3121cd53111cc0020000000ff3003123110200821635 .emp .emp)))) (.node0 (.node0 (.node1
    0x10b076210c07600200000004c30010c10b02000a06f1 .emp .emp) (.node0 (.node0 .emp (.node1
    0x52802b10000052801000b26f1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x2200a8121f0a800200000006c30022021f0200820e35 .emp .emp) (.node0 (.node0 (.node1
    0x6290d610000062901000b36f1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1
    0x3271d9b3261d300200000010330032732602000a16f1 .emp .emp)))))) (.node0 (.node1
    0x1b011e01c01200200000000c30001c01b02000a00f1 (.node0 (.node0 (.node0 .emp (.node0 (.node0
    (.node1 0x6030b01000006030100233493 .emp .emp) .emp) (.node1 0x54804b10000054801000b28f1 (.node1
    0x70a15710000070a0100834035 .emp .emp) .emp))) (.node1 0x146007c0100000000530000014601000a08f1
    .emp .emp)) (.node0 .emp (.node0 .emp (.node0 (.node0 (.node1 0x6490f610000064901000b38f1 .emp
    .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node1
    0x1b4125b1b51260020000000ab3001b51b40200220c93 (.node1
    0x34b1f0834a1f100200000011130034b34a0200821835 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6c91161000006c901000b40f1 .emp .emp) .emp))) .emp) (.node0 (.node1
    0x1320a011310a00020000000673001321310200820835 (.node0 (.node0 (.node1
    0x5c80401000005c801000b30f1 .emp .emp) (.node1 0x78a1ce10000078a0100834835 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3cb225b3ca22600200000012a3003cb3ca0200221c93 .emp .emp) .emp)
    .emp)))) (.node0 (.node0 .emp (.node1 0xa701390a601400200000000d3000a70a602000a04f1 (.node0
    (.node0 .emp (.node1 0x4ff0021000004ff01000b24f1 .emp .emp)) .emp) .emp)) (.node0 (.node0
    (.node0 (.node0 .emp (.node1 0x4eb06f24ec06f0020000000483004ec4eb0200822435 .emp .emp)) .emp)
    (.node0 .emp (.node0 .emp (.node1 0x58808b10000058801000b2cf1 (.node1
    0x74a19710000074a0100834435 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x68908810000068901000b3cf1 .emp .emp) .emp)) .emp) (.node1
    0x1ca0e411c90e40020000000883001ca1c90208020b79 .emp .emp)))))) (.node0 (.node0 (.node0 (.node0
    (.node0 (.node1 0xd709090d609100200000005e3000d70d602000a05f1 .emp .emp) (.node0 (.node0 .emp
    (.node1 0x51701a10000051701000b25f1 .emp .emp)) .emp)) (.node0 (.node0 (.node1
    0x201137b2021380020000000b43002022010200820d35 .emp .emp) (.node0 (.node0 (.node1
    0x6190c610000061901000b35f1 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node1
    0x1e912051e811f0020000000a83001e91e80208020c79 .emp .emp) (.node0 (.node1
    0x41b1dec0100000010730000041b01000a1df1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1
    0x69909810000069901000b3df1 .emp .emp) .emp)) (.node1
    0x2f40a212f30a20020000000683002f42f30200821535 .emp .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node1 0x75b19f10000075b0100074820 .emp .emp)) (.node1 0x50c00f10000050c0100832535 .emp .emp))
    .emp) (.node0 .emp (.node0 .emp (.node1 0x59809910000059801000b2df1 (.node1
    0x75c1a010000075c0100834535 .emp .emp) .emp)))))) (.node1
    0x25017202601700200000000f3000260250200820135 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x3e8250b3e92510020000001413003e93e80200221d93 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node1
    0x5d80501000005d801000b31f1 .emp .emp) (.node1 0x79a1de10000079a0100834935 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 (.node0 (.node1 0x369208536820700200000011d3003693680200821935 .emp .emp)
    .emp) (.node0 .emp (.node0 (.node1 0x6d91261000006d901000b41f1 .emp .emp) .emp))) .emp)) (.node0
    (.node0 (.node0 .emp (.node0 .emp (.node1 0x55705a10000055701000b29f1 (.node1
    0x71a16710000071a0100834135 .emp .emp) .emp))) (.node1
    0x163003e16400400200000000330016416302000a09f1 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x37f217537e21600200000012430037f37e02000a19f1 .emp .emp) .emp) .emp) (.node0 (.node1
    0x27915bb27815a0020000000c43002792780200821135 .emp .emp) .emp))))) (.node0 (.node0 (.node0
    (.node0 (.node0 (.node0 .emp (.node1 0x4cd09d24cc09d0020000000653004cd4cc0200822335 .emp .emp))
    .emp) (.node0 .emp (.node0 .emp (.node1 0x57807b10000057801000b2bf1 (.node1
    0x73a18710000073a0100834335 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x67907710000067901000b3bf1 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1
    0x3b81dd0010000001063000003b801000a1bf1 .emp .emp) .emp) .emp))) (.node0 (.node0 .emp (.node0
    .emp (.node0 .emp (.node0 (.node1 0x6f91461000006f901000b43f1 .emp .emp) .emp)))) (.node0
    (.node0 .emp (.node1 0x2cb198a2cc1990020000000e43002cc2cb02000a13f1 .emp .emp)) (.node0 (.node0
    (.node0 (.node1 0x5f806f1000005f801000b33f1 .emp .emp) .emp) .emp) .emp)))) (.node0 (.node0
    (.node1 0x81058b0820590020000000393000820810200220393 (.node0 (.node0 (.node1
    0x3431ecb3441eb00200000010e30034434302000a17f1 .emp .emp) .emp) .emp) (.node0 .emp (.node0
    (.node0 (.node1 0x6390e610000063901000b37f1 .emp .emp) .emp) .emp))) (.node0 .emp (.node0
    (.node0 .emp (.node1 0x53803b10000053801000b27f1 .emp .emp)) .emp))) (.node0 (.node0 (.node0
    (.node0 (.node0 (.node1 0x5b80301000005b801000b2ff1 .emp .emp) (.node1
    0x77c1c010000077c0100834735 .emp .emp)) .emp) .emp) (.node0 (.node1
    0x252003e25300400200000000330025325202000a0ff1 .emp .emp) .emp)) (.node0 .emp (.node1
    0x1950e9b1960ea00200000008b3001961950200220b93 (.node0 .emp (.node0 (.node1
    0x6b91061000006b901000b3ff1 .emp .emp) .emp)) .emp))))))) (.node0 (.node0 (.node1
    0xd00cb00e00d00200000000930000e00d02000a0071 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1
    0x2da1a2a2db1a10020000000e83002db2da02000a1471 .emp .emp))) (.node1
    0x9900000100000000030000009901000a0471 .emp (.node0 .emp (.node0 .emp (.node0 (.node1
    0x70114e10000070101000b4471 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 .emp (.node1
    0x4da28db4db13a0020000000b53004db4da02008223b5 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x58008310000058001000b2c71 (.node1 0x74218f10000074201008343b5 .emp .emp) .emp))))
    (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x68108010000068101000b3c71 .emp .emp) .emp)) .emp)
    (.node1 0x1ba0cc21bb0cc00200000007a3001bb1ba0208020af9 (.node0 (.node1
    0x3c61ea73c71e900200000010d3003c73c602000a1c71 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0
    (.node0 (.node1 0x1a5107b1a410800200000009b3001a51a40200220c13 .emp .emp) (.node0 .emp (.node0
    (.node1 0x6c110e1000006c101000b4071 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x46601420000046601000a2071 .emp .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1
    0x5c00381000005c001000b3071 .emp .emp) (.node1 0x7841c810000078401008347b5 .emp .emp)) .emp)
    .emp) (.node0 (.node1 0x26100d126200d00200000000930026226102000a1071 .emp .emp) .emp))) (.node0
    (.node0 .emp (.node0 .emp (.node0 (.node0 (.node1 0x6410ee10000064101000b3871 .emp .emp) .emp)
    .emp))) (.node0 .emp (.node0 (.node0 .emp (.node1 0x54004310000054001000b2871 .emp .emp))
    .emp))))) (.node0 (.node0 (.node1 0x34022c0100000001630000003401008201b5 (.node0 (.node0 (.node0
    .emp (.node0 (.node1 0x66101310000066101000b3a71 .emp .emp) .emp)) (.node1
    0x287167a2881660020000000cb30028828702008211b5 .emp .emp)) (.node0 (.node0 (.node1
    0x38c21fe38d22000200000012930038d38c02000a1a71 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x55f06210000055f01000b2a71 (.node1 0x72216f10000072201008341b5 .emp .emp)
    .emp))) (.node1 0x17200d117300d00200000000930017317202000a0a71 .emp .emp))) (.node1
    0x48032904703300200000002130004804702000a0271 (.node0 .emp (.node0 (.node0 (.node0 (.node1
    0x5e00571000005e001000b3271 .emp .emp) (.node1 0x7a21e61000007a201008349b5 .emp .emp)) .emp)
    .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x6e112e1000006e101000b4271 .emp .emp)
    .emp))) (.node0 .emp (.node0 (.node1 0x49f1d324a01d30020000001033004a049f02000a2271 .emp .emp)
    .emp))))) (.node0 (.node0 (.node0 (.node1 0xfc003e0fd0040020000000033000fd0fc02000a0671 .emp
    .emp) (.node0 (.node0 .emp (.node1 0x52002310000052001000b2671 .emp .emp)) .emp)) (.node0
    (.node0 (.node1 0x21113d521013c0020000000b63002112100200820db5 .emp .emp) (.node0 (.node0
    (.node1 0x6210ce10000062101000b3671 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x42d033142c03300200000002130042d42c02000a1e71 .emp .emp) .emp)) (.node0 (.node0
    .emp (.node0 (.node1 0x6a109e1000006a101000b3e71 .emp .emp) .emp)) (.node1
    0x3021c1e3031c20020000000f930030330202008215b5 .emp .emp))) (.node1
    0xed08ab0ee08b0020000000593000ee0ed02008205b5 .emp (.node0 (.node0 (.node1
    0x3fe23cb3ff23b0020000001353003ff3fe0208021cf9 .emp .emp) .emp) (.node0 .emp (.node1
    0x5a00a11000005a001000b2e71 (.node1 0x7641a810000076401008345b5 .emp .emp) .emp)))))))) (.node0
    (.node0 (.node0 (.node0 (.node1 0x59043e05a04400200000002c30005a0590200220313 (.node0 (.node0
    (.node1 0x3341dec0100000010730000033401000a1771 .emp .emp) .emp) .emp) (.node0 (.node1
    0x22f15452301530020000000c030023022f0200820eb5 .emp .emp) (.node0 (.node0 (.node1
    0x6310de10000063101000b3771 .emp .emp) .emp) .emp))) (.node0 (.node1
    0x11a08cc0100000005a30000011a01000a0771 .emp .emp) (.node0 (.node0 .emp (.node1
    0x53003310000053001000b2771 .emp .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x5b00aa1000005b001000b2f71 .emp .emp) (.node1 0x7741b810000077401008346b5 .emp .emp)) .emp)
    .emp) (.node0 (.node1 0x2450b952440b800200000007430024524402000a0f71 .emp .emp) .emp)) (.node0
    (.node0 .emp (.node0 (.node1 0x44b0011db00410540000044b01000a1f71 .emp .emp) .emp)) (.node1
    0x1870d171860d200200000007d3001871860200220b13 (.node0 .emp (.node0 (.node1
    0x6b10071000006b101000b3f71 .emp .emp) .emp)) .emp)))) (.node0 (.node0 (.node1
    0x6604e906504f00200000003430006606502000a0371 (.node0 (.node0 .emp (.node1
    0x4bb0152000004bb01000a2371 .emp .emp)) .emp) (.node0 .emp (.node0 .emp (.node0 (.node1
    0x6f113e1000006f101000b4371 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1
    0x2bb048e2bc0490020000000303002bc2bb02000a1371 .emp .emp)) (.node0 (.node0 (.node0 (.node1
    0x5f00671000005f001000b3371 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 (.node1 0x67102410000067101000b3b71 .emp .emp) .emp)) (.node1
    0x2a6185a2a71840020000000db3002a72a602008212b5 .emp .emp)) (.node0 (.node0 (.node1
    0x3aa1d873a91d30020000001033003aa3a902000a1b71 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x56f07210000056f01000b2b71 (.node1 0x73217f10000073201008342b5 .emp .emp)
    .emp))) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1
    0x1d9102c010000000983000001d90108020bf9 .emp .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1
    0x69109010000069101000b3d71 .emp .emp) .emp)) .emp)) (.node1
    0xb206c30b306c0020000000463000b30b202008204b5 (.node0 (.node0 .emp (.node1
    0x4f91c9b4fa1ca0020000000fe3004fa4f902008224b5 .emp .emp)) .emp) (.node0 .emp (.node0 .emp
    (.node1 0x59009310000059001000b2d71 .emp .emp))))) (.node0 (.node0 (.node0 .emp (.node0 (.node0
    (.node1 0x6110be10000061101000b3571 .emp .emp) .emp) .emp)) .emp) (.node1
    0xc707ae0c807b0020000000503000c80c702000a0571 .emp .emp))) (.node0 (.node0 (.node0 (.node0 .emp
    (.node0 .emp (.node1 0x55005310000055001000b2971 (.node1 0x71215f10000071201008340b5 .emp .emp)
    .emp))) (.node1 0x1560b951550b800200000007430015615502000a0971 .emp .emp)) (.node0 .emp (.node0
    .emp (.node0 (.node0 (.node1 0x6510fe10000065101000b3971 .emp .emp) .emp) (.node0 (.node1
    0x7580b51000007580100234513 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1
    0x3591fde35a1fe00200000011830035a35902008218b5 .emp .emp) .emp) (.node0 .emp (.node0 (.node1
    0x6d111e1000006d101000b4171 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1
    0x48301120000048301000a2171 .emp .emp) .emp))) (.node0 (.node1
    0x1400aeb1410af00200000007030014114002008208b5 (.node0 (.node0 (.node1
    0x5d00481000005d001000b3171 .emp .emp) (.node1 0x7921d610000079201008348b5 .emp .emp)) .emp)
    .emp) (.node0 (.node0 (.node1 0x3db04723da04700200000002f3003db3da0200221d13 .emp .emp) .emp)
    .emp)))))))))
noncomputable def slotTbl : NatTbl :=
    (.node0 (.node1 0x100000000030000000001000a0001 slotTbl_LL slotTbl_LR) (.node0 slotTbl_RL
    slotTbl_RR))
set_option linter.style.longLine false in
noncomputable def cEdgeListTbl : NatTbl :=
    (.node0 (.node1 0xe40e302 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0
    .emp (.node0 (.node0 (.node1 0x3df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d122922822712 .emp
    .emp) .emp) .emp))) (.node0 (.node1 0x10f01 (.node0 (.node0 .emp (.node1 0x4104003f03 .emp
    .emp)) .emp) (.node0 (.node0 (.node1 0x32420602 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp
    (.node1 0x1c81c71c61c51c41c31c21c11c01bf0a .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x14401
    (.node0 (.node0 (.node1 0x25525425325225125024f24e24d1e01df1de0c .emp .emp) .emp) .emp) (.node0
    (.node1 0x14f14e14d03 .emp .emp) .emp)) (.node0 (.node1
    0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp .emp) .emp)) (.node0 (.node0
    .emp (.node0 (.node1 0x17101 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x2101 .emp
    .emp) .emp)) (.node1 0x19519419319219119018f18e18d18c18b18a18918818718618518418318218115 .emp
    .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1
    0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532332232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120058 .emp .emp) .emp)) (.node1 0x14f14e14d03 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x34f34e34d34c34b34a34934834720f20e20d0c .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x4104003f03 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x17101 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x3c53c43c33c222505 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1 0x16f01 .emp .emp) .emp) .emp) (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp .emp)) (.node0 .emp (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp (.node0 (.node1 0x48224602 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp) .emp)) (.node0 .emp (.node1 0x34f34e34d34c34b34a34934834720f20e20d0c .emp .emp)))) (.node0 (.node0 (.node1 0x12f12e12d03 .emp (.node0 (.node1 0x2b01 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1 0x1ba01 .emp .emp) .emp) (.node0 .emp (.node1 0x34f34e34d34c34b34a34934834720f20e20d0c .emp .emp))))) (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 (.node0 (.node0 .emp (.node1 0x1bb01 .emp .emp)) (.node0 (.node0 (.node1 0x3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e022f22e22d22c22b22a23 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1be1bd1bc03 .emp (.node0 (.node1 0x2101 .emp .emp) .emp)))) (.node1 0x10f01 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x2b01 .emp .emp) .emp)))))) (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x17201 .emp .emp))) (.node1 0xce0cd0cc03 .emp .emp)) (.node0 .emp (.node0 .emp (.node1 0x1b901 .emp .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x16716616503 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x4104003f03 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1be1bd1bc03 .emp .emp) .emp))) .emp)))) (.node1 0xce0cd0cc03 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1be1bd1bc03 .emp .emp) .emp) .emp) (.node0 (.node0 (.node0 .emp (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp)) .emp) .emp)) (.node0 .emp (.node1 0x10f01 .emp .emp))) (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 (.node0 (.node0 .emp (.node1 0x16f01 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x15e15c02 (.node1 0x2be2bd2bc26f26e26d26c26b26a2692682672662651e61e510 .emp .emp) .emp) (.node0 (.node1 0x2b01 .emp .emp) .emp)) (.node0 .emp (.node0 (.node1 0x800700500400305 .emp .emp) .emp))) (.node0 (.node1 0x9b09a09909809709609509409309209109008f0d .emp .emp) (.node0 (.node0 (.node1 0x2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce1f81f71f612 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d (.node0 (.node0 .emp (.node1 0x800700500400305 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1b701 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x17f17e17d17c17b17a1791781771760a .emp .emp)) (.node0 (.node0 (.node1 0x37f21602 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d122922822712 .emp .emp) .emp)) (.node0 (.node1 0x16f01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp) .emp)) (.node0 .emp (.node1 0x2fa1ff02 .emp .emp)))) (.node0 (.node0 (.node1 0x12f12e12d03 .emp .emp) .emp) (.node0 (.node0 (.node1 0x17517417303 .emp .emp) .emp) (.node0 .emp (.node1 0x3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e022f22e22d22c22b22a23 .emp .emp))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1b51b402 .emp .emp) .emp) (.node0 (.node0 (.node1 0x32320602 .emp .emp) .emp) (.node0 (.node1 0x800700500400305 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1b901 .emp .emp) .emp))) (.node0 (.node1 0xee0ed0ec03 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp)) .emp) .emp) (.node0 (.node1 0xe40e302 .emp .emp) (.node0 (.node0 (.node1 0x49f49e49d49c49b49a49949849749649549449349249149048f48e48d48c48b48a48948848748648548448348148047f47e47d47b47a47947847747647547447347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a45945845745645545445324c24b24a24924824724624524424324224124058 .emp .emp) .emp) .emp))) (.node0 (.node1 0x10f01 .emp .emp) (.node0 (.node0 .emp (.node1 0x17001 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp .emp) .emp) (.node0 (.node0 (.node1 0x19819719603 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x17101 .emp .emp) (.node0 (.node1 0x3b01 .emp .emp) .emp)) (.node0 .emp (.node1 0x26426326226126025f25e25d25c25b25a2592582561e41e21e111 .emp .emp))) (.node1 0x14401 .emp (.node0 (.node0 (.node1 0x49f49e49d49c49b49a49949849749649549449349249149048f48e48d48c48b48a48948848748648548448348148047f47e47d47b47a47947847747647547447347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a45945845745645545445324c24b24a24924824724624524424324224124058 .emp .emp) .emp) .emp)))) (.node1 0x12f12e12d03 (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d (.node0 (.node0 .emp (.node0 (.node1 0x3c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b422422310 .emp .emp) .emp)) .emp) (.node0 .emp (.node0 .emp (.node0 (.node1 0x3103002f03 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x1b901 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x44944844744644544444344244144043f43e43d43c43b43a43943843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a41941841741641541441341241141040f40e40d40c40b40a4094084074064054044034024014003ff3fe3fd23c23b23a2392382372362352342332322312305a .emp .emp) .emp) .emp) (.node0 (.node1 0x1a501 .emp .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x17f17e17d17c17b17a1791781771760a .emp .emp))) (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x4104003f03 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x26426326226126025f25e25d25c25b25a2592582561e41e21e111 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x16e01 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x19819719603 .emp .emp) .emp))) .emp)) (.node0 (.node0 (.node1 0x9b09a09909809709609509409309209109008f0d (.node0 (.node0 .emp (.node1 0x1c81c71c61c51c41c31c21c11c01bf0a .emp .emp)) (.node0 (.node0 (.node1 0x37f21602 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x19819719603 .emp .emp))) (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xe301 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1be1bd1bc03 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x4104003f03 .emp .emp) .emp)) (.node0 .emp (.node1 0x48224602 .emp .emp))) (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 (.node1 0xee01 .emp .emp) (.node0 (.node0 (.node1 0x2be2bd2bc26f26e26d26c26b26a2692682672662651e61e510 .emp .emp) .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node1 0xe301 (.node0 (.node0 (.node1 0x32420602 .emp .emp) .emp) .emp) (.node0 (.node1 0x17101 .emp .emp) .emp)) (.node0 (.node1 0x9b09a09909809709609509409309209109008f0d .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x17517417303 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp) .emp)) (.node1 0x1b601 .emp .emp)))) (.node0 (.node0 (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d (.node0 (.node0 .emp (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1a501 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x17201 .emp .emp)) (.node0 (.node0 (.node1 0x3b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a622222122011 .emp .emp) .emp) .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1ba01 .emp .emp) .emp) .emp) (.node1 0xce0cd0cc03 (.node0 (.node0 .emp (.node1 0x4104003f03 .emp .emp)) (.node0 (.node1 0x2c02b02 .emp .emp) .emp)) .emp)) (.node0 .emp (.node1 0x14401 .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x17517417303 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x48224602 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp) .emp))) (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp .emp) (.node0 (.node0 (.node1 0x3c53c43c33c222505 .emp .emp) .emp) .emp))))))) (.node1 0xce0cd0cc03 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp .emp) .emp) (.node0 (.node0 (.node1 0x1b901 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x17517417303 .emp .emp) (.node0 (.node1 0x2b01 .emp .emp) .emp)) (.node0 .emp (.node1 0x2c22c12c02bf1f405 .emp .emp))) (.node0 (.node0 (.node0 (.node1 0x2f92f82f72f62f52f42f32f22f12f02ef2ee2ed2ec2eb2ea2e92e82e72e62e52e42e32e22e12e02df2de2dd1fe1fd1fc1fb1fa1f923 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3a53a43a33a23a13a039f39e39d21f21e21d0c .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d122922822712 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x15c01 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce1f81f71f612 .emp .emp) .emp) .emp) (.node0 (.node1 0x1b701 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x800700500400305 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x45245145044f44e44d44c44b44a23f23e23d0c .emp .emp) .emp) .emp))) (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp .emp) (.node0 (.node0 .emp (.node1 0x1bb01 .emp .emp)) (.node0 (.node1 0x15e15d15c03 .emp .emp) .emp)))) (.node0 (.node0 (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 (.node0 (.node0 (.node1 0x2be2bd2bc26f26e26d26c26b26a2692682672662651e61e510 .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x15c01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x800700500400305 .emp .emp) .emp)) (.node1 0x1b01af1ae03 .emp .emp)))))) (.node0 (.node0 (.node1 0x14401 .emp (.node0 (.node0 (.node0 (.node1 0x16c16b02 (.node1 0x49f49e49d49c49b49a49949849749649549449349249149048f48e48d48c48b48a48948848748648548448348148047f47e47d47b47a47947847747647547447347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a45945845745645545445324c24b24a24924824724624524424324224124058 .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0x12f12e12d03 .emp .emp) (.node0 (.node1 0x1ba01 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x800700500400305 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x19819719603 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x34f34e34d34c34b34a34934834720f20e20d0c .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x3b01 .emp .emp) .emp)) (.node0 .emp (.node1 0x3df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d122922822712 .emp .emp)))) (.node0 (.node0 (.node1 0x9b09a09909809709609509409309209109008f0d .emp .emp) .emp) (.node0 (.node0 (.node1 0x16f01 .emp .emp) .emp) (.node0 .emp (.node1 0x3c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b422422310 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x17001 .emp .emp)) .emp) (.node0 .emp (.node1 0x1ba01 .emp .emp))) (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp (.node0 (.node0 .emp (.node0 (.node1 0x2b01 .emp .emp) .emp)) (.node0 .emp (.node0 (.node1 0x2001201101000f00e00d00c00b00a0090b .emp .emp) .emp)))))))))) (.node1 0xe40e302 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1be1bd1bc03 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1b601 .emp .emp) .emp))) (.node0 (.node1 0x10f01 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x8801 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x2fa1ff02 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp .emp) (.node1 0x18001 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp .emp) .emp) (.node0 (.node0 (.node1 0x19519419319219119018f18e18d18c18b18a18918818718618518418318218115 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x16c16b02 .emp .emp) (.node0 (.node1 0x2001201101000f00e00d00c00b00a0090b .emp .emp) .emp)) (.node0 .emp (.node1 0x25525425325225125024f24e24d1e01df1de0c .emp .emp))) (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d .emp .emp))) (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d (.node1 0x9b09a09909809709609509409309209109008f0d (.node0 (.node0 .emp (.node0 (.node1 0x3df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d122922822712 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b422422310 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x1b601 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x2be2bd2bc26f26e26d26c26b26a2692682672662651e61e510 .emp .emp) .emp) .emp) (.node0 (.node1 0x1b801 .emp .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1dd1dc1db1da1d91d81d71d61d51d41d31d21d11d01cf1ce1cd1cc1cb1ca1c915 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3a53a43a33a23a13a039f39e39d21f21e21d0c .emp .emp) .emp)) (.node0 (.node1 0x16e01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp) .emp)) (.node0 .emp (.node1 0x3c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b422422310 .emp .emp)))) (.node0 (.node0 (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d .emp .emp) .emp) (.node0 (.node0 (.node1 0x16716616503 .emp .emp) .emp) (.node0 .emp (.node1 0x3d03cf3ce3cd3cc3cb3ca3c93c83c73c62260c .emp .emp)))))) (.node0 (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d (.node0 (.node0 .emp (.node1 0x16e01 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x17101 (.node1 0x2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce1f81f71f612 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp) .emp))) (.node0 (.node1 0x8e08d08c03 .emp .emp) (.node0 (.node0 (.node1 0x49f49e49d49c49b49a49949849749649549449349249149048f48e48d48c48b48a48948848748648548448348148047f47e47d47b47a47947847747647547447347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a45945845745645545445324c24b24a24924824724624524424324224124058 .emp .emp) .emp) .emp)))) (.node0 (.node1 0xe70e40e303 .emp (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x8801 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1b01af1ae03 .emp .emp))))))) (.node0 (.node0 (.node1 0xe70e40e303 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x48224602 .emp .emp) .emp)) (.node1 0x15e15c02 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120057 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x3103002f03 .emp .emp) .emp)))) (.node0 (.node1 0xe70e40e303 .emp (.node1 0x16c16b02 .emp .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 (.node1 0x16e01 .emp .emp) .emp) .emp) (.node1 0x14401 (.node0 (.node0 .emp (.node1 0x4604504404304205 .emp .emp)) .emp) .emp)) (.node0 .emp (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp .emp)))) (.node0 (.node0 (.node0 (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d (.node0 (.node0 (.node1 0x2c22c12c02bf1f405 .emp .emp) .emp) .emp) (.node0 (.node1 0x15e15c02 .emp .emp) .emp)) (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x16c16b02 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x7e07d07c03 .emp .emp) .emp)) (.node1 0x1b901 .emp .emp)))) (.node0 (.node0 (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 (.node0 (.node0 .emp (.node1 0x3103002f03 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1ad1ac1ab1aa1a91a81a71a61a51a41a31a21a11a019f19e19d19c19b19a19915 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x16d01 .emp .emp)) (.node0 (.node0 (.node1 0x3c53c43c33c222505 .emp .emp) .emp) .emp)) .emp)))) (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x16a16916803 .emp .emp))) (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x4604504404304205 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1b601 (.node0 (.node1 0x2cd2cc2cb2ca2c92c82c72c62c52c42c31f50c .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x16f01 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x3103002f03 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1b01af1ae03 .emp .emp) .emp))) .emp)) (.node0 (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d (.node0 (.node0 .emp (.node1 0x1b31b21b103 .emp .emp)) (.node0 (.node0 (.node1 0x39c39b39a39939839739639539439339239139038f38e38d38c38b38a38938838738638538438338238138037f37e37d37c37b37a37937837737637537437337237137036f36e36d36c36b36a36936836736636536436336236136035f35e35d35c35b35a35935835735635535435335235135021c21b21a2192182172162152142132122112105a .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1b01af1ae03 .emp .emp))) (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x8801 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d .emp .emp) .emp) (.node0 (.node0 (.node1 0x1b51b402 .emp .emp) .emp) (.node0 .emp (.node1 0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532432332232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120059 .emp .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x200100003 .emp .emp) .emp)) (.node0 .emp (.node1 0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120057 .emp .emp))) (.node0 .emp (.node0 (.node0 (.node1 0x3c53c43c33c222505 .emp .emp) .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node1 0xce0cd0cc03 .emp (.node0 (.node0 (.node0 (.node1 0x17517417303 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x4604504404304205 .emp .emp) .emp))) (.node0 (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d .emp .emp) (.node0 (.node1 0x1b51b402 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x16d01 .emp .emp))) (.node1 0x14401 .emp .emp)) (.node0 (.node1 0xe301 (.node0 (.node0 .emp (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x19519419319219119018f18e18d18c18b18a18918818718618518418318218115 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp (.node0 (.node1 0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532332232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120058 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x7e07d07c03 .emp .emp) .emp)) (.node0 .emp (.node1 0x3a53a43a33a23a13a039f39e39d21f21e21d0c .emp .emp)))) (.node0 (.node0 (.node1 0x8e08d08c03 .emp (.node0 (.node1 0x2001201101000f00e00d00c00b00a0090b .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1 0x16e01 .emp .emp) .emp) (.node0 .emp (.node1 0x3a53a43a33a23a13a039f39e39d21f21e21d0c .emp .emp))))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x18001 .emp .emp)) (.node0 (.node0 (.node1 0x3b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a622222122011 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1b51b402 .emp .emp))) (.node1 0xee0ed0ec03 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp) .emp))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x44944844744644544444344244144043f43e43d43c43b43a43943843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a41941841741641541441341241141040f40e40d40c40b40a4094084074064054044034024014003ff3fe3fd23c23b23a2392382372362352342332322312305a .emp .emp) .emp) .emp))) (.node0 (.node1 0xee0ed0ec03 (.node0 (.node0 .emp (.node1 0x4604504404304205 .emp .emp)) .emp) (.node0 (.node0 (.node1 0x2f92f82f72f62f52f42f32f22f12f02ef2ee2ed2ec2eb2ea2e92e82e72e62e52e42e32e22e12e02df2de2dd1fe1fd1fc1fb1fa1f923 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x1b31b21b103 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d (.node0 (.node0 (.node1 0x2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce1f81f71f612 .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x15e15c02 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x200100003 .emp .emp) .emp)) (.node1 0x19819719603 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x34f34e34d34c34b34a34934834720f20e20d0c .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3a53a43a33a23a13a039f39e39d21f21e21d0c .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x4604504404304205 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x15e15c02 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x49f49e49d49c49b49a49949849749649549449349249149048f48e48d48c48b48a48948848748648548448348148047f47e47d47b47a47947847747647547447347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a45945845745645545445324c24b24a24924824724624524424324224124058 .emp .emp) .emp) .emp) (.node0 (.node1 0x1dd1dc1db1da1d91d81d71d61d51d41d31d21d11d01cf1ce1cd1cc1cb1ca1c915 .emp .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x16716616503 .emp .emp) .emp) (.node0 .emp (.node1 0x3d03cf3ce3cd3cc3cb3ca3c93c83c73c62260c .emp .emp))) (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 (.node0 (.node0 (.node1 0x32420602 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x1b601 .emp .emp) .emp) .emp) (.node1 0xee0ed0ec03 .emp .emp)))))) (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d (.node0 (.node0 (.node1 0x8e08d08c03 (.node0 (.node0 .emp (.node1 0x1ad1ac1ab1aa1a91a81a71a61a51a41a31a21a11a019f19e19d19c19b19a19915 .emp .emp)) (.node0 (.node0 (.node1 0x45245145044f44e44d44c44b44a23f23e23d0c .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x19519419319219119018f18e18d18c18b18a18918818718618518418318218115 .emp .emp))) (.node1 0x14401 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x4104003f03 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xe40e302 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1b01af1ae03 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3103002f03 .emp .emp) .emp)) (.node0 .emp (.node1 0x2cd2cc2cb2ca2c92c82c72c62c52c42c31f50c .emp .emp))) (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp (.node0 (.node0 (.node1 0x2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce1f81f71f612 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1ba01 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x8801 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x19519419319219119018f18e18d18c18b18a18918818718618518418318218115 .emp .emp) .emp))) (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d (.node0 (.node0 .emp (.node1 0x2101 .emp .emp)) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x3103002f03 .emp .emp)) .emp) .emp) (.node0 (.node1 0xce0cd0cc03 .emp .emp) (.node0 (.node0 (.node1 0x2f92f82f72f62f52f42f32f22f12f02ef2ee2ed2ec2eb2ea2e92e82e72e62e52e42e32e22e12e02df2de2dd1fe1fd1fc1fb1fa1f923 .emp .emp) .emp) .emp))) (.node0 (.node1 0xee0ed0ec03 .emp .emp) (.node0 (.node0 .emp (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp .emp)) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1b51b402 .emp .emp) .emp) .emp) (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d (.node0 (.node0 .emp (.node1 0x3103002f03 .emp .emp)) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x2101 .emp .emp) .emp))) (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x16716616503 .emp (.node1 0x2fa1ff02 .emp .emp))) .emp) (.node1 0xe80e70e40e304 (.node0 (.node0 (.node1 0x14f14e14d03 (.node1 0x3c53c43c33c222505 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x8801 .emp .emp) .emp))) (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp .emp) (.node0 (.node0 (.node1 0x2be2bd2bc26f26e26d26c26b26a2692682672662651e61e510 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x14401 (.node0 (.node0 .emp (.node1 0x8801 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1b801 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x16a16916803 .emp .emp)) (.node0 (.node0 (.node1 0x39c39b39a39939839739639539439339239139038f38e38d38c38b38a38938838738638538438338238138037f37e37d37c37b37a37937837737637537437337237137036f36e36d36c36b36a36936836736636536436336236136035f35e35d35c35b35a35935835735635535435335235135021c21b21a2192182172162152142132122112105a .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b422422310 .emp .emp) .emp)) (.node0 (.node1 0x16716616503 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x4604504404304205 .emp .emp) .emp)) .emp)) (.node0 (.node0 (.node1 0x8e08d08c03 .emp (.node1 0x15c01 .emp .emp)) .emp) (.node0 (.node0 (.node1 0x16c16b02 .emp .emp) .emp) (.node0 .emp (.node1 0x48224602 .emp .emp))))))))))) (.node0 (.node0 (.node0 (.node1 0xe301 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x10f01 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1b701 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x17f17e17d17c17b17a1791781771760a .emp .emp) .emp) (.node0 .emp (.node1 0x3c53c43c33c222505 .emp .emp))) (.node1 0x9b09a09909809709609509409309209109008f0d (.node0 (.node0 (.node1 0x2fa1ff02 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x39c39b39a39939839739639539439339239139038f38e38d38c38b38a38938838738638538438338238138037f37e37d37c37b37a37937837737637537437337237137036f36e36d36c36b36a36936836736636536436336236136035f35e35d35c35b35a35935835735635535435335235135021c21b21a2192182172162152142132122112105a .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e022f22e22d22c22b22a23 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x1dd1dc1db1da1d91d81d71d61d51d41d31d21d11d01cf1ce1cd1cc1cb1ca1c915 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x25525425325225125024f24e24d1e01df1de0c .emp .emp) .emp) .emp) (.node0 (.node1 0x1b601 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x200100003 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x48224602 .emp .emp) .emp) .emp))) (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp .emp) (.node0 (.node0 .emp (.node1 0x1b51b402 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x8e08d08c03 (.node0 (.node0 (.node1 0x26426326226126025f25e25d25c25b25a2592582561e41e21e111 .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x1dd1dc1db1da1d91d81d71d61d51d41d31d21d11d01cf1ce1cd1cc1cb1ca1c915 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x2001201101000f00e00d00c00b00a0090b .emp .emp) .emp)) (.node1 0x1ad1ac1ab1aa1a91a81a71a61a51a41a31a21a11a019f19e19d19c19b19a19915 .emp .emp)))))) (.node0 (.node0 (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d .emp (.node0 (.node0 (.node0 (.node1 0x16a16916803 (.node1 0x2c22c12c02bf1f405 .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0x14401 .emp .emp) (.node0 (.node1 0x1bb01 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x12f12e12d03 .emp .emp)) (.node0 (.node1 0xce0cd0cc03 (.node0 (.node0 .emp (.node1 0x200100003 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1a501 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp (.node0 (.node1 0x37f21602 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp) .emp)) (.node0 .emp (.node1 0x3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e022f22e22d22c22b22a23 .emp .emp)))) (.node0 (.node0 (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 .emp .emp) .emp) (.node0 (.node0 (.node1 0x17001 .emp .emp) .emp) (.node0 .emp (.node1 0x3b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a622222122011 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x16e01 .emp .emp)) (.node0 (.node0 (.node1 0x3c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b422422310 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1bb01 .emp .emp))) (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x200100003 .emp .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xe40e302 (.node0 (.node0 (.node1 0x45245145044f44e44d44c44b44a23f23e23d0c .emp .emp) .emp) .emp) (.node0 (.node1 0x17201 .emp .emp) .emp)) (.node0 (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 .emp (.node1 0x14f14e14d03 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3d03cf3ce3cd3cc3cb3ca3c93c83c73c62260c .emp .emp) .emp)) (.node0 (.node1 0x17f17e17d17c17b17a1791781771760a .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp) .emp)) (.node1 0x1dd1dc1db1da1d91d81d71d61d51d41d31d21d11d01cf1ce1cd1cc1cb1ca1c915 .emp .emp)))) (.node0 (.node0 (.node1 0x12f12e12d03 (.node0 (.node0 .emp (.node1 0x7e07d07c03 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x19519419319219119018f18e18d18c18b18a18918818718618518418318218115 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x16c16b02 .emp .emp)) (.node0 (.node0 (.node1 0x3a53a43a33a23a13a039f39e39d21f21e21d0c .emp .emp) .emp) .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1bb01 .emp .emp) .emp) .emp) (.node1 0xe301 (.node0 (.node0 .emp (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp)) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x2001201101000f00e00d00c00b00a0090b .emp .emp) .emp))) (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x17f17e17d17c17b17a1791781771760a .emp (.node1 0x2f92f82f72f62f52f42f32f22f12f02ef2ee2ed2ec2eb2ea2e92e82e72e62e52e42e32e22e12e02df2de2dd1fe1fd1fc1fb1fa1f923 .emp .emp))) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x44944844744644544444344244144043f43e43d43c43b43a43943843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a41941841741641541441341241141040f40e40d40c40b40a4094084074064054044034024014003ff3fe3fd23c23b23a2392382372362352342332322312305a .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x7e07d07c03 .emp .emp) .emp))) (.node0 (.node1 0xee0ed0ec03 .emp .emp) (.node0 (.node0 (.node1 0x2cd2cc2cb2ca2c92c82c72c62c52c42c31f50c .emp .emp) .emp) .emp)))))) (.node1 0xee0ed0ec03 (.node0 (.node0 (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 (.node0 (.node0 .emp (.node1 0x1b01af1ae03 .emp .emp)) (.node0 (.node0 (.node1 0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532332232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120058 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x3101 .emp .emp)) .emp) (.node1 0x1a501 .emp .emp))) (.node1 0x12f12e12d03 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x4604504404304205 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d .emp .emp) .emp) (.node0 (.node0 (.node1 0x1c81c71c61c51c41c31c21c11c01bf0a .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp) .emp)) (.node0 .emp (.node1 0x44944844744644544444344244144043f43e43d43c43b43a43943843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a41941841741641541441341241141040f40e40d40c40b40a4094084074064054044034024014003ff3fe3fd23c23b23a2392382372362352342332322312305a .emp .emp))) (.node1 0x8e08d08c03 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp .emp) (.node0 (.node0 (.node1 0x26426326226126025f25e25d25c25b25a2592582561e41e21e111 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x18001 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x7e07d07c03 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1a501 .emp .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x2001201101000f00e00d00c00b00a0090b .emp .emp)) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce1f81f71f612 .emp .emp) .emp) .emp))) (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 .emp .emp) (.node0 (.node0 .emp (.node1 0x16716616503 .emp .emp)) .emp))))))) (.node1 0xe301 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x10f01 .emp (.node0 (.node1 0x44944844744644544444344244144043f43e43d43c43b43a43943843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a41941841741641541441341241141040f40e40d40c40b40a4094084074064054044034024014003ff3fe3fd23c23b23a2392382372362352342332322312305a .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x800700500400305 .emp .emp) .emp)) (.node0 .emp (.node1 0x37f21602 .emp .emp)))) (.node0 (.node0 (.node1 0x14401 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1bb01 .emp .emp) .emp) (.node0 .emp (.node1 0x37f21602 .emp .emp))))) (.node0 (.node1 0xee0ed0ec03 (.node0 (.node0 .emp (.node1 0x1b51b402 .emp .emp)) (.node0 (.node0 (.node1 0x3a53a43a33a23a13a039f39e39d21f21e21d0c .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1c81c71c61c51c41c31c21c11c01bf0a .emp (.node0 (.node1 0x2b01 .emp .emp) .emp)))) (.node1 0x9b09a09909809709609509409309209109008f0d .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x7e07d07c03 .emp .emp) .emp)))))) (.node1 0xe40e302 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x16c16b02 .emp .emp))) (.node1 0xe301 .emp .emp)) (.node0 .emp (.node0 .emp (.node1 0x1b701 .emp .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1c81c71c61c51c41c31c21c11c01bf0a .emp .emp) .emp))) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x45245145044f44e44d44c44b44a23f23e23d0c .emp .emp) .emp)) (.node1 0x15c01 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x37f21602 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x17201 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x3d03cf3ce3cd3cc3cb3ca3c93c83c73c62260c .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1 0x17001 .emp .emp) .emp) .emp) (.node1 0x12f12e12d03 .emp .emp)) (.node0 .emp (.node1 0x8e08d08c03 .emp .emp)))) (.node0 (.node0 (.node1 0xe80e70e40e304 (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d (.node0 (.node0 (.node1 0x49f49e49d49c49b49a49949849749649549449349249149048f48e48d48c48b48a48948848748648548448348148047f47e47d47b47a47947847747647547447347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a45945845745645545445324c24b24a24924824724624524424324224124058 .emp .emp) .emp) .emp) (.node0 (.node1 0x15c01 .emp .emp) .emp)) (.node0 (.node1 0xee0ed0ec03 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x17201 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x2b01 .emp .emp) .emp)) (.node1 0x1b801 .emp .emp)))) (.node0 (.node0 (.node1 0x9b09a09909809709609509409309209109008f0d (.node0 (.node0 .emp (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1b01af1ae03 .emp .emp)) .emp)) (.node0 (.node0 .emp (.node0 (.node0 (.node1 0x3d03cf3ce3cd3cc3cb3ca3c93c83c73c62260c .emp .emp) .emp) (.node1 0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532332232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120058 .emp .emp))) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1b31b21b103 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x200100003 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1b701 .emp .emp) .emp))) (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x7e07d07c03 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x2c22c12c02bf1f405 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 (.node1 0x16701 .emp .emp) (.node1 0x16e01 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp .emp) .emp) (.node0 (.node0 (.node1 0x1a501 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x17201 .emp .emp) (.node0 (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp) .emp)) (.node0 .emp (.node1 0x2dc2db2da2d92d82d72d62d52d42d32d22d12d02cf2ce1f81f71f612 .emp .emp))) (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d .emp (.node0 (.node0 (.node1 0x2c22c12c02bf1f405 .emp .emp) .emp) .emp)))) (.node1 0x14401 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a622222122011 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3d03cf3ce3cd3cc3cb3ca3c93c83c73c62260c .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x3b01 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x1b701 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x2cd2cc2cb2ca2c92c82c72c62c52c42c31f50c .emp .emp) .emp) (.node1 0x15e15d15c03 .emp .emp)) (.node0 (.node1 0x19519419319219119018f18e18d18c18b18a18918818718618518418318218115 .emp .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x200100003 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1b601 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x16716616503 .emp .emp)) (.node0 (.node0 (.node1 0x34634534434334234134033f33e33d33c33b33a33933833733633533433333233133032f32e32d32c32b32a32932832732632532432332232132031f31e31d31c31b31a31931831731631531431331231131030f30e30d30c30b30a3093083073063053043033023013002ff2fe2fd2fc2fb20c20b20a20920820720620520420320220120059 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e022f22e22d22c22b22a23 .emp .emp) .emp)) (.node0 (.node1 0x17001 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x4104003f03 .emp .emp) .emp)) (.node0 .emp (.node1 0x32420602 .emp .emp)))) (.node0 (.node0 (.node1 0x14401 .emp .emp) .emp) (.node0 (.node0 (.node1 0x17f17e17d17c17b17a1791781771760a .emp .emp) .emp) (.node0 .emp (.node1 0x3df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d122922822712 .emp .emp)))))) (.node0 (.node1 0x8e08d08c03 (.node0 (.node0 .emp (.node1 0x17001 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x16d01 (.node1 0x26426326226126025f25e25d25c25b25a2592582561e41e21e111 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x200100003 .emp .emp) .emp))) (.node0 (.node1 0xae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c13 .emp .emp) (.node0 (.node0 (.node1 0x25525425325225125024f24e24d1e01df1de0c .emp .emp) .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x9b09a09909809709609509409309209109008f0d .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x7e07d07c03 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1c81c71c61c51c41c31c21c11c01bf0a .emp .emp))))))))) (.node0 (.node0 (.node0 (.node1 0x10f01 (.node0 (.node0 (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d (.node0 (.node0 .emp (.node1 0x19819719603 .emp .emp)) (.node0 (.node0 (.node1 0x48224602 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x2e02d02c02b02a0290280270260250240230220d .emp .emp)) .emp) (.node1 0x1b801 .emp .emp))) (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d (.node0 (.node0 .emp (.node0 (.node1 0x3d03cf3ce3cd3cc3cb3ca3c93c83c73c62260c .emp .emp) .emp)) .emp) (.node0 .emp (.node0 .emp (.node0 (.node1 0x3e03d03c03b03a0390380370360350340330320d .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp .emp) .emp) (.node0 (.node0 (.node1 0x1ad1ac1ab1aa1a91a81a71a61a51a41a31a21a11a019f19e19d19c19b19a19915 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x16d01 .emp .emp) .emp) (.node0 .emp (.node1 0x2be2bd2bc26f26e26d26c26b26a2692682672662651e61e510 .emp .emp))) (.node1 0x12f12e12d03 .emp (.node0 (.node0 (.node1 0x25525425325225125024f24e24d1e01df1de0c .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1bb01 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1b801 .emp .emp) .emp))) (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 (.node0 (.node0 .emp (.node1 0x2b01 .emp .emp)) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x3b01 .emp .emp)) .emp) .emp) (.node0 (.node1 0xe301 .emp .emp) (.node0 (.node0 (.node1 0x25525425325225125024f24e24d1e01df1de0c .emp .emp) .emp) .emp))) (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp .emp) (.node0 (.node0 .emp (.node1 0x16f01 .emp .emp)) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x1b31b21b103 .emp .emp) .emp) .emp) (.node1 0xe40e302 (.node0 (.node0 .emp (.node1 0x3b01 .emp .emp)) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x2b01 .emp .emp) .emp))) (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp (.node1 0x32420602 .emp .emp))) .emp) (.node0 (.node0 (.node0 (.node1 0x15c01 (.node1 0x2cd2cc2cb2ca2c92c82c72c62c52c42c31f50c .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp) .emp))) (.node0 (.node1 0x10f01 .emp .emp) (.node0 (.node0 (.node1 0x26426326226126025f25e25d25c25b25a2592582561e41e21e111 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d (.node0 (.node0 .emp (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1b901 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x17517417303 .emp .emp)) (.node0 (.node0 (.node1 0x34f34e34d34c34b34a34934834720f20e20d0c .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a622222122011 .emp .emp) .emp)) (.node0 (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x4604504404304205 .emp .emp) .emp)) (.node0 .emp (.node1 0x2f92f82f72f62f52f42f32f22f12f02ef2ee2ed2ec2eb2ea2e92e82e72e62e52e42e32e22e12e02df2de2dd1fe1fd1fc1fb1fa1f923 .emp .emp)))) (.node0 (.node0 (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp (.node1 0x15e15c02 .emp .emp)) (.node0 .emp (.node0 (.node1 0x2b01 .emp .emp) .emp))) (.node0 (.node0 (.node1 0x16a16916803 .emp .emp) .emp) (.node0 .emp (.node1 0x44944844744644544444344244144043f43e43d43c43b43a43943843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a41941841741641541441341241141040f40e40d40c40b40a4094084074064054044034024014003ff3fe3fd23c23b23a2392382372362352342332322312305a .emp .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node0 (.node0 (.node1 0x3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e022f22e22d22c22b22a23 .emp .emp) .emp) (.node1 0x34f20f02 .emp .emp)))) (.node0 (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d (.node0 (.node0 .emp (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp)) .emp) (.node0 (.node0 (.node1 0x2fa1ff02 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x1be1bd1bc03 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x12f12e12d03 (.node0 (.node0 (.node1 0x2f92f82f72f62f52f42f32f22f12f02ef2ee2ed2ec2eb2ea2e92e82e72e62e52e42e32e22e12e02df2de2dd1fe1fd1fc1fb1fa1f923 .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x16d01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp) .emp)) (.node1 0x1a501 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x37f21602 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x39c39b39a39939839739639539439339239139038f38e38d38c38b38a38938838738638538438338238138037f37e37d37c37b37a37937837737637537437337237137036f36e36d36c36b36a36936836736636536436336236136035f35e35d35c35b35a35935835735635535435335235135021c21b21a2192182172162152142132122112105a .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x16d01 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x2c22c12c02bf1f405 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp .emp) .emp) .emp) (.node1 0x8e08d08c03 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x1dd1dc1db1da1d91d81d71d61d51d41d31d21d11d01cf1ce1cd1cc1cb1ca1c915 .emp .emp) .emp) .emp) (.node1 0x9b09a09909809709609509409309209109008f0d .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xee0ed0ec03 .emp (.node0 (.node1 0x45245145044f44e44d44c44b44a23f23e23d0c .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x8801 .emp .emp) .emp)) (.node0 .emp (.node1 0x39c39b39a39939839739639539439339239139038f38e38d38c38b38a38938838738638538438338238138037f37e37d37c37b37a37937837737637537437337237137036f36e36d36c36b36a36936836736636536436336236136035f35e35d35c35b35a35935835735635535435335235135021c21b21a2192182172162152142132122112105a .emp .emp)))) (.node0 (.node0 (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp (.node0 (.node1 0x2101 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1 0x18001 .emp .emp) .emp) (.node0 .emp (.node1 0x39c39b39a39939839739639539439339239139038f38e38d38c38b38a38938838738638538438338238138037f37e37d37c37b37a37937837737637537437337237137036f36e36d36c36b36a36936836736636536436336236136035f35e35d35c35b35a35935835735635535435335235135021c21b21a2192182172162152142132122112105a .emp .emp))))) (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d (.node0 (.node0 .emp (.node1 0x1ba01 .emp .emp)) (.node0 (.node0 (.node1 0x3df3de3dd3dc3db3da3d93d83d73d63d53d43d33d23d122922822712 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1b31b21b103 .emp (.node0 (.node1 0x2001201101000f00e00d00c00b00a0090b .emp .emp) .emp)))) (.node1 0xeb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf1d .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x2101 .emp .emp) .emp)))))) (.node1 0xe301 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x17101 .emp .emp))) (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d .emp .emp)) (.node0 (.node1 0xe40e302 .emp .emp) (.node0 .emp (.node1 0x1b801 .emp .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x17f17e17d17c17b17a1791781771760a .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp) .emp))) (.node0 (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d .emp .emp) (.node0 (.node1 0x1b31b21b103 .emp .emp) .emp))) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x800700500400305 .emp .emp)) .emp) .emp) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x32320602 .emp .emp) .emp) (.node1 0x16f01 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x39c39b39a39939839739639539439339239139038f38e38d38c38b38a38938838738638538438338238138037f37e37d37c37b37a37937837737637537437337237137036f36e36d36c36b36a36936836736636536436336236136035f35e35d35c35b35a35935835735635535435335235135021c21b21a2192182172162152142132122112105a .emp .emp) .emp)) (.node0 (.node1 0x18001 .emp .emp) (.node0 (.node1 0x2c02b02 .emp .emp) .emp))) (.node0 (.node0 .emp (.node0 (.node1 0x3103002f03 .emp .emp) .emp)) (.node0 .emp (.node1 0x3b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a622222122011 .emp .emp)))) (.node0 (.node0 (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d .emp .emp) .emp) (.node0 (.node0 (.node1 0x16416316216116015f15e15d15c15b15a15915815715615515415315215115015 .emp .emp) .emp) (.node0 .emp (.node1 0x3c53c43c33c222505 .emp .emp)))))) (.node0 (.node1 0x12f12e12d03 (.node0 (.node0 .emp (.node1 0x18001 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x17201 (.node1 0x25525425325225125024f24e24d1e01df1de0c .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0x14c14b14a14914814714614514414314214114013f13e13d13c13b13a1391381371361351341331321311301d .emp .emp) (.node0 (.node0 (.node1 0x2c22c12c02bf1f405 .emp .emp) .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x8e08d08c03 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1ad1ac1ab1aa1a91a81a71a61a51a41a31a21a11a019f19e19d19c19b19a19915 .emp .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xee0ed0ec03 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1b801 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x16a16916803 .emp .emp) (.node0 (.node1 0x2101 .emp .emp) .emp)) (.node0 .emp (.node1 0x49f49e49d49c49b49a49949849749649549449349249149048f48e48d48c48b48a48948848748648548448348148047f47e47d47b47a47947847747647547447347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a45945845745645545445324c24b24a24924824724624524424324224124058 .emp .emp))) .emp)) (.node1 0xcb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af1d (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3fc3fb3fa3f93f83f73f63f53f43f33f23f13f03ef3ee3ed3ec3eb3ea3e93e83e73e63e53e43e33e23e13e022f22e22d22c22b22a23 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a622222122011 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x14f14e14d03 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x26426326226126025f25e25d25c25b25a2592582561e41e21e111 .emp .emp) .emp) .emp) (.node0 (.node1 0x1b901 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x32420602 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp (.node1 0x1ba01 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x9b09a09909809709609509409309209109008f0d (.node0 (.node0 (.node1 0x2cd2cc2cb2ca2c92c82c72c62c52c42c31f50c .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x14f14e14d03 .emp .emp) .emp)) (.node0 .emp (.node1 0x1c81c71c61c51c41c31c21c11c01bf0a .emp .emp))))))) (.node0 (.node0 (.node1 0x10e10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc13 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x17517417303 .emp .emp))) (.node1 0xe40e302 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1dd1dc1db1da1d91d81d71d61d51d41d31d21d11d01cf1ce1cd1cc1cb1ca1c915 (.node0 (.node1 0x2be2bd2bc26f26e26d26c26b26a2692682672662651e61e510 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x17001 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x3b01 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1ad1ac1ab1aa1a91a81a71a61a51a41a31a21a11a019f19e19d19c19b19a19915 .emp .emp) .emp))) .emp)) (.node0 (.node0 (.node1 0x10f01 (.node0 (.node0 .emp (.node1 0x1be1bd1bc03 .emp .emp)) (.node0 (.node0 (.node1 0x34f34e34d34c34b34a34934834720f20e20d0c .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1ad1ac1ab1aa1a91a81a71a61a51a41a31a21a11a019f19e19d19c19b19a19915 .emp .emp))) (.node1 0x8e08d08c03 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x6106005f05e05d05b05a0590580570560550540d .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xce0cd0cc03 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1b31b21b103 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x8b08a08908808708608508408308208108007f0d .emp .emp) .emp)) (.node0 .emp (.node1 0x45245145044f44e44d44c44b44a23f23e23d0c .emp .emp))) (.node1 0x9b09a09909809709609509409309209109008f0d .emp (.node0 (.node0 (.node1 0x2cd2cc2cb2ca2c92c82c72c62c52c42c31f50c .emp .emp) .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node1 0xce0cd0cc03 (.node0 (.node0 (.node1 0x2fa1ff02 .emp .emp) .emp) .emp) (.node0 (.node1 0x16d01 .emp .emp) .emp)) (.node0 (.node1 0x10f01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x16a16916803 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x8801 .emp .emp) .emp)) (.node1 0x1b701 .emp .emp)))) (.node0 (.node0 (.node1 0x8e08d08c03 (.node0 (.node0 .emp (.node1 0x3b01 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x19819719603 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x17101 .emp .emp)) (.node0 (.node0 (.node1 0x3c13c03bf3be3bd3bc3bb3ba3b93b83b73b63b53b422422310 .emp .emp) .emp) .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x18001 .emp .emp) .emp) .emp) (.node1 0x12c12b12a12912812712612512412312212112011f11e11d11c11b11a1191181171161151141131121111101d (.node0 (.node0 .emp (.node1 0x5105004f04e04d04c04b04a0490480470b .emp .emp)) .emp) .emp)) (.node0 .emp (.node1 0x12f12e12d03 .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x16a16916803 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x45245145044f44e44d44c44b44a23f23e23d0c .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x3b01 .emp .emp) .emp))) (.node0 (.node1 0xfb0fa0f90f80f70f60f50f40f30f20f10f00ef0d .emp .emp) (.node0 (.node0 (.node1 0x44944844744644544444344244144043f43e43d43c43b43a43943843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a41941841741641541441341241141040f40e40d40c40b40a4094084074064054044034024014003ff3fe3fd23c23b23a2392382372362352342332322312305a .emp .emp) .emp) .emp)))))))))))
set_option linter.style.longLine false in
noncomputable def cEdgeMaskTbl : NatTbl :=
    (.node0 (.node1 0x18000000000000000000000000000000000000000000000000000000000001 (.node0 (.node0
    (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node0 (.node0 (.node1
    0xfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba1 .emp .emp) .emp) .emp))) (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000003a1 (.node0 (.node0 .emp (.node1 0x3800000000000000023a1 .emp .emp)) .emp) (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae5 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x1ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a1 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000343 (.node0 (.node0 (.node1 0x3fe000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a1 .emp .emp) .emp) .emp) (.node0 (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee5 .emp .emp) .emp)) (.node0 (.node1 0x7ffff00000000000000000000000000000000000000000000000000000000000000007a1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x2000000001fa1 .emp .emp) .emp)) (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b43 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x7fffffffeffffffffff800000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d43 .emp .emp) .emp)) (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000008e5 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0xff800000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e5 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x3800000000000000021a1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a1 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a1 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c29 .emp .emp) .emp) .emp) (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000004e5 .emp .emp)) (.node0 .emp (.node1 0x7ffff00000000000000000000000000000000000000005a1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000000000005e5 .emp (.node0 (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d29 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x3eff0000000000000000000001ea1 .emp .emp) .emp)) (.node0 .emp (.node1 0xff800000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e5 .emp .emp)))) (.node0 (.node0 (.node1 0xe00000000000000000000000000000000000000000000000000000000000000000000000000006a1 .emp (.node0 (.node1 0x800000000001de5 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de5 .emp .emp) .emp) (.node0 .emp (.node1 0xff800000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a1 .emp .emp))))) (.node0 (.node1 0x7ffff00000000000000000000000000000000000000000000000000000000000000001e5 (.node0 (.node0 .emp (.node1 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e5 .emp .emp)) (.node0 (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa1 .emp (.node0 (.node1 0x20000000021e5 .emp .emp) .emp)))) (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000002a1 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x8000000000022a1 .emp .emp) .emp)))))) (.node1 0xfffffff8000000000000000000000000000000000000000000000a1 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a1 .emp .emp))) (.node1 0x700000000000000000000000000000000000000000000000000004a1 .emp .emp)) (.node0 .emp (.node0 .emp (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b29 .emp .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c43 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x3800000000000000020a1 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a1 .emp .emp) .emp))) .emp)))) (.node1 0x70000000000000000000000000000000000000000000000000000021 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba9 .emp .emp) .emp) .emp) (.node0 (.node0 (.node0 .emp (.node1 0x7ffc000000002465 .emp .emp)) .emp) .emp)) (.node0 .emp (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000521 .emp .emp))) (.node1 0x7ffff0000000000000000000000000000000000000000121 (.node0 (.node0 .emp (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000921 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc3 (.node1 0x70000000000000000000ffe0000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001865 .emp .emp) .emp) (.node0 (.node1 0x800000000001e36 .emp .emp) .emp)) (.node0 .emp (.node0 (.node1 0x1b82121 .emp .emp) .emp))) (.node0 (.node1 0xfff8000000000000000000000000000000000000865 .emp .emp) (.node0 (.node0 (.node1 0x1fffc00000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc3 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000321 (.node0 (.node0 .emp (.node1 0x1b82321 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001321 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0xffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001265 .emp .emp)) (.node0 (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b21 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0xfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da9 .emp .emp) .emp)) (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f21 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x3ff8000000000000000001f21 .emp .emp) .emp)) (.node0 .emp (.node1 0x400000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001665 .emp .emp)))) (.node0 (.node0 (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000721 .emp .emp) .emp) (.node0 (.node0 (.node1 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e65 .emp .emp) .emp) (.node0 .emp (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001721 .emp .emp))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc3 .emp .emp) .emp) (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a50 .emp .emp) .emp) (.node0 (.node1 0x1b82021 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001021 .emp .emp) .emp))) (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000003c3 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x7ffc000000002365 .emp .emp)) .emp) .emp) (.node0 (.node1 0x180000000000000000000000000000000000000000000000000000000007c3 .emp .emp) (.node0 (.node0 (.node1 0xfffffffbeffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c21 .emp .emp) .emp) .emp))) (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000421 .emp .emp) (.node0 (.node0 .emp (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001421 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000000000000000000000000000621 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d65 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca9 .emp .emp) (.node0 (.node1 0x8000000000000001e21 .emp .emp) .emp)) (.node0 .emp (.node1 0x1fff4000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001565 .emp .emp))) (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000565 .emp (.node0 (.node0 (.node1 0xfffffffbeffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca9 .emp .emp) .emp) .emp)))) (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000165 (.node1 0xfffffff800000000000000000000000000000000000000000000221 (.node0 (.node0 .emp (.node0 (.node1 0x3fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc3 .emp .emp) .emp)) .emp) (.node0 .emp (.node0 .emp (.node0 (.node1 0x38000000000002221 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a21 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x3ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a21 .emp .emp) .emp) .emp) (.node0 (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001165 .emp .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0xffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001461 .emp .emp))) (.node1 0xfff8000000000000000000000000000000000000000000000000000000000000461 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x3800000000000000023a5 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x1fff4000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c61 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c03 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x7ffc000000002061 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001061 .emp .emp) .emp))) .emp)) (.node0 (.node0 (.node1 0xfff80000000000000000000000000000000000001a5 (.node0 (.node0 .emp (.node1 0x1ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a5 .emp .emp)) (.node0 (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a61 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a61 .emp .emp))) (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000261 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x3ff8000000000000000002261 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000661 .emp .emp) .emp) (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da5 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x380000000000000001e61 .emp .emp) .emp)) (.node0 .emp (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a5 .emp .emp))) (.node1 0x7ffff00000000000000000000000000000000000000005a5 (.node1 0x4000000000000000000000000000000000000000000000000000000000000890 .emp .emp) (.node0 (.node0 (.node1 0x70000000000000000000ffe0000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce9 .emp .emp) .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000303 (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001761 .emp .emp) .emp) .emp) (.node0 (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea5 .emp .emp) .emp)) (.node0 (.node1 0xfff8000000000000000000000000000000000000761 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f61 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x3eff0000000000000000000001f61 .emp .emp) .emp)) (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b03 .emp .emp)))) (.node0 (.node0 (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000361 (.node0 (.node0 .emp (.node1 0x7ffc000000002361 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001361 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a5 .emp .emp)) (.node0 (.node0 (.node1 0xfffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b61 .emp .emp) .emp) .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be9 .emp .emp) .emp) .emp) (.node1 0x700000000000000000000000000000000000000000000000000004a5 (.node0 (.node0 .emp (.node1 0x3800000000000000024a5 .emp .emp)) (.node0 (.node1 0x1800000000001ed4 .emp .emp) .emp)) .emp)) (.node0 .emp (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000561 .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000961 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a5 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x7ffc000000002161 .emp .emp) .emp))) (.node0 (.node1 0x7ffff00000000000000000000000000000000000000000000000000000000000000008a5 .emp .emp) (.node0 (.node0 (.node1 0x3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d03 .emp .emp) .emp) .emp))))))) (.node1 0x70000000000000000000000000000000000000000000000000000025 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000000000005e1 .emp .emp) .emp) (.node0 (.node0 (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d25 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c69 .emp .emp) (.node0 (.node1 0x800000000001de1 .emp .emp) .emp)) (.node0 .emp (.node1 0x7800000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525 .emp .emp))) (.node0 (.node0 (.node0 (.node1 0x3ffffffe00000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001983 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d83 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0xfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001925 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e1 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x1fffc00000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e1 .emp .emp) .emp) .emp) (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001125 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x1b82325 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be1 .emp .emp) .emp) .emp))) (.node0 (.node1 0xfff80000000000000000000000000000000000000000000000000000000000003e1 .emp .emp) (.node0 (.node0 .emp (.node1 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e1 .emp .emp)) (.node0 (.node1 0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f6 .emp .emp) .emp)))) (.node0 (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000383 (.node0 (.node0 (.node1 0x70000000000000000000ffe00000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e1 .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x1b81fe1 .emp .emp) .emp)) (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b83 .emp .emp)))))) (.node0 (.node0 (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000e1 .emp (.node0 (.node0 (.node0 (.node1 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c83 (.node1 0xfffffffbeffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001825 .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000825 .emp .emp) (.node0 (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000004e1 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x1b82425 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b69 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0xff800000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d69 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x8000000000000001ee1 .emp .emp) .emp)) (.node0 .emp (.node1 0xfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001625 .emp .emp)))) (.node0 (.node0 (.node1 0xfff80000000000000000000000000000000000006e1 .emp .emp) .emp) (.node0 (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e25 .emp .emp) .emp) (.node0 .emp (.node1 0x3fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016e1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001225 .emp .emp)) .emp) (.node0 .emp (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae1 .emp .emp))) (.node1 0xfff80000000000000000000000000000000000000000000000000000000000002e1 .emp (.node0 (.node0 .emp (.node0 (.node1 0x800000000001ff6 .emp .emp) .emp)) (.node0 .emp (.node0 (.node1 0x10007fe0022e1 .emp .emp) .emp)))))))))) (.node1 0x18000000000000000000000000000000000000000000000000000000000005 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba3 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0xfff800000000000000000000000000000002001 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001 .emp .emp) .emp))) (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000003a3 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x100000000000000000000000000000000002345 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c01 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e30 .emp .emp) (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001401 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000000000000000000000000000601 .emp .emp) .emp) (.node0 (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d45 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c89 .emp .emp) (.node0 (.node1 0x10007fe001e01 .emp .emp) .emp)) (.node0 .emp (.node1 0x3fe000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001545 .emp .emp))) (.node1 0xfffffff800000000000000000000000000000000000000000000545 .emp .emp))) (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000145 (.node1 0xfff8000000000000000000000000000000000000201 (.node0 (.node0 .emp (.node0 (.node1 0xfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da3 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001945 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x7ffc000000002201 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a01 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x70000000000000000000ffe0000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a01 .emp .emp) .emp) .emp) (.node0 (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145 .emp .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0xfff800000000000000000000000000000002301 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001301 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000001245 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d89 .emp .emp) .emp)) (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f01 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x7ffc0000000000001f01 .emp .emp) .emp)) (.node0 .emp (.node1 0x3fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001645 .emp .emp)))) (.node0 (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000701 .emp .emp) .emp) (.node0 (.node0 (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e45 .emp .emp) .emp) (.node0 .emp (.node1 0x1ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001701 .emp .emp)))))) (.node0 (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000101 (.node0 (.node0 .emp (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000901 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca3 (.node1 0x1fffc00000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001845 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0xfff800000000000000000000000000000002101 .emp .emp) .emp))) (.node0 (.node1 0x7000000000000000000000000000000000000845 .emp .emp) (.node0 (.node0 (.node1 0xfffffffbeffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca3 .emp .emp) .emp) .emp)))) (.node0 (.node1 0x98000000000000000000000000000000000000000000000000000000000216 .emp (.node1 0x7ffff0000000000000000000000000000000000000000501 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x100000000000000000000000000000000002445 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b89 .emp .emp))))))) (.node0 (.node0 (.node1 0x98000000000000000000000000000000000000000000000000000000000067 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d23 .emp .emp) .emp)) (.node1 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c5 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x7fffffffe7fffffffff800000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c5 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x38000000000002181 .emp .emp) .emp)))) (.node0 (.node1 0x980000000000000000000000000000000000000000000000000000000003b0 .emp (.node1 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000981 .emp .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c09 .emp .emp) .emp) .emp) (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000004c5 (.node0 (.node0 .emp (.node1 0x7c000000000000000024c5 .emp .emp)) .emp) .emp)) (.node0 .emp (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000581 .emp .emp)))) (.node0 (.node0 (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000323 (.node0 (.node0 (.node1 0x7800000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001781 .emp .emp) .emp) .emp) (.node0 (.node1 0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec5 .emp .emp) .emp)) (.node0 (.node1 0xfffffff80000000000000000000000000000000000000000000000000000781 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f81 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x700000000000000000000000000000001f81 .emp .emp) .emp)) (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b23 .emp .emp)))) (.node0 (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000381 (.node0 (.node0 .emp (.node1 0x38000000000002381 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001381 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c5 .emp .emp)) (.node0 (.node0 (.node1 0x3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b81 .emp .emp) .emp) .emp)) .emp)))) (.node0 (.node1 0xfff8000000000000000000000000000000000000000000000000000000000000081 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001481 .emp .emp))) (.node1 0xfffffff800000000000000000000000000000000000000000000481 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x7c000000000000000023c5 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b09 (.node0 (.node1 0x3ff8000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c81 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c23 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x38000000000002081 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001081 .emp .emp) .emp))) .emp)) (.node0 (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000000000001c5 (.node0 (.node0 .emp (.node1 0xe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c5 .emp .emp)) (.node0 (.node0 (.node1 0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a81 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a81 .emp .emp))) (.node1 0x7ffff0000000000000000000000000000000000000000281 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x100000000000000000000000000000000002281 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000681 .emp .emp) .emp) (.node0 (.node0 (.node1 0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc5 .emp .emp) .emp) (.node0 .emp (.node1 0x7ffffffffffffffffff800000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001681 .emp .emp)))) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x71e81 .emp .emp) .emp)) (.node0 .emp (.node1 0x7fffffffe7fffffffff800000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c5 .emp .emp))) (.node0 .emp (.node0 (.node0 (.node1 0x3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d09 .emp .emp) .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node1 0x700000000000000000000000000000000000000000000000000000c1 .emp (.node0 (.node0 (.node0 (.node1 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c63 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x7c000000000000000020c1 .emp .emp) .emp))) (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000805 .emp .emp) (.node0 (.node1 0x3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c1 .emp .emp) .emp)))) (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c1 .emp .emp))) (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000004c1 .emp .emp)) (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000405 (.node0 (.node0 .emp (.node1 0xfff800000000000000000000000000000002405 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b49 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000000000000000000000000000605 .emp (.node0 (.node1 0x7fffffffeffffffffff800000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d49 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x700000000000000000000000000000001ec1 .emp .emp) .emp)) (.node0 .emp (.node1 0x3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001605 .emp .emp)))) (.node0 (.node0 (.node1 0x70000000000000000000000000000000000006c1 .emp (.node0 (.node1 0x10007fe001e05 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e05 .emp .emp) .emp) (.node0 .emp (.node1 0x3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205 .emp .emp)) (.node0 (.node0 (.node1 0xfffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac1 .emp .emp))) (.node1 0x70000000000000000000000000000000000000000000000000000000000002c1 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0xfff8000000000000000000000000000000022c1 .emp .emp) .emp))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0xfff800000000000000000000000000000002305 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x3ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc1 .emp .emp) .emp) .emp))) (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000003c1 (.node0 (.node0 .emp (.node1 0x7c000000000000000023c1 .emp .emp)) .emp) (.node0 (.node0 (.node1 0x3ffffffe00000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b05 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0xe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c1 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000363 (.node0 (.node0 (.node1 0x1fffc00000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c1 .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x71fc1 .emp .emp) .emp)) (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b63 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0xff800000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d63 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001905 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x7c000000000000000021c1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c1 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0xfffffffbeffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c1 .emp .emp) .emp) .emp) (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105 .emp .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c49 .emp .emp) .emp) (.node0 .emp (.node1 0x1ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001505 .emp .emp))) (.node1 0x7ffff0000000000000000000000000000000000000000505 (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001963 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d05 .emp .emp) .emp) .emp) (.node1 0x70000000000000000000000000000000000000000000000000000000000005c1 .emp .emp)))))) (.node0 (.node1 0xfffffff80000000000000000000000000000000000000000000000000000041 (.node0 (.node0 (.node1 0x7000000000000000000000000000000000000185 (.node0 (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001185 .emp .emp)) (.node0 (.node0 (.node1 0x7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a41 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a41 .emp .emp))) (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000241 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x380000000000000002241 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x18000000000000000000000000000000000000000000000000000000000641 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d85 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x38000000000001e41 .emp .emp) .emp)) (.node0 .emp (.node1 0x3ff8000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001585 .emp .emp))) (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000585 .emp (.node0 (.node0 (.node1 0x1fffc00000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc9 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be3 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x100000000000000000000000000000000002041 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041 .emp .emp) .emp))) (.node0 (.node1 0xfff80000000000000000000000000000000000000000000000000000000000003e3 (.node0 (.node0 .emp (.node1 0x20000000023e3 .emp .emp)) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x38000000000002385 .emp .emp)) .emp) .emp) (.node0 (.node1 0x700000000000000000000000000000000000000000000000000007e3 .emp .emp) (.node0 (.node0 (.node1 0x3ffffffe00000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c41 .emp .emp) .emp) .emp))) (.node0 (.node1 0x7000000000000000000000000000000000000000000000000000000000000441 .emp .emp) (.node0 (.node0 .emp (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000001441 .emp .emp)) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc9 .emp .emp) .emp) .emp) (.node1 0xfffffff800000000000000000000000000000000000000000000485 (.node0 (.node0 .emp (.node1 0x38000000000002485 .emp .emp)) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x20000000020e3 .emp .emp) .emp))) (.node1 0xfffffff800000000000000000000000000000000000000000000541 .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000941 .emp (.node1 0x4000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e3 .emp .emp))) .emp) (.node1 0x1980000000000000000000000000000000000000000000000000000000002b4 (.node0 (.node0 (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce3 (.node1 0x3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001885 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x100000000000000000000000000000000002141 .emp .emp) .emp))) (.node0 (.node1 0xfffffff80000000000000000000000000000000000000000000000000000885 .emp .emp) (.node0 (.node0 (.node1 0x70000000000000000000ffe0000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce3 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000341 (.node0 (.node0 .emp (.node1 0x100000000000000000000000000000000002341 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001341 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001285 .emp .emp)) (.node0 (.node0 (.node1 0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b41 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x3fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc9 .emp .emp) .emp)) (.node0 (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f41 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x7c00000000000000001f41 .emp .emp) .emp)) .emp)) (.node0 (.node0 (.node1 0x7000000000000000000000000000000000000741 .emp (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e3 .emp .emp)) .emp) (.node0 (.node0 (.node1 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e85 .emp .emp) .emp) (.node0 .emp (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001741 .emp .emp))))))))))) (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000015 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000005d1 .emp .emp) .emp) (.node0 (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d15 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0xffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c59 .emp .emp) .emp) (.node0 .emp (.node1 0x3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001515 .emp .emp))) (.node1 0xfff8000000000000000000000000000000000000515 (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001973 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d73 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001915 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x3ffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d1 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x3fe000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d1 .emp .emp) .emp) .emp) (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001115 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x72315 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bd1 .emp .emp) .emp) .emp))) (.node0 (.node1 0x7ffff00000000000000000000000000000000000000000000000000000000000000003d1 .emp .emp) (.node0 (.node0 .emp (.node1 0x3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d1 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0x7000000000000000000000000000000000000373 (.node0 (.node0 (.node1 0x1fff40000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d1 .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x10007fe001fd1 .emp .emp) .emp)) (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b73 .emp .emp)))))) (.node0 (.node0 (.node1 0x1fffffff0000000000000000000000000000000000000000000000000000000000000000000000d1 .emp (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c73 (.node1 0x7800000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001815 .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000815 .emp .emp) (.node0 (.node1 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0xe00000000000000000000000000000000000000000000000000000000000000000000000000004d1 .emp .emp)) (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000415 (.node0 (.node0 .emp (.node1 0x72415 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b59 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node1 0xfff8000000000000000000000000000000000000000000000000000000000000615 .emp (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d59 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x7ffc000000001ed1 .emp .emp) .emp)) (.node0 .emp (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001615 .emp .emp)))) (.node0 (.node0 (.node1 0x7ffff00000000000000000000000000000000000000006d1 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e15 .emp .emp) .emp) (.node0 .emp (.node1 0xfffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001215 .emp .emp)) (.node0 (.node0 (.node1 0x3fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad1 .emp .emp))) (.node1 0x7ffff00000000000000000000000000000000000000000000000000000000000000002d1 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x722d1 .emp .emp) .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x180000000000000000000000000000000000000000000000000000000002f3 (.node0 (.node0 (.node1 0x7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001751 .emp .emp) .emp) .emp) (.node0 (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e95 .emp .emp) .emp)) (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000751 .emp (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000012f3 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x1ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd9 .emp .emp) .emp)) (.node0 (.node1 0xffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f51 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x3ff8000000000000000001f51 .emp .emp) .emp)) (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af3 .emp .emp)))) (.node0 (.node0 (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000351 (.node0 (.node0 .emp (.node1 0x700000000000000000000000000000002351 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001351 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001295 .emp .emp)) (.node0 (.node0 (.node1 0x3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b51 .emp .emp) .emp) .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd9 .emp .emp) .emp) .emp) (.node1 0x8000000000000000000000000000000000000000000000000000000000495 (.node0 (.node0 .emp (.node1 0x7ffc0000000000002495 .emp .emp)) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x10007fe0020f3 .emp .emp) .emp))) (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000551 .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0xffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000951 .emp (.node1 0x3ffffffe00000000000000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f3 .emp .emp))) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x3ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001895 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x700000000000000000000000000000002151 .emp .emp) .emp))) (.node0 (.node1 0x7000000000000000000000000000000000000000000000000000000000000895 .emp .emp) (.node0 (.node0 (.node1 0x3ff8000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf3 .emp .emp) .emp) .emp)))))) (.node1 0x7000000000000000000000000000000000000000000000000000000000000051 (.node0 (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000195 (.node0 (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001195 .emp .emp)) (.node0 (.node0 (.node1 0x7fffffffeffffffffff800000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a51 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x20000000000002480 .emp .emp)) .emp) (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a51 .emp .emp))) (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000251 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x7c00000000000000002251 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000651 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d95 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x7ffc0000000000001e51 .emp .emp) .emp)) (.node0 .emp (.node1 0x3ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001595 .emp .emp))) (.node1 0x7000000000000000000000000000000000000595 (.node1 0xfffffff80000000000000000000000000000000000000000000000000000880 .emp .emp) (.node0 (.node0 (.node1 0x1fff4000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd9 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf3 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x700000000000000000000000000000002051 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001051 .emp .emp) .emp))) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x10007fe0023f3 .emp .emp)) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x7ffc0000000000002395 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x1fffc00000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c51 .emp .emp) .emp) .emp))) (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000000000000000000000000000451 .emp .emp) (.node0 (.node0 .emp (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001451 .emp .emp)) .emp))))))) (.node1 0x8000000000000000000000000000000000000000000000000000000000011 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000005d5 .emp (.node0 (.node1 0x3ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d19 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x1b81e91 .emp .emp) .emp)) (.node0 .emp (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015d5 .emp .emp)))) (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000691 .emp .emp) .emp) (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd5 .emp .emp) .emp) (.node0 .emp (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001691 .emp .emp))))) (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000001d5 (.node0 (.node0 .emp (.node1 0x3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d5 .emp .emp)) (.node0 (.node0 (.node1 0x3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a91 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x1ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a91 .emp (.node0 (.node1 0x8000000000021d5 .emp .emp) .emp)))) (.node1 0xfff8000000000000000000000000000000000000291 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x700000000000000000000000000000002291 .emp .emp) .emp)))))) (.node1 0x18000000000000000000000000000000000000000000000000000000000091 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001491 .emp .emp))) (.node1 0x8000000000000000000000000000000000000000000000000000000000491 .emp .emp)) (.node0 .emp (.node0 .emp (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b19 .emp .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000c33 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x7ffc0000000000002091 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001091 .emp .emp) .emp))) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d33 .emp .emp) .emp)) (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d5 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d5 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x7ffc0000000000002191 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x1ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001991 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c19 .emp .emp) .emp) .emp) (.node1 0xe00000000000000000000000000000000000000000000000000000000000000000000000000004d5 .emp .emp)) (.node0 .emp (.node1 0x7000000000000000000000000000000000000591 .emp .emp)))) (.node0 (.node0 (.node1 0x1980000000000000000000000000000000000000000000000000000000001c0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000333 (.node0 (.node0 (.node1 0xfffffffbeffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001791 .emp .emp) .emp) .emp) (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed5 .emp .emp) .emp)) (.node0 (.node1 0x7000000000000000000000000000000000000000000000000000000000000791 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f91 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x800000000001f91 .emp .emp) .emp)) (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b33 .emp .emp)))) (.node0 (.node0 (.node1 0xfff8000000000000000000000000000000000000391 (.node0 (.node0 .emp (.node1 0x7ffc0000000000002391 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001391 .emp .emp)) .emp)) (.node0 (.node0 .emp (.node0 (.node0 (.node1 0x1ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b91 .emp .emp) .emp) (.node1 0x7fffffffeffffffffff800000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c0 .emp .emp))) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb3 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x72011 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001011 .emp .emp) .emp))) (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000000000003b3 .emp .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x700000000000000000000000000000002355 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x7800000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c11 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40 .emp .emp) (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001411 .emp .emp)) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0xfff8000000000000000000000000000000000000000000000000000000000000611 .emp .emp) .emp) (.node0 (.node0 (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d55 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c99 .emp .emp) (.node0 (.node1 0x7ffc000000001e11 .emp .emp) .emp)) (.node0 .emp (.node1 0x1fffc00000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001555 .emp .emp))) (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000555 .emp (.node0 (.node0 (.node1 0x7800000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c99 .emp .emp) .emp) .emp)))) (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000155 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0xfffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db3 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x1ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001955 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x8000000000000002211 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a11 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x3ff8000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a11 .emp .emp) .emp) (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000001440 .emp .emp)) (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001155 .emp .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x72311 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001311 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001255 .emp .emp)) (.node0 (.node0 (.node1 0x7ffffffffffffffffff800000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b11 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d99 .emp .emp) .emp)) (.node0 (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f11 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x380000000000000001f11 .emp .emp) .emp)) (.node0 .emp (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001655 .emp .emp)))) (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000711 .emp .emp) .emp) (.node0 (.node0 (.node1 0xffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e55 .emp .emp) .emp) (.node0 .emp (.node1 0xfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001711 .emp .emp)))))) (.node0 (.node1 0x7000000000000000000000000000000000000111 (.node0 (.node0 .emp (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000911 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3 (.node1 0x1fff4000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001855 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x72111 .emp .emp) .emp))) (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000855 .emp .emp) (.node0 (.node0 (.node1 0x3fe000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb3 .emp .emp) .emp) .emp)))) (.node0 (.node0 .emp (.node1 0xfff8000000000000000000000000000000000000511 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x700000000000000000000000000000002455 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x1ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b99 .emp .emp))))))))) (.node0 (.node0 (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000031 (.node0 (.node0 (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000175 (.node0 (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001175 .emp .emp)) (.node0 (.node0 (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a31 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x7ffc000000002460 .emp .emp)) .emp) (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a31 .emp .emp))) (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000231 (.node0 (.node0 .emp (.node0 (.node1 0x1ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd3 .emp .emp) .emp)) .emp) (.node0 .emp (.node0 .emp (.node0 (.node1 0x7ffc0000000000002231 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0xfff8000000000000000000000000000000000000000000000000000000000000631 .emp .emp) .emp) (.node0 (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d75 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb9 .emp .emp) .emp) (.node0 .emp (.node1 0x70000000000000000000ffe0000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001575 .emp .emp))) (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000575 .emp (.node0 (.node0 (.node1 0x3fe000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb9 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd3 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x3eff0000000000000000000002031 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001031 .emp .emp) .emp))) (.node0 (.node1 0x7ffff00000000000000000000000000000000000000000000000000000000000000003d3 (.node0 (.node0 .emp (.node1 0x8000000000023d3 .emp .emp)) .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x8000000000000002375 .emp .emp)) .emp) .emp) (.node0 (.node1 0x80000000000000000000000000000000000000000000000000000000007d3 .emp .emp) (.node0 (.node0 (.node1 0x3fe000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c31 .emp .emp) .emp) .emp))) (.node0 (.node1 0xfffffff80000000000000000000000000000000000000000000000000000431 .emp .emp) (.node0 (.node0 .emp (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001431 .emp .emp)) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb9 .emp .emp) .emp) .emp) (.node1 0x18000000000000000000000000000000000000000000000000000000000475 (.node0 (.node0 .emp (.node1 0x8000000000000002475 .emp .emp)) .emp) .emp)) (.node0 (.node0 .emp (.node0 .emp (.node0 (.node1 0x8000000000020d3 .emp .emp) .emp))) (.node1 0xfffffff80000000000000000000000000000000000000000000000000000531 .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000931 .emp (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d3 .emp .emp))) .emp) (.node0 (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd3 (.node1 0x3ff8000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001875 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x3eff0000000000000000000002131 .emp .emp) .emp))) (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000875 .emp .emp) (.node0 (.node0 (.node1 0x1fff4000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd3 .emp .emp) .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000331 (.node0 (.node0 .emp (.node1 0x3eff0000000000000000000002331 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001331 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001275 .emp .emp)) (.node0 (.node0 (.node1 0xff800000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b31 .emp .emp) .emp) .emp)) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0xfffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db9 .emp .emp) .emp)) (.node0 (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000f31 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x7c00000000000000001f31 .emp .emp) .emp)) (.node0 .emp (.node1 0x3ffffffe00000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001675 .emp .emp)))) (.node0 (.node0 (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000731 .emp (.node1 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d3 .emp .emp)) (.node0 .emp (.node0 (.node1 0x800000000002160 .emp .emp) .emp))) (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e75 .emp .emp) .emp) (.node0 .emp (.node1 0x3ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001731 .emp .emp)))))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node0 (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb1 .emp .emp) .emp) (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e0 .emp .emp)))) (.node0 (.node1 0xfffffff800000000000000000000000000000000000000000000000000003b1 (.node0 (.node0 .emp (.node1 0x3ff80000000000000000023b1 .emp .emp)) .emp) (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af5 .emp .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b1 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000353 (.node0 (.node0 (.node1 0x3ffffffe00000000000000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b1 .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0xfff80000000000000000000000000000000000000000000000000000000000007b1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb1 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0xfff800000000000000000000000000000001fb1 .emp .emp) .emp)) (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b53 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d53 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018f5 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x3ff80000000000000000021b1 .emp .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b1 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x78000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b1 .emp .emp) .emp) .emp) .emp))) (.node0 (.node0 (.node0 (.node0 (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000c39 .emp .emp) .emp) .emp) (.node1 0x70000000000000000000000000000000000004f5 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf5 .emp .emp) .emp) .emp) (.node1 0xfff80000000000000000000000000000000000005b1 .emp .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000005f5 .emp (.node0 (.node1 0x7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d39 .emp .emp) .emp)) .emp) (.node0 (.node0 .emp (.node0 (.node1 0x100000000000000000000000000000000001eb1 .emp .emp) .emp)) (.node0 .emp (.node1 0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f5 .emp .emp)))) (.node0 (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000006b1 .emp (.node0 (.node1 0x2000000001df5 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df5 .emp .emp) .emp) (.node0 .emp (.node1 0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b1 .emp .emp))))) (.node0 (.node1 0xfff80000000000000000000000000000000000000000000000000000000000001f5 (.node0 (.node0 .emp (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011f5 .emp .emp)) (.node0 (.node0 (.node1 0xfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab1 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab1 .emp (.node0 (.node1 0x10007fe0021f5 .emp .emp) .emp)))) (.node1 0xfffffff800000000000000000000000000000000000000000000000000002b1 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x20000000022b1 .emp .emp) .emp)))))) (.node1 0x80000000000000000000000000000000000000000000000000000000000b1 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b1 .emp .emp))) (.node1 0x1fffffff0000000000000000000000000000000000000000000000000000000000000000000004b1 .emp .emp)) (.node0 (.node1 0x180000000000000000000000000000000000000000000000000000000003f5 .emp .emp) (.node0 .emp (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b39 .emp .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0xffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c53 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x3ff80000000000000000020b1 .emp .emp) .emp))) (.node0 (.node1 0xfffffff8000000000000000000000000000000000000000000007f5 .emp .emp) (.node0 (.node1 0xe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b1 .emp .emp) .emp))) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x1b822f1 .emp .emp)) .emp) .emp) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001806 .emp .emp) .emp) (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001235 .emp .emp)) .emp) .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x1fffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d79 .emp .emp) .emp)) (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef1 .emp .emp) (.node0 (.node1 0x1800000000002064 .emp .emp) .emp))) (.node0 (.node0 .emp (.node0 (.node1 0x38000000000001ef1 .emp .emp) .emp)) (.node0 .emp (.node1 0xfffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001635 .emp .emp)))) (.node0 (.node0 (.node1 0xfffffff8000000000000000000000000000000000000000000006f1 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e35 .emp .emp) .emp) (.node0 .emp (.node1 0x3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f1 .emp .emp)))))) (.node0 (.node1 0xe00000000000000000000000000000000000000000000000000000000000000000000000000000f1 (.node0 (.node0 .emp (.node1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f1 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c93 (.node1 0x3fe000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001835 .emp .emp) .emp) .emp) .emp) (.node0 (.node1 0x1fffffff00000000000000000000000000000000000000000000000000000000000000000000000000000835 .emp .emp) (.node0 (.node0 (.node1 0x7800000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c93 .emp .emp) .emp) .emp)))) (.node0 (.node0 .emp (.node1 0x70000000000000000000000000000000000004f1 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x3eff0000000000000000000002435 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b79 .emp .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000005f1 .emp .emp) .emp) (.node0 (.node0 (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d35 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c79 .emp .emp) (.node0 (.node1 0x2000000001df1 .emp .emp) .emp)) (.node0 .emp (.node1 0xfffffffbeffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001535 .emp .emp))) .emp)) (.node1 0xfffffff800000000000000000000000000000000000000000000135 (.node0 (.node0 (.node0 .emp (.node0 (.node1 0x1fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d93 .emp .emp) .emp)) .emp) (.node0 (.node0 (.node0 (.node1 0xfffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001935 .emp .emp) .emp) .emp) .emp)) (.node0 (.node0 .emp (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000009f1 .emp .emp)) (.node0 (.node0 (.node0 (.node1 0x1fff40000000000000000000000000001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f1 .emp .emp) .emp) .emp) (.node0 (.node1 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001135 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x3eff0000000000000000000002335 .emp .emp)) .emp) .emp) (.node0 .emp (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf1 .emp .emp) .emp) .emp))) (.node0 .emp (.node0 (.node0 .emp (.node1 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f1 .emp .emp)) .emp))) (.node0 (.node0 (.node1 0xfff8000000000000000000000000000000000000393 (.node0 (.node0 (.node1 0x3ff80000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f1 .emp .emp) .emp) .emp) .emp) .emp) (.node0 (.node0 .emp (.node0 (.node1 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff1 .emp .emp) .emp)) (.node0 .emp (.node1 0x1ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b93 .emp .emp))))))) (.node0 (.node0 (.node1 0x7ffff0000000000000000000000000000000000000000000000000000000000000000071 (.node0 (.node0 (.node0 .emp (.node0 .emp (.node1 0x38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001471 .emp .emp))) (.node1 0x18000000000000000000000000000000000000000000000000000000000471 .emp .emp)) (.node0 (.node0 (.node0 (.node0 .emp (.node1 0x3ff80000000000000000023b5 .emp .emp)) .emp) .emp) (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af9 (.node0 (.node1 0x70000000000000000000ffe0000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c71 .emp .emp) .emp) .emp)))) (.node0 (.node0 (.node0 (.node0 (.node1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c13 .emp .emp) .emp) (.node0 .emp (.node0 (.node1 0x8000000000000002071 .emp .emp) .emp))) (.node0 .emp (.node0 (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001071 .emp .emp) .emp))) .emp)) (.node0 (.node0 (.node1 0x8000000000000000000000000000000000000000000000000000000000000000000001b5 (.node0 (.node0 .emp (.node1 0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b5 .emp .emp)) (.node0 (.node0 (.node1 0xff800000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a71 .emp .emp) .emp) .emp)) (.node0 .emp (.node1 0x3ffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a71 .emp .emp))) (.node1 0x7000000000000000000000000000000000000271 .emp (.node0 .emp (.node0 .emp (.node0 (.node1 0x3eff0000000000000000000002271 .emp .emp) .emp))))) (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000671 .emp .emp) .emp) (.node0 (.node0 (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db5 .emp .emp) .emp) .emp)) (.node0 (.node0 (.node0 .emp (.node0 (.node1 0xfff800000000000000000000000000000001e71 .emp .emp) .emp)) (.node0 .emp (.node1 0x7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b5 .emp .emp))) (.node1 0xfff80000000000000000000000000000000000005b5 .emp (.node0 (.node0 (.node1 0x3ff8000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf9 .emp .emp) .emp) .emp)))))) (.node0 (.node0 (.node0 (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000313 (.node0 (.node0 (.node1 0x400000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001771 .emp .emp) .emp) .emp) (.node0 (.node1 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb5 .emp .emp) .emp)) (.node0 (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000771 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f71 .emp .emp) .emp)) (.node0 (.node0 .emp (.node0 (.node1 0x100000000000000000000000000000000001f71 .emp .emp) .emp)) (.node1 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b13 .emp .emp)))) (.node0 (.node0 (.node1 0x7000000000000000000000000000000000000371 (.node0 (.node0 .emp (.node1 0x8000000000000002371 .emp .emp)) .emp) .emp) (.node0 (.node0 .emp (.node1 0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001371 .emp .emp)) .emp)) (.node0 (.node0 (.node0 .emp (.node1 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b5 .emp .emp)) (.node0 (.node0 (.node1 0x3fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b71 .emp .emp) .emp) .emp)) .emp))) (.node0 (.node0 (.node0 (.node0 (.node0 (.node1 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf9 .emp .emp) .emp) .emp) (.node1 0x1fffffff0000000000000000000000000000000000000000000000000000000000000000000004b5 (.node0 (.node0 .emp (.node1 0x3ff80000000000000000024b5 .emp .emp)) .emp) .emp)) (.node0 .emp (.node1 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000571 .emp .emp))) (.node0 (.node0 (.node0 .emp (.node1 0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000971 .emp .emp)) .emp) (.node0 (.node0 (.node0 (.node0 (.node1 0x7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b5 .emp .emp) .emp) .emp) (.node0 .emp (.node0 (.node1 0x8000000000000002171 .emp .emp) .emp))) (.node0 (.node1 0xfff80000000000000000000000000000000000000000000000000000000000008b5 .emp .emp) (.node0 (.node0 (.node1 0x3ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d13 .emp .emp) .emp) .emp)))))))))))

def slCEdges (w : ℕ) : List ℕ :=
  forceNat [] (slV w * 11 + slLc w) (fun idx =>
    match ntGet cEdgeListTbl idx with
    | some ceW => decWords 12 4095 ceW
    | none => [])

def getSlot (lc v : ℕ) : Option ℕ :=
  forceNat none (v * 11 + lc) (fun idx =>
    match ntGet slotTbl idx with
    | some sl => if (slLc sl == lc) && (slV sl == v) then some sl else none
    | none => none)

def validT (lc v : ℕ) : Bool :=
  match getSlot lc v with
  | some sl => slIsT sl
  | none => false

def validCEdge (lc u vr : ℕ) : Bool :=
  forceNat false (u * 11 + lc) (fun idx =>
    match ntGet cEdgeMaskTbl idx with
    | some mw => ((mw &&& 15) == lc) && (((mw >>> 4) &&& 4095) == u) && (mw >>> 16).testBit vr
    | none => false)

def checkCEdgeMaskEntry (mw : ℕ) : Bool :=
  let lc := mw &&& 15
  let u := (mw >>> 4) &&& 4095
  match getSlot lc u with
  | some sl => (mw >>> 16) == orBits (slCEdges sl)
  | none => false

def stepActive (lc v : ℕ) : Bool :=
  match getSlot lc v with
  | some sl => slAct sl
  | none => false

def hasSout (lc v sid : ℕ) : Bool :=
  match getSlot lc v with
  | some sl => memNat sid (slSoutIds sl)
  | none => false

def validRel (lc v lnew : ℕ) : Bool :=
  (lc == lnew) ||
  match getSlot lc v with
  | some sl => decide (lnew < 11) && (((slRelMask sl >>> lnew) &&& 1) == 1)
  | none => false

def ValidChain : ℕ → List ℕ → ℕ → Bool
  | lc, [], t => validT lc t
  | lc, u :: rest, t =>
      validCEdge lc u (headVid rest t) &&
      ValidChain (endCtx10 lc (vSeg u)) rest t

def checkNewCells : ℕ → List ℕ → ℕ → Bool
  | _, [], _ => true
  | lc, u :: us, vr =>
      validCEdge lc u (headVid us vr) &&
      checkNewCells (endCtx10 lc (vSeg u)) us vr

theorem ValidChain_prepend : ∀ (ncs : List ℕ) (lc : ℕ) (cs : List ℕ) (t : ℕ),
    checkNewCells lc ncs (headVid cs t) = true →
    ValidChain (endCtx10 lc (flatVSegs ncs)) cs t = true →
    ValidChain lc (ncs ++ cs) t = true
  | [], _, _, _, _, hvc => hvc
  | u :: us, lc, cs, t, hnc, hvc => by
      simp only [checkNewCells, Bool.and_eq_true] at hnc
      simp only [flatVSegs, endCtx10_append] at hvc
      simp only [List.cons_append, ValidChain, Bool.and_eq_true, headVid_append]
      exact ⟨hnc.1, ValidChain_prepend us (endCtx10 lc (vSeg u)) cs t hnc.2 hvc⟩

def allMask11 (mask : ℕ) (f : ℕ → Bool) : Bool :=
  (((mask >>> 0) &&& 1 == 0) || f 0) &&
  (((mask >>> 1) &&& 1 == 0) || f 1) &&
  (((mask >>> 2) &&& 1 == 0) || f 2) &&
  (((mask >>> 3) &&& 1 == 0) || f 3) &&
  (((mask >>> 4) &&& 1 == 0) || f 4) &&
  (((mask >>> 5) &&& 1 == 0) || f 5) &&
  (((mask >>> 6) &&& 1 == 0) || f 6) &&
  (((mask >>> 7) &&& 1 == 0) || f 7) &&
  (((mask >>> 8) &&& 1 == 0) || f 8) &&
  (((mask >>> 9) &&& 1 == 0) || f 9) &&
  (((mask >>> 10) &&& 1 == 0) || f 10)

theorem mask_bit_helper {b : ℕ} {v : Bool} (h0 : ((b == 0) ||
    v) = true) (h1 : (b == 1) = true) : v = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h0 h1
  rcases h0 with h0 | hv
  · omega
  · exact hv

theorem allMask11_spec {mask : ℕ} {f : ℕ → Bool} (h : allMask11 mask f = true)
    {l : ℕ} (hl : l < 11) (hb : ((mask >>> l) &&& 1 == 1) = true) : f l = true := by
  simp only [allMask11, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | l'
  · exact mask_bit_helper h0 hb
  · exact mask_bit_helper h1 hb
  · exact mask_bit_helper h2 hb
  · exact mask_bit_helper h3 hb
  · exact mask_bit_helper h4 hb
  · exact mask_bit_helper h5 hb
  · exact mask_bit_helper h6 hb
  · exact mask_bit_helper h7 hb
  · exact mask_bit_helper h8 hb
  · exact mask_bit_helper h9 hb
  · exact mask_bit_helper h10 hb
  · omega

def checkSoutEntry (w : ℕ) : Bool :=
  let lc := seLc w
  let cOut := cpCarry (seCp w)
  decide (lc < 11) && listRTokBeq ((p1Guard lc).take (carryPop cOut).length) (carryPop cOut)

inductive Vec11 where
  | mk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Vec11

def mkVec11 (f : ℕ → ℕ) : Vec11 :=
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 0) (fun c0 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 1) (fun c1 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 2) (fun c2 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 3) (fun c3 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 4) (fun c4 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 5) (fun c5 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 6) (fun c6 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 7) (fun c7 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 8) (fun c8 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 9) (fun c9 =>
  forceNat (Vec11.mk 0 0 0 0 0 0 0 0 0 0 0) (f 10) (fun c10 =>
    Vec11.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10)))))))))))

def getVec11 : Vec11 → ℕ → ℕ
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10, l =>
      match l with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5
      | 6 => c6 | 7 => c7 | 8 => c8 | 9 => c9 | _ => c10

theorem getVec11_mkVec11 (f : ℕ → ℕ) {l : ℕ} (hl : l < 11) :
    getVec11 (mkVec11 f) l = f l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | l'
  any_goals rfl
  omega

inductive PrepCC where
  | mk : ℕ → ℕ → ℕ → Vec11 → PrepCC

def findPrepCC : List PrepCC → ℕ → Option (ℕ × ℕ × Vec11)
  | [], _ => none
  | .mk cpR uF postF v11 :: rest, cp =>
      if cpR == cp then some (uF, postF, v11)
      else findPrepCC rest cp

def buildPrepCCs (lc rmidW : ℕ) (sids : List ℕ) : List ℕ → Option (List PrepCC)
  | [] => some []
  | cw :: cws =>
      let cpR := cw &&& 15
      let cp2Id := (cw >>> 4) &&& 4095
      let sidSelf := cw >>> 16
      if memNat sidSelf sids then
        match ntGet primCP2Tbl cp2Id, ntGet soutTbl sidSelf, buildPrepCCs lc rmidW sids cws with
        | some cp2w, some swS, some rest =>
            let cpS := seCp swS
            let u' := seVNew swS
            forceListOpt (vSeg u') (fun segU' =>
              if (cp2CIn cp2w == cpCarry cpR) && (cp2RmW cp2w == rmidW) &&
                 (cp2LcOrig cp2w == lc) && (cpCarry cpS == cp2COut cp2w) &&
                 listNatBeq (decToks (cp2NsW cp2w) ++ cpPush cpR) (cpPush cpS ++ segU') then
                forceNat none u' (fun uF =>
                forceNat none (sePost swS) (fun postF =>
                Vec11.casesOn (mkVec11 (fun l => endCtx10 l segU')) (fun c0 c1 c2 c3 c4 c5 c6 c7 c8
                    c9 c10 =>
                  some (PrepCC.mk cpR uF postF (Vec11.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) ::
                      rest))))
              else none)
        | _, _, _ => none
      else none

def buildPrepWCs (cOut : ℕ) (nsToks sids : List ℕ) : List ℕ → Option (List PrepCC)
  | [] => some []
  | ww :: wws =>
      let cp2 := ww &&& 15
      let sidSelf := ww >>> 4
      if memNat sidSelf sids then
        match ntGet soutTbl sidSelf, buildPrepWCs cOut nsToks sids wws with
        | some swS, some rest =>
            let cpS := seCp swS
            let u' := seVNew swS
            forceListOpt (vSeg u') (fun segU' =>
              if (cpCarry cpS == cOut) &&
                 listNatBeq (nsToks ++ cpPush cp2) (cpPush cpS ++ segU') then
                forceNat none u' (fun uF =>
                forceNat none (sePost swS) (fun postF =>
                Vec11.casesOn (mkVec11 (fun l => endCtx10 l segU')) (fun c0 c1 c2 c3 c4 c5 c6 c7 c8
                    c9 c10 =>
                  some (PrepCC.mk cp2 uF postF (Vec11.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) ::
                      rest))))
              else none)
        | _, _ => none
      else none

theorem findPrepCC_sound {lc rmidW : ℕ} {sids cases : List ℕ} {pccs : List PrepCC}
    {cp u' postS : ℕ} {v11 : Vec11}
    (hbuild : buildPrepCCs lc rmidW sids cases = some pccs)
    (hfind : findPrepCC pccs cp = some (u', postS, v11)) :
    ∃ cp2Id sidSelf cp2w swS,
      memNat sidSelf sids = true ∧
      ntGet primCP2Tbl cp2Id = some cp2w ∧
      ntGet soutTbl sidSelf = some swS ∧
      u' = seVNew swS ∧
      postS = sePost swS ∧
      v11 = mkVec11 (fun l => endCtx10 l (vSeg (seVNew swS))) ∧
      cp2CIn cp2w = cpCarry cp ∧
      cp2RmW cp2w = rmidW ∧
      cp2LcOrig cp2w = lc ∧
      cpCarry (seCp swS) = cp2COut cp2w ∧
      listNatBeq (decToks (cp2NsW cp2w) ++ cpPush cp) (cpPush (seCp swS) ++
          vSeg (seVNew swS)) = true := by
  induction cases generalizing pccs with
  | nil =>
      simp only [buildPrepCCs, Option.some.injEq] at hbuild
      subst hbuild; simp [findPrepCC] at hfind
  | cons cw cws ih =>
      simp only [buildPrepCCs] at hbuild
      cases hm : memNat (cw >>> 16) sids with
      | false =>
        rw [hm] at hbuild; simp only [Bool.false_eq_true, ↓reduceIte] at hbuild; simp at hbuild
      | true =>
        rw [hm] at hbuild; simp only [↓reduceIte] at hbuild
        cases hcp2 : ntGet primCP2Tbl ((cw >>> 4) &&& 4095) with
        | none => rw [hcp2] at hbuild; simp at hbuild
        | some cp2w =>
          rw [hcp2] at hbuild
          cases hswS : ntGet soutTbl (cw >>> 16) with
          | none => rw [hswS] at hbuild; simp at hbuild
          | some swS =>
            rw [hswS] at hbuild
            cases hrest : buildPrepCCs lc rmidW sids cws with
            | none => rw [hrest] at hbuild; simp at hbuild
            | some rest =>
              rw [hrest] at hbuild; dsimp only at hbuild
              rw [forceListOpt_eq] at hbuild
              cases hcond : ((cp2CIn cp2w == cpCarry (cw &&& 15)) && (cp2RmW cp2w == rmidW) &&
                  (cp2LcOrig cp2w == lc) && (cpCarry (seCp swS) == cp2COut cp2w) &&
                  listNatBeq (decToks (cp2NsW cp2w) ++ cpPush (cw &&& 15)) (cpPush (seCp swS) ++
                      vSeg (seVNew swS))) with
              | false =>
                rw [hcond] at hbuild; simp only [Bool.false_eq_true, ↓reduceIte] at hbuild
                simp at hbuild
              | true =>
                rw [hcond] at hbuild; simp only [↓reduceIte] at hbuild
                rw [forceNat_eq, forceNat_eq] at hbuild
                injection hbuild with hbuild
                subst hbuild
                simp only [findPrepCC] at hfind
                cases hcp_eq : ((cw &&& 15) == cp) with
                | true =>
                  rw [hcp_eq] at hfind; simp only [↓reduceIte] at hfind
                  rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hfind
                  rcases hfind with ⟨rfl, rfl, rfl⟩
                  simp only [beq_iff_eq] at hcp_eq
                  subst hcp_eq
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
                  exact ⟨(cw >>> 4) &&& 4095, cw >>>
                      16, cp2w, swS, hm, hcp2, hswS, rfl, rfl, rfl, h1, h2, h3, h4, h5⟩
                | false =>
                  rw [hcp_eq] at hfind; simp only [Bool.false_eq_true, ↓reduceIte] at hfind
                  exact ih hrest hfind

theorem findPrepWC_sound {cOut : ℕ} {nsToks sids wCases : List ℕ} {pwcs : List PrepCC}
    {cp2 u' postS : ℕ} {v11 : Vec11}
    (hbuild : buildPrepWCs cOut nsToks sids wCases = some pwcs)
    (hfind : findPrepCC pwcs cp2 = some (u', postS, v11)) :
    ∃ sidSelf swS,
      memNat sidSelf sids = true ∧
      ntGet soutTbl sidSelf = some swS ∧
      u' = seVNew swS ∧
      postS = sePost swS ∧
      v11 = mkVec11 (fun l => endCtx10 l (vSeg (seVNew swS))) ∧
      cpCarry (seCp swS) = cOut ∧
      listNatBeq (nsToks ++ cpPush cp2) (cpPush (seCp swS) ++ vSeg (seVNew swS)) = true := by
  induction wCases generalizing pwcs with
  | nil =>
      simp only [buildPrepWCs, Option.some.injEq] at hbuild
      subst hbuild; simp [findPrepCC] at hfind
  | cons ww wws ih =>
      simp only [buildPrepWCs] at hbuild
      cases hm : memNat (ww >>> 4) sids with
      | false =>
        rw [hm] at hbuild; simp only [Bool.false_eq_true, ↓reduceIte] at hbuild; simp at hbuild
      | true =>
        rw [hm] at hbuild; simp only [↓reduceIte] at hbuild
        cases hswS : ntGet soutTbl (ww >>> 4) with
        | none => rw [hswS] at hbuild; simp at hbuild
        | some swS =>
          rw [hswS] at hbuild
          cases hrest : buildPrepWCs cOut nsToks sids wws with
          | none => rw [hrest] at hbuild; simp at hbuild
          | some rest =>
            rw [hrest] at hbuild; dsimp only at hbuild
            rw [forceListOpt_eq] at hbuild
            cases hcond : ((cpCarry (seCp swS) == cOut) &&
                listNatBeq (nsToks ++ cpPush (ww &&& 15)) (cpPush (seCp swS) ++
                    vSeg (seVNew swS))) with
            | false =>
              rw [hcond] at hbuild; simp only [Bool.false_eq_true, ↓reduceIte] at hbuild
              simp at hbuild
            | true =>
              rw [hcond] at hbuild; simp only [↓reduceIte] at hbuild
              rw [forceNat_eq, forceNat_eq] at hbuild
              injection hbuild with hbuild
              subst hbuild
              simp only [findPrepCC] at hfind
              cases hcp_eq : ((ww &&& 15) == cp2) with
              | true =>
                rw [hcp_eq] at hfind; simp only [↓reduceIte] at hfind
                rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hfind
                rcases hfind with ⟨rfl, rfl, rfl⟩
                simp only [beq_iff_eq] at hcp_eq
                subst hcp_eq
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨h1, h2⟩
                exact ⟨ww >>> 4, swS, hm, hswS, rfl, rfl, rfl, h1, h2⟩
              | false =>
                rw [hcp_eq] at hfind; simp only [Bool.false_eq_true, ↓reduceIte] at hfind
                exact ih hrest hfind

def checkSlotEntryCore (sl lc u : ℕ) (segU : List ℕ) (rLc : ℕ) (sids cedges : List ℕ) : Bool :=
  let rTag := slRTag sl
  let rIds := slRIds sl
  let okSouts := allNat (fun sid =>
    match ntGet soutTbl sid with
    | some sw => (seLc sw == lc) && (seV sw == u) && checkSoutEntry sw
    | none => false) sids
  let okRel := allMask11 (slRelMask sl) (fun lnew =>
    forceNat false (endCtx10 lnew segU) (fun rLnew =>
      (if slIsT sl then validT lnew u else true) &&
      allNat (fun vr =>
        validCEdge lnew u vr && validRel rLc vr rLnew) cedges))
  let okT := if slIsT sl && slAct sl then
    let ptId := rIds &&& 4095
    let sid := rIds >>> 12
    (rTag == 1) && memNat sid sids &&
    match ntGet primTTbl ptId, ntGet soutTbl sid with
    | some ptw, some sw =>
        let cp := seCp sw
        let v' := seVNew sw
        (ptLc ptw == lc) && listNatBeq (decToks (ptSegW ptw)) segU &&
        (cpCarry cp == ptCOut ptw) &&
        listNatBeq (decToks (ptRawW ptw)) (cpPush cp ++ vSeg v') &&
        allMask11 (sePost sw) (fun lnew => validT lnew v')
    | _, _ => false
  else true
  let okC := if nonEmptyNat cedges && slAct sl then
    if rTag == 2 then
      let ctId := rIds &&& 4095
      let sid := rIds >>> 12
      memNat sid sids &&
      match ntGet primCTurnTbl ctId, ntGet soutTbl sid with
      | some ctw, some sw =>
          let cp := seCp sw
          let u' := seVNew sw
          forceListNat (vSeg u') (fun segU' =>
            (ptLc ctw == lc) && listNatBeq (decToks (ptSegW ctw)) segU &&
            (cpCarry cp == ptCOut ctw) &&
            listNatBeq (decToks (ptRawW ctw)) (cpPush cp ++ segU') &&
            allMask11 (sePost sw) (fun lnew =>
              forceNat false (endCtx10 lnew segU') (fun rLnew =>
                allNat (fun vr =>
                  validCEdge lnew u' vr && validRel rLc vr rLnew) cedges)))
      | _, _ => false
    else if rTag == 3 then
      let p1Id := rIds
      forceListNat (decWords 28 0xfffffff (slRCasesW sl)) (fun cases =>
        match ntGet primP1Tbl p1Id with
        | some p1w =>
            (p1IsLA p1w == p1ModeIsLA lc) &&
            listRTokBeq (decRToks (p1RinW p1w)) (p1Guard lc) &&
            listNatBeq (decToks (p1SegW p1w)) segU &&
            (p1LcOut p1w == rLc) &&
            match buildPrepCCs lc (p1RmidW p1w) sids cases with
            | some pccs =>
                allNat (fun vr =>
                  match getSlot rLc vr with
                  | some slR =>
                      slAct slR &&
                      allNat (fun sidR =>
                        match ntGet soutTbl sidR with
                        | some swR =>
                            match findPrepCC pccs (seCp swR) with
                            | some (u', postS, v11) =>
                                allMask11 postS (fun lnew =>
                                  validCEdge lnew u' (seVNew swR) &&
                                  seHasPost swR (getVec11 v11 lnew))
                            | none => false
                        | none => false) (slSoutIds slR)
                  | none => false) cedges
            | none => false
        | none => false)
    else if rTag == 4 then
      let p1Id := rIds &&& 4095
      let mwId := (rIds >>> 12) &&& 4095
      let cp2Id := rIds >>> 24
      forceListNat (decWords 16 0xffff (slRCasesW sl)) (fun wCases =>
        match ntGet primP1Tbl p1Id, ntGet primMidWTbl mwId, ntGet primCP2Tbl cp2Id with
        | some p1w, some mww, some cp2w =>
            (p1IsLA p1w == p1ModeIsLA lc) &&
            listRTokBeq (decRToks (p1RinW p1w)) (p1Guard lc) &&
            listNatBeq (decToks (p1SegW p1w)) segU &&
            (p1LcOut p1w == 0) && (mwRmW mww == p1RmidW p1w) && (mwLcMid mww == 0) &&
            (cp2CIn cp2w == 0) && (cp2RmW cp2w == mwRm2W mww) && (cp2LcOrig cp2w == lc) &&
            match buildPrepWCs (cp2COut cp2w) (decToks (cp2NsW cp2w)) sids wCases with
            | some pwcs =>
                allNat (fun vr =>
                  validRel rLc vr 0 &&
                  match getSlot 0 vr with
                  | some slR0 =>
                      slAct slR0 &&
                      allNat (fun sidR1 =>
                        match ntGet soutTbl sidR1 with
                        | some sw1 =>
                            (seCp sw1 == 0) && seHasPost sw1 0 &&
                            match getSlot 0 (seVNew sw1) with
                            | some slR1 =>
                                slAct slR1 &&
                                allNat (fun sidR2 =>
                                  match ntGet soutTbl sidR2 with
                                  | some sw2 =>
                                      (cpCarry (seCp sw2) == 0) &&
                                      match findPrepCC pwcs (seCp sw2) with
                                      | some (u', postS, v11) =>
                                          allMask11 postS (fun lnew =>
                                            validCEdge lnew u' (seVNew sw2) &&
                                            seHasPost sw2 (getVec11 v11 lnew))
                                      | none => false
                                  | none => false) (slSoutIds slR1)
                            | none => false
                        | none => false) (slSoutIds slR0)
                  | none => false) cedges
            | none => false
        | _, _, _ => false)
    else false
  else true
  okSouts && okRel && okT && okC

def checkSlotEntry (sl : ℕ) : Bool :=
  forceNat false (slLc sl) (fun lc =>
  forceNat false (slV sl) (fun u =>
  forceListNat (vSeg u) (fun segU =>
  forceNat false (endCtx10 lc segU) (fun rLc =>
  forceListNat (slSoutIds sl) (fun sids =>
  forceListNat (slCEdges sl) (fun cedges =>
    checkSlotEntryCore sl lc u segU rLc sids cedges))))))

-- HNode Decoders
def hnId (w : ℕ) : ℕ := w &&& 8191
def hnFirstVid (w : ℕ) : ℕ := (w >>> 13) &&& 4095
def hnCd (w : ℕ) : ℕ := (w >>> 25) &&& 127
def hnTail (w : ℕ) : List ℕ := decToks ((w >>> 32) &&& m80)
def hnSeg (w : ℕ) : List ℕ := [5, 1, 3] ++ hnTail w
def hnRTag (w : ℕ) : ℕ := (w >>> 112) &&& 0xf
def hnRFixed (w : ℕ) : ℕ := (w >>> 116) &&& 0xfffffffffff
def hnRCasesW (w : ℕ) : ℕ := w >>> 160

noncomputable def hTbl_LLL : NatTbl :=
    (.node1 0x38010258008004095020000000015d1000000000000002861030008a007 (.node1
    0x800184c801e006131020000000015f1000000000004310861060010600f (.node1
    0xf802806404200a01802000000001611000000000006310861060001a01f (.node1
    0x1f804411007c01104302000000001661000000000000020861040004a03f (.node1
    0x40807c0300fe01f00b020000000016e1000000000000618c61050000a07f (.node1
    0x7f80f01301fc03c04b02000000001821000000000000000c4203000520ff (.node1
    0xff81ac58440206b16002000000001a01000000000000410441050013a1ff (.node1
    0x20002807847fe0a01e002000000001c2100000000000000042503001863ff (.node1
    0xffc0ed5b701000000001ef1000000000000018c4204005fc7ff (.node1
    0x1ffc16869b0100000000237100000000000000184503007c2fff .emp .emp) .emp) (.node1
    0x180412b59c01000000002131000000000000018c8204005c6bff .emp .emp)) (.node1
    0xbf20c164501000000001d6100000000000002082204007165ff (.node1
    0x50084452d53fe1114b402000000002031000000000000000c6203004669ff (.node1
    0x2406187610010000000024a10000000000000000c502006ad1ff .emp .emp) .emp) (.node1
    0x70005413a1bfe1504e7020000000022910000000000002188450500482dff .emp .emp))) (.node1
    0x17f82148b85fc08522d02000000001b1100000000000001144104001d42ff (.node1
    0x9fc0ba70d01000000001d11000000000000010822040080c4ff (.node1
    0x11fc0f766d01000000001f51000000000000038c4204007668ff (.node1
    0x21f217a51b01000000002421000000000000028c6504004c70ff .emp .emp) .emp) (.node1
    0x1a061385e9010000000021b10000000000000000c20200660cff .emp .emp)) (.node1
    0xdf40da79201000000001e41000000000004308c4206009166ff (.node1
    0x16041186320100000000208100000000000000146203006f0aff .emp .emp) (.node1
    0x1dfc15d6e501000000002301000000000000000c450300856eff .emp .emp)))) (.node1
    0x18005a0ac01000000001961000000000000000048020008e17f (.node1
    0x4fc0781f201000000001a91000000000002208841060019827f (.node1
    0x8fc0ad78d01000000001ca1000000000004308822060090c47f (.node1
    0x10fc0f062801000000001f11000000000000020c4204006dc87f (.node1
    0x2106173777010000000023e1000000000000010c6504008dd07f .emp .emp) .emp) (.node1
    0x18f41346d4010000000021810000000000000000a20200834c7f .emp .emp)) (.node1
    0x33f833924cd020ce49202000000001dd1000000000000000142020044067f (.node1
    0x15921155c2010000000020610000000000000010620300612a7f (.node1
    0x250618c692010000000024d100000000000000010502007b127f .emp .emp) .emp) (.node1
    0x1cfc1545ad010000000022b100000000000031884505005e8e7f .emp .emp))) (.node1
    0x73209114201000000001b91000000000000010c61040011837f (.node1
    0xafc0be5d501000000001d41000000000000018822040063857f (.node1
    0x12ca10479801000000001fc1000000000000218862050092297f (.node1
    0x22fc18375401000000002471000000000000008885040089b17f .emp .emp) .emp) (.node1
    0x1afc13d48f010000000021e10000000000000008e2030043cd7f .emp .emp)) (.node1
    0xef40e558401000000001ea100000000000e308c42060059677f (.node1
    0x16fc121675010000000020d10000000000000024620300776b7f .emp .emp) (.node1
    0x1efc16156f01000000002331000000000000001045030056ef7f .emp .emp))))) (.node1
    0x32602c0bf0100000000177100000000000000000c01000a40bf (.node1
    0xa081304b427e04c12c020000000018d1000000000000000865030010013f (.node1
    0x43c07224e01000000001a5100000000000032844105001f823f (.node1
    0x87c0ab57a01000000001c91000000000014308822060058243f (.node1
    0x10740ed5f901000000001ef1000000000000018c42040068083f (.node1
    0x6f805b926a07e16d499020000000023a1000000000000002445030044903f .emp .emp) .emp) (.node1
    0x188413052201000000002161000000000000030c8204004d2c3f .emp .emp)) (.node1
    0xc7c0c56b601000000001d8100000000000002882204007f863f (.node1
    0x14861116ed01000000002031000000000000000c620300866a3f (.node1
    0x2474187650010000000024a10000000000000000c5020072d23f .emp .emp) .emp) (.node1
    0x1c86150790010000000022910000000000002188450500912e3f .emp .emp))) (.node1
    0x19f82306dc67c08c1b602000000001b51000000000000000461030019433f (.node1
    0xa720ba74d01000000001d11000000000000010822040088c53f (.node1
    0x49f84113d92801044f502000000001fc1000000000000218862050049293f (.node1
    0x227c1806cc01000000002451000000000000000085020082513f .emp .emp) .emp) (.node1
    0x1b1213b618010000000021d10000000000000000e202006bcd3f .emp .emp)) (.node1
    0xe720de5af01000000001e61000000000006308c4206005ec73f (.node1
    0x167c11c6a3010000000020a100000000000000186203007d2b3f .emp .emp) (.node1
    0x1e8616152f0100000000233100000000000000104503004ecf3f .emp .emp)))) (.node1
    0xe081909dc37e064276020000000019c100000000000021044105002241bf (.node1
    0x15f81f4b9456807d2e402000000001ac100000000000001884104002982bf (.node1
    0x9840b251401000000001cd100000000000a30882206004b84bf (.node1
    0x45f83d12b517c0f44ac02000000001f31000000000000028c42040045e8bf (.node1
    0x85f85dd15617817745402000000002401000000000000018c6504003fb0bf .emp .emp) .emp) (.node1
    0x65f84e1179a3413845d020000000021b10000000000000000c20200404cbf .emp .emp)) (.node1
    0x35f83693b0d820da4eb02000000001e41000000000004308c4206004866bf (.node1
    0x157c11747301000000002071000000000000119062050041cabf .emp .emp) (.node1
    0x1d8615b582010000000022f10000000000007188450500592ebf .emp .emp))) (.node1
    0x1df82548c076809522f02000000001bb10000000000000008c103001d63bf (.node1
    0x2df8305214b7c0c148402000000001d6100000000000002082204004305bf (.node1
    0x4df842513537c10944c02000000001ff100000000000041886205003f09bf (.node1
    0x237c1845e1010000000024810000000000000000a502006511bf .emp .emp) .emp) (.node1
    0x3fb8509194fea14246402000000002211000000000000018805040040cdbf .emp .emp)) (.node1
    0xf7c0e972f01000000001ec1000000000000010c4204008507bf (.node1
    0x17ae12777f01000000002111000000000000010c8204008ecbbf .emp .emp) (.node1
    0x1f7216462a0100000000235100000000000000144503006e0fbf .emp .emp)))))) (.node1
    0xba01809c010000000016a1000000000000030861040009205f (.node1
    0x4f809015413c02405402000000001721000000000000001461030005c09f (.node1
    0x8f810c28c23c0430a202000000001861000000000000001442030009a11f (.node1
    0x10f81bc7e847c06f1f902000000001a31000000000000228441050019e21f (.node1
    0x8280a614601000000001c61000000000000001c25030011e41f (.node1
    0x106c0ed5d701000000001ef1000000000000018c42040063c81f (.node1
    0x203c16968c01000000002381000000000000001c4503007a501f .emp .emp) .emp) (.node1
    0x183c12c58d01000000002141000000000000020c8204005a8c1f .emp .emp)) (.node1
    0x310031529cc3e0c54a602000000001d81000000000000028822040045861f (.node1
    0x143c1116cd01000000002031000000000000000c620300826a1f (.node1
    0x243c187630010000000024a10000000000000000c502006ed21f .emp .emp) .emp) (.node1
    0x1c2c1507700100000000229100000000000021884505008cee1f .emp .emp))) (.node1
    0x190022c91463e08b24402000000001b4100000000000003144104001ee31f (.node1
    0xa3c0ba72d01000000001d11000000000000010822040084c51f (.node1
    0x123c0fd68201000000001f81000000000000002862030079091f (.node1
    0x88f86012ce2f61804b202000000002451000000000000000085020046511f .emp .emp) .emp) (.node1
    0x1a3c13a605010000000021c1000000000000008cc20400696d1f .emp .emp)) (.node1
    0xe3c0dc50e01000000001e51000000000084308c4207004aa71f (.node1
    0x163c118652010000000020810000000000000014620300730b1f .emp .emp) (.node1
    0x38cc75a75b010015e1823102000000000000080c450400904f1f .emp .emp)))) (.node1
    0xd5818062433e06018802000000001991000000000000110441050016419f (.node1
    0x15b8090000000000022110841060028829f (.node1
    0x93c0af50901000000001cb100000000008430882207004a049f (.node1
    0x11060f064801000000001f11000000000000020c42040071c89f (.node1
    0x213c173797010000000023e1000000000000010c65040092109f .emp .emp) .emp) (.node1
    0x193c1346f4010000000021810000000000000000a20200874c9f .emp .emp)) (.node1
    0xd3c0d067b01000000001de1000000000000000162020078269f (.node1
    0x15761155e3010000000020610000000000000010620300654a9f .emp .emp) (.node1
    0x1d44157514010000000022d100000000000051884505004b8e9f .emp .emp))) (.node1
    0x1cf80ac56873802b15902000000001761000000000000001c61030013239f (.node1
    0xb3c0be5f601000000001d41000000000000018822040067a59f (.node1
    0x4cf842115d33c10845602000000001fe100000000000031886205003fc99f (.node1
    0x233c1845c1010000000024810000000000000000a5020061119f .emp .emp) .emp) (.node1
    0x1b3c13f6a9010000000021f100000000000000010202007ded9f .emp .emp)) (.node1
    0xf320e970f01000000001ec1000000000000010c42040081079f (.node1
    0x173c12775f01000000002111000000000000010c8204008acb9f .emp .emp) (.node1
    0x1f6416460a0100000000235100000000000000144503006a0f9f .emp .emp))))) (.node1
    0x7080d40801be03501f020000000017d100000000000031844205000220df (.node1
    0xb0814c4382be05310d0200000000191100000000000000000601000e015f (.node1
    0x1db808000000000000430084106001c625f (.node1
    0x8bc0ad76d01000000001ca100000000000430882206008c845f (.node1
    0x42f83c122d0ae0f048a02000000001f11000000000000020c42040043685f (.node1
    0x82f85cd3d20bc1734f3020000000023e1000000000000010c65040049105f .emp .emp) .emp) (.node1
    0x63084d13058be1344c0020000000021810000000000000000a20200474c5f .emp .emp)) (.node1
    0xcbc0c866a01000000001da1000000000000038822040076065f (.node1
    0x14bc11475501000000002051000000000000110c62050089ca5f (.node1
    0x24bc18b6a1010000000024c10000000000000000e502007cf25f .emp .emp) .emp) (.node1
    0x1cbc15250c010000000022a100000000000421884506004a6e5f .emp .emp))) (.node1
    0x6bc08e2aa01000000001b71000000000000118861050025a35f (.node1
    0xabc0be5b501000000001d4100000000000001882204005f855f (.node1
    0x12bc10477801000000001fc100000000000021886205008de95f (.node1
    0x22bc1806ec01000000002451000000000000000085020086515f .emp .emp) .emp) (.node1
    0x1abc13b638010000000021d10000000000000000e202006fcd5f .emp .emp)) (.node1
    0xec60e151601000000001e8100000000000a308c4206004bc75f (.node1
    0x16b411d694010000000020b1000000000000001c6203007b4b5f .emp .emp) (.node1
    0x1ebc16154f01000000002331000000000000001045030052cf5f .emp .emp)))) (.node1
    0xf0019cac43be0672b0020000000019e100000000000031044105002621df (.node1
    0x171020c5605be08315702000000001af100000000000003884104001302df (.node1
    0x9c60b658201000000001cf100000000000e30882206005924df (.node1
    0x46f83d528d1bc0f54a202000000001f41000000000000030c4204004528df (.node1
    0x217a17944b01000000002411000000000000020c6504003ef0df .emp .emp) .emp) (.node1
    0x19bc1385c9010000000021b10000000000000000c20200620cdf .emp .emp)) (.node1
    0xdbc0da77201000000001e41000000000004308c4206008d26df (.node1
    0x15b41186120100000000208100000000000000146203006b0adf .emp .emp) (.node1
    0x1e5615d6c501000000002301000000000000000c450300816edf .emp .emp))) (.node1
    0x1f1026c91c7be09b24602000000001be10000000000000018c103001f03df (.node1
    0xbc60c162501000000001d6100000000000002082204006d65df (.node1
    0x13bc10b51c0100000000200100000000000051886205004c89df (.node1
    0x91401400000000000000884a504006ff1df .emp .emp) .emp) (.node1
    0x6e98521271bbe14749b020000000022410000000000000001c5020044addf .emp .emp)) (.node1
    0xfbc0e974f01000000001ec1000000000000010c4204008907df (.node1
    0x17bc12779f01000000002111000000000000010c820400930bdf .emp .emp) (.node1
    0x1fbc16464a010000000023510000000000000014450300720fdf .emp .emp))))))) (.node1
    0x18003432805e00d0c90200000000163100000000000001886104000b002f (.node1
    0xa201406001000000001681000000000000028861040006804f (.node1
    0x7704a44a00ee09409381d812712703000210d17002000000000000081061040011008f (.node1
    0x8780fc1a021203f06702000000001841000000000000001042030007010f (.node1
    0x10781ac5fc41806b17e02000000001a01000000000000410441050015a20f (.node1
    0x207829459081c0a516302000000001c51000000000000001025030013e40f (.node1
    0x101c0ed5c701000000001ef1000000000000018c42040061c80f (.node1
    0x201c1686ab0100000000237100000000000000184503007e300f .emp .emp) .emp) (.node1
    0x181412b5ac01000000002131000000000000018c8204005e6c0f .emp .emp)) (.node1
    0xc1c0c165501000000001d61000000000000020822040073660f (.node1
    0x14261116bd01000000002031000000000000000c620300806a0f (.node1
    0x241c187620010000000024a10000000000000000c502006cd20f .emp .emp) .emp) (.node1
    0x1c241507600100000000229100000000000021884505008aee0f .emp .emp))) (.node1
    0x187822498862008926102000000001b31000000000000019441040020e30f (.node1
    0xa240ba71d01000000001d11000000000000010822040082c50f (.node1
    0x121c0f967b01000000001f61000000000000040c42040078290f (.node1
    0x221c17c57501000000002431000000000000030c65040057b10f .emp .emp) .emp) (.node1
    0x1a141385f9010000000021b10000000000000000c20200680d0f .emp .emp)) (.node1
    0xe1c0da7a201000000001e41000000000004308c42060093670f (.node1
    0x1614118642010000000020810000000000000014620300710b0f .emp .emp) (.node1
    0x1de615d6f501000000002301000000000000000c450300876f0f .emp .emp)))) (.node1
    0x2ce05e0f80100000000198100000000000000000901000c818f (.node1
    0x14781e8a3050607a28b02000000001aa1000000000000010841040023a28f (.node1
    0x91c0ad79d01000000001ca1000000000004308822060092c48f (.node1
    0x111c0f063801000000001f11000000000000020c4204006fc88f (.node1
    0x2116173787010000000023e1000000000000010c6504008ff08f .emp .emp) .emp) (.node1
    0x191c1346e4010000000021810000000000000000a20200854c8f .emp .emp)) (.node1
    0xd1c0ce66d01000000001dd1000000000000000142020076668f (.node1
    0x151c1155d2010000000020610000000000000010620300632a8f (.node1
    0x252418e665010000000024e1000000000000000125020075728f .emp .emp) .emp) (.node1
    0x1d2615558e010000000022c100000000000041884505005aae8f .emp .emp))) (.node1
    0x1c780805dc706020176020000000016f1000000000000001061030015238f (.node1
    0xb1c0be5e601000000001d41000000000000018822040065a58f (.node1
    0x131c10641f01000000001fd100000000000421886206003be98f (.node1
    0x8c886111b231e18446b020000000024810000000000000000a5020041518f .emp .emp) .emp) (.node1
    0x6c784fd2b5b1c13f4ac020000000021f1000000000000000102020045ed8f .emp .emp)) (.node1
    0x3c783a5354f1c0e94d402000000001ec1000000000000010c42040047078f (.node1
    0x5c8049d39971e1274e502000000002111000000000000010c820400480b8f .emp .emp) (.node1
    0x1f1c16360701000000002341000000000000119045050069af8f .emp .emp))))) (.node1
    0x190031139010000000017b1000000000000218442050010e0cf (.node1
    0xa781400502a2050013020000000018f1000000000000000c65030001414f (.node1
    0x12781cc9b048607326b02000000001a51000000000000328441050021824f (.node1
    0x89c0ad75d01000000001ca100000000000430882206008a844f (.node1
    0x109c0ef60501000000001f01000000000002318c42060069684f (.node1
    0x1b8016f600010000000023b1000000000000010065040064904f .emp .emp) .emp) (.node1
    0x189c13258101000000002171000000000000038c820400590c4f .emp .emp)) (.node1
    0xc920c669701000000001d9100000000000003082204007ba64f (.node1
    0x14941116fd01000000002031000000000000000c620300886a4f (.node1
    0x249c18965d010000000024b10000000000000008c5030074724f .emp .emp) .emp) (.node1
    0x1c941507a0010000000022910000000000002188450500932e4f .emp .emp))) (.node1
    0x1a78234a3869808d28d02000000001b61000000000000000861030023c34f (.node1
    0xa9c0bd75801000000001d3100000000000221082206008a254f (.node1
    0x12a410476801000000001fc100000000000021886205008be94f (.node1
    0x229c1806dc01000000002451000000000000000085020084514f .emp .emp) .emp) (.node1
    0x1a9c13b628010000000021d10000000000000000e202006dcd4f .emp .emp)) (.node1
    0xe940df59001000000001e71000000000008308c4206005ae74f (.node1
    0x169211c6b3010000000020a100000000000000186203007f2b4f .emp .emp) (.node1
    0x1e9c16153f01000000002331000000000000001045030050cf4f .emp .emp)))) (.node1
    0xec0190a5439e064294020000000019c100000000000021044105002441cf (.node1
    0x16902045d459e08117402000000001ae100000000000002084104001502cf (.node1
    0x99c0b452301000000001ce100000000000c30882206004d44cf (.node1
    0x119c0f46a901000000001f31000000000000028c4204007de8cf (.node1
    0x21841775a401000000002401000000000000018c6504005d70cf .emp .emp) .emp) (.node1
    0x199c1385b9010000000021b10000000000000000c20200600ccf .emp .emp)) (.node1
    0xda60da76201000000001e41000000000004308c4206008b26cf (.node1
    0x567846120159c11847f02000000002081000000000000001462030042aacf .emp .emp) (.node1
    0x767857530dd8e15d4c202000000002301000000000000000c450300476ecf .emp .emp))) (.node1
    0x1e9026499079e09926302000000001bd1000000000000000cc103002103cf (.node1
    0xb920c161501000000001d6100000000000002082204006b65cf (.node1
    0x4e7842d08d3a210b4220200000000200100000000000051886205003c29cf (.node1
    0x23681845f1010000000024810000000000000000a502006711cf .emp .emp) .emp) (.node1
    0x1b9c14367801000000002221000000000000000145020077cdcf .emp .emp)) (.node1
    0xf920e973f01000000001ec1000000000000010c4204008707cf (.node1
    0x179c12778f01000000002111000000000000010c820400910bcf .emp .emp) (.node1
    0x1fd616463a010000000023510000000000000014450300700fcf .emp .emp)))))) (.node1
    0xe201b12e010000000016c1000000000000218c61050010206f (.node1
    0x57809c1c415802707002000000001741000000000000001861030007a0af (.node1
    0x98011c0b425e04702c02000000001891000000000000000045020002e12f (.node1
    0x44806f21801000000001a3100000000000022844105001be22f (.node1
    0x85a0a951d01000000001c8100000000000000006103004ae42f (.node1
    0x10660ed5e901000000001ef1000000000000018c42040066082f (.node1
    0x81785ad25a05c16b49502000000002391000000000000002045030044502f .emp .emp) .emp) (.node1
    0x185c12e51301000000002151000000000000028c8204004b6c2f .emp .emp)) (.node1
    0xc5c0c56a601000000001d8100000000000002882204007d862f (.node1
    0x145c1116dd01000000002031000000000000000c620300846a2f (.node1
    0x2466187640010000000024a10000000000000000c5020070d22f .emp .emp) .emp) (.node1
    0x1c5c1507800100000000229100000000000021884505008eee2f .emp .emp))) (.node1
    0x197823066065c08c19702000000001b51000000000000000461030017432f (.node1
    0xa5c0ba73d01000000001d11000000000000010822040086c52f (.node1
    0x125a10145801000000001fa100000000000001886205003fe92f (.node1
    0x225c1806bc01000000002451000000000000000085020080512f .emp .emp) .emp) (.node1
    0x69784ed22da4e13b48a020000000021d10000000000000000e20200436d2f .emp .emp)) (.node1
    0xe5c0de59f01000000001e61000000000006308c4206005cc72f (.node1
    0x165c11a65f01000000002091000000000000011462040074ab2f .emp .emp) (.node1
    0x79885850cde5e1614320200000000233100000000000000104503003d4f2f .emp .emp)))) (.node1
    0xd7818069c35c0601a60200000000199100000000000011044105001841af (.node1
    0x15801f4b1855e07d2c502000000001ac100000000000001884104002782af (.node1
    0x9660b058e01000000001cc100000000000830882206005aa4af (.node1
    0x115c0f248f01000000001f21000000000000220c42050043c8af (.node1
    0x21e017441e010000000023f1000000000000210c6505003bd0af .emp .emp) .emp) (.node1
    0xb95138d38d72e271271ae5c4e44e2030013517219020000000000000040a2030048ccaf .emp .emp)) (.node1
    0xd5c0d467e01000000001e010000000000000001e202007886af (.node1
    0x155c1155f3010000000020610000000000000010620300674aaf .emp .emp) (.node1
    0x1d5c159523010000000022e100000000000061884505004d4eaf .emp .emp))) (.node1
    0x1d8025484475e09521002000000001bb10000000000000008c103001b63af (.node1
    0xb5c0c060201000000001d5100000000000231882206006905af (.node1
    0x135c1085a501000000001fe100000000000031886205005d89af (.node1
    0x23541845d1010000000024810000000000000000a502006311af .emp .emp) .emp) (.node1
    0x6d7850128db5c1404a2020000000022010000000000000001220200452daf .emp .emp)) (.node1
    0xf660e971f01000000001ec1000000000000010c4204008307af (.node1
    0x175c12776f01000000002111000000000000010c8204008ccbaf .emp .emp) (.node1
    0x1f5816461a0100000000235100000000000000144503006c0faf .emp .emp))))) (.node1
    0x1d00380ef010000000017f100000000000000084203000ba0ef (.node1
    0xb7815c1d42fc05707402000000001941000000000000000028020006416f (.node1
    0x13781d86784d807619d02000000001a71000000000000008841040017a26f (.node1
    0x8dc0ad77d01000000001ca100000000000430882206008e846f (.node1
    0x11720f061801000000001f11000000000000020c4204006bc86f (.node1
    0x20d2173767010000000023e1000000000000010c6504008bd06f .emp .emp) .emp) (.node1
    0x18dc1346c4010000000021810000000000000000a20200814c6f .emp .emp)) (.node1
    0xcdc0ca67801000000001db1000000000000040822040077c66f (.node1
    0x53784551b94ce11546d020000000020610000000000000010620300416a6f (.node1
    0x24dc18b6b1010000000024c10000000000000000e502007ef26f .emp .emp) .emp) (.node1
    0x1cdc15459d010000000022b100000000000031884505005c8e6f .emp .emp))) (.node1
    0x1b78240b206c60902c702000000001b81000000000000000c61030027a36f (.node1
    0xadc0be5c501000000001d41000000000000018822040061856f (.node1
    0x12dc10478801000000001fc1000000000000218862050090096f (.node1
    0x22dc1806fc01000000002451000000000000000085020088516f .emp .emp) .emp) (.node1
    0x1aa613b648010000000021d10000000000000000e2020071cd6f .emp .emp)) (.node1
    0xedc0e352501000000001e9100000000000c308c4206004d876f (.node1
    0x16e611f667010000000020c1000000000000002062030075ab6f .emp .emp) (.node1
    0x1ed416155f01000000002331000000000000001045030054ef6f .emp .emp)))) (.node1
    0xf8819cb3c3de0672ce020000000019e100000000000031044105002821ef (.node1
    0x177821483c5dc08520e02000000001b1100000000000001144104001b42ef (.node1
    0x27882e93489de0ba4d102000000001d11000000000000010822040046c4ef (.node1
    0x47783dd24d1e20f749202000000001f51000000000000038c4204004408ef (.node1
    0x21dc17859501000000002411000000000000020c6504005b90ef .emp .emp) .emp) (.node1
    0x19dc1385d9010000000021b10000000000000000c20200640cef .emp .emp)) (.node1
    0xddc0da78201000000001e41000000000004308c4206008f26ef (.node1
    0x15dc1186220100000000208100000000000000146203006d0aef .emp .emp) (.node1
    0x1ddc15d6d501000000002301000000000000000c450300836eef .emp .emp))) (.node1
    0x1f7828070c7dc0a01c202000000001c2100000000000000042503001663ef (.node1
    0xbdc0c163501000000001d6100000000000002082204006f65ef (.node1
    0x13dc10d57601000000002011000000000000618862050057c9ef (.node1
    0x8f7861d1f63e218747c020000000024a10000000000000000c502004271ef .emp .emp) .emp) (.node1
    0x1bdc14968a0100000000225100000000000000284503007a0def .emp .emp)) (.node1
    0x3f803b5168fde0ed45902000000001ef1000000000000018c4204004007ef (.node1
    0x17dc12950b01000000002121000000000000210c8205004a4bef .emp .emp) (.node1
    0x207a16565701000000002361000000000000011445040073afef .emp .emp)))))))) (.node1
    0xb801850402c006140020000000015f10000000000043108610600116017 (.node1
    0x13803002805000c0090200000000162100000000000c3108610600008027 (.node1
    0x23804414c08801105202000000001661000000000000020861040005a047 (.node1
    0x44808033010e0200cb020000000016f100000000000000106103000b2087 (.node1
    0x20c03e05801000000001831000000000000118c420500060107 (.node1
    0x41206b16f01000000001a01000000000000410441050014a207 (.node1
    0x20382807c47f80a01f002000000001c210000000000000004250300196407 (.node1
    0x10020ed5bf01000000001ef1000000000000018c42040060c807 (.node1
    0x200c1686a30100000000237100000000000000184503007d3007 .emp .emp) .emp) (.node1
    0x17f412b5a401000000002131000000000000018c8204005d6c07 .emp .emp)) (.node1
    0xc0c0c164d01000000001d610000000000000208220400726607 (.node1
    0x503844530d3fe1114c202000000002031000000000000000c620300476a07 (.node1
    0x24a2187618010000000024a10000000000000000c502006bd207 .emp .emp) .emp) (.node1
    0x70385413d9c101504f5020000000022910000000000002188450500492e07 .emp .emp))) (.node1
    0x183822494c60c08925202000000001b3100000000000001944104001fe307 (.node1
    0xa0c0ba71501000000001d11000000000000010822040081c507 (.node1
    0x120c0f967301000000001f61000000000000040c420400772907 (.node1
    0x221417c52201000000002431000000000000030c6504004d3107 .emp .emp) .emp) (.node1
    0x19d81385f1010000000021b10000000000000000c20200670d07 .emp .emp)) (.node1
    0xe0c0da79a01000000001e41000000000004308c420600926707 (.node1
    0x164611863a010000000020810000000000000014620300700b07 .emp .emp) (.node1
    0x1e1615d6ed01000000002301000000000000000c450300866f07 .emp .emp)))) (.node1
    0xc4816c2e830e05b0b902000000001961000000000000000048020009e187 (.node1
    0x14481e89f450e07a27c02000000001aa1000000000000010841040022a287 (.node1
    0x9020ad79501000000001ca1000000000004308822060091c487 (.node1
    0x110c0f063001000000001f11000000000000020c4204006ec887 (.node1
    0x213e17377f010000000023e1000000000000010c6504008ed087 .emp .emp) .emp) (.node1
    0x190c1346dc010000000021810000000000000000a20200844c87 .emp .emp)) (.node1
    0xd140ce66501000000001dd10000000000000001420200756687 (.node1
    0x150c1155ca010000000020610000000000000010620300622a87 (.node1
    0x943863924e51218e492020000000024e10000000000000001250200441287 .emp .emp) .emp) (.node1
    0x7438555135d0c15544c020000000022c100000000000041884505003f0e87 .emp .emp))) (.node1
    0x1c480805a070e020167020000000016f10000000000000010610300142387 (.node1
    0xb160be5de01000000001d41000000000000018822040064a587 (.node1
    0x13041047a001000000001fc10000000000002188620500932987 (.node1
    0x8c3861117a3c418445d020000000024810000000000000000a50200405187 .emp .emp) .emp) (.node1
    0x1b0c13d65d010000000021e10000000000000008e20300746d87 .emp .emp)) (.node1
    0x3c403a531cf0e0e94c602000000001ec1000000000000010c420400460787 (.node1
    0xb0c123600010000000020e10000000000000100820400648b87 .emp .emp) (.node1
    0x1f0c16347301000000002341000000000000119045050041cf87 .emp .emp))))) (.node1
    0x6380c44ac1ac03112a020000000017b100000000000021844205000fe0c7 (.node1
    0xa401304ec28e04c13a020000000018d10000000000000008650300110147 (.node1
    0x12381cc97449207325c02000000001a510000000000003284410500208247 (.node1
    0x22382b53c48920ad4f002000000001ca1000000000004308822060048c447 (.node1
    0x44800d0000000000022118c4206006fe847 (.node1
    0x208c16d675010000000023a10000000000000024450300777047 .emp .emp) .emp) (.node1
    0x188c13057501000000002161000000000000030c82040057ac47 .emp .emp)) (.node1
    0xc8c0c668f01000000001d9100000000000003082204007aa647 (.node1
    0x14561116f501000000002031000000000000000c620300876a47 (.node1
    0x248c18948f010000000024b10000000000000008c5030043d247 .emp .emp) .emp) (.node1
    0x1c5a150798010000000022910000000000002188450500922e47 .emp .emp))) (.node1
    0x69208d27e01000000001b61000000000000000861030022c347 (.node1
    0x2a382f5384a8c0bd4e002000000001d31000000000002210822060047e547 (.node1
    0x129410476001000000001fc100000000000021886205008ae947 (.node1
    0x22841806d4010000000024510000000000000000850200835147 .emp .emp) .emp) (.node1
    0x1a8c13b620010000000021d10000000000000000e202006ccd47 .emp .emp)) (.node1
    0xe8c0df58801000000001e71000000000008308c42060059e747 (.node1
    0x168c11c6ab010000000020a100000000000000186203007e2b47 .emp .emp) (.node1
    0x1f221615370100000000233100000000000000104503004fcf47 .emp .emp)))) (.node1
    0xe38190a1837a064285020000000019c100000000000021044105002341c7 (.node1
    0x164020459858e08116502000000001ae100000000000002084104001402c7 (.node1
    0x98c0b251c01000000001cd100000000000a30882206004c84c7 (.node1
    0x118c0f46a101000000001f31000000000000028c4204007ce8c7 (.node1
    0x219417759c01000000002401000000000000018c6504005c70c7 .emp .emp) .emp) (.node1
    0x66484e11b198e13846b020000000021b10000000000000000c20200414cc7 .emp .emp)) (.node1
    0x36383693e8d7e0da4f902000000001e41000000000004308c4206004966c7 (.node1
    0x158c11760701000000002071000000000000119062050069aac7 .emp .emp) (.node1
    0x76485752d5d8e15d4b402000000002301000000000000000c450300466ec7 .emp .emp))) (.node1
    0x1e4026495478e09925402000000001bd1000000000000000cc103002003c7 (.node1
    0xb8c0c160d01000000001d6100000000000002082204006a65c7 (.node1
    0x139610958e01000000001ff100000000000041886205005aa9c7 (.node1
    0x23961845e9010000000024810000000000000000a502006611c7 .emp .emp) .emp) (.node1
    0x1b8c14367001000000002221000000000000000145020076cdc7 .emp .emp)) (.node1
    0xf8c0e973701000000001ec1000000000000010c4204008607c7 (.node1
    0x178612778701000000002111000000000000010c8204008febc7 .emp .emp) (.node1
    0x1f941646320100000000235100000000000000144503006f0fc7 .emp .emp)))))) (.node1
    0x3380602ac0cc0180aa020000000016a100000000000003086104000a2067 (.node1
    0x53809c18814c02706102000000001741000000000000001861030006a0a7 (.node1
    0x93811425824804509502000000001871000000000000002042030008a127 (.node1
    0x11401bc82444e06f20802000000001a3100000000000022844105001ae227 (.node1
    0x214029c55884e0a715502000000001c61000000000000001c25030012e427 (.node1
    0x104c0ed5e101000000001ef1000000000000018c420400650827 (.node1
    0x204416969401000000002381000000000000001c4503007b5027 .emp .emp) .emp) (.node1
    0x184c12c59501000000002141000000000000020c8204005b8c27 .emp .emp)) (.node1
    0xc4c0c569e01000000001d8100000000000002882204007c8627 (.node1
    0x144c1116d501000000002031000000000000000c620300836a27 (.node1
    0x244c187638010000000024a10000000000000000c502006fd227 .emp .emp) .emp) (.node1
    0x1c4c1507780100000000229100000000000021884505008dee27 .emp .emp))) (.node1
    0x199823062464e08c18802000000001b510000000000000004610300164327 (.node1
    0xa4c0ba73501000000001d11000000000000010822040085c527 (.node1
    0x124c0fd68a01000000001f8100000000000000286203007a0927 (.node1
    0x894860130624e1804c0020000000024510000000000000000850200475127 .emp .emp) .emp) (.node1
    0x69384ed1f5a5213b47c020000000021d10000000000000000e20200426d27 .emp .emp)) (.node1
    0xe4c0de59701000000001e61000000000006308c4206005bc727 (.node1
    0x16ea11965701000000002091000000000000011462040073ab27 .emp .emp) (.node1
    0x1e4c16075501000000002321000000000000110c45050089cf27 .emp .emp)))) (.node1
    0xd3818066034c0601970200000000199100000000000011044105001741a7 (.node1
    0x15381f4adc54c07d2b602000000001ac100000000000001884104002682a7 (.node1
    0x25382c113494c0b044c02000000001cc100000000000830882206003f04a7 (.node1
    0x11440f065001000000001f11000000000000020c42040072c8a7 (.node1
    0x214c17379f010000000023e1000000000000010c6504009310a7 .emp .emp) .emp) (.node1
    0x194c1346fc010000000021810000000000000000a20200884ca7 .emp .emp)) (.node1
    0xd560d268601000000001df100000000000000018202007986a7 (.node1
    0x15441155eb010000000020610000000000000010620300664aa7 .emp .emp) (.node1
    0x1d4c15751c010000000022d100000000000051884505004c8ea7 .emp .emp))) (.node1
    0x1d3825480874c09520102000000001bb10000000000000008c103001a63a7 (.node1
    0xb4c0be5fe01000000001d41000000000000018822040068a5a7 (.node1
    0x134c10859d01000000001fe100000000000031886205005c89a7 (.node1
    0x234c1845c9010000000024810000000000000000a502006211a7 .emp .emp) .emp) (.node1
    0x1b4c13f6b1010000000021f100000000000000010202007eeda7 .emp .emp)) (.node1
    0xf4c0e971701000000001ec1000000000000010c4204008207a7 (.node1
    0x174212776701000000002111000000000000010c8204008bcba7 .emp .emp) (.node1
    0x1f441646120100000000235100000000000000144503006b0fa7 .emp .emp))))) (.node1
    0x7380e03841ee0380e0020000000017f100000000000000084203000a80e7 (.node1
    0xb4014c4702ce05311b0200000000191100000000000000000601000f0167 (.node1
    0x4d207618e01000000001a71000000000000008841040016a267 (.node1
    0x8d40ad77501000000001ca100000000000430882206008d8467 (.node1
    0x10d60f061001000000001f11000000000000020c4204006ac867 (.node1
    0x20cc17375f010000000023e1000000000000010c6504008ad067 .emp .emp) .emp) (.node1
    0x18cc1346bc010000000021810000000000000000a20200804c67 .emp .emp)) (.node1
    0xccc0ca67001000000001db1000000000000040822040076c667 (.node1
    0x53484551814ce11545f020000000020610000000000000010620300406a67 (.node1
    0x24cc18b6a9010000000024c10000000000000000e502007df267 .emp .emp) .emp) (.node1
    0x733855115dccc154456020000000022b100000000000031884505003fce67 .emp .emp))) (.node1
    0x1b48240ae46ce0902b802000000001b81000000000000000c61030026a367 (.node1
    0xacc0be5bd01000000001d410000000000000188220400608567 (.node1
    0x12cc10478001000000001fc100000000000021886205008ee967 (.node1
    0x22cc1806f4010000000024510000000000000000850200875167 .emp .emp) .emp) (.node1
    0x1ad613b640010000000021d10000000000000000e2020070cd67 .emp .emp)) (.node1
    0x35b83910acece0e342a02000000001e9100000000000c308c4206003cc767 (.node1
    0x5b3847d2596cc11f495020000000020c10000000000000020620300444b67 .emp .emp) (.node1
    0x1f0616155701000000002331000000000000001045030053ef67 .emp .emp)))) (.node1
    0xf5019cb003ce0672bf020000000019e100000000000031044105002721e7 (.node1
    0x17982148005ce0851ff02000000001b1100000000000001144104001a42e7 (.node1
    0x9cc0b867e01000000001d0100000000000006082204007884e7 (.node1
    0x11d60f569201000000001f41000000000000030c4204007b08e7 (.node1
    0x21cc17858d01000000002411000000000000020c6504005a90e7 .emp .emp) .emp) (.node1
    0x19c41385d1010000000021b10000000000000000c20200630ce7 .emp .emp)) (.node1
    0xdcc0da77a01000000001e41000000000004308c4206008e26e7 (.node1
    0x15c811861a0100000000208100000000000000146203006c0ae7 .emp .emp) (.node1
    0x1dcc15d6cd01000000002301000000000000000c450300826ee7 .emp .emp))) (.node1
    0x11b827888846809e22102000000001c0100000000000001162304001c83e7 (.node1
    0xc020c162d01000000001d6100000000000002082204006e65e7 (.node1
    0x13cc10d5230100000000201100000000000061886205004d49e7 (.node1
    0x23cc18660501000000002491000000000000008ca504006971e7 .emp .emp) .emp) (.node1
    0x1bcc149682010000000022510000000000000028450300790de7 .emp .emp)) (.node1
    0xfcc0ec75201000000001ee1000000000002210c4206008967e7 (.node1
    0x185012841e01000000002121000000000000210c8205003bcbe7 .emp .emp) (.node1
    0x1fcc164652010000000023510000000000000014450300730fe7 .emp .emp))))))) (.node1
    0x1b803436c06c00d0da0200000000163100000000000001886104000c2037 (.node1
    0x2c80501bc0ae01406e020000000016810000000000000288610400078057 (.node1
    0x4c009011812e02404502000000001721000000000000001461030004c097 (.node1
    0x22c04108d010000000018510000000000000110420400080117 (.node1
    0x10b81b454842206d15102000000001a11000000000000710441050012a217 (.node1
    0x20b82945cc8300a517202000000001c51000000000000001025030014e417 (.node1
    0x10360ed5cf01000000001ef1000000000000018c42040062c817 (.node1
    0x20221686b30100000000237100000000000000184503007f3017 .emp .emp) .emp) (.node1
    0x17ea12d44b01000000002141000000000000020c8204003eec17 .emp .emp)) (.node1
    0xc2c0c365a01000000001d710000000000002208220500740617 (.node1
    0x14c61116c501000000002031000000000000000c620300816a17 (.node1
    0x242c187628010000000024a10000000000000000c502006dd217 .emp .emp) .emp) (.node1
    0x1c341507680100000000229100000000000021884505008bee17 .emp .emp))) (.node1
    0x61808a23501000000001b4100000000000003144104001de317 (.node1
    0xa2c0ba72501000000001d11000000000000010822040083c517 (.node1
    0x12360fb68601000000001f71000000000000048c420400798917 (.node1
    0x222c17e58101000000002441000000000000038c650400591117 .emp .emp) .emp) (.node1
    0x6b001000000000000000884c204006fed17 .emp .emp)) (.node1
    0xeca0db50601000000001e51000000000084308c42070049a717 (.node1
    0x162c11864a010000000020810000000000000014620300720b17 .emp .emp) (.node1
    0x1e2415d6fd01000000002301000000000000000c450300886f17 .emp .emp)))) (.node1
    0xcc817c41832e05f1050200000000198100000000000000000901000d8197 (.node1
    0x14d01e8a6c52e07a29a02000000001aa1000000000000010841040024a297 (.node1
    0x92c0ad7a501000000001ca1000000000004308822060093c497 (.node1
    0x11360f064001000000001f11000000000000020c42040070c897 (.node1
    0x212c17378f010000000023e1000000000000010c650400911097 .emp .emp) .emp) (.node1
    0x192c1346ec010000000021810000000000000000a20200864c97 .emp .emp)) (.node1
    0xd2c0d067301000000001de10000000000000001620200772697 (.node1
    0x152c1155da010000000020610000000000000010620300642a97 (.node1
    0x252c18e66d010000000024e10000000000000001250200767297 .emp .emp) .emp) (.node1
    0x74b855d08dd32157422020000000022d100000000000051884505003c2e97 .emp .emp))) (.node1
    0x1d000ac52872e02b14902000000001761000000000000001c610300122397 (.node1
    0xb220be5ee01000000001d41000000000000018822040066a597 (.node1
    0x132c10650c01000000001fd100000000000421886206004a6997 (.node1
    0x232c1845b9010000000024810000000000000000a50200601197 .emp .emp) .emp) (.node1
    0x1b2c13f6a1010000000021f100000000000000010202007ced97 .emp .emp)) (.node1
    0xf2c0e970701000000001ec1000000000000010c420400800797 (.node1
    0x5cb849d3d172c1274f302000000002111000000000000010c820400490b97 .emp .emp) (.node1
    0x7cb8591201f2c16447f02000000002351000000000000001445030042af97 .emp .emp))))) (.node1
    0x18c034012010000000017d100000000000031844205000120d7 (.node1
    0xab814008829e050021020000000018f1000000000000000c650300024157 (.node1
    0x12d01d48fc4ae07523e02000000001a6100000000000062844105001e8257 (.node1
    0x8ac0ad76501000000001ca100000000000430882206008b8457 (.node1
    0x42b83c11f50b20f047c02000000001f11000000000000020c420400426857 (.node1
    0x82c05cd39a0ae1734e5020000000023e1000000000000010c650400481057 .emp .emp) .emp) (.node1
    0x62b84d12cd9661344b2020000000021810000000000000000a20200464c57 .emp .emp)) (.node1
    0xcac0c866201000000001da10000000000000388220400750657 (.node1
    0x25ac75a75b01001121620402000000000000080c620400904a57 (.node1
    0x92b862d2b64ac18b4ac020000000024c10000000000000000e5020045f257 .emp .emp) .emp) (.node1
    0x1cac15241f010000000022a100000000000421884506003bee57 .emp .emp))) (.node1
    0x1ab8234a746a208d29c02000000001b61000000000000000861030024c357 (.node1
    0x2ac82f9194aae0be46402000000001d41000000000000018822040040c557 (.node1
    0x129c10477001000000001fc100000000000021886205008ce957 (.node1
    0x22ac1806e4010000000024510000000000000000850200855157 .emp .emp) .emp) (.node1
    0x1aac13b630010000000021d10000000000000000e202006ecd57 .emp .emp)) (.node1
    0x3ab8385098eac0e142502000000001e8100000000000a308c4206003c8757 (.node1
    0x16ac11d68c010000000020b1000000000000001c6203007a4b57 .emp .emp) (.node1
    0x1eac16154701000000002331000000000000001045030051cf57 .emp .emp)))) (.node1
    0xeb8190a943a80642a4020000000019c100000000000021044105002541d7 (.node1
    0x16c820c5205ae08314702000000001af100000000000003884104001202d7 (.node1
    0x9ac0b457601000000001ce100000000000c308822060057c4d7 (.node1
    0x11ac0f46b101000000001f31000000000000028c4204007ee8d7 (.node1
    0x21a41775ac01000000002401000000000000018c6504005e70d7 .emp .emp) .emp) (.node1
    0x19ac1385c1010000000021b10000000000000000c20200610cd7 .emp .emp)) (.node1
    0xe3e0da76a01000000001e41000000000004308c4206008c26d7 (.node1
    0x15d411860a0100000000208100000000000000146203006a0ad7 .emp .emp) (.node1
    0x1db615d6bd01000000002301000000000000000c450300806ed7 .emp .emp))) (.node1
    0x1ec826c8dc7ae09b23602000000001be10000000000000018c103001e03d7 (.node1
    0xbac0c161d01000000001d6100000000000002082204006c65d7 (.node1
    0x13b410b5140100000000200100000000000051886205004b89d7 (.node1
    0x23a41845f9010000000024810000000000000000a502006811d7 .emp .emp) .emp) (.node1
    0x1bac145683010000000022310000000000000001650200792dd7 .emp .emp)) (.node1
    0xfac0e974701000000001ec1000000000000010c4204008807d7 (.node1
    0x17ac12779701000000002111000000000000010c820400920bd7 .emp .emp) (.node1
    0x1fa4164642010000000023510000000000000014450300710fd7 .emp .emp)))))) (.node1
    0x3c806c4f40ee01b13c020000000016c1000000000000218c610500112077 (.node1
    0x5b80ac27816c02b09d02000000001761000000000000001c6103000940b7 (.node1
    0x9b811c0f026c04703b02000000001891000000000000000045020003e137 (.node1
    0x11c01bc8a046e06f22702000000001a3100000000000022844105001ce237 (.node1
    0x86c09050101000000001b81000000000000000c6103004a2437 (.node1
    0x103c0ed5f101000000001ef1000000000000018c420400670837 (.node1
    0x207616b66701000000002391000000000000002045030075b037 .emp .emp) .emp) (.node1
    0x186212e51b01000000002151000000000000028c8204004c6c37 .emp .emp)) (.node1
    0xc760c56ae01000000001d8100000000000002882204007e8637 (.node1
    0x146c1116e501000000002031000000000000000c620300856a37 (.node1
    0x2436187648010000000024a10000000000000000c5020071d237 .emp .emp) .emp) (.node1
    0x1c6c150788010000000022910000000000002188450500900e37 .emp .emp))) (.node1
    0x19b823069c66c08c1a602000000001b510000000000000004610300184337 (.node1
    0xa6c0ba74501000000001d11000000000000010822040087c537 (.node1
    0x49c04113a126e1044e702000000001fc10000000000002188620500482937 (.node1
    0x226c1806c4010000000024510000000000000000850200815137 .emp .emp) .emp) (.node1
    0x1a7613b610010000000021d10000000000000000e202006acd37 .emp .emp)) (.node1
    0xe6c0de5a701000000001e61000000000006308c4206005dc737 (.node1
    0x166c11c69b010000000020a100000000000000186203007c2b37 .emp .emp) (.node1
    0x79b8585105e5e1614400200000000233100000000000000104503003e4f37 .emp .emp)))) (.node1
    0xdb81806dc36c0601b60200000000199100000000000011044105001941b7 (.node1
    0x15c01f4b5456e07d2d402000000001ac100000000000001884104002882b7 (.node1
    0x25b82c908c9720b242202000000001cd100000000000a30882206003c24b7 (.node1
    0x116c0f265d01000000001f21000000000000220c4205007468b7 (.node1
    0x216c17550b010000000023f1000000000000210c6505004a50b7 .emp .emp) .emp) (.node1
    0x196c137754010000000021a10000000000000088a2040089acb7 .emp .emp)) (.node1
    0x3bb0365118d6e0d844502000000001e31000000000014308c4206003e86b7 (.node1
    0x156c1155fb010000000020610000000000000010620300684ab7 .emp .emp) (.node1
    0x1d6c159576010000000022e1000000000000618845050057ceb7 .emp .emp))) (.node1
    0x1dc025488076e09521f02000000001bb10000000000000008c103001c63b7 (.node1
    0x2dc03051dcb6e0c147602000000001d6100000000000002082204004205b7 (.node1
    0x136c1085ad01000000001fe100000000000031886205005e89b7 (.node1
    0x236c1845d9010000000024810000000000000000a502006411b7 .emp .emp) .emp) (.node1
    0x1b761406920100000000220100000000000000012202007b0db7 .emp .emp)) (.node1
    0xfa20e972701000000001ec1000000000000010c4204008407b7 (.node1
    0x177612777701000000002111000000000000010c8204008dcbb7 .emp .emp) (.node1
    0x1f6c1646220100000000235100000000000000144503006d0fb7 .emp .emp))))) (.node1
    0x7b80ec4981ec03b1250200000000181100000000000011084205000fc0f7 (.node1
    0x2e0057083010000000019410000000000000000280200074177 (.node1
    0x13b81d86b44e20761ac02000000001a71000000000000008841040018a277 (.node1
    0x8f60ad78501000000001ca100000000000430882206008fa477 (.node1
    0x10ec0f062001000000001f11000000000000020c4204006cc877 (.node1
    0x20ec17376f010000000023e1000000000000010c6504008cd077 .emp .emp) .emp) (.node1
    0x18ec1346cc010000000021810000000000000000a20200824c77 .emp .emp)) (.node1
    0xcec0cc68301000000001dc10000000000000488220400792677 (.node1
    0x14f61155ba010000000020610000000000000010620300602a77 (.node1
    0x93b863128e4ec18c4a2020000000024d10000000000000001050200453277 .emp .emp) .emp) (.node1
    0x1cec1545a5010000000022b100000000000031884505005d8e77 .emp .emp))) (.node1
    0x1bd0240b5c6ee0902d602000000001b81000000000000000c61030028a377 (.node1
    0xaf40be5cd01000000001d410000000000000188220400628577 (.node1
    0x12f610479001000000001fc10000000000002188620500912977 (.node1
    0x105d138d38e0be271271c17c4e44e203001811924602000000000000004085030048d177 .emp .emp) .emp)
    (.node1 0x1ae413b650010000000021d10000000000000000e2020072cd77 .emp .emp)) (.node1
    0xea80e657c01000000001ea100000000000e308c420600586777 (.node1
    0x49404892696ee121499020000000020d10000000000000024620300448b77 .emp .emp) (.node1
    0x1eec16156701000000002331000000000000001045030055ef77 .emp .emp)))) (.node1
    0xfd019cb7c3ee0672de020000000019e100000000000031044105002921f7 (.node1
    0x17b82148785ec08521d02000000001b1100000000000001144104001c42f7 (.node1
    0x9ec0ba70501000000001d1100000000000001082204007fc4f7 (.node1
    0x11f40f766501000000001f51000000000000038c4204007568f7 (.node1
    0x21ec17a51301000000002421000000000000028c6504004b70f7 .emp .emp) .emp) (.node1
    0x19ec1385e1010000000021b10000000000000000c20200650cf7 .emp .emp)) (.node1
    0xe260da78a01000000001e41000000000004308c4206009066f7 (.node1
    0x15e211862a0100000000208100000000000000146203006e0af7 .emp .emp) (.node1
    0x1dec15d6dd01000000002301000000000000000c450300846ef7 .emp .emp))) (.node1
    0x1fc02807487ee0a01d102000000001c2100000000000000042503001763f7 (.node1
    0xbec0c163d01000000001d6100000000000002082204007065f7 (.node1
    0x13f610f5820100000000202100000000000071886205005929f7 (.node1
    0x8fb861d22e3de18748a020000000024a10000000000000000c502004371f7 .emp .emp) .emp) (.node1
    0x1bea14d4580100000000227100000000000001884505003fedf7 .emp .emp)) (.node1
    0x3fb83b51a0fec0ed46702000000001ef1000000000000018c4204004107f7 (.node1
    0x5fb84ad1557e812b45402000000002131000000000000018c8204003fabf7 .emp .emp) (.node1
    0x1fec16665f01000000002361000000000000011445040074aff7 .emp .emp)))))))))
noncomputable def hTbl_LLR : NatTbl :=
    (.node1 0x580184ac03400612a020000000015f100000000000431086106000fe00b (.node1
    0x18006139010000000015f1000000000004310861060010e013 (.node1
    0x12802808004600a01f020000000016110000000000063108610600022023 (.node1
    0x21804413008401104b020000000016610000000000000208610400052043 (.node1
    0x4280803141060200c4020000000016f100000000000000106103000aa083 (.node1
    0x8180f014c20003c05202000000001821000000000000000c42030005a103 (.node1
    0x10281ac5a040606b16702000000001a010000000000004104410500142203 (.node1
    0x20202807a48060a01e802000000001c21000000000000000425030018e403 (.node1
    0x10040ed5bb01000000001ef1000000000000018c420400604803 (.node1
    0x200416869f0100000000237100000000000000184503007cb003 .emp .emp) .emp) (.node1
    0x17fc12b5a001000000002131000000000000018c8204005cec03 .emp .emp)) (.node1
    0xc040c164901000000001d61000000000000020822040071e603 (.node1
    0x140a1114bb01000000002031000000000000000c62030046ea03 (.node1
    0x2404187614010000000024a10000000000000000c502006b5203 .emp .emp) .emp) (.node1
    0x70185413bdc041504ee02000000002291000000000000218845050048ae03 .emp .emp))) (.node1
    0x181821c8d060408723302000000001b2100000000000021144105001dc303 (.node1
    0xa040ba71101000000001d110000000000000108220400814503 (.node1
    0x12040f966f01000000001f61000000000000040c42040076a903 (.node1
    0x20ac17d51e01000000002431000000000000030c6504004cb103 .emp .emp) .emp) (.node1
    0x1a041385ed010000000021b10000000000000000c20200668d03 .emp .emp)) (.node1
    0xe040da79601000000001e41000000000004308c42060091e703 (.node1
    0x15fc1186360100000000208100000000000000146203006f8b03 .emp .emp) (.node1
    0x1e0415d6e901000000002301000000000000000c45030085ef03 .emp .emp)))) (.node1
    0xc1816c2cc30a05b0b2020000000019610000000000000000480200096183 (.node1
    0x14201e89d450607a27402000000001aa10000000000000108410400222283 (.node1
    0x9040ad79101000000001ca10000000000043088220600914483 (.node1
    0x11040f062c01000000001f11000000000000020c4204006e4883 (.node1
    0x210417377b010000000023e1000000000000010c6504008e5083 .emp .emp) .emp) (.node1
    0x19041346d8010000000021810000000000000000a2020083cc83 .emp .emp)) (.node1
    0xd040ce66101000000001dd1000000000000000142020074e683 (.node1
    0x15041155c601000000002061000000000000001062030061aa83 (.node1
    0x250418c696010000000024d100000000000000010502007b9283 .emp .emp) .emp) (.node1
    0x1d041545b1010000000022b100000000000031884505005f0e83 .emp .emp))) (.node1
    0x1c1808058470a020160020000000016f1000000000000001061030013a383 (.node1
    0xb040be5d901000000001d410000000000000188220400640583 (.node1
    0x130c10479c01000000001fc1000000000000218862050092a983 (.node1
    0x23041837580100000000247100000000000000888504008a3183 .emp .emp) .emp) (.node1
    0x1b0413d659010000000021e10000000000000008e2030073ed83 .emp .emp)) (.node1
    0x122c0e867c01000000001eb1000000000000060c420400784783 (.node1
    0x16fa121679010000000020d1000000000000002462030077eb83 .emp .emp) (.node1
    0x1f04161573010000000023310000000000000010450300576f83 .emp .emp))))) (.node1
    0x6180b437c18402d0de0200000000177100000000000000000c01000c60c3 (.node1
    0xa281304d028604c133020000000018d10000000000000008650300108143 (.node1
    0x12201cc95448607325402000000001a510000000000003284410500200243 (.node1
    0x22182b53a89360ad4e902000000001ca10000000000043088220600484443 (.node1
    0x10840ed5fd01000000001ef1000000000000018c420400688843 (.node1
    0x208416d671010000000023a1000000000000002445030076f043 .emp .emp) .emp) (.node1
    0x187c13052601000000002161000000000000030c8204004dac43 .emp .emp)) (.node1
    0xc600c768b01000000001d9100000000000003082204007a2643 (.node1
    0x14841116f101000000002031000000000000000c62030086ea43 (.node1
    0x2484187654010000000024a10000000000000000c50200735243 .emp .emp) .emp) (.node1
    0x1c8415079401000000002291000000000000218845050091ae43 .emp .emp))) (.node1
    0x1a282349dc68608d27602000000001b610000000000000008610300224343 (.node1
    0x447138d38c89227127191244e44e203000bb141d202000000000001010822050048c543 (.node1
    0x12ac10475c01000000001fc100000000000021886205008a6943 (.node1
    0x228c1806d001000000002451000000000000000085020082d143 .emp .emp) .emp) (.node1
    0x1a8413b61c010000000021d10000000000000000e202006c4d43 .emp .emp)) (.node1
    0x3a1837d128e8a0df44902000000001e71000000000008308c4206003ec743 (.node1
    0x167a11c6a7010000000020a100000000000000186203007dab43 .emp .emp) (.node1
    0x1e841615330100000000233100000000000000104503004f4f43 .emp .emp)))) (.node1
    0x38a06427e010000000019c1000000000000210441050022c1c3 (.node1
    0x4ea08015f01000000001ae100000000000002084104001382c3 (.node1
    0x97c0b251801000000001cd100000000000a30882206004c04c3 (.node1
    0x11840f469d01000000001f31000000000000028c4204007c68c3 (.node1
    0x21ba17759801000000002401000000000000018c6504005bf0c3 .emp .emp) .emp) (.node1
    0x66284e1195986138464020000000021b10000000000000000c2020040ccc3 .emp .emp)) (.node1
    0xd8a0da4f201000000001e41000000000004308c42060048e6c3 (.node1
    0x1584117603010000000020710000000000001190620500692ac3 .emp .emp) (.node1
    0x1d8415b586010000000022f1000000000000718845050059aec3 .emp .emp))) (.node1
    0x74409824e01000000001bd1000000000000000cc103001f83c3 (.node1
    0x2e18305234b840c148c02000000001d6100000000000002082204004385c3 (.node1
    0x138410958a01000000001ff100000000000041886205005a29c3 (.node1
    0x23841845e5010000000024810000000000000000a502006591c3 .emp .emp) .emp) (.node1
    0x6e1850d261b88143497020000000022210000000000000001450200446dc3 .emp .emp)) (.node1
    0xf7a0e973301000000001ec1000000000000010c4204008587c3 (.node1
    0x178412778301000000002111000000000000010c8204008f4bc3 .emp .emp) (.node1
    0x1f8416462e0100000000235100000000000000144503006e8fc3 .emp .emp)))))) (.node1
    0x31806028c0c40180a2020000000016a1000000000000030861040009a063 (.node1
    0x5180981681440260590200000000173100000000000011946105000620a3 (.node1
    0x91810c2ac2440430aa0200000000186100000000000000144203000a2123 (.node1
    0x11181bc80844406f20102000000001a3100000000000022844105001a6223 (.node1
    0x211829c5388480a714d02000000001c61000000000000001c250304126423 (.node1
    0x10440ed5db01000000001ef1000000000000018c420400644823 (.node1
    0x204c16969001000000002381000000000000001c4503007ad023 .emp .emp) .emp) (.node1
    0x184412c59101000000002141000000000000020c8204005b0c23 .emp .emp)) (.node1
    0xa4a0c469a01000000001d8100000000000002882204007c0623 (.node1
    0x14441116d101000000002031000000000000000c62030082ea23 (.node1
    0x244e187634010000000024a10000000000000000c502006f5223 .emp .emp) .emp) (.node1
    0x1c441507740100000000229100000000000021884505008d6e23 .emp .emp))) (.node1
    0x191822c93463008b24c02000000001b4100000000000003144104001f6323 (.node1
    0xa440ba73101000000001d110000000000000108220400854523 (.node1
    0x124e0fd68601000000001f810000000000000028620300798923 (.node1
    0x89286012ea2461804b902000000002451000000000000000085020046d123 .emp .emp) .emp) (.node1
    0x1a4413a609010000000021c1000000000000008cc2040069ed23 .emp .emp)) (.node1
    0x392837914ce460de45202000000001e61000000000006308c4206003f8723 (.node1
    0x1644118656010000000020810000000000000014620300738b23 .emp .emp) (.node1
    0x1e3e15f75101000000002321000000000000110c450500894f23 .emp .emp)))) (.node1
    0xd1818064034406018f02000000001991000000000000110441050016c1a3 (.node1
    0x15181f4abc58407d2ae02000000001ac100000000000001884104002602a3 (.node1
    0x9440af50d01000000001cb100000000008430882207004a84a3 (.node1
    0x114c0f064c01000000001f11000000000000020c4204007248a3 (.node1
    0x214417379b010000000023e1000000000000010c6504009290a3 .emp .emp) .emp) (.node1
    0x19441346f8010000000021810000000000000000a2020087cca3 .emp .emp)) (.node1
    0xd440d268201000000001df100000000000000018202007906a3 (.node1
    0x154c1155e701000000002061000000000000001062030065caa3 .emp .emp) (.node1
    0x1d3c157518010000000022d100000000000051884505004c0ea3 .emp .emp))) (.node1
    0x1d182547e87840951f902000000001bb10000000000000008c1030019e3a3 (.node1
    0xb440be5fa01000000001d4100000000000001882204006825a3 (.node1
    0x134410859901000000001fe100000000000031886205005c09a3 (.node1
    0x23441845c5010000000024810000000000000000a502006191a3 .emp .emp) .emp) (.node1
    0x1b4413f6ad010000000021f100000000000000010202007e6da3 .emp .emp)) (.node1
    0xf440e971301000000001ec1000000000000010c4204008187a3 (.node1
    0x174412776301000000002111000000000000010c8204008b4ba3 .emp .emp) (.node1
    0x1f4c16460e0100000000235100000000000000144503006a8fa3 .emp .emp))))) (.node1
    0x7180dc0281c8037009020000000017e100000000000061844205000080e3 (.node1
    0xb2814c4542c60531140200000000191100000000000000000601000e8163 (.node1
    0x13281d861c4c607618602000000001a710000000000000088410400162263 (.node1
    0x8c40ad77101000000001ca100000000000430882206008d0463 (.node1
    0x10c40f060c01000000001f11000000000000020c4204006a4863 (.node1
    0x83185cd3f20c41734fb020000000023e1000000000000010c650400499063 .emp .emp) .emp) (.node1
    0x18c41346b8010000000021810000000000000000a202007fcc63 .emp .emp)) (.node1
    0x3318329260cc80ca49702000000001db10000000000000408220400446663 (.node1
    0x14c411475901000000002051000000000000110c6205008a4a63 (.node1
    0x24c418b6a5010000000024c10000000000000000e502007d7263 .emp .emp) .emp) (.node1
    0x1cc415444f010000000022b100000000000031884505003f4e63 .emp .emp))) (.node1
    0x1b20240ac46c60902b002000000001b81000000000000000c610300262363 (.node1
    0xac40be5b901000000001d410000000000000188220400600563 (.node1
    0x12ba10477c01000000001fc100000000000021886205008e6963 (.node1
    0x22c41806f001000000002451000000000000000085020086d163 .emp .emp) .emp) (.node1
    0x1ac413b63c010000000021d10000000000000000e20200704d63 .emp .emp)) (.node1
    0xec40e151a01000000001e8100000000000a308c4206004c4763 (.node1
    0x16c411d698010000000020b1000000000000001c6203007bcb63 .emp .emp) (.node1
    0x1ec4161553010000000023310000000000000010450300536f63 .emp .emp)))) (.node1
    0xf2819cae43c60672b8020000000019e1000000000000310441050026a1e3 (.node1
    0x52c08427101000000001b01000000000000001441040021e2e3 (.node1
    0x9c40b658601000000001cf100000000000e308822060059a4e3 (.node1
    0x11c40f568e01000000001f41000000000000030c4204007a88e3 (.node1
    0x21c417858901000000002411000000000000020c6504005a10e3 .emp .emp) .emp) (.node1
    0x19cc1385cd010000000021b10000000000000000c20200628ce3 .emp .emp)) (.node1
    0xdc40da77601000000001e41000000000004308c4206008da6e3 (.node1
    0x15cc1186160100000000208100000000000000146203006b8ae3 .emp .emp) (.node1
    0x1dc415d6c901000000002301000000000000000c45030081eee3 .emp .emp))) (.node1
    0x84649c14201000000001bf100000000000000000201001183e3 (.node1
    0xbc40c162901000000001d6100000000000002082204006de5e3 (.node1
    0x13c410d51f0100000000201100000000000061886205004cc9e3 (.node1
    0x23be18560101000000002491000000000000008ca5040068f1e3 .emp .emp) .emp) (.node1
    0x1bc414767f010000000022410000000000000001c5020078ade3 .emp .emp)) (.node1
    0xfc20eb4de01000000001ee1000000000002210c42060047a7e3 (.node1
    0x17ba1277a301000000002111000000000000010c820400938be3 .emp .emp) (.node1
    0x1fce16464e010000000023510000000000000014450300728fe3 .emp .emp))))))) (.node1
    0x5800d0d30100000000163100000000000001886104000ba033 (.node1
    0x2980501a009a014067020000000016810000000000000288610400070053 (.node1
    0x4980900fc14602403e020000000017210000000000000014610300044093 (.node1
    0x8a80fc1bc22603f06e020000000018410000000000000010420300078113 (.node1
    0x10e01b452842606d14902000000001a110000000000007104410500122213 (.node1
    0x20982945b08240a516b02000000001c510000000000000010250300146413 (.node1
    0x10240ed5cb01000000001ef1000000000000018c420400624813 (.node1
    0x20241686af0100000000237100000000000000184503007eb013 .emp .emp) .emp) (.node1
    0x182412b5b001000000002131000000000000018c8204005eec13 .emp .emp)) (.node1
    0x309830d244c240c349002000000001d71000000000000220822050043e613 (.node1
    0x14241116c101000000002031000000000000000c62030080ea13 (.node1
    0x2424187624010000000024a10000000000000000c502006d5213 .emp .emp) .emp) (.node1
    0x1c1c1507640100000000229100000000000021884505008b6e13 .emp .emp))) (.node1
    0x18a02249a862608926902000000001b310000000000000194410400216313 (.node1
    0xa1c0ba72101000000001d110000000000000108220400834513 (.node1
    0x12240fb68201000000001f71000000000000048c420400790913 (.node1
    0x222417e57d01000000002441000000000000038c650400589113 .emp .emp) .emp) (.node1
    0x1a241385fd010000000021b10000000000000000c20200688d13 .emp .emp)) (.node1
    0xe240da7a601000000001e41000000000004308c42060093e713 (.node1
    0x1624118646010000000020810000000000000014620300718b13 .emp .emp) (.node1
    0x1e2c15d6f901000000002301000000000000000c45030087ef13 .emp .emp)))) (.node1
    0xc9817c3fc32a05f0fe0200000000198100000000000000000901000d0193 (.node1
    0x14a81e8a4c52607a29202000000001aa10000000000000108410400242293 (.node1
    0x9240ad7a101000000001ca10000000000043088220600934493 (.node1
    0x11240f063c01000000001f11000000000000020c420400704893 (.node1
    0x212417378b010000000023e1000000000000010c650400909093 .emp .emp) .emp) (.node1
    0x19241346e8010000000021810000000000000000a2020085cc93 .emp .emp)) (.node1
    0xd240d066f01000000001de1000000000000000162020076a693 (.node1
    0x15241155d601000000002061000000000000001062030063aa93 (.node1
    0x251c18e669010000000024e1000000000000000125020075f293 .emp .emp) .emp) (.node1
    0x1d24155592010000000022c100000000000041884505005b2e93 .emp .emp))) (.node1
    0x1c980805fc72002017e020000000016f1000000000000001061030015a393 (.node1
    0xb240be5ea01000000001d410000000000000188220400662593 (.node1
    0x132410650801000000001fd1000000000004218862060049e993 (.node1
    0x23241845b5010000000024810000000000000000a502005f9193 .emp .emp) .emp) (.node1
    0x1b2413f69d010000000021f100000000000000010202007c6d93 .emp .emp)) (.node1
    0x3c983a5374f240e94dc02000000001ec1000000000000010c420400478793 (.node1
    0x171e1274ed01000000002111000000000000010c820400488b93 .emp .emp) (.node1
    0x7ca05911e5f26164478020000000023510000000000000014450300422f93 .emp .emp))))) (.node1
    0x6980c45041a4031140020000000017b100000000000021844205001160d3 (.node1
    0x2aa05001a010000000018f1000000000000000c65030001c153 (.node1
    0x12a81d48dc4a607523602000000001a6100000000000062844105001e0253 (.node1
    0x8a40ad76101000000001ca100000000000430882206008b0453 (.node1
    0x10a40ef60901000000001f01000000000002318c42060069e853 (.node1
    0x222e172578010000000023d1000000000000050c65040057f053 .emp .emp) .emp) (.node1
    0x18a413258501000000002171000000000000038c820400598c53 .emp .emp)) (.node1
    0xcc60c949401000000001da10000000000000388220400442653 (.node1
    0x14a411170101000000002031000000000000000c62030088ea53 (.node1
    0x24a418b4a5010000000024c10000000000000000e50200457253 .emp .emp) .emp) (.node1
    0x1ca41507a401000000002291000000000000218845050093ae53 .emp .emp))) (.node1
    0x1ae0234a546a608d29402000000001b610000000000000008610300244353 (.node1
    0x2a982f9178b5a0be45d02000000001d410000000000000188220400404553 (.node1
    0x12a010476c01000000001fc100000000000021886205008c6953 (.node1
    0x22a41806e001000000002451000000000000000085020084d153 .emp .emp) .emp) (.node1
    0x1aa413b62c010000000021d10000000000000000e202006e4d53 .emp .emp)) (.node1
    0xea40df59401000000001e71000000000008308c4206005b6753 (.node1
    0x5a984752816aa11d49f020000000020b1000000000000001c62030044eb53 .emp .emp) (.node1
    0x1ea4161543010000000023310000000000000010450300514f53 .emp .emp)))) (.node1
    0xe98190a7439a06429c020000000019c1000000000000210441050024c1d3 (.node1
    0x16982045f458e08117c02000000001ae100000000000002084104001582d3 (.node1
    0x9a40b452701000000001ce100000000000c30882206004dc4d3 (.node1
    0x11a40f46ad01000000001f31000000000000028c4204007e68d3 (.node1
    0x21ac1775a801000000002401000000000000018c6504005df0d3 .emp .emp) .emp) (.node1
    0x19a41385bd010000000021b10000000000000000c20200608cd3 .emp .emp)) (.node1
    0xda40da76601000000001e41000000000004308c4206008ba6d3 (.node1
    0x569846121d5a8118486020000000020810000000000000014620300432ad3 .emp .emp) (.node1
    0x1da415d6b901000000002301000000000000000c4503007feed3 .emp .emp))) (.node1
    0x1e982649b078e09926b02000000001bd1000000000000000cc103002183d3 (.node1
    0xba40c161901000000001d6100000000000002082204006be5d3 (.node1
    0x13a410b5100100000000200100000000000051886205004b09d3 (.node1
    0x23ac1845f5010000000024810000000000000000a502006791d3 .emp .emp) .emp) (.node1
    0x93a8519279ba614549d02000000002231000000000000000165020044cdd3 .emp .emp)) (.node1
    0xfa40e974301000000001ec1000000000000010c4204008787d3 (.node1
    0x17a412779301000000002111000000000000010c820400918bd3 .emp .emp) (.node1
    0x1fac16463e010000000023510000000000000014450300708fd3 .emp .emp)))))) (.node1
    0x39806c4d80da01b135020000000016c1000000000000218c61050010a073 (.node1
    0x5980a423c16402908e0200000000175100000000000001186104000820b3 (.node1
    0x258047034010000000018910000000000000000450200036133 (.node1
    0x11a01bc88046606f21f02000000001a3100000000000022844105001c6233 (.node1
    0x85e0aa4fd01000000001b81000000000000000c61030049a433 (.node1
    0x10640ed5ed01000000001ef1000000000000018c420400668833 (.node1
    0x206416b663010000000023910000000000000020450300753033 .emp .emp) .emp) (.node1
    0x186412e51701000000002151000000000000028c8204004bec33 .emp .emp)) (.node1
    0xc640c56aa01000000001d8100000000000002882204007e0633 (.node1
    0x146e1116e101000000002031000000000000000c62030084ea33 (.node1
    0x2464187644010000000024a10000000000000000c50200715233 .emp .emp) .emp) (.node1
    0x1c6a1507840100000000229100000000000021884505008f6e33 .emp .emp))) (.node1
    0x199823068066408c19f02000000001b51000000000000000461030017c333 (.node1
    0xa640ba74101000000001d110000000000000108220400874533 (.node1
    0x126410257901000000001fb1000000000000a188620500580933 (.node1
    0x22641806c001000000002451000000000000000085020080d133 .emp .emp) .emp) (.node1
    0x1a6413b60c010000000021d10000000000000000e202006a4d33 .emp .emp)) (.node1
    0xe5a0de5a301000000001e61000000000006308c4206005d4733 (.node1
    0x59a84712a566611c4a8020000000020a1000000000000001862030045ab33 .emp .emp) (.node1
    0x1e6a1614390100000000233100000000000000104503003dcf33 .emp .emp)))) (.node1
    0xd981806bc3640601ae02000000001991000000000000110441050018c1b3 (.node1
    0x55007d2cd01000000001ac100000000000001884104002802b3 (.node1
    0x9640b059201000000001cc100000000000830882206005b24b3 (.node1
    0x11640f265901000000001f21000000000000220c42050073e8b3 (.node1
    0x2164175507010000000023f1000000000000210c65050049d0b3 .emp .emp) .emp) (.node1
    0x65984dd3859641374e0020000000021a10000000000000088a2040047ecb3 .emp .emp)) (.node1
    0xd620d647101000000001e11000000000004008c42060040c6b3 (.node1
    0x156e1155f701000000002061000000000000001062030067cab3 .emp .emp) (.node1
    0x1d64159527010000000022e100000000000061884505004dceb3 .emp .emp))) (.node1
    0x75009521801000000001bb10000000000000008c103001be3b3 (.node1
    0xb640c060601000000001d5100000000000231882206006985b3 (.node1
    0x13641085a901000000001fe100000000000031886205005e09b3 (.node1
    0x23641845d5010000000024810000000000000000a502006391b3 .emp .emp) .emp) (.node1
    0x1b6414068e0100000000220100000000000000012202007a8db3 .emp .emp)) (.node1
    0xf640e972301000000001ec1000000000000010c4204008387b3 (.node1
    0x176412777301000000002111000000000000010c8204008d4bb3 .emp .emp) (.node1
    0x1f5416461e0100000000235100000000000000144503006c8fb3 .emp .emp))))) (.node1
    0x7980e03dc1e40380f6020000000017f100000000000000084203000c20f3 (.node1
    0xba015c1f02e605707b02000000001941000000000000000028020006c173 (.node1
    0x13e01d86944e60761a402000000001a710000000000000088410400182273 (.node1
    0x8e40ad78101000000001ca100000000000430882206008f0473 (.node1
    0x10e40f061c01000000001f11000000000000020c4204006c4873 (.node1
    0x20e417376b010000000023e1000000000000010c6504008c5073 .emp .emp) .emp) (.node1
    0x18e41346c8010000000021810000000000000000a2020081cc73 .emp .emp)) (.node1
    0x3200335278ce60cc49d02000000001dc1000000000000048822040044c673 (.node1
    0x14e41155b60100000000206100000000000000106203005faa73 (.node1
    0x24e418b6b5010000000024c10000000000000000e502007f7273 .emp .emp) .emp) (.node1
    0x1ce41545a1010000000022b100000000000031884505005d0e73 .emp .emp))) (.node1
    0x1ba8240b3c6e60902ce02000000001b81000000000000000c610300282373 (.node1
    0xae40be5c901000000001d410000000000000188220400620573 (.node1
    0x12e410478c01000000001fc1000000000000218862050090a973 (.node1
    0x22da18070001000000002451000000000000000085020088d173 .emp .emp) .emp) (.node1
    0x1aec13b64c010000000021d10000000000000000e20200724d73 .emp .emp)) (.node1
    0xeda0e357401000000001e9100000000000c308c420600578773 (.node1
    0x16e411f66b010000000020c10000000000000020620300762b73 .emp .emp) (.node1
    0x1ee4161563010000000023310000000000000010450300556f73 .emp .emp)))) (.node1
    0xfb019cb5c3e60672d6020000000019e1000000000000310441050028a1f3 (.node1
    0x179821485c5e408521602000000001b1100000000000001144104001bc2f3 (.node1
    0x27a82e93649e60ba4d802000000001d1100000000000001082204004744f3 (.node1
    0x11e40f766101000000001f51000000000000038c42040074e8f3 (.node1
    0x222017b50f01000000002421000000000000028c6504004ad0f3 .emp .emp) .emp) (.node1
    0x19e41385dd010000000021b10000000000000000c20200648cf3 .emp .emp)) (.node1
    0xde40da78601000000001e41000000000004308c4206008fc6f3 (.node1
    0x15e41186260100000000208100000000000000146203006d8af3 .emp .emp) (.node1
    0x1de415d6d901000000002301000000000000000c45030083eef3 .emp .emp))) (.node1
    0x1fa02807287e60a01c902000000001c21000000000000000425030016e3f3 (.node1
    0xbda0c163901000000001d6100000000000002082204006fe5f3 (.node1
    0x13e410f57e01000000002021000000000000718862050058a9f3 (.node1
    0x23ea187483010000000024a10000000000000000c5020042f1f3 .emp .emp) .emp) (.node1
    0x1be414b67e010000000022610000000000000034450300788df3 .emp .emp)) (.node1
    0xfde0ed46101000000001ef1000000000000018c4204004087f3 (.node1
    0x171012a44e01000000002131000000000000018c8204003f2bf3 .emp .emp) (.node1
    0x1fe416665b010000000023610000000000000114450400742ff3 .emp .emp)))))))) (.node1
    0x1400901201000000001611000000000006310861060001201b (.node1
    0x15803430c07600d0c20200000000163100000000000001886104000a802b (.node1
    0x9401305801000000001671000000000002320861060006004b (.node1
    0x4600803541160200d4020000000016f100000000000000106103000bc08b (.node1
    0x21a03f06001000000001841000000000000001042030006810b (.node1
    0x10581ac5dc3fe06b17602000000001a01000000000000410441050015220b (.node1
    0x205828c7d48140a31f402000000001c41000000000000110425050019c40b (.node1
    0x10140ed5c301000000001ef1000000000000018c42040061480b (.node1
    0x200a1686a70100000000237100000000000000184503007db00b .emp .emp) .emp) (.node1
    0x181c12b5a801000000002131000000000000018c8204005dec0b .emp .emp)) (.node1
    0xc140c165101000000001d61000000000000020822040072e60b (.node1
    0x14141116b901000000002031000000000000000c6203007fea0b (.node1
    0x241418761c010000000024a10000000000000000c502006c520b .emp .emp) .emp) (.node1
    0x1c3c15075c0100000000229100000000000021884505008a6e0b .emp .emp))) (.node1
    0x185822496c61408925a02000000001b31000000000000019441040020630b (.node1
    0xa140ba71901000000001d11000000000000010822040082450b (.node1
    0x12140f967701000000001f61000000000000040c42040077a90b (.node1
    0x220c17c52601000000002431000000000000030c6504004db10b .emp .emp) .emp) (.node1
    0x1a1c1385f5010000000021b10000000000000000c20200678d0b .emp .emp)) (.node1
    0xe1e0da79e01000000001e41000000000004308c42060092e70b (.node1
    0x161c11863e010000000020810000000000000014620300708b0b .emp .emp) (.node1
    0x1e1415d6f101000000002301000000000000000c45030086ef0b .emp .emp)))) (.node1
    0xc5817424831805d091020000000019710000000000000000a8020008618b (.node1
    0x14701e8a1051607a28302000000001aa1000000000000010841040023228b (.node1
    0x9140ad79901000000001ca1000000000004308822060092448b (.node1
    0x111e0f063401000000001f11000000000000020c4204006f488b (.node1
    0x2114173783010000000023e1000000000000010c6504008f508b .emp .emp) .emp) (.node1
    0x19141346e0010000000021810000000000000000a2020084cc8b .emp .emp)) (.node1
    0xd0c0ce66901000000001dd1000000000000000142020075e68b (.node1
    0x15141155ce01000000002061000000000000001062030062aa8b (.node1
    0x251418e661010000000024e1000000000000000125020074f28b .emp .emp) .emp) (.node1
    0x1d1415558a010000000022c100000000000041884505005a2e8b .emp .emp))) (.node1
    0x71a02016f010000000016f1000000000000001061030014a38b (.node1
    0xb140be5e201000000001d41000000000000018822040065258b (.node1
    0x13141047a401000000001fc1000000000000218862050093a98b (.node1
    0x8c68611196316184464020000000024810000000000000000a5020040d18b .emp .emp) .emp) (.node1
    0x1b1413f4a5010000000021f10000000000000001020200456d8b .emp .emp)) (.node1
    0xf0e0e94ce01000000001ec1000000000000010c42040046878b (.node1
    0x189e12657801000000002101000000000000050c82040057eb8b .emp .emp) (.node1
    0x1f14163603010000000023410000000000001190450500692f8b .emp .emp))))) (.node1
    0x6600c44c8196031131020000000017b100000000000021844205001060cb (.node1
    0x2b404d004010000000018e1000000000000010865040000014b (.node1
    0x12701cc99049607326302000000001a51000000000000328441050021024b (.node1
    0x22682b53e08960ad4f702000000001ca1000000000004308822060049444b (.node1
    0x108e0ee60101000000001f01000000000002318c42060068e84b (.node1
    0x208a16d679010000000023a1000000000000002445030077f04b .emp .emp) .emp) (.node1
    0x189413257d01000000002171000000000000038c820400588c4b .emp .emp)) (.node1
    0xc940c669301000000001d9100000000000003082204007b264b (.node1
    0x149c1116f901000000002031000000000000000c62030087ea4b (.node1
    0x2494189659010000000024b10000000000000008c5030073f24b .emp .emp) .emp) (.node1
    0x1c9c15079c01000000002291000000000000218845050092ae4b .emp .emp))) (.node1
    0x1a58234a1868208d28502000000001b61000000000000000861030023434b (.node1
    0xa940bd75401000000001d31000000000002210822060089a54b (.node1
    0x128c10476401000000001fc100000000000021886205008b694b (.node1
    0x22941806d801000000002451000000000000000085020083d14b .emp .emp) .emp) (.node1
    0x1a9413b624010000000021d10000000000000000e202006d4d4b .emp .emp)) (.node1
    0xe9c0df58c01000000001e71000000000008308c4206005a674b (.node1
    0x169411c6af010000000020a100000000000000186203007eab4b .emp .emp) (.node1
    0x1e9416153b010000000023310000000000000010450300504f4b .emp .emp)))) (.node1
    0xe58190a3839006428d020000000019c1000000000000210441050023c1cb (.node1
    0x16582045b859a08116d02000000001ae100000000000002084104001482cb (.node1
    0x9940b451f01000000001ce100000000000c30882206004cc4cb (.node1
    0x11940f46a501000000001f31000000000000028c4204007d68cb (.node1
    0x218c1775a001000000002401000000000000018c6504005cf0cb .emp .emp) .emp) (.node1
    0x19941385b5010000000021b10000000000000000c202005f8ccb .emp .emp)) (.node1
    0xd940da75e01000000001e41000000000004308c4206008aa6cb (.node1
    0x56604611e5596118478020000000020810000000000000014620300422acb .emp .emp) (.node1
    0x1d9a15d4bb01000000002301000000000000000c45030046eecb .emp .emp))) (.node1
    0x1e5826497479a09925c02000000001bd1000000000000000cc103002083cb (.node1
    0xb940c161101000000001d6100000000000002082204006ae5cb (.node1
    0x139410959201000000001ff100000000000041886205005b29cb (.node1
    0x23941845ed010000000024810000000000000000a502006691cb .emp .emp) .emp) (.node1
    0x1b9e143674010000000022210000000000000001450200774dcb .emp .emp)) (.node1
    0xf940e973b01000000001ec1000000000000010c4204008687cb (.node1
    0x179412778b01000000002111000000000000010c820400908bcb .emp .emp) (.node1
    0x1f8c1646360100000000235100000000000000144503006f8fcb .emp .emp)))))) (.node1
    0x3580682580d001a095020000000016b1000000000000048861040008a06b (.node1
    0x55809c1a81540270690200000000174100000000000000186103000720ab (.node1
    0x95811c09827804702502000000001891000000000000000045020002612b (.node1
    0x11601bc84445606f21002000000001a3100000000000022844105001b622b (.node1
    0x215829c5788400a715d02000000001c61000000000000001c25030013642b (.node1
    0x10540ed5e501000000001ef1000000000000018c42040065882b (.node1
    0x205416969801000000002381000000000000001c4503007bd02b .emp .emp) .emp) (.node1
    0x189012f50f01000000002151000000000000028c8204004acc2b .emp .emp)) (.node1
    0xc5e0c56a201000000001d8100000000000002882204007d062b (.node1
    0x14541116d901000000002031000000000000000c62030083ea2b (.node1
    0x245418763c010000000024a10000000000000000c5020070522b .emp .emp) .emp) (.node1
    0x1c4a15077c0100000000229100000000000021884505008e6e2b .emp .emp))) (.node1
    0x195823064065408c18f02000000001b51000000000000000461030016c32b (.node1
    0xa540ba73901000000001d11000000000000010822040086452b (.node1
    0x12540ff67e01000000001f91000000000000003462030078892b (.node1
    0x22541806b80100000000245100000000000000008502007fd12b .emp .emp) .emp) (.node1
    0x1a5a13b483010000000021d10000000000000000e2020042ed2b .emp .emp)) (.node1
    0xe540de59b01000000001e61000000000006308c4206005c472b (.node1
    0x165411a65b010000000020910000000000000114620400742b2b .emp .emp) (.node1
    0x1e5416075901000000002321000000000000110c4505008a4f2b .emp .emp)))) (.node1
    0xd5818068035406019f02000000001991000000000000110441050017c1ab (.node1
    0x15601f4af855607d2bd02000000001ac100000000000001884104002702ab (.node1
    0x9540b058a01000000001cc100000000000830882206005a24ab (.node1
    0x11540f065401000000001f11000000000000020c4204007348ab (.node1
    0x214a1737a3010000000023e1000000000000010c6504009390ab .emp .emp) .emp) (.node1
    0x194a134700010000000021810000000000000000a2020088ccab .emp .emp)) (.node1
    0xd540d268a01000000001df100000000000000018202007a06ab (.node1
    0x15541155ef01000000002061000000000000001062030066caab .emp .emp) (.node1
    0x1d5415951f010000000022e100000000000061884505004cceab .emp .emp))) (.node1
    0x1d6025482475609520802000000001bb10000000000000008c103001ae3ab (.node1
    0xb520bf47201000000001d51000000000002318822060041a5ab (.node1
    0x13541085a101000000001fe100000000000031886205005d09ab (.node1
    0x235c1845cd010000000024810000000000000000a502006291ab .emp .emp) .emp) (.node1
    0x1b5413f6b5010000000021f100000000000000010202007f6dab .emp .emp)) (.node1
    0xf540e971b01000000001ec1000000000000010c4204008287ab (.node1
    0x175412776b01000000002111000000000000010c8204008c4bab .emp .emp) (.node1
    0x1f5c1646160100000000235100000000000000144503006b8fab .emp .emp))))) (.node1
    0x7600e03a01d60380e7020000000017f100000000000000084203000b00eb (.node1
    0x14804a44a0290094093851c12712703000541019202000000000000000206020011016b (.node1
    0x13581d86584c207619502000000001a71000000000000008841040017226b (.node1
    0x8cc0ad77901000000001ca100000000000430882206008e046b (.node1
    0x10d40f061401000000001f11000000000000020c4204006b486b (.node1
    0x20d4173763010000000023e1000000000000010c6504008b506b .emp .emp) .emp) (.node1
    0x18d41346c0010000000021810000000000000000a2020080cc6b .emp .emp)) (.node1
    0xcde0ca67401000000001db1000000000000040822040077466b (.node1
    0x14da11546601000000002061000000000000001062030040ea6b (.node1
    0x24d418b6ad010000000024c10000000000000000e502007e726b .emp .emp) .emp) (.node1
    0x1cd4154599010000000022b100000000000031884505005c0e6b .emp .emp))) (.node1
    0x1b70240b006d60902bf02000000001b81000000000000000c61030027236b (.node1
    0xad40be5c101000000001d41000000000000018822040061056b (.node1
    0x12da10478401000000001fc100000000000021886205008f696b (.node1
    0x22d41806f801000000002451000000000000000085020087d16b .emp .emp) .emp) (.node1
    0x1ad413b644010000000021d10000000000000000e20200714d6b .emp .emp)) (.node1
    0xed40e352101000000001e9100000000000c308c4206004d076b (.node1
    0x16d411f663010000000020c10000000000000020620300752b6b .emp .emp) (.node1
    0x1edc16155b010000000023310000000000000010450300546f6b .emp .emp)))) (.node1
    0xf5819cb203be0672c7020000000019e1000000000000310441050027a1eb (.node1
    0x175821481c5d408520602000000001b1100000000000001144104001ac2eb (.node1
    0x27582e932ca8e0ba4ca02000000001d1100000000000001082204004644eb (.node1
    0x11d40f569601000000001f41000000000000030c4204007b88eb (.node1
    0x21d417859101000000002411000000000000020c6504005b10eb .emp .emp) .emp) (.node1
    0x19d41385d5010000000021b10000000000000000c20200638ceb .emp .emp)) (.node1
    0xdd40da77e01000000001e41000000000004308c4206008ea6eb (.node1
    0x15c411861e0100000000208100000000000000146203006c8aeb .emp .emp) (.node1
    0x1dd415d6d101000000002301000000000000000c45030082eeeb .emp .emp))) (.node1
    0x1f582806ec8160a01ba02000000001c21000000000000000425030015e3eb (.node1
    0xbd40c163101000000001d6100000000000002082204006ee5eb (.node1
    0x13d410d5270100000000201100000000000061886205004dc9eb (.node1
    0x23d418660901000000002491000000000000008ca5040069f1eb .emp .emp) .emp) (.node1
    0x1bde149686010000000022510000000000000028450300798deb .emp .emp)) (.node1
    0xfd40ec75601000000001ee1000000000002210c42060089e7eb (.node1
    0x17d412950701000000002121000000000000210c82050049cbeb .emp .emp) (.node1
    0x1fd4164656010000000023510000000000000014450300738feb .emp .emp))))))) (.node1
    0x1d80404980740101250200000000165100000000000221886106000fc03b (.node1
    0xb401608d01000000001691000000000000228861050008005b (.node1
    0x12802404d01000000001721000000000000001461030005409b (.node1
    0x23204309c01000000001861000000000000001442030009211b (.node1
    0x10d81b456843006d15902000000001a11000000000000710441050013221b (.node1
    0x20e02945ec8360a517a02000000001c51000000000000001025030015641b (.node1
    0x10340ed5d301000000001ef1000000000000018c42040063481b (.node1
    0x80d85a528203a16949f02000000002381000000000000001c45030044f01b .emp .emp) .emp) (.node1
    0x183412c58901000000002141000000000000020c8204005a0c1b .emp .emp)) (.node1
    0xc340c365e01000000001d71000000000000220822050074861b (.node1
    0x14341116c901000000002031000000000000000c62030081ea1b (.node1
    0x243418762c010000000024a10000000000000000c502006e521b .emp .emp) .emp) (.node1
    0x1c3015076c0100000000229100000000000021884505008c6e1b .emp .emp))) (.node1
    0x18d822c8f463808b23c02000000001b4100000000000003144104001e631b (.node1
    0xa340ba72901000000001d11000000000000010822040084451b (.node1
    0x12340fb68a01000000001f71000000000000048c4204007a091b (.node1
    0x223417e58501000000002441000000000000038c65040059911b .emp .emp) .emp) (.node1
    0x1a2e139601010000000021c1000000000000008cc2040068ed1b .emp .emp)) (.node1
    0xe340dc50a01000000001e51000000000084308c4207004a271b (.node1
    0x163e11864e010000000020810000000000000014620300728b1b .emp .emp) (.node1
    0x1e3415d70101000000002301000000000000000c45030088ef1b .emp .emp)))) (.node1
    0x17c806000000000008601044107001c819b (.node1
    0x14f01e8a8c53607a2a202000000001aa1000000000000010841040025229b (.node1
    0x24d82bd0849340af42002000000001cb100000000008430882207003c049b (.node1
    0x11340f064401000000001f11000000000000020c42040071489b (.node1
    0x2134173793010000000023e1000000000000010c65040091909b .emp .emp) .emp) (.node1
    0x19341346f0010000000021810000000000000000a2020086cc9b .emp .emp)) (.node1
    0xd340d067701000000001de1000000000000000162020077a69b (.node1
    0x15341155df01000000002061000000000000001062030064ca9b .emp .emp) (.node1
    0x1d34157510010000000022d100000000000051884505004b0e9b .emp .emp))) (.node1
    0x1cd80ac54872a02b15102000000001761000000000000001c61030012a39b (.node1
    0xb340be5f201000000001d41000000000000018822040067259b (.node1
    0x133410844f01000000001fe100000000000031886205003f499b (.node1
    0x23341845bd010000000024810000000000000000a5020060919b .emp .emp) .emp) (.node1
    0x1b3413f6a5010000000021f100000000000000010202007d6d9b .emp .emp)) (.node1
    0xf340e970b01000000001ec1000000000000010c42040080879b (.node1
    0x5cd849d3f17341274fb02000000002111000000000000010c820400498b9b .emp .emp) (.node1
    0x7cd859121df38164486020000000023510000000000000014450300432f9b .emp .emp))))) (.node1
    0x6d80d40641ba035018020000000017d1000000000000318442050001a0db (.node1
    0xae81480302b605200b02000000001901000000000000001865030000a15b (.node1
    0x12f01d491c4b607524602000000001a6100000000000062844105001f025b (.node1
    0x8b40ad76901000000001ca100000000000430882206008c045b (.node1
    0x10ba0f048301000000001f11000000000000020c42040042e85b (.node1
    0x20ae1734ed010000000023e1000000000000010c65040048905b .emp .emp) .emp) (.node1
    0x62e84d12e98b61344b9020000000021810000000000000000a2020046cc5b .emp .emp)) (.node1
    0xcb40c866601000000001da1000000000000038822040075865b (.node1
    0x14ae11375101000000002051000000000000110c620500894a5b (.node1
    0x24b418b69d010000000024c10000000000000000e502007c725b .emp .emp) .emp) (.node1
    0x1cb4152508010000000022a1000000000004218845060049ee5b .emp .emp))) (.node1
    0x1ad8234a946b008d2a402000000001b61000000000000000861030025435b (.node1
    0x2ae82f91b0ab60be46b02000000001d41000000000000018822040041455b (.node1
    0x12b410477401000000001fc100000000000021886205008d695b (.node1
    0x22b41806e801000000002451000000000000000085020085d15b .emp .emp) .emp) (.node1
    0x1abe13b634010000000021d10000000000000000e202006f4d5b .emp .emp)) (.node1
    0xeb40e151201000000001e8100000000000a308c4206004b475b (.node1
    0x16bc11d690010000000020b1000000000000001c6203007acb5b .emp .emp) (.node1
    0x1eb416154b010000000023310000000000000010450300524f5b .emp .emp)))) (.node1
    0x3b40652aa010000000019d1000000000046210441070025a1db (.node1
    0x16f020c5405b608314f02000000001af100000000000003884104001282db (.node1
    0x9b40b657e01000000001cf100000000000e308822060058a4db (.node1
    0x11b40f46b501000000001f31000000000000028c4204007f68db (.node1
    0x21b41775b001000000002401000000000000018c6504005ef0db .emp .emp) .emp) (.node1
    0x19b41385c5010000000021b10000000000000000c20200618cdb .emp .emp)) (.node1
    0xdb40da76e01000000001e41000000000004308c4206008ca6db (.node1
    0x15bc11860e0100000000208100000000000000146203006a8adb .emp .emp) (.node1
    0x1db415d6c101000000002301000000000000000c45030080eedb .emp .emp))) (.node1
    0x1ef026c8fc7b609b23e02000000001be10000000000000018c103001e83db (.node1
    0xbb40c162101000000001d6100000000000002082204006ce5db (.node1
    0x13ac10b5180100000000200100000000000051886205004c09db (.node1
    0x23b41845fd010000000024810000000000000000a502006891db .emp .emp) .emp) (.node1
    0x1bb414568701000000002231000000000000000165020079addb .emp .emp)) (.node1
    0xfb40e974b01000000001ec1000000000000010c4204008887db (.node1
    0x17b412779b01000000002111000000000000010c820400928bdb .emp .emp) (.node1
    0x1fb4164646010000000023510000000000000014450300718fdb .emp .emp)))))) (.node1
    0xf401d005010000000016d1000000000004218c61060000207b (.node1
    0x5d80ac29417802b0a402000000001761000000000000001c61030009c0bb (.node1
    0x27404a058010000000018b1000000000000009045040006013b (.node1
    0x11d81bc8c046006f22f02000000001a3100000000000022844105001d623b (.node1
    0x87409050501000000001b81000000000000000c6103044aa43b (.node1
    0x107c0ed5f501000000001ef1000000000000018c42040067883b (.node1
    0x207416b66b01000000002391000000000000002045030076303b .emp .emp) .emp) (.node1
    0x171c13151e01000000002161000000000000030c8204004cac3b .emp .emp)) (.node1
    0xc740c56b201000000001d8100000000000002882204007f063b (.node1
    0x14741116e901000000002031000000000000000c62030085ea3b (.node1
    0x247c18764c010000000024a10000000000000000c5020072523b .emp .emp) .emp) (.node1
    0x1c7415078c01000000002291000000000000218845050090ae3b .emp .emp))) (.node1
    0x19d82306bc67408c1ae02000000001b51000000000000000461030018c33b (.node1
    0xa740ba74901000000001d11000000000000010822040088453b (.node1
    0x49d84113bd2741044ee02000000001fc1000000000000218862050048a93b (.node1
    0x22741806c801000000002451000000000000000085020081d13b .emp .emp) .emp) (.node1
    0x1a7413b614010000000021d10000000000000000e202006b4d3b .emp .emp)) (.node1
    0xe740de5ab01000000001e61000000000006308c4206005e473b (.node1
    0x167411c69f010000000020a100000000000000186203007cab3b .emp .emp) (.node1
    0x1e7416152b0100000000233100000000000000104503004e4f3b .emp .emp)))) (.node1
    0x3740631f3010000000019b1000000000044110441070019a1bb (.node1
    0x15e01f4b7457607d2dc02000000001ac100000000000001884104002902bb (.node1
    0x9740b251001000000001cd100000000000a30882206004b04bb (.node1
    0x11740f44a501000000001f31000000000000028c4204004568bb (.node1
    0x20a017644e01000000002401000000000000018c6504003f30bb .emp .emp) .emp) (.node1
    0x1974137758010000000021a10000000000000088a204008a2cbb .emp .emp)) (.node1
    0xd740d857b01000000001e31000000000014308c4206005846bb (.node1
    0x15741155ff01000000002061000000000000001062030068cabb .emp .emp) (.node1
    0x1d7415b57e010000000022f1000000000000718845050058aebb .emp .emp))) (.node1
    0x1de02548a077609522702000000001bb10000000000000008c103001ce3bb (.node1
    0xb6e0c147e01000000001d6100000000000002082204004285bb (.node1
    0x13741085b101000000001fe100000000000031886205005f09bb (.node1
    0x23741845dd010000000024810000000000000000a502006491bb .emp .emp) .emp) (.node1
    0x1b741406960100000000220100000000000000012202007b8dbb .emp .emp)) (.node1
    0xf740e972b01000000001ec1000000000000010c4204008487bb (.node1
    0x177412777b01000000002111000000000000010c8204008e4bbb .emp .emp) (.node1
    0x1f741646260100000000235100000000000000144503006d8fbb .emp .emp))))) (.node1
    0x7d80f01101f403c04302000000001821000000000000000c42030004a0fb (.node1
    0xbd815c22c2f405708a02000000001941000000000000000028020007c17b (.node1
    0x13d81d86d44f00761b402000000001a71000000000000008841040019227b (.node1
    0x8f40ad78901000000001ca1000000000004308822060090247b (.node1
    0x10f40f062401000000001f11000000000000020c4204006d487b (.node1
    0x20f4173773010000000023e1000000000000010c6504008d507b .emp .emp) .emp) (.node1
    0x18fc1346d0010000000021810000000000000000a2020082cc7b .emp .emp)) (.node1
    0xcf40cc68701000000001dc1000000000000048822040079a67b (.node1
    0x14f41155be01000000002061000000000000001062030060aa7b (.node1
    0x24f418c68e010000000024d100000000000000010502007a927b .emp .emp) .emp) (.node1
    0x1cf41545a9010000000022b100000000000031884505005e0e7b .emp .emp))) (.node1
    0x1bf0240b7c6f60902de02000000001b81000000000000000c61030029237b (.node1
    0xaec0be5d101000000001d41000000000000018822040063057b (.node1
    0x12f410479401000000001fc1000000000000218862050091a97b (.node1
    0x8bd860d3862f41834e002000000002471000000000000008885040047f17b .emp .emp) .emp) (.node1
    0x1af413b654010000000021d10000000000000000e20200734d7b .emp .emp)) (.node1
    0xefc0e558001000000001ea100000000000e308c42060058e77b (.node1
    0x16f4121671010000000020d1000000000000002462030076eb7b .emp .emp) (.node1
    0x1efe16156b010000000023310000000000000010450300566f7b .emp .emp)))) (.node1
    0x42a068142010000000019f100000000000431044106001181fb (.node1
    0x17d82148985f408522502000000001b1100000000000001144104001cc2fb (.node1
    0x9f40ba70901000000001d1100000000000001082204008044fb (.node1
    0x11ec0f766901000000001f51000000000000038c42040075e8fb (.node1
    0x21f417a51701000000002421000000000000028c6504004bf0fb .emp .emp) .emp) (.node1
    0x19f41385e5010000000021b10000000000000000c20200658cfb .emp .emp)) (.node1
    0xdfc0da78e01000000001e41000000000004308c42060090e6fb (.node1
    0x15f411862e0100000000208100000000000000146203006e8afb .emp .emp) (.node1
    0x1dfe15d6e101000000002301000000000000000c45030084eefb .emp .emp))) (.node1
    0x7e00a01d901000000001c21000000000000000425030017e3fb (.node1
    0xbf40c164101000000001d61000000000000020822040070e5fb (.node1
    0x13f410f58601000000002021000000000000718862050059a9fb (.node1
    0x23f418760c010000000024a10000000000000000c502006a51fb .emp .emp) .emp) (.node1
    0x1bf414e57901000000002281000000000000a188450500580dfb .emp .emp)) (.node1
    0x3fd83b51c0ff40ed46f02000000001ef1000000000000018c4204004187fb (.node1
    0x182a12b59801000000002131000000000000018c8204005bebfb .emp .emp) (.node1
    0x7fe85a12a5ff61684a802000000002371000000000000001845030045affb .emp .emp)))))))))
noncomputable def hTbl_LRL : NatTbl :=
    (.node1 0x4e00000000000000040108610600056009 (.node1
    0x880184d8016006135020000000015f1000000000004310861060010a011 (.node1
    0x10802807004000a01b02000000001611000000000006310861060001e021 (.node1
    0x21804412008201104702000000001661000000000000020861040004e041 (.node1
    0x40807c04010001f00f020000000016e1000000000000618c610500010081 (.node1
    0x8100f013c20203c04e02000000001821000000000000000c420300056101 (.node1
    0x10081ac59040006b16302000000001a01000000000000410441050013e201 (.node1
    0x20082807947f60a01e402000000001c21000000000000000425030018a401 (.node1
    0x10000ed5b901000000001ef1000000000000018c420400600801 (.node1
    0x200016869d0100000000237100000000000000184503007c7001 .emp .emp) .emp) (.node1
    0x180a12b59e01000000002131000000000000018c8204005cac01 .emp .emp)) (.node1
    0xc000c164701000000001d61000000000000020822040071a601 (.node1
    0x50084452e14001114b702000000002031000000000000000c62030046aa01 (.node1
    0x23f8187612010000000024a10000000000000000c502006b1201 .emp .emp) .emp) (.node1
    0x70085413b1c061504eb020000000022910000000000002188450500486e01 .emp .emp))) (.node1
    0x63608623101000000001b2100000000000021144105001d8301 (.node1
    0x9f60ba70f01000000001d110000000000000108220400810501 (.node1
    0x3c103e92692020f949902000000001f61000000000000040c420400448901 (.node1
    0x88085f10a620417c42802000000002431000000000000030c6504003cb101 .emp .emp) .emp) (.node1
    0x19f81385eb010000000021b10000000000000000c20200664d01 .emp .emp)) (.node1
    0xe000da79401000000001e41000000000004308c42060091a701 (.node1
    0x160a1186340100000000208100000000000000146203006f4b01 .emp .emp) (.node1
    0x1e3a15d6e701000000002301000000000000000c45030085af01 .emp .emp)))) (.node1
    0x2fe05b0af010000000019610000000000000000480200092181 (.node1
    0x14081e47d45000791f402000000001a91000000000002208841060019c281 (.node1
    0x9000ad78f01000000001ca10000000000043088220600910481 (.node1
    0x10f60f062a01000000001f11000000000000020c4204006e0881 (.node1
    0x20f8173779010000000023e1000000000000010c6504008e1081 .emp .emp) .emp) (.node1
    0x19001346d6010000000021810000000000000000a20200838c81 .emp .emp)) (.node1
    0x3408339258d000ce49502000000001dd10000000000000001420200444681 (.node1
    0x14fc1155c4010000000020610000000000000010620300616a81 (.node1
    0x24f818c694010000000024d100000000000000010502007b5281 .emp .emp) .emp) (.node1
    0x1cf61545af010000000022b100000000000031884505005ece81 .emp .emp))) (.node1
    0x1c0824851470009214402000000001b91000000000000010c61040011c381 (.node1
    0xb320be5d701000000001d41000000000000018822040063c581 (.node1
    0x130010479a01000000001fc10000000000002188620500926981 (.node1
    0x230018375601000000002471000000000000008885040089f181 .emp .emp) .emp) (.node1
    0xd1e13c657010000000021e10000000000000008e2030073ad81 .emp .emp)) (.node1
    0xf000e558601000000001ea100000000000e308c42060059a781 (.node1
    0x1700121677010000000020d1000000000000002462030077ab81 .emp .emp) (.node1
    0x1f00161571010000000023310000000000000010450300572f81 .emp .emp))))) (.node1
    0x6180b434818202d0d10200000000177100000000000000000c01000b80c1 (.node1
    0xa081304c028004c12f020000000018d10000000000000008650300104141 (.node1
    0x47e07325101000000001a5100000000000032844105001fc241 (.node1
    0x22102b53988820ad4e502000000001ca10000000000043088220600480441 (.node1
    0x10800ed5fb01000000001ef1000000000000018c420400684841 (.node1
    0x208016d66f010000000023a1000000000000002445030076b041 .emp .emp) .emp) (.node1
    0x188a13052401000000002161000000000000030c8204004d6c41 .emp .emp)) (.node1
    0xc3e0c74a101000000001d910000000000000308220400450641 (.node1
    0x14781116ef01000000002031000000000000000c62030086aa41 (.node1
    0x2480187652010000000024a10000000000000000c50200731241 .emp .emp) .emp) (.node1
    0x1c78150792010000000022910000000000002188450500916e41 .emp .emp))) (.node1
    0x1a082349cc6c208d27202000000001b610000000000000008610300220341 (.node1
    0xa800ba74f01000000001d110000000000000108220400890541 (.node1
    0x4a084113e92721044f902000000001fc10000000000002188620500496941 (.node1
    0x22801806ce010000000024510000000000000000850200829141 .emp .emp) .emp) (.node1
    0x1a7c13b61a010000000021d10000000000000000e202006c0d41 .emp .emp)) (.node1
    0xe800de5b101000000001e61000000000006308c4206005f0741 (.node1
    0x168011c6a5010000000020a100000000000000186203007d6b41 .emp .emp) (.node1
    0x1e781615310100000000233100000000000000104503004f0f41 .emp .emp)))) (.node1
    0xe081909ec38006427a020000000019c100000000000021044105002281c1 (.node1
    0x58007f14301000000001ad1000000000000218841050011a2c1 (.node1
    0x98a0b251601000000001cd100000000000a30882206004bc4c1 (.node1
    0x11800f469b01000000001f31000000000000028c4204007c28c1 (.node1
    0x20a217659601000000002401000000000000018c6504005bb0c1 .emp .emp) .emp) (.node1
    0x197a138461010000000021b10000000000000000c20200408cc1 .emp .emp)) (.node1
    0x36083693bcd800da4ee02000000001e41000000000004308c42060048a6c1 (.node1
    0x157a11660101000000002071000000000000119062050068eac1 .emp .emp) (.node1
    0x1d7815b584010000000022f10000000000007188450500596ec1 .emp .emp))) (.node1
    0x78009723201000000001bc10000000000000108c104001da3c1 (.node1
    0x2e18305224b820c148802000000001d6100000000000002082204004345c1 (.node1
    0x138010958801000000001ff1000000000000418862050059e9c1 (.node1
    0x23ba1845e3010000000024810000000000000000a502006551c1 .emp .emp) .emp) (.node1
    0x799011000000000000048842505043dadc1 .emp .emp)) (.node1
    0xf800e973101000000001ec1000000000000010c4204008547c1 (.node1
    0x178012778101000000002111000000000000010c8204008f0bc1 .emp .emp) (.node1
    0x1f8016462c0100000000235100000000000000144503006e4fc1 .emp .emp)))))) (.node1
    0x3080602800c601809f020000000016a10000000000000308610400096061 (.node1
    0x14002505701000000001731000000000000119461050005e0a1 (.node1
    0x91810c29c2420430a602000000001861000000000000001442030009e121 (.node1
    0x11181bc7f844206f1fd02000000001a3100000000000022844105001a2221 (.node1
    0x215029c5288420a714902000000001c61000000000000001c250300122421 (.node1
    0x10400ed5d901000000001ef1000000000000018c420400640821 (.node1
    0x204016968e01000000002381000000000000001c4503007a9021 .emp .emp) .emp) (.node1
    0x184012c58f01000000002141000000000000020c8204005acc21 .emp .emp)) (.node1
    0x31083152acc3c0c54aa02000000001d81000000000000028822040045c621 (.node1
    0x14401116cf01000000002031000000000000000c62030082aa21 (.node1
    0x2448187632010000000024a10000000000000000c502006f1221 .emp .emp) .emp) (.node1
    0x1c401507720100000000229100000000000021884505008d2e21 .emp .emp))) (.node1
    0x190822c92463c08b24802000000001b4100000000000003144104001f2321 (.node1
    0xa400ba72f01000000001d110000000000000108220400850521 (.node1
    0x12480fd68401000000001f810000000000000028620300794921 (.node1
    0x223a1804b6010000000024510000000000000000850200469121 .emp .emp) .emp) (.node1
    0x1a4013a607010000000021c1000000000000008cc2040069ad21 .emp .emp)) (.node1
    0xe400de44f01000000001e61000000000006308c4206003f4721 (.node1
    0x1640118654010000000020810000000000000014620300734b21 .emp .emp) (.node1
    0x1e401604df01000000002321000000000000110c45050047cf21 .emp .emp)))) (.node1
    0xd1818063434206018c0200000000199100000000000011044105001681a1 (.node1
    0x54007c2ab01000000001ab1000000000002310841060025c2a1 (.node1
    0x9400af50b01000000001cb100000000008430882207004a44a1 (.node1
    0x11400f064a01000000001f11000000000000020c4204007208a1 (.node1
    0x2140173799010000000023e1000000000000010c6504009250a1 .emp .emp) .emp) (.node1
    0x19401346f6010000000021810000000000000000a20200878ca1 .emp .emp)) (.node1
    0x1b7c0d368001000000001df1000000000000000182020078c6a1 (.node1
    0x15401155e5010000000020610000000000000010620300658aa1 .emp .emp) (.node1
    0x1d4a157516010000000022d100000000000051884505004bcea1 .emp .emp))) (.node1
    0x1d080ac57872c02b15d02000000001761000000000000001c6103001363a1 (.node1
    0xb400be5f801000000001d41000000000000018822040067e5a1 (.node1
    0x134010859701000000001fe100000000000031886205005bc9a1 (.node1
    0x23401845c3010000000024810000000000000000a502006151a1 .emp .emp) .emp) (.node1
    0x1b4013f6ab010000000021f100000000000000010202007e2da1 .emp .emp)) (.node1
    0xf400e971101000000001ec1000000000000010c4204008147a1 (.node1
    0x174012776101000000002111000000000000010c8204008b0ba1 .emp .emp) (.node1
    0x1f4016460c0100000000235100000000000000144503006a4fa1 .emp .emp))))) (.node1
    0x7080d40901c0035023020000000017d100000000000031844205000400e1 (.node1
    0xb0814c4442c00531100200000000191100000000000000000601000e4161 (.node1
    0x13081d860c50207618202000000001a71000000000000008841040015e261 (.node1
    0x8c00ad76f01000000001ca100000000000430882206008cc461 (.node1
    0x10e80f060a01000000001f11000000000000020c4204006a0861 (.node1
    0x83185cd3e20c21734f7020000000023e1000000000000010c650400495061 .emp .emp) .emp) (.node1
    0x63084d13158c01344c4020000000021810000000000000000a20200478c61 .emp .emp)) (.node1
    0xcb60c866c01000000001da10000000000000388220400764661 (.node1
    0x14c011475701000000002051000000000000110c6205008a0a61 (.node1
    0x24c018b6a3010000000024c10000000000000000e502007d3261 .emp .emp) .emp) (.node1
    0x1cc015250e010000000022a100000000000421884506004aae61 .emp .emp))) (.node1
    0x1b0823cab46c008f2ac02000000001b71000000000000118861050025e361 (.node1
    0xac00be5b701000000001d4100000000000001882204005fc561 (.node1
    0x12c010477a01000000001fc100000000000021886205008e2961 (.node1
    0x22c01806ee010000000024510000000000000000850200869161 .emp .emp) .emp) (.node1
    0x1afa13b63a010000000021d10000000000000000e20200700d61 .emp .emp)) (.node1
    0xeb80e151801000000001e8100000000000a308c4206004c0761 (.node1
    0x16c011d696010000000020b1000000000000001c6203007b8b61 .emp .emp) (.node1
    0x1ec6161551010000000023310000000000000010450302530f61 .emp .emp)))) (.node1
    0xf6819cad43c20672b4020000000019e100000000000031044105002661e1 (.node1
    0x170820c5705c008315b02000000001af100000000000003884104001342e1 (.node1
    0x9b80b658401000000001cf100000000000e30882206005964e1 (.node1
    0x11c00f568c01000000001f41000000000000030c4204007a48e1 (.node1
    0x219c17958701000000002411000000000000020c65040059d0e1 .emp .emp) .emp) (.node1
    0x19c01385cb010000000021b10000000000000000c20200624ce1 .emp .emp)) (.node1
    0xdc00da77401000000001e41000000000004308c4206008d66e1 (.node1
    0x15c01186140100000000208100000000000000146203006b4ae1 .emp .emp) (.node1
    0x1dbc15d6c701000000002301000000000000000c45030081aee1 .emp .emp))) (.node1
    0x1f0826c92c7c009b24a02000000001be10000000000000018c103001f43e1 (.node1
    0xbb80c162701000000001d6100000000000002082204006da5e1 (.node1
    0x49884390ad3c210d42a0200000000201100000000000061886205003cc9e1 (.node1
    0x23c018647301000000002491000000000000008ca5040041d1e1 .emp .emp) .emp) (.node1
    0x1bc014767d010000000022410000000000000001c50200786de1 .emp .emp)) (.node1
    0x6c2138d38cd882712719b104e44e203000ea151ed02000000000001010c42050048c7e1 (.node1
    0x17c01277a101000000002111000000000000010c820400934be1 .emp .emp) (.node1
    0x1fc816464c010000000023510000000000000014450300724fe1 .emp .emp))))))) (.node1
    0x18803433805600d0cd0200000000163100000000000001886104000b4031 (.node1
    0x2900501900a201406302000000001681000000000000028861040006c051 (.node1
    0x1200231240100000000171100000000000011106105000fa091 (.node1
    0x21403f06b010000000018410000000000000010420300074111 (.node1
    0x40c06c14601000000001a11000000000000710441050011e211 (.node1
    0x20982945a08220a516702000000001c510000000000000010250300142411 (.node1
    0x10200ed5c901000000001ef1000000000000018c420400620811 (.node1
    0x20201686ad0100000000237100000000000000184503007e7011 .emp .emp) .emp) (.node1
    0x182012b5ae01000000002131000000000000018c8204005eac11 .emp .emp)) (.node1
    0xca40c248e01000000001d71000000000000220822050043a611 (.node1
    0x14181116bf01000000002031000000000000000c62030080aa11 (.node1
    0x2420187622010000000024a10000000000000000c502006d1211 .emp .emp) .emp) (.node1
    0x1c2a1507620100000000229100000000000021884505008b2e11 .emp .emp))) (.node1
    0x188822499860a08926502000000001b310000000000000194410400212311 (.node1
    0xa2a0ba71f01000000001d110000000000000108220400830511 (.node1
    0x11dc0fc68001000000001f71000000000000048c42040078c911 (.node1
    0x86f05fd12222217e44702000000002441000000000000038c6504003eb111 .emp .emp) .emp) (.node1
    0x1a201385fb010000000021b10000000000000000c20200684d11 .emp .emp)) (.node1
    0xe200da7a401000000001e41000000000004308c42060093a711 (.node1
    0x1620118644010000000020810000000000000014620300714b11 .emp .emp) (.node1
    0x1e2015d6f701000000002301000000000000000c45030087af11 .emp .emp)))) (.node1
    0x31e05f0fb0100000000198100000000000000000901000cc191 (.node1
    0x14881e8a4052007a28f02000000001aa1000000000000010841040023e291 (.node1
    0x9200ad79f01000000001ca10000000000043088220600930491 (.node1
    0x115a0f063a01000000001f11000000000000020c420400700891 (.node1
    0x2120173789010000000023e1000000000000010c650400903091 .emp .emp) .emp) (.node1
    0x19161346e6010000000021810000000000000000a20200858c91 .emp .emp)) (.node1
    0x3560345268d220d049902000000001de10000000000000001620200448691 (.node1
    0x15161155d4010000000020610000000000000010620300636a91 (.node1
    0x252a18e667010000000024e1000000000000000125020075b291 .emp .emp) .emp) (.node1
    0x1d18155590010000000022c100000000000041884505005aee91 .emp .emp))) (.node1
    0x1c900805ec72202017a020000000016f10000000000000010610300156391 (.node1
    0xb200be5e801000000001d41000000000000018822040065e591 (.node1
    0x13be10550601000000001fd1000000000004218862060049a991 (.node1
    0x8c886111c232018446f020000000024810000000000000000a50200419191 .emp .emp) .emp) (.node1
    0x1b2013f69b010000000021f100000000000000010202007c2d91 .emp .emp)) (.node1
    0x3c983a5364f220e94d802000000001ec1000000000000010c420400474791 (.node1
    0x5c8849d3a97d21274e902000000002111000000000000010c820400484b91 .emp .emp) (.node1
    0x1f2016360901000000002341000000000000119045050069ef91 .emp .emp))))) (.node1
    0x6980c44f41a203113c020000000017b100000000000021844205001120d1 (.node1
    0xa8814005c2a0050016020000000018f1000000000000000c650300018151 (.node1
    0x12881cc9c04a007326f02000000001a51000000000000328441050021c251 (.node1
    0x8a00ad75f01000000001ca100000000000430882206008ac451 (.node1
    0x10a00ef60701000000001f01000000000002318c42060069a851 (.node1
    0x209e1705b3010000000023c1000000000000000c6504005f5051 .emp .emp) .emp) (.node1
    0x18a013258301000000002171000000000000038c820400594c51 .emp .emp)) (.node1
    0xca00c669901000000001d9100000000000003082204007be651 (.node1
    0x14a01116ff01000000002031000000000000000c62030088aa51 (.node1
    0x24a018965f010000000024b10000000000000008c5030074b251 .emp .emp) .emp) (.node1
    0x1ca01507a2010000000022910000000000002188450500936e51 .emp .emp))) (.node1
    0x68c08d29101000000001b610000000000000008610300240351 (.node1
    0x2a902f9168aa20be45902000000001d410000000000000188220400400551 (.node1
    0x133210476a01000000001fc100000000000021886205008c2951 (.node1
    0x22a01806de010000000024510000000000000000850200849151 .emp .emp) .emp) (.node1
    0x1a9613b62a010000000021d10000000000000000e202006e0d51 .emp .emp)) (.node1
    0xea00df59201000000001e71000000000008308c4206005b2751 (.node1
    0x16a011c6b5010000000020a100000000000000186203007f6b51 .emp .emp) (.node1
    0x1ea0161541010000000023310000000000000010450300510f51 .emp .emp)))) (.node1
    0xe90190a643a2064298020000000019c100000000000021044105002481d1 (.node1
    0x16882045e45a008117802000000001ae100000000000002084104001542d1 (.node1
    0x9a00b452501000000001ce100000000000c30882206004d84d1 (.node1
    0x11a00f46ab01000000001f31000000000000028c4204007e28d1 (.node1
    0x21a01775a601000000002401000000000000018c6504005db0d1 .emp .emp) .emp) (.node1
    0x19a01385bb010000000021b10000000000000000c20200604cd1 .emp .emp)) (.node1
    0xd980da76401000000001e41000000000004308c4206008b66d1 (.node1
    0x15a611848301000000002081000000000000001462030042ead1 .emp .emp) (.node1
    0x1dc815d6b701000000002301000000000000000c4503007faed1 .emp .emp))) (.node1
    0x1e882649a07a009926702000000001bd1000000000000000cc103002143d1 (.node1
    0xba00c161701000000001d6100000000000002082204006ba5d1 (.node1
    0x4e8842d0993a010b4250200000000200100000000000051886205003c89d1 (.node1
    0x23a01845f3010000000024810000000000000000a502006751d1 .emp .emp) .emp) (.node1
    0x1ba014367a010000000022210000000000000001450200780dd1 .emp .emp)) (.node1
    0xfa00e974101000000001ec1000000000000010c4204008747d1 (.node1
    0x17a012779101000000002111000000000000010c820400914bd1 .emp .emp) (.node1
    0x1fa016463c010000000023510000000000000014450300704fd1 .emp .emp)))))) (.node1
    0x39006c4c80e201b131020000000016c1000000000000218c610500106071 (.node1
    0xa02808c01000000001751000000000000011861040007e0b1 (.node1
    0x98811c0c4256047030020000000018910000000000000000450200032131 (.node1
    0x11d01bc87046206f21b02000000001a3100000000000022844105001c2231 (.node1
    0x86009041b01000000001b81000000000000000c6103003be431 (.node1
    0x10580ed5eb01000000001ef1000000000000018c420400664831 (.node1
    0x206016b66101000000002391000000000000002045030074f031 .emp .emp) .emp) (.node1
    0x186012e51501000000002151000000000000028c8204004bac31 .emp .emp)) (.node1
    0xc480c56a801000000001d8100000000000002882204007dc631 (.node1
    0x14681116df01000000002031000000000000000c62030084aa31 (.node1
    0x2458187642010000000024a10000000000000000c50200711231 .emp .emp) .emp) (.node1
    0x1c601507820100000000229100000000000021884505008f2e31 .emp .emp))) (.node1
    0x198823067064a08c19b02000000001b510000000000000004610300178331 (.node1
    0xa560ba73f01000000001d110000000000000108220400870531 (.node1
    0x4f8040d11926210244502000000001fb1000000000000a1886205003e8931 (.node1
    0x22601806be010000000024510000000000000000850200809131 .emp .emp) .emp) (.node1
    0x1a8813b60a010000000021d10000000000000000e202006a0d31 .emp .emp)) (.node1
    0xe600de5a101000000001e61000000000006308c4206005d0731 (.node1
    0x166011c4a5010000000020a10000000000000018620300456b31 .emp .emp) (.node1
    0x79885850d9e601614350200000000233100000000000000104503003d8f31 .emp .emp)))) (.node1
    0xda01806ac3620601aa0200000000199100000000000011044105001881b1 (.node1
    0x15881f4b2855c07d2c902000000001ac1000000000000018841040027c2b1 (.node1
    0x9580b059001000000001cc100000000000830882206005ae4b1 (.node1
    0x11fe0f165701000000001f21000000000000220c42050073a8b1 (.node1
    0x85885d5086160175420020000000023f1000000000000210c6505003c10b1 .emp .emp) .emp) (.node1
    0x195e1364de010000000021a10000000000000088a2040047acb1 .emp .emp)) (.node1
    0x53500c0000000000000488442050040c6b1 (.node1
    0x15681155f5010000000020610000000000000010620300678ab1 .emp .emp) (.node1
    0x1d60159525010000000022e100000000000061884505004d8eb1 .emp .emp))) (.node1
    0x1d8825485475c09521402000000001bb10000000000000008c103001ba3b1 (.node1
    0xb600c060401000000001d5100000000000231882206006945b1 (.node1
    0x13601085a701000000001fe100000000000031886205005dc9b1 (.node1
    0x23601845d3010000000024810000000000000000a502006351b1 .emp .emp) .emp) (.node1
    0x1b6014068c0100000000220100000000000000012202007a4db1 .emp .emp)) (.node1
    0xf580e972101000000001ec1000000000000010c4204008347b1 (.node1
    0x176012777101000000002111000000000000010c8204008d0bb1 .emp .emp) (.node1
    0x1f6016461c0100000000235100000000000000144503006c4fb1 .emp .emp))))) (.node1
    0x7980e03cc1e20380f2020000000017f100000000000000084203000be0f1 (.node1
    0x2e6057078010000000019410000000000000000280200068171 (.node1
    0x4cc0761a101000000001a71000000000000008841040017e271 (.node1
    0x9120ad77f01000000001ca100000000000430882206008ec471 (.node1
    0x10dc0f061a01000000001f11000000000000020c4204006c0871 (.node1
    0x20e0173769010000000023e1000000000000010c6504008c1071 .emp .emp) .emp) (.node1
    0x18e01346c6010000000021810000000000000000a20200818c71 .emp .emp)) (.node1
    0xce00ca67a01000000001db10000000000000408220400780671 (.node1
    0x15081155b40100000000206100000000000000106203005f6a71 (.node1
    0x24d618b6b3010000000024c10000000000000000e502007f3271 .emp .emp) .emp) (.node1
    0x1ce015459f010000000022b100000000000031884505005cce71 .emp .emp))) (.node1
    0x1b88240b306e00902cb02000000001b81000000000000000c61030027e371 (.node1
    0xae00be5c701000000001d41000000000000018822040061c571 (.node1
    0x131a10478a01000000001fc10000000000002188620500906971 (.node1
    0x22e01806fe010000000024510000000000000000850200889171 .emp .emp) .emp) (.node1
    0x1ae013b64a010000000021d10000000000000000e20200720d71 .emp .emp)) (.node1
    0xee00e352701000000001e9100000000000c308c4206004dc771 (.node1
    0x16d811f669010000000020c1000000000000002062030075eb71 .emp .emp) (.node1
    0x1ee0161561010000000023310000000000000010450300552f71 .emp .emp)))) (.node1
    0xf8819cb4c3e00672d2020000000019e100000000000031044105002861f1 (.node1
    0x178821484c5ca08521202000000001b1100000000000001144104001b82f1 (.node1
    0x27882e93549e00ba4d402000000001d1100000000000001082204004704f1 (.node1
    0x47883dd2591e00f749502000000001f51000000000000038c4204004448f1 (.node1
    0x220217b42401000000002421000000000000028c6504003c50f1 .emp .emp) .emp) (.node1
    0x19e01385db010000000021b10000000000000000c20200644cf1 .emp .emp)) (.node1
    0xde60da78401000000001e41000000000004308c4206008f66f1 (.node1
    0x15e01186240100000000208100000000000000146203006d4af1 .emp .emp) (.node1
    0x1dd615d6d701000000002301000000000000000c45030083aef1 .emp .emp))) (.node1
    0x7e60a01c601000000001c21000000000000000425030016a3f1 (.node1
    0xbe00c163701000000001d6100000000000002082204006fa5f1 (.node1
    0x139c11057c0100000000202100000000000071886205005869f1 (.node1
    0x8f8861d2023e018747f020000000024a10000000000000000c5020042b1f1 .emp .emp) .emp) (.node1
    0x1bd414c67c010000000022610000000000000034450300784df1 .emp .emp)) (.node1
    0x3f883b51790940ed45d02000000001ef1000000000000018c4204004047f1 (.node1
    0x17e012950d01000000002121000000000000210c8205004a8bf1 .emp .emp) (.node1
    0x1fe016665901000000002361000000000000011445040073eff1 .emp .emp)))))))) (.node1
    0x30008005010000000016010000000000843108610700002019 (.node1
    0x14803003804c00c00d0200000000162100000000000c310861060000e029 (.node1
    0x2b00100000000000221208610600076049 (.node1
    0x4480803401100200cf020000000016f100000000000000106103000b6089 (.node1
    0x8480fc17423003f05c020000000018410000000000000010420300064109 (.node1
    0x10481ac5cc41406b17202000000001a01000000000000410441050014e209 (.node1
    0x8100a21f201000000001c410000000000001104250500198409 (.node1
    0x10100ed5c101000000001ef1000000000000018c420400610809 (.node1
    0x20101686a50100000000237100000000000000184503007d7009 .emp .emp) .emp) (.node1
    0x181012b5a601000000002131000000000000018c8204005dac09 .emp .emp)) (.node1
    0xc100c164f01000000001d61000000000000020822040072a609 (.node1
    0x14381116b701000000002031000000000000000c6203007faa09 (.node1
    0x240c18761a010000000024a10000000000000000c502006c1209 .emp .emp) .emp) (.node1
    0x70485413e9c021504f9020000000022910000000000002188450500496e09 .emp .emp))) (.node1
    0x185822495c61208925602000000001b310000000000000194410400202309 (.node1
    0xa100ba71701000000001d110000000000000108220400820509 (.node1
    0x12100f967501000000001f61000000000000040c420400776909 (.node1
    0x221a17c52401000000002431000000000000030c6504004d7109 .emp .emp) .emp) (.node1
    0x1a101385f3010000000021b10000000000000000c20200674d09 .emp .emp)) (.node1
    0xe180da79c01000000001e41000000000004308c42060092a709 (.node1
    0x161011863c010000000020810000000000000014620300704b09 .emp .emp) (.node1
    0x1e0815d6ef01000000002301000000000000000c45030086af09 .emp .emp)))) (.node1
    0xc4816c2f831005b0bd0200000000196100000000000000004802000a2189 (.node1
    0x14481e8a0051007a27f02000000001aa1000000000000010841040022e289 (.node1
    0x9100ad79701000000001ca10000000000043088220600920489 (.node1
    0x11180f063201000000001f11000000000000020c4204006f0889 (.node1
    0x2110173781010000000023e1000000000000010c6504008f1089 .emp .emp) .emp) (.node1
    0x19101346de010000000021810000000000000000a20200848c89 .emp .emp)) (.node1
    0xd1a0ce66701000000001dd1000000000000000142020075a689 (.node1
    0x15101155cc010000000020610000000000000010620300626a89 (.node1
    0x944863925a51018e495020000000024e10000000000000001250200445289 .emp .emp) .emp) (.node1
    0x1d10155588010000000022c1000000000000418845050059ee89 .emp .emp))) (.node1
    0x1c480805b071002016b020000000016f10000000000000010610300146389 (.node1
    0xb0a0be5e001000000001d41000000000000018822040064e589 (.node1
    0x13101047a201000000001fc10000000000002188620500936989 (.node1
    0x230a184461010000000024810000000000000000a50200409189 .emp .emp) .emp) (.node1
    0x1b1013d65f010000000021e10000000000000008e2030074ad89 .emp .emp)) (.node1
    0x3c483a532cfca0e94ca02000000001ec1000000000000010c420400464789 (.node1
    0x170e1245b3010000000020f1000000000000000c8204005f4b89 .emp .emp) (.node1
    0x1f0a16260101000000002341000000000000119045050068ef89 .emp .emp))))) (.node1
    0x19603112e010000000017b100000000000021844205001020c9 (.node1
    0xa481304fc28c04c13e020000000018d10000000000000008650300114149 (.node1
    0x12481cc98049007325f02000000001a51000000000000328441050020c249 (.node1
    0x22482b53d08900ad4f302000000001ca10000000000043088220600490449 (.node1
    0x10900ef47301000000001f01000000000002318c42060041c849 (.node1
    0x209016d677010000000023a1000000000000002445030077b049 .emp .emp) .emp) (.node1
    0x60b04cd12189213244702000000002171000000000000038c8204003eac49 .emp .emp)) (.node1
    0xc900c669101000000001d9100000000000003082204007ae649 (.node1
    0x14901116f701000000002031000000000000000c62030087aa49 (.node1
    0x252e188657010000000024b10000000000000008c5030073b249 .emp .emp) .emp) (.node1
    0x1c9015079a010000000022910000000000002188450500926e49 .emp .emp))) (.node1
    0x1a50234a0869208d28102000000001b610000000000000008610300230349 (.node1
    0xa900bd75201000000001d310000000000022108220600896549 (.node1
    0x129a10476201000000001fc100000000000021886205008b2949 (.node1
    0x22901806d6010000000024510000000000000000850200839149 .emp .emp) .emp) (.node1
    0x1a9013b622010000000021d10000000000000000e202006d0d49 .emp .emp)) (.node1
    0xe900df58a01000000001e71000000000008308c4206005a2749 (.node1
    0x169011c6ad010000000020a100000000000000186203007e6b49 .emp .emp) (.node1
    0x1e8c161539010000000023310000000000000010450300500f49 .emp .emp)))) (.node1
    0xe50190a28392064289020000000019c100000000000021044105002381c9 (.node1
    0x16a82045a859208116902000000001ae100000000000002084104001442c9 (.node1
    0x21e02d50ac9920b442a02000000001ce100000000000c30882206003cc4c9 (.node1
    0x11900f46a301000000001f31000000000000028c4204007d28c9 (.node1
    0x219a17759e01000000002401000000000000018c6504005cb0c9 .emp .emp) .emp) (.node1
    0x66484e11c199013846f020000000021b10000000000000000c20200418cc9 .emp .emp)) (.node1
    0xdb80da75c01000000001e41000000000004308c4206008a66c9 (.node1
    0x159011760901000000002071000000000000119062050069eac9 .emp .emp) (.node1
    0x76485752e1d9015d4b702000000002301000000000000000c45030046aec9 .emp .emp))) (.node1
    0x1ea826496479209925802000000001bd1000000000000000cc103002043c9 (.node1
    0xb900c160f01000000001d6100000000000002082204006aa5c9 (.node1
    0x138810959001000000001ff100000000000041886205005ae9c9 (.node1
    0x23881845eb010000000024810000000000000000a502006651c9 .emp .emp) .emp) (.node1
    0x1b98143672010000000022210000000000000001450200770dc9 .emp .emp)) (.node1
    0xf900e973901000000001ec1000000000000010c4204008647c9 (.node1
    0x179012778901000000002111000000000000010c820400902bc9 .emp .emp) (.node1
    0x1f9a1646340100000000235100000000000000144503006f4fc9 .emp .emp)))))) (.node1
    0x3480682480d401a091020000000016b10000000000000488610400086069 (.node1
    0x55809c19815202706502000000001741000000000000001861030006e0a9 (.node1
    0x202046056010000000018810000000000000008050300056129 (.node1
    0x11481bc83443e06f20c02000000001a3100000000000022844105001b2229 (.node1
    0x214829c56884c0a715902000000001c61000000000000001c250300132429 (.node1
    0x108a0ed5e301000000001ef1000000000000018c420400654829 (.node1
    0x205016969601000000002381000000000000001c4503007b9029 .emp .emp) .emp) (.node1
    0x187212f42401000000002151000000000000028c8204003c4c29 .emp .emp)) (.node1
    0xc580c56a001000000001d8100000000000002882204007cc629 (.node1
    0x14461116d701000000002031000000000000000c62030083aa29 (.node1
    0x248a18763a010000000024a10000000000000000c50200701229 .emp .emp) .emp) (.node1
    0x1c5015077a0100000000229100000000000021884505008e2e29 .emp .emp))) (.node1
    0x195823063465208c18c02000000001b510000000000000004610300168329 (.node1
    0xa500ba73701000000001d110000000000000108220400860529 (.node1
    0x124410067c01000000001f910000000000000034620300784929 (.node1
    0x89486013162501804c4020000000024510000000000000000850200479129 .emp .emp) .emp) (.node1
    0x69484ed201a5013b47f020000000021d10000000000000000e2020042ad29 .emp .emp)) (.node1
    0xe500de59901000000001e61000000000006308c4206005c0729 (.node1
    0x165011a65901000000002091000000000000011462040073eb29 .emp .emp) (.node1
    0x1e5016075701000000002321000000000000110c4505008a0f29 .emp .emp)))) (.node1
    0xd4818067033a06019b0200000000199100000000000011044105001781a9 (.node1
    0x55607d2ba01000000001ac1000000000000018841040026c2a9 (.node1
    0x9500b058801000000001cc1000000000008308822060059e4a9 (.node1
    0x11500f065201000000001f11000000000000020c4204007308a9 (.node1
    0x21501737a1010000000023e1000000000000010c6504009350a9 .emp .emp) .emp) (.node1
    0x19501346fe010000000021810000000000000000a20200888ca9 .emp .emp)) (.node1
    0xd480d268801000000001df1000000000000000182020079c6a9 (.node1
    0x15501155ed010000000020610000000000000010620300668aa9 .emp .emp) (.node1
    0x6fc85690add5215942a020000000022e100000000000061884505003ccea9 .emp .emp))) (.node1
    0x75609520501000000001bb10000000000000008c103001aa3a9 (.node1
    0x2de80b0000000000022118822060042c5a9 (.node1
    0x135010859f01000000001fe100000000000031886205005cc9a9 (.node1
    0x23501845cb010000000024810000000000000000a502006251a9 .emp .emp) .emp) (.node1
    0x1b4613f6b3010000000021f100000000000000010202007f2da9 .emp .emp)) (.node1
    0xf500e971901000000001ec1000000000000010c4204008247a9 (.node1
    0x175012776901000000002111000000000000010c8204008c0ba9 .emp .emp) (.node1
    0x1f501646140100000000235100000000000000144503006b4fa9 .emp .emp))))) (.node1
    0x1d60380e4010000000017f100000000000000084203000ac0e9 (.node1
    0xb4814c4802cc05311f0200000000191100000000000000000601000f4169 (.node1
    0x13501d86484d207619102000000001a71000000000000008841040016e269 (.node1
    0x8da0ad77701000000001ca100000000000430882206008dc469 (.node1
    0x10c80f061201000000001f11000000000000020c4204006b0869 (.node1
    0x20d0173761010000000023e1000000000000010c6504008b1069 .emp .emp) .emp) (.node1
    0x18d01346be010000000021810000000000000000a20200808c69 .emp .emp)) (.node1
    0xcd80ca67201000000001db10000000000000408220400770669 (.node1
    0x534845518d4d011546202000000002061000000000000001062030040aa69 (.node1
    0x24d018b6ab010000000024c10000000000000000e502007e3269 .emp .emp) .emp) (.node1
    0x1cd0154597010000000022b100000000000031884505005bce69 .emp .emp))) (.node1
    0x1b48240af06d00902bb02000000001b81000000000000000c61030026e369 (.node1
    0xac60be5bf01000000001d41000000000000018822040060c569 (.node1
    0x12d010478201000000001fc100000000000021886205008f2969 (.node1
    0x22d01806f6010000000024510000000000000000850200879169 .emp .emp) .emp) (.node1
    0x1ac813b642010000000021d10000000000000000e20200710d69 .emp .emp)) (.node1
    0xed00e351f01000000001e9100000000000c308c4206004cc769 (.node1
    0x16d011f661010000000020c1000000000000002062030074eb69 .emp .emp) (.node1
    0x1ed0161559010000000023310000000000000010450300542f69 .emp .emp)))) (.node1
    0xf4819cb103d00672c3020000000019e100000000000031044105002761e9 (.node1
    0x17582148105d208520302000000001b1100000000000001144104001a82e9 (.node1
    0x27502e931c9d20ba4c602000000001d1100000000000001082204004604e9 (.node1
    0x11c80f569401000000001f41000000000000030c4204007b48e9 (.node1
    0x21d017858f01000000002411000000000000020c6504005ad0e9 .emp .emp) .emp) (.node1
    0x19d01385d3010000000021b10000000000000000c20200634ce9 .emp .emp)) (.node1
    0xdc60da77c01000000001e41000000000004308c4206008e66e9 (.node1
    0x15d011861c0100000000208100000000000000146203006c4ae9 .emp .emp) (.node1
    0x1dd015d6cf01000000002301000000000000000c45030082aee9 .emp .emp))) (.node1
    0x1f3827c8807cc09f21f02000000001c1100000000000021802505001c63e9 (.node1
    0xbd00c162f01000000001d6100000000000002082204006ea5e9 (.node1
    0x13d010d5250100000000201100000000000061886205004d89e9 (.node1
    0x23d018660701000000002491000000000000008ca5040069b1e9 .emp .emp) .emp) (.node1
    0x1bd8149684010000000022510000000000000028450300794de9 .emp .emp)) (.node1
    0xfd00ec75401000000001ee1000000000002210c42060089a7e9 (.node1
    0x5f484a50857d012942002000000002121000000000000210c8205003c0be9 .emp .emp) (.node1
    0x1fd0164654010000000023510000000000000014450300734fe9 .emp .emp))))))) (.node1
    0x7000f1230100000000165100000000000221886106000f8039 (.node1
    0x2c80501cc0b001407202000000001681000000000000028861040007c059 (.node1
    0x4c8090128126024049020000000017210000000000000014610300050099 (.node1
    0x1e004209901000000001861000000000000001442030008e119 (.node1
    0x10d01b455843206d15502000000001a11000000000000710441050012e219 (.node1
    0x20c82945dc81a0a517602000000001c510000000000000010250300152419 (.node1
    0x10280ed5d101000000001ef1000000000000018c420400630819 (.node1
    0x20301686b50100000000237100000000000000184503007f7019 .emp .emp) .emp) (.node1
    0x180c12d58701000000002141000000000000020c82040059cc19 .emp .emp)) (.node1
    0xc300c365c01000000001d710000000000002208220500744619 (.node1
    0x142c1116c701000000002031000000000000000c62030081aa19 (.node1
    0x242618762a010000000024a10000000000000000c502006e1219 .emp .emp) .emp) (.node1
    0x1cc215076a0100000000229100000000000021884505008c2e19 .emp .emp))) (.node1
    0x191022c8e463208b23802000000001b4100000000000003144104001e2319 (.node1
    0xa660ba72701000000001d110000000000000108220400840519 (.node1
    0x12280fb68801000000001f71000000000000048c42040079c919 (.node1
    0x223017e58301000000002441000000000000038c650400595119 .emp .emp) .emp) (.node1
    0x1a3013a473010000000021c1000000000000008cc2040041cd19 .emp .emp)) (.node1
    0xe300dc50801000000001e51000000000084308c42070049e719 (.node1
    0x163811864c010000000020810000000000000014620300724b19 .emp .emp) (.node1
    0x1e3015d6ff01000000002301000000000000000c45030088af19 .emp .emp)))) (.node1
    0xcc817c42833005f1090200000000198100000000000000000901000dc199 (.node1
    0x14c81e8a7c53007a29e02000000001aa1000000000000010841040024e299 (.node1
    0x96e0ae41e01000000001cb100000000008430882207003bc499 (.node1
    0x11280f064201000000001f11000000000000020c420400710899 (.node1
    0x2130173791010000000023e1000000000000010c650400915099 .emp .emp) .emp) (.node1
    0x19301346ee010000000021810000000000000000a20200868c99 .emp .emp)) (.node1
    0xd300d067501000000001de10000000000000001620200776699 (.node1
    0x15361155dc010000000020610000000000000010620300646a99 .emp .emp) (.node1
    0x74c855d099d30157425020000000022d100000000000051884505003c8e99 .emp .emp))) (.node1
    0x1cc80ac53873402b14d02000000001761000000000000001c610300126399 (.node1
    0xb300be5f001000000001d41000000000000018822040066e599 (.node1
    0x133010650e01000000001fd100000000000421886206004aa999 (.node1
    0x23301845bb010000000024810000000000000000a50200605199 .emp .emp) .emp) (.node1
    0x1b3013f6a3010000000021f100000000000000010202007d2d99 .emp .emp)) (.node1
    0xf300e970901000000001ec1000000000000010c420400804799 (.node1
    0x5cd849d3e17321274f702000000002111000000000000010c820400494b99 .emp .emp) (.node1
    0x1f3616448301000000002351000000000000001445030042ef99 .emp .emp))))) (.node1
    0x1ae035015010000000017d100000000000031844205000160d9 (.node1
    0x2a4051008010000000019010000000000000018650300006159 (.node1
    0x12c81d490c4b007524202000000001a6100000000000062844105001ec259 (.node1
    0x8a60ad76701000000001ca100000000000430882206008bc459 (.node1
    0x42c83c12010b00f047f02000000001f11000000000000020c42040042a859 (.node1
    0x82c85cd3aa1621734e9020000000023e1000000000000010c650400485059 .emp .emp) .emp) (.node1
    0x18aa1344b6010000000021810000000000000000a20200468c59 .emp .emp)) (.node1
    0xcb00c866401000000001da10000000000000388220400754659 (.node1
    0x14b01144df01000000002051000000000000110c62050047ca59 (.node1
    0x24b018b69b010000000024c10000000000000000e502007c3259 .emp .emp) .emp) (.node1
    0x1d4e151506010000000022a1000000000004218845060049ae59 .emp .emp))) (.node1
    0x1ad0234a846b208d2a002000000001b610000000000000008610300250359 (.node1
    0x2ac82f91a0ab00be46702000000001d410000000000000188220400410559 (.node1
    0x12b010477201000000001fc100000000000021886205008d2959 (.node1
    0x22a61806e6010000000024510000000000000000850200859159 .emp .emp) .emp) (.node1
    0x1ab813b632010000000021d10000000000000000e202006f0d59 .emp .emp)) (.node1
    0xeb00e151001000000001e8100000000000a308c4206004b0759 (.node1
    0x16b011d68e010000000020b1000000000000001c6203007a8b59 .emp .emp) (.node1
    0x1ea6161549010000000023310000000000000010450300520f59 .emp .emp)))) (.node1
    0xec8190aa439c0642a8020000000019c100000000000021044105002581d9 (.node1
    0x16c820c5305b008314b02000000001af100000000000003884104001242d9 (.node1
    0x96c0b757c01000000001cf100000000000e30882206005864d9 (.node1
    0x11a60f46b301000000001f31000000000000028c4204007f28d9 (.node1
    0x21b01775ae01000000002401000000000000018c6504005eb0d9 .emp .emp) .emp) (.node1
    0x19b01385c3010000000021b10000000000000000c20200614cd9 .emp .emp)) (.node1
    0xdac0da76c01000000001e41000000000004308c4206008c66d9 (.node1
    0x15b011860c0100000000208100000000000000146203006a4ad9 .emp .emp) (.node1
    0x1da815d6bf01000000002301000000000000000c45030080aed9 .emp .emp))) (.node1
    0x1ec826c8ec7b009b23a02000000001be10000000000000018c103001e43d9 (.node1
    0xbb00c161f01000000001d6100000000000002082204006ca5d9 (.node1
    0x13ba10b5160100000000200100000000000051886205004bc9d9 (.node1
    0x23b01845fb010000000024810000000000000000a502006851d9 .emp .emp) .emp) (.node1
    0x1bb0145685010000000022310000000000000001650200796dd9 .emp .emp)) (.node1
    0xfb00e974901000000001ec1000000000000010c4204008847d9 (.node1
    0x17b012779901000000002111000000000000010c820400924bd9 .emp .emp) (.node1
    0x1fb0164644010000000023510000000000000014450300714fd9 .emp .emp)))))) (.node1
    0x3c806c5040f001b140020000000016c1000000000000218c610500116079 (.node1
    0x17602b0a101000000001761000000000000001c6103000980b9 (.node1
    0x27004805b010000000018a10000000000000888450400076139 (.node1
    0x11c81bc8b046c06f22b02000000001a3100000000000022844105001d2239 (.node1
    0x87009050301000000001b81000000000000000c6103004a6439 (.node1
    0x10700ed5f301000000001ef1000000000000018c420400674839 (.node1
    0x206816b66901000000002391000000000000002045030075f039 .emp .emp) .emp) (.node1
    0x61c84c10a587413042802000000002161000000000000030c8204003cac39 .emp .emp)) (.node1
    0xc680c56b001000000001d8100000000000002882204007ec639 (.node1
    0x14aa1116e701000000002031000000000000000c62030085aa39 (.node1
    0x247018764a010000000024a10000000000000000c50200721239 .emp .emp) .emp) (.node1
    0x1caa15078a010000000022910000000000002188450500906e39 .emp .emp))) (.node1
    0x19e02306ac67208c1aa02000000001b510000000000000004610300188339 (.node1
    0xa700ba74701000000001d110000000000000108220400880539 (.node1
    0x49c84113b12761044eb02000000001fc10000000000002188620500486939 (.node1
    0x22701806c6010000000024510000000000000000850200819139 .emp .emp) .emp) (.node1
    0x1a6813b612010000000021d10000000000000000e202006b0d39 .emp .emp)) (.node1
    0xe700de5a901000000001e61000000000006308c4206005e0739 (.node1
    0x167011c69d010000000020a100000000000000186203007c6b39 .emp .emp) (.node1
    0x1e981615290100000000233100000000000000104503004e0f39 .emp .emp)))) (.node1
    0x19b07e07dc3360fb8fb06681f61f603000611119a0200000000002011044106001c61b9 (.node1
    0x15c81f4b6456607d2d802000000001ac1000000000000018841040028c2b9 (.node1
    0x25c82c90989700b242502000000001cd100000000000a30882206003c84b9 (.node1
    0x11700f265f01000000001f21000000000000220c42050074a8b9 (.node1
    0x217017550d010000000023f1000000000000210c6505004a90b9 .emp .emp) .emp) (.node1
    0x1970137756010000000021a10000000000000088a2040089ecb9 .emp .emp)) (.node1
    0xd700d857901000000001e31000000000014308c4206005806b9 (.node1
    0x15701155fd010000000020610000000000000010620300688ab9 .emp .emp) (.node1
    0x1d2c15c57c010000000022f10000000000007188450500586eb9 .emp .emp))) (.node1
    0x1dc825489076609522302000000001bb10000000000000008c103001ca3b9 (.node1
    0x2dc83051ecc260c147a02000000001d6100000000000002082204004245b9 (.node1
    0x13661085af01000000001fe100000000000031886205005ec9b9 (.node1
    0x23701845db010000000024810000000000000000a502006451b9 .emp .emp) .emp) (.node1
    0x1b681406940100000000220100000000000000012202007b4db9 .emp .emp)) (.node1
    0xf700e972901000000001ec1000000000000010c4204008447b9 (.node1
    0x176812777901000000002111000000000000010c8204008e0bb9 .emp .emp) (.node1
    0x1f701646240100000000235100000000000000144503006d4fb9 .emp .emp))))) (.node1
    0x7d80f01041f203c04002000000001821000000000000000c4203000460f9 (.node1
    0xbd815c21c2f2057086020000000019410000000000000000280200078179 (.node1
    0x13d01d86c44f20761b002000000001a71000000000000008841040018e279 (.node1
    0x8ea0ad78701000000001ca100000000000430882206008fe479 (.node1
    0x10f00f062201000000001f11000000000000020c4204006d0879 (.node1
    0x20f0173771010000000023e1000000000000010c6504008d1079 .emp .emp) .emp) (.node1
    0x18f01346ce010000000021810000000000000000a20200828c79 .emp .emp)) (.node1
    0xcf00cc68501000000001dc10000000000000488220400796679 (.node1
    0x14e81155bc010000000020610000000000000010620300606a79 (.node1
    0x24f018c68c010000000024d100000000000000010502007a5279 .emp .emp) .emp) (.node1
    0x1cf01545a7010000000022b100000000000031884505005dce79 .emp .emp))) (.node1
    0x1bc8240b6c6f00902da02000000001b81000000000000000c61030028e379 (.node1
    0xafa0be5cf01000000001d41000000000000018822040062c579 (.node1
    0x12e810479201000000001fc10000000000002188620500916979 (.node1
    0x22ee1824de01000000002471000000000000008885040047b179 .emp .emp) .emp) (.node1
    0x1af013b652010000000021d10000000000000000e20200730d79 .emp .emp)) (.node1
    0xef00e557e01000000001ea100000000000e308c42060058a779 (.node1
    0x16f012166f010000000020d1000000000000002462030076ab79 .emp .emp) (.node1
    0x1ef8161569010000000023310000000000000010450300562f79 .emp .emp)))) (.node1
    0xfc819cb8c3f00672e2020000000019e100000000000031044105002961f9 (.node1
    0x17e02148885f208522102000000001b1100000000000001144104001c82f9 (.node1
    0x9f00ba70701000000001d1100000000000001082204008004f9 (.node1
    0x11fa0f766701000000001f51000000000000038c42040075a8f9 (.node1
    0x21f017a51501000000002421000000000000028c6504004bb0f9 .emp .emp) .emp) (.node1
    0x1a2a1385e3010000000021b10000000000000000c20200654cf9 .emp .emp)) (.node1
    0xdf00da78c01000000001e41000000000004308c42060090a6f9 (.node1
    0x15f011862c0100000000208100000000000000146203006e4af9 .emp .emp) (.node1
    0x1df815d6df01000000002301000000000000000c45030084aef9 .emp .emp))) (.node1
    0x1fc82807587ec0a01d502000000001c21000000000000000425030017a3f9 (.node1
    0xbf00c163f01000000001d61000000000000020822040070a5f9 (.node1
    0x13e810f5840100000000202100000000000071886205005969f9 (.node1
    0x241818760a010000000024a10000000000000000c502006a11f9 .emp .emp) .emp) (.node1
    0x75c053d119bf214e44502000000002281000000000000a1884505003e8df9 .emp .emp)) (.node1
    0x3fd83b51b0ff20ed46b02000000001ef1000000000000018c4204004147f9 (.node1
    0x171212a59601000000002131000000000000018c8204005babf9 .emp .emp) (.node1
    0x1ff01684a5010000000023710000000000000018450300456ff9 .emp .emp)))))))))
noncomputable def hTbl_LRR : NatTbl :=
    (.node1 0x1e00612e010000000015f1000000000004310861060010200d (.node1
    0xb80184f402a00613c020000000015f10000000000043108610600112015 (.node1
    0x12802809004800a023020000000016110000000000063108610600040025 (.node1
    0x23004413c08a01104e020000000016610000000000000208610400056045 (.node1
    0x4280803201080200c7020000000016f100000000000000106103000ae085 (.node1
    0x890030000000000001108c420500076105 (.node1
    0x10281ac5b040806b16b02000000001a010000000000004104410500146205 (.node1
    0x20282807b48040a01ec02000000001c210000000000000004250300192405 (.node1
    0x10080ed5bd01000000001ef1000000000000018c420400608805 (.node1
    0x20081686a10100000000237100000000000000184503007cf005 .emp .emp) .emp) (.node1
    0x180812b5a201000000002131000000000000018c8204005d2c05 .emp .emp)) (.node1
    0xc080c164b01000000001d610000000000000208220400722605 (.node1
    0x50304452fd40a1114be02000000002031000000000000000c620300472a05 (.node1
    0x2410187616010000000024a10000000000000000c502006b9205 .emp .emp) .emp) (.node1
    0x1c0e1504f201000000002291000000000000218845050048ee05 .emp .emp))) (.node1
    0x182822494060e08924f02000000001b3100000000000001944104001fa305 (.node1
    0xa080ba71301000000001d110000000000000108220400818505 (.node1
    0x12080f967101000000001f61000000000000040c42040076e905 (.node1
    0x220817c52001000000002431000000000000030c6504004cf105 .emp .emp) .emp) (.node1
    0x1a081385ef010000000021b10000000000000000c2020066cd05 .emp .emp)) (.node1
    0xdd60da79801000000001e41000000000004308c420600922705 (.node1
    0x16081186380100000000208100000000000000146203006fcb05 .emp .emp) (.node1
    0x1e1015d6eb01000000002301000000000000000c450300862f05 .emp .emp)))) (.node1
    0xc2816c2d830805b0b502000000001961000000000000000048020009a185 (.node1
    0x14881e89e450a07a27802000000001aa10000000000000108410400226285 (.node1
    0x9080ad79301000000001ca10000000000043088220600918485 (.node1
    0x11080f062e01000000001f11000000000000020c4204006e8885 (.node1
    0x210817377d010000000023e1000000000000010c6504008e9085 .emp .emp) .emp) (.node1
    0x193e1346da010000000021810000000000000000a20200840c85 .emp .emp)) (.node1
    0xd080ce66301000000001dd10000000000000001420200752685 (.node1
    0x14f81155c801000000002061000000000000001062030061ea85 (.node1
    0x250818c698010000000024d100000000000000010502007bd285 .emp .emp) .emp) (.node1
    0x7428555129d0e155449020000000022c100000000000041884505003ece85 .emp .emp))) (.node1
    0x1c28080590708020163020000000016f1000000000000001061030013e385 (.node1
    0xb080be5db01000000001d410000000000000188220400644585 (.node1
    0x131210479e01000000001fc1000000000000218862050092e985 (.node1
    0x8c3061116a30a184459020000000024810000000000000000a50200401185 .emp .emp) .emp) (.node1
    0x1b0813d65b010000000021e10000000000000008e20300742d85 .emp .emp)) (.node1
    0xf080e767e01000000001eb1000000000000060c420400788785 (.node1
    0x170812167b010000000020d10000000000000024620300782b85 .emp .emp) (.node1
    0x7e7013000000000000110904505006fef85 .emp .emp))))) (.node1
    0x18802f0560100000000179100000000000020044205000560c5 (.node1
    0xa281304e028804c137020000000018d1000000000000000865030010c145 (.node1
    0x12881cc96448a07325802000000001a510000000000003284410500204245 (.node1
    0x8820ad4ed01000000001ca10000000000043088220600488445 (.node1
    0x10880ed5ff01000000001ef1000000000000018c42040068c845 (.node1
    0x208816d673010000000023a10000000000000024450300773045 .emp .emp) .emp) (.node1
    0x188813052801000000002161000000000000030c8204004dec45 .emp .emp)) (.node1
    0xc880c668d01000000001d9100000000000003082204007a6645 (.node1
    0x14881116f301000000002031000000000000000c620300872a45 (.node1
    0x2488187656010000000024a10000000000000000c50200739245 .emp .emp) .emp) (.node1
    0x1c8815079601000000002291000000000000218845050091ee45 .emp .emp))) (.node1
    0x1a282349ec68808d27a02000000001b610000000000000008610300228345 (.node1
    0xa860bc4de01000000001d31000000000002210822060047a545 (.node1
    0x128810475e01000000001fc100000000000021886205008aa945 (.node1
    0x22921806d2010000000024510000000000000000850200831145 .emp .emp) .emp) (.node1
    0x1a7813b61e010000000021d10000000000000000e202006c8d45 .emp .emp)) (.node1
    0x3a2837d134e880df44c02000000001e71000000000008308c4206003f0745 (.node1
    0x168811c6a9010000000020a100000000000000186203007deb45 .emp .emp) (.node1
    0x1e901615350100000000233100000000000000104503004f8f45 .emp .emp)))) (.node1
    0xe30190a0838a064281020000000019c100000000000021044105002301c5 (.node1
    0x58608116201000000001ae1000000000000020841040013c2c5 (.node1
    0x9880b251a01000000001cd100000000000a30882206004c44c5 (.node1
    0x11880f469f01000000001f31000000000000028c4204007ca8c5 (.node1
    0x218817759a01000000002401000000000000018c6504005c30c5 .emp .emp) .emp) (.node1
    0x66284e11a1988138467020000000021b10000000000000000c20200410cc5 .emp .emp)) (.node1
    0x36283693d8d8c0da4f502000000001e41000000000004308c4206004926c5 (.node1
    0x1588117605010000000020710000000000001190620500696ac5 .emp .emp) (.node1
    0x76305752c5d8a15d4b002000000002301000000000000000c450300462ec5 .emp .emp))) (.node1
    0x78609925101000000001bd1000000000000000cc103001fc3c5 (.node1
    0xb880c160b01000000001d6100000000000002082204006a25c5 (.node1
    0x139010958c01000000001ff100000000000041886205005a69c5 (.node1
    0x23901845e7010000000024810000000000000000a5020065d1c5 .emp .emp) .emp) (.node1
    0x1bc614466e010000000022210000000000000001450200768dc5 .emp .emp)) (.node1
    0xf880e973501000000001ec1000000000000010c42040085c7c5 (.node1
    0x179212778501000000002111000000000000010c8204008fabc5 .emp .emp) (.node1
    0x1f881646300100000000235100000000000000144503006ecfc5 .emp .emp)))))) (.node1
    0x33806029c0ca0180a6020000000016a1000000000000030861040009e065 (.node1
    0x53809c17c14a02705e0200000000174100000000000000186103000660a5 (.node1
    0x92811424824c045091020000000018710000000000000020420300086125 (.node1
    0x44e06f20501000000001a3100000000000022844105001aa225 (.node1
    0x212829c54883e0a715102000000001c61000000000000001c25030012a425 (.node1
    0x10480ed5df01000000001ef1000000000000018c42040064c825 (.node1
    0x205216969201000000002381000000000000001c4503007b1025 .emp .emp) .emp) (.node1
    0x183e12c59301000000002141000000000000020c8204005b4c25 .emp .emp)) (.node1
    0xc7e0c569c01000000001d8100000000000002882204007c4625 (.node1
    0x14481116d301000000002031000000000000000c620300832a25 (.node1
    0x2440187636010000000024a10000000000000000c502006f9225 .emp .emp) .emp) (.node1
    0x1c481507760100000000229100000000000021884505008dae25 .emp .emp))) (.node1
    0x193023061464a08c18402000000001b510000000000000004610300160325 (.node1
    0xa3e0ba73301000000001d110000000000000108220400858525 (.node1
    0x12400fd68801000000001f81000000000000002862030079c925 (.node1
    0x89286012f62481804bc020000000024510000000000000000850200471125 .emp .emp) .emp) (.node1
    0x69304ed1e5a4a13b478020000000021d10000000000000000e20200422d25 .emp .emp)) (.node1
    0x392837915ce480de45602000000001e61000000000006308c4206003fc725 (.node1
    0x164811a48f01000000002091000000000000011462040043cb25 .emp .emp) (.node1
    0x1e4816075301000000002321000000000000110c450500898f25 .emp .emp)))) (.node1
    0xd4018065034a0601930200000000199100000000000011044105001701a5 (.node1
    0x15381f4acc54a07d2b202000000001ac100000000000001884104002642a5 (.node1
    0x25282c112894e0b044902000000001cc100000000000830882206003ec4a5 (.node1
    0x11520f064e01000000001f11000000000000020c4204007288a5 (.node1
    0x214817379d010000000023e1000000000000010c65040092d0a5 .emp .emp) .emp) (.node1
    0x19481346fa010000000021810000000000000000a20200880ca5 .emp .emp)) (.node1
    0xd500d268401000000001df100000000000000018202007946a5 (.node1
    0x15521155e9010000000020610000000000000010620300660aa5 .emp .emp) (.node1
    0x1d4815751a010000000022d100000000000051884505004c4ea5 .emp .emp))) (.node1
    0x1d382547f874a0951fd02000000001bb10000000000000008c103001a23a5 (.node1
    0xb3e0be5fc01000000001d4100000000000001882204006865a5 (.node1
    0x134810859b01000000001fe100000000000031886205005c49a5 (.node1
    0x23481845c7010000000024810000000000000000a5020061d1a5 .emp .emp) .emp) (.node1
    0x1b4813f6af010000000021f100000000000000010202007eada5 .emp .emp)) (.node1
    0xf480e971501000000001ec1000000000000010c42040081c7a5 (.node1
    0x174812776501000000002111000000000000010c8204008b8ba5 .emp .emp) (.node1
    0x1f521646100100000000235100000000000000144503006acfa5 .emp .emp))))) (.node1
    0x7280dc0381c403700d020000000017e1000000000000618442050000e0e5 (.node1
    0xb2814c4642c80531180200000000191100000000000000000601000ec165 (.node1
    0x13281d862c4c807618a02000000001a710000000000000088410400166265 (.node1
    0x8c80ad77301000000001ca100000000000430882206008d4465 (.node1
    0x10d00f060e01000000001f11000000000000020c4204006a8865 (.node1
    0x20c817375d010000000023e1000000000000010c6504008a9065 .emp .emp) .emp) (.node1
    0x18c81346ba010000000021810000000000000000a20200800c65 .emp .emp)) (.node1
    0x9d00cb66e01000000001db10000000000000408220400768665 (.node1
    0x53304551714ca11545b020000000020610000000000000010620300402a65 (.node1
    0x24be18b6a7010000000024c10000000000000000e502007db265 .emp .emp) .emp) (.node1
    0x733855114dcca154452020000000022b100000000000031884505003f8e65 .emp .emp))) (.node1
    0x1b88240ad46ca0902b402000000001b81000000000000000c610300266365 (.node1
    0xac80be5bb01000000001d410000000000000188220400604565 (.node1
    0x12c810477e01000000001fc100000000000021886205008ea965 (.node1
    0x22be1806f2010000000024510000000000000000850200871165 .emp .emp) .emp) (.node1
    0x1ad013b63e010000000021d10000000000000000e20200708d65 .emp .emp)) (.node1
    0xec80e151c01000000001e8100000000000a308c4206004c8765 (.node1
    0x5b2847d24d6ce11f492020000000020c10000000000000020620300440b65 .emp .emp) (.node1
    0x1ec816155501000000002331000000000000001045030053af65 .emp .emp)))) (.node1
    0xf2819caf03c80672bb020000000019e1000000000000310441050026e1e5 (.node1
    0x17302147f05ca0851fb02000000001b1100000000000001144104001a02e5 (.node1
    0xcf20b967c01000000001d0100000000000006082204007844e5 (.node1
    0x11d00f569001000000001f41000000000000030c4204007ac8e5 (.node1
    0x21c817858b01000000002411000000000000020c6504005a50e5 .emp .emp) .emp) (.node1
    0x19d21385cf010000000021b10000000000000000c2020062cce5 .emp .emp)) (.node1
    0xdc80da77801000000001e41000000000004308c4206008de6e5 (.node1
    0x165e1186180100000000208100000000000000146203006bcae5 .emp .emp) (.node1
    0x1db815d6cb01000000002301000000000000000c450300822ee5 .emp .emp))) (.node1
    0x1f282745147c809d14402000000001bf1000000000000000002010011c3e5 (.node1
    0xbc80c162b01000000001d6100000000000002082204006e25e5 (.node1
    0x13c810d5210100000000201100000000000061886205004d09e5 (.node1
    0x23c818660301000000002491000000000000008ca504006931e5 .emp .emp) .emp) (.node1
    0x205814a68001000000002251000000000000002845030078cde5 .emp .emp)) (.node1
    0x3f283b1384fc80ec4e002000000001ee1000000000002210c42060047e7e5 (.node1
    0x17c81277a501000000002111000000000000010c82040093cbe5 .emp .emp) (.node1
    0x1fc016465001000000002351000000000000001445030072cfe5 .emp .emp))))))) (.node1
    0x1b803435c06a00d0d60200000000163100000000000001886104000be035 (.node1
    0x9c01406b010000000016810000000000000288610400074055 (.node1
    0x12e024042010000000017210000000000000014610300048095 (.node1
    0x8a80fc1cc22803f07202000000001841000000000000001042030007c115 (.node1
    0x10a81b453842c06d14d02000000001a110000000000007104410500126215 (.node1
    0x82e0a516f01000000001c51000000000000001025030014a415 (.node1
    0x10300ed5cd01000000001ef1000000000000018c420400628815 (.node1
    0x20281686b10100000000237100000000000000184503007ef015 .emp .emp) .emp) (.node1
    0x182812b5b201000000002131000000000000018c8204005f2c15 .emp .emp)) (.node1
    0xc280c365801000000001d71000000000000220822050073c615 (.node1
    0x14301116c301000000002031000000000000000c620300812a15 (.node1
    0x2428187626010000000024a10000000000000000c502006d9215 .emp .emp) .emp) (.node1
    0x1c281507660100000000229100000000000021884505008bae15 .emp .emp))) (.node1
    0x18a82249b862408926d02000000001b31000000000000019441040021a315 (.node1
    0xa280ba72301000000001d110000000000000108220400838515 (.node1
    0x12300fb68401000000001f71000000000000048c420400794915 (.node1
    0x222817e57f01000000002441000000000000038c65040058d115 .emp .emp) .emp) (.node1
    0x1a281385ff010000000021b10000000000000000c2020068cd15 .emp .emp)) (.node1
    0xe280dc41f01000000001e51000000000084308c4207003be715 (.node1
    0x15f211864801000000002081000000000000001462030071cb15 .emp .emp) (.node1
    0x1e3215d6fb01000000002301000000000000000c450300882f15 .emp .emp)))) (.node1
    0xca817c40832805f1010200000000198100000000000000000901000d4195 (.node1
    0x14a81e8a5c52807a29602000000001aa10000000000000108410400246295 (.node1
    0x91e0ad7a301000000001ca10000000000043088220600938495 (.node1
    0x11300f063e01000000001f11000000000000020c420400708895 (.node1
    0x212817378d010000000023e1000000000000010c65040090d095 .emp .emp) .emp) (.node1
    0x19281346ea010000000021810000000000000000a20200860c95 .emp .emp)) (.node1
    0xd280d067101000000001de1000000000000000162020076e695 (.node1
    0x15281155d801000000002061000000000000001062030063ea95 (.node1
    0x252818e66b010000000024e10000000000000001250200763295 .emp .emp) .emp) (.node1
    0x1d28155594010000000022c100000000000041884505005b6e95 .emp .emp))) (.node1
    0x71402a14601000000001761000000000000001c61030011e395 (.node1
    0xb280be5ec01000000001d410000000000000188220400666595 (.node1
    0x132810650a01000000001fd100000000000421886206004a2995 (.node1
    0x23281845b7010000000024810000000000000000a502005fd195 .emp .emp) .emp) (.node1
    0x1b2813f69f010000000021f100000000000000010202007cad95 .emp .emp)) (.node1
    0xf280e970501000000001ec1000000000000010c4204007fc795 (.node1
    0x5ca849d3c572e1274f002000000002111000000000000010c82040048cb95 .emp .emp) (.node1
    0x7ca85911f5f2e16447c020000000023510000000000000014450300426f95 .emp .emp))))) (.node1
    0x1a8033005010000000017c100000000000421844206000020d5 (.node1
    0xaa81400782ac05001d020000000018f1000000000000000c650300020155 (.node1
    0x12a81d48ec4a807523a02000000001a6100000000000062844105001e4255 (.node1
    0x8a80ad76301000000001ca100000000000430882206008b4455 (.node1
    0x42b03c11e50aa0f047802000000001f11000000000000020c420400422855 (.node1
    0x20a817157a010000000023d1000000000000050c650400583055 .emp .emp) .emp) (.node1
    0x62b04d12bd8aa1344ae020000000021810000000000000000a20200460c55 .emp .emp)) (.node1
    0xce40c966001000000001da1000000000000038822040074c655 (.node1
    0x14a811170301000000002031000000000000000c620300892a55 (.node1
    0x92b862d2a64aa18b4a8020000000024c10000000000000000e5020045b255 .emp .emp) .emp) (.node1
    0x1ca81507a601000000002291000000000000218845050093ee55 .emp .emp))) (.node1
    0x1ab0234a646aa08d29802000000001b610000000000000008610300248355 (.node1
    0xaa20be46101000000001d410000000000000188220400408555 (.node1
    0x12a810476e01000000001fc100000000000021886205008ca955 (.node1
    0x22a81806e2010000000024510000000000000000850200851155 .emp .emp) .emp) (.node1
    0x1aa813b62e010000000021d10000000000000000e202006e8d55 .emp .emp)) (.node1
    0x3aa838508ceae0e142202000000001e8100000000000a308c4206003c2755 (.node1
    0x5aa847528d6a811d4a2020000000020b1000000000000001c620300452b55 .emp .emp) (.node1
    0x1ea8161545010000000023310000000000000010450300518f55 .emp .emp)))) (.node1
    0xeb0190a843aa0642a0020000000019c100000000000021044105002501d5 (.node1
    0x16a82046045a808118002000000001ae1000000000000020841040015c2d5 (.node1
    0x99e0b457401000000001ce100000000000c30882206005784d5 (.node1
    0x11a80f46af01000000001f31000000000000028c4204007ea8d5 (.node1
    0x21b21775aa01000000002401000000000000018c6504005e30d5 .emp .emp) .emp) (.node1
    0x199e1385bf010000000021b10000000000000000c2020060ccd5 .emp .emp)) (.node1
    0xdb00da76801000000001e41000000000004308c4206008be6d5 (.node1
    0x56a846122d59a11848a020000000020810000000000000014620300436ad5 .emp .emp) (.node1
    0x1db015d6bb01000000002301000000000000000c450300802ed5 .emp .emp))) (.node1
    0x1ea82649c07a809926f02000000001bd1000000000000000cc1030021c3d5 (.node1
    0xba80c161b01000000001d6100000000000002082204006c25d5 (.node1
    0x13a810b5120100000000200100000000000051886205004b49d5 (.node1
    0x23b21845f7010000000024810000000000000000a5020067d1d5 .emp .emp) .emp) (.node1
    0x1ba814568101000000002231000000000000000165020078edd5 .emp .emp)) (.node1
    0xfa80e974501000000001ec1000000000000010c42040087c7d5 (.node1
    0x179e12779501000000002111000000000000010c82040091cbd5 .emp .emp) (.node1
    0x1fb216464001000000002351000000000000001445030070cfd5 .emp .emp)))))) (.node1
    0xdc01b139010000000016c1000000000000218c61050010e075 (.node1
    0x5a80ac26c16e02b09a02000000001761000000000000001c6103000900b5 (.node1
    0x9b811c0e026a04703702000000001891000000000000000045020003a135 (.node1
    0x11a81bc89045e06f22302000000001a3100000000000022844105001ca235 (.node1
    0x8680904ff01000000001b81000000000000000c61030049e435 (.node1
    0x10680ed5ef01000000001ef1000000000000018c42040066c835 (.node1
    0x207016b665010000000023910000000000000020450300757035 .emp .emp) .emp) (.node1
    0x186812e51901000000002151000000000000028c8204004c2c35 .emp .emp)) (.node1
    0xc700c56ac01000000001d8100000000000002882204007e4635 (.node1
    0x14601116e301000000002031000000000000000c620300852a35 (.node1
    0x2468187646010000000024a10000000000000000c50200719235 .emp .emp) .emp) (.node1
    0x1c681507860100000000229100000000000021884505008fce35 .emp .emp))) (.node1
    0x19b823068c66a08c1a202000000001b510000000000000004610300180335 (.node1
    0xa680ba74301000000001d110000000000000108220400878535 (.node1
    0x126810257b01000000001fb1000000000000a188620500584935 (.node1
    0x225e1806c2010000000024510000000000000000850200811135 .emp .emp) .emp) (.node1
    0x1a7013b60e010000000021d10000000000000000e202006a8d35 .emp .emp)) (.node1
    0xe680de5a501000000001e61000000000006308c4206005d8735 (.node1
    0x59a84712b566811c4ac020000000020a1000000000000001862030045eb35 .emp .emp) (.node1
    0x79b05850f5e6a16143c0200000000233100000000000000104503003e0f35 .emp .emp)))) (.node1
    0xdc01806cc36a0601b20200000000199100000000000011044105001901b5 (.node1
    0x15f01f4b4456a07d2d002000000001ac100000000000001884104002842b5 (.node1
    0x9680b059401000000001cc100000000000830882206005b64b5 (.node1
    0x11680f265b01000000001f21000000000000220c4205007428b5 (.node1
    0x2168175509010000000023f1000000000000210c6505004a10b5 .emp .emp) .emp) (.node1
    0x1968137752010000000021a10000000000000088a20400896cb5 .emp .emp)) (.node1
    0xd660d745801000000001e21000000000000308c4206003fe6b5 (.node1
    0x15601155f9010000000020610000000000000010620300680ab5 .emp .emp) (.node1
    0x1d5e159574010000000022e10000000000006188450500578eb5 .emp .emp))) (.node1
    0x1df025487076a09521b02000000001bb10000000000000008c103001c23b5 (.node1
    0xb680c060801000000001d51000000000002318822060069c5b5 (.node1
    0x13681085ab01000000001fe100000000000031886205005e49b5 (.node1
    0x239c1845d7010000000024810000000000000000a5020063d1b5 .emp .emp) .emp) (.node1
    0x1b701406900100000000220100000000000000012202007acdb5 .emp .emp)) (.node1
    0xf680e972501000000001ec1000000000000010c42040083c7b5 (.node1
    0x177012777501000000002111000000000000010c8204008d8bb5 .emp .emp) (.node1
    0x1f681646200100000000235100000000000000144503006ccfb5 .emp .emp))))) (.node1
    0x1e803a1230100000000181100000000000011084205000f80f5 (.node1
    0xba815c2002de05707f020000000019410000000000000000280200070175 (.node1
    0x13b01d86a44ea0761a802000000001a710000000000000088410400186275 (.node1
    0x8e80ad78301000000001ca100000000000430882206008f4475 (.node1
    0x10d80f061e01000000001f11000000000000020c4204006c8875 (.node1
    0x20e817376d010000000023e1000000000000010c6504008c9075 .emp .emp) .emp) (.node1
    0x18e81346ca010000000021810000000000000000a20200820c75 .emp .emp)) (.node1
    0xce80cc68101000000001dc1000000000000048822040078e675 (.node1
    0x14f01155b80100000000206100000000000000106203005fea75 (.node1
    0x93a86312824ee18c49f020000000024d1000000000000000105020044f275 .emp .emp) .emp) (.node1
    0x1cde1545a3010000000022b100000000000031884505005d4e75 .emp .emp))) (.node1
    0x1ba8240b4c6e80902d202000000001b81000000000000000c610300286375 (.node1
    0xae80be5cb01000000001d410000000000000188220400624575 (.node1
    0x12f010478e01000000001fc1000000000000218862050090e975 (.node1
    0x22e8180702010000000024510000000000000000850200891175 .emp .emp) .emp) (.node1
    0x1af213b64e010000000021d10000000000000000e20200728d75 .emp .emp)) (.node1
    0xee80e357601000000001e9100000000000c308c42060057c775 (.node1
    0x16e811f66d010000000020c10000000000000020620300766b75 .emp .emp) (.node1
    0x1eb616156501000000002331000000000000001045030055af75 .emp .emp)))) (.node1
    0xfa819cb6c3e80672da020000000019e1000000000000310441050028e1f5 (.node1
    0x17b82148685ea08521902000000001b1100000000000001144104001c02f5 (.node1
    0x27a82e93749e80ba4dc02000000001d1100000000000001082204004784f5 (.node1
    0x11e80f766301000000001f51000000000000038c4204007528f5 (.node1
    0x21e817a51101000000002421000000000000028c6504004b30f5 .emp .emp) .emp) (.node1
    0x19e81385df010000000021b10000000000000000c2020064ccf5 .emp .emp)) (.node1
    0xde80da78801000000001e41000000000004308c4206009006f5 (.node1
    0x15e81186280100000000208100000000000000146203006dcaf5 .emp .emp) (.node1
    0x1de815d6db01000000002301000000000000000c450300842ef5 .emp .emp))) (.node1
    0x1fa82807387d60a01cd02000000001c2100000000000000042503001723f5 (.node1
    0xbe80c163b01000000001d6100000000000002082204007025f5 (.node1
    0x13f010f58001000000002021000000000000718862050058e9f5 (.node1
    0x8fa861d21e3ec187486020000000024a10000000000000000c502004331f5 .emp .emp) .emp) (.node1
    0x8c58120000000000000200845050040cdf5 .emp .emp)) (.node1
    0x3fb83b5194fea0ed46402000000001ef1000000000000018c42040040c7f5 (.node1
    0x5fb04ad1457ea12b45002000000002131000000000000018c8204003f6bf5 .emp .emp) (.node1
    0x1fe816665d010000000023610000000000000114450400746ff5 .emp .emp)))))))) (.node1
    0x3600a01501000000001611000000000006310861060001601d (.node1
    0x5e00d0c60100000000163100000000000001886104000ac02d (.node1
    0x2680501740b801405c02000000001681000000000000028861040006404d (.node1
    0x4680803641140200d8020000000016f100000000000000106103000c008d (.node1
    0x8700fc19021a03f06302000000001841000000000000001042030006c10d (.node1
    0x10701ac5ec41a06b17a02000000001a01000000000000410441050015620d (.node1
    0x206829458481e0a516002000000001c51000000000000001025030013a40d (.node1
    0x10180ed5c501000000001ef1000000000000018c42040061880d (.node1
    0x20181686a90100000000237100000000000000184503007df00d .emp .emp) .emp) (.node1
    0x182212b5aa01000000002131000000000000018c8204005e2c0d .emp .emp)) (.node1
    0xc0e0c165301000000001d61000000000000020822040073260d (.node1
    0x14201116bb01000000002031000000000000000c620300802a0d (.node1
    0x240818761e010000000024a10000000000000000c502006c920d .emp .emp) .emp) (.node1
    0x1c1815075e0100000000229100000000000021884505008aae0d .emp .emp))) (.node1
    0x61e08925e01000000001b31000000000000019441040020a30d (.node1
    0xa180ba71b01000000001d11000000000000010822040082850d (.node1
    0x120e0f967901000000001f61000000000000040c42040077e90d (.node1
    0x221817c52801000000002431000000000000030c6504004df10d .emp .emp) .emp) (.node1
    0x1a221385f7010000000021b10000000000000000c2020067cd0d .emp .emp)) (.node1
    0xe100da7a001000000001e41000000000004308c42060093270d (.node1
    0x162211864001000000002081000000000000001462030070cb0d .emp .emp) (.node1
    0x1e1815d6f301000000002301000000000000000c450300872f0d .emp .emp)))) (.node1
    0xc6817425831405d095020000000019710000000000000000a8020008a18d (.node1
    0x14681e8a2051807a28702000000001aa1000000000000010841040023628d (.node1
    0x9180ad79b01000000001ca1000000000004308822060092848d (.node1
    0x11100f063601000000001f11000000000000020c4204006f888d (.node1
    0x2122173785010000000023e1000000000000010c6504008fb08d .emp .emp) .emp) (.node1
    0x19181346e2010000000021810000000000000000a20200850c8d .emp .emp)) (.node1
    0xd180ce66b01000000001dd1000000000000000142020076268d (.node1
    0x15181155d001000000002061000000000000001062030062ea8d (.node1
    0x251818e663010000000024e1000000000000000125020075328d .emp .emp) .emp) (.node1
    0x1d2015558c010000000022c100000000000041884505005a6e8d .emp .emp))) (.node1
    0x1c680805cc71c020172020000000016f1000000000000001061030014e38d (.node1
    0xb180be5e401000000001d41000000000000018822040065658d (.node1
    0x13181047a601000000001fc1000000000000218862050093e98d (.node1
    0x8c686111a2318184467020000000024810000000000000000a5020041118d .emp .emp) .emp) (.node1
    0x6c784fd2a5b1a13f4a8020000000021f1000000000000000102020045ad8d .emp .emp)) (.node1
    0x3c783a5348f1a0e94d102000000001ec1000000000000010c42040046c78d (.node1
    0x171812557a01000000002101000000000000050c820400582b8d .emp .emp) (.node1
    0x1f18163605010000000023410000000000001190450500696f8d .emp .emp))))) (.node1
    0x6680c44d818e031135020000000017b1000000000000218442050010a0cd (.node1
    0xa6813801c29804e006020000000018e1000000000000010865040000414d (.node1
    0x12681cc9a049807326702000000001a51000000000000328441050021424d (.node1
    0x22682b53f08980ad4fb02000000001ca1000000000004308822060049844d (.node1
    0x10980ef60301000000001f01000000000002318c42060069284d (.node1
    0x209816d67b010000000023a1000000000000002445030078304d .emp .emp) .emp) (.node1
    0x189813257f01000000002171000000000000038c82040058cc4d .emp .emp)) (.node1
    0xc980c669501000000001d9100000000000003082204007b664d (.node1
    0x14a21116fb01000000002031000000000000000c620300882a4d (.node1
    0x249818965b010000000024b10000000000000008c5030074324d .emp .emp) .emp) (.node1
    0x1ca215079e01000000002291000000000000218845050092ee4d .emp .emp))) (.node1
    0x1a70234a2869a08d28902000000001b61000000000000000861030023834d (.node1
    0xa980bd75601000000001d31000000000002210822060089e54d (.node1
    0x129810476601000000001fc100000000000021886205008ba94d (.node1
    0x22ce1806da01000000002451000000000000000085020084114d .emp .emp) .emp) (.node1
    0x1a9813b626010000000021d10000000000000000e202006d8d4d .emp .emp)) (.node1
    0xea20df58e01000000001e71000000000008308c4206005aa74d (.node1
    0x169811c6b1010000000020a100000000000000186203007eeb4d .emp .emp) (.node1
    0x1e8816153d010000000023310000000000000010450300508f4d .emp .emp)))) (.node1
    0x384064291010000000019c100000000000021044105002401cd (.node1
    0x16682045c459808117002000000001ae1000000000000020841040014c2cd (.node1
    0x9980b452101000000001ce100000000000c30882206004d04cd (.node1
    0x118e0f46a701000000001f31000000000000028c4204007da8cd (.node1
    0x21981775a201000000002401000000000000018c6504005d30cd .emp .emp) .emp) (.node1
    0x19981385b7010000000021b10000000000000000c202005fcccd .emp .emp)) (.node1
    0xda00da76001000000001e41000000000004308c4206008ae6cd (.node1
    0x56684611f559e11847c020000000020810000000000000014620300426acd .emp .emp) (.node1
    0x76705752fdd9a15d4be02000000002301000000000000000c450300472ecd .emp .emp))) (.node1
    0x1e6826498079809925f02000000001bd1000000000000000cc1030020c3cd (.node1
    0xb980c161301000000001d6100000000000002082204006b25cd (.node1
    0x139810959401000000001ff100000000000041886205005b69cd (.node1
    0x23981845ef010000000024810000000000000000a5020066d1cd .emp .emp) .emp) (.node1
    0x1b90143676010000000022210000000000000001450200778dcd .emp .emp)) (.node1
    0xf980e973d01000000001ec1000000000000010c42040086c7cd (.node1
    0x179812778d01000000002111000000000000010c82040090cbcd .emp .emp) (.node1
    0x1f981646380100000000235100000000000000144503006fcfcd .emp .emp)))))) (.node1
    0x36806c4ac0f801b12a020000000016c1000000000000218c6105000fe06d (.node1
    0x57009c1b415a02706c0200000000174100000000000000186103000760ad (.node1
    0x25e04702901000000001891000000000000000045020002a12d (.node1
    0x11681bc85445406f21402000000001a3100000000000022844105001ba22d (.node1
    0x1b844a857701000000001c71000000000000000801030053242d (.node1
    0x10600ed5e701000000001ef1000000000000018c42040065c82d (.node1
    0x81685ad24e05e16b49202000000002391000000000000002045030044102d .emp .emp) .emp) (.node1
    0x185812e51101000000002151000000000000028c8204004b2c2d .emp .emp)) (.node1
    0xc500c56a401000000001d8100000000000002882204007d462d (.node1
    0x14581116db01000000002031000000000000000c620300842a2d (.node1
    0x246018763e010000000024a10000000000000000c5020070922d .emp .emp) .emp) (.node1
    0x1c5815077e0100000000229100000000000021884505008eae2d .emp .emp))) (.node1
    0x198023065065a08c19302000000001b51000000000000000461030017032d (.node1
    0xa580ba73b01000000001d11000000000000010822040086852d (.node1
    0x66180e0000000000000200862050040c92d (.node1
    0x22581806ba01000000002451000000000000000085020080112d .emp .emp) .emp) (.node1
    0x69684ed21da5c13b486020000000021d10000000000000000e20200432d2d .emp .emp)) (.node1
    0xe580de59d01000000001e61000000000006308c4206005c872d (.node1
    0x165811a65d010000000020910000000000000114620400746b2d .emp .emp) (.node1
    0x79705850bde5a16142e0200000000233100000000000000104503003d0f2d .emp .emp)))) (.node1
    0xd7818068c35a0601a20200000000199100000000000011044105001801ad (.node1
    0x15681f4b0854607d2c102000000001ac100000000000001884104002742ad (.node1
    0x9600b058c01000000001cc100000000000830882206005a64ad (.node1
    0x11580f065601000000001f11000000000000020c4204007388ad (.node1
    0x21581737a5010000000023e1000000000000010c65040093d0ad .emp .emp) .emp) (.node1
    0x1958134702010000000021810000000000000000a20200890cad .emp .emp)) (.node1
    0xd4c0d567c01000000001e010000000000000001e202007846ad (.node1
    0x15261155f1010000000020610000000000000010620300670aad .emp .emp) (.node1
    0x1d58159521010000000022e100000000000061884505004d0ead .emp .emp))) (.node1
    0x1d6825483474609520c02000000001bb10000000000000008c103001b23ad (.node1
    0x2d683011d4b580c047402000000001d51000000000002318822060041e5ad (.node1
    0x134e1085a301000000001fe100000000000031886205005d49ad (.node1
    0x23621845cf010000000024810000000000000000a5020062d1ad .emp .emp) .emp) (.node1
    0x6d68501281b5e14049f02000000002201000000000000000122020044edad .emp .emp)) (.node1
    0xf600e971d01000000001ec1000000000000010c42040082c7ad (.node1
    0x175812776d01000000002111000000000000010c8204008c8bad .emp .emp) (.node1
    0x1fee1646180100000000235100000000000000144503006bcfad .emp .emp))))) (.node1
    0x7680e03b01ce0380eb020000000017f100000000000000084203000b40ed (.node1
    0x2d80561240100000000193100000000000000044603000fa16d (.node1
    0x13701d86684da07619902000000001a71000000000000008841040017626d (.node1
    0x8d80ad77b01000000001ca100000000000430882206008e446d (.node1
    0x10e00f061601000000001f11000000000000020c4204006b886d (.node1
    0x20d8173765010000000023e1000000000000010c6504008b906d .emp .emp) .emp) (.node1
    0x18ce1346c2010000000021810000000000000000a20200810c6d .emp .emp)) (.node1
    0xcd00ca67601000000001db1000000000000040822040077866d (.node1
    0x53704551a94da115469020000000020610000000000000010620300412a6d (.node1
    0x24d818b6af010000000024c10000000000000000e502007eb26d .emp .emp) .emp) (.node1
    0x1cd815459b010000000022b100000000000031884505005c4e6d .emp .emp))) (.node1
    0x1b68240b106d80902c302000000001b81000000000000000c61030027636d (.node1
    0xad80be5c301000000001d41000000000000018822040061456d (.node1
    0x12d810478601000000001fc100000000000021886205008fc96d (.node1
    0x22d81806fa01000000002451000000000000000085020088116d .emp .emp) .emp) (.node1
    0x1ad813b646010000000021d10000000000000000e20200718d6d .emp .emp)) (.node1
    0xed80e352301000000001e9100000000000c308c4206004d476d (.node1
    0x16e011f665010000000020c10000000000000020620300756b6d .emp .emp) (.node1
    0x1ee216155d01000000002331000000000000001045030054af6d .emp .emp)))) (.node1
    0xf6819cb303d80672cb020000000019e1000000000000310441050027e1ed (.node1
    0x178021482c5da08520a02000000001b1100000000000001144104001b02ed (.node1
    0x9d20ba4ce01000000001d1100000000000001082204004684ed (.node1
    0x11d80f569801000000001f41000000000000030c4204007bc8ed (.node1
    0x21ce17859301000000002411000000000000020c6504005b50ed .emp .emp) .emp) (.node1
    0x1a0c1385d7010000000021b10000000000000000c2020063cced .emp .emp)) (.node1
    0xdd80da78001000000001e41000000000004308c4206008ee6ed (.node1
    0x15d81186200100000000208100000000000000146203006ccaed .emp .emp) (.node1
    0x1dd815d6d301000000002301000000000000000c450300832eed .emp .emp))) (.node1
    0x1f782806fc7da0a01be02000000001c2100000000000000042503001623ed (.node1
    0xbd80c163301000000001d6100000000000002082204006f25ed (.node1
    0x13ce10d5740100000000201100000000000061886205005789ed (.node1
    0x8f7061d1e63da187478020000000024a10000000000000000c502004231ed .emp .emp) .emp) (.node1
    0x1bd014968801000000002251000000000000002845030079cded .emp .emp)) (.node1
    0xfd80ec75801000000001ee1000000000002210c4206008a27ed (.node1
    0x17d812950901000000002121000000000000210c8205004a0bed .emp .emp) (.node1
    0x1fd816648f01000000002361000000000000011445040043cfed .emp .emp))))))) (.node1
    0x1f804410407a01104002000000001661000000000000020861040004603d (.node1
    0x68017099010000000016a1000000000000030861040008e05d (.node1
    0x4f809014413a02405002000000001721000000000000001461030005809d (.node1
    0x8e810c28023e04309f02000000001861000000000000001442030009611d (.node1
    0x10e81b457842406d15d02000000001a11000000000000710441050013621d (.node1
    0x20e82945fc8340a517e02000000001c51000000000000001025030015a41d (.node1
    0x10380ed5d501000000001ef1000000000000018c42040063881d (.node1
    0x80e85a528e0381694a202000000002381000000000000001c45030045301d .emp .emp) .emp) (.node1
    0x183812c58b01000000002141000000000000020c8204005a4c1d .emp .emp)) (.node1
    0x9de0c44a401000000001d81000000000000028822040045461d (.node1
    0x14281116cb01000000002031000000000000000c620300822a1d (.node1
    0x243818762e010000000024a10000000000000000c502006e921d .emp .emp) .emp) (.node1
    0x1c3815076e0100000000229100000000000021884505008cae1d .emp .emp))) (.node1
    0x18e822c90462e08b24002000000001b4100000000000003144104001ea31d (.node1
    0xa380ba72b01000000001d11000000000000010822040084851d (.node1
    0x16c80fe68001000000001f81000000000000002862030078c91d (.node1
    0x88f06012be23a1804ae02000000002451000000000000000085020046111d .emp .emp) .emp) (.node1
    0x1a3813a603010000000021c1000000000000008cc20400692d1d .emp .emp)) (.node1
    0xe380dc50c01000000001e51000000000084308c4207004a671d (.node1
    0x163011865001000000002081000000000000001462030072cb1d .emp .emp) (.node1
    0x1e3815d70301000000002301000000000000000c450300892f1d .emp .emp)))) (.node1
    0xcf018061433a06018402000000001991000000000000110441050016019d (.node1
    0x14e81e8a9c53807a2a602000000001aa1000000000000010841040025629d (.node1
    0x9380af50701000000001cb1000000000084308822070049c49d (.node1
    0x11380f064601000000001f11000000000000020c42040071889d (.node1
    0x212e173795010000000023e1000000000000010c65040091d09d .emp .emp) .emp) (.node1
    0x192e1346f2010000000021810000000000000000a20200870c9d .emp .emp)) (.node1
    0xd2e0d067901000000001de1000000000000000162020077e69d (.node1
    0x15381155e1010000000020610000000000000010620300650a9d .emp .emp) (.node1
    0x1d38157512010000000022d100000000000051884505004b4e9d .emp .emp))) (.node1
    0x1cf00ac55873a02b15502000000001761000000000000001c61030012e39d (.node1
    0xb380be5f401000000001d41000000000000018822040067659d (.node1
    0x4cf842114d33a10845202000000001fe100000000000031886205003f899d (.node1
    0x232e1845bf010000000024810000000000000000a5020060d19d .emp .emp) .emp) (.node1
    0x1b2e13f6a7010000000021f100000000000000010202007dad9d .emp .emp)) (.node1
    0xf380e970d01000000001ec1000000000000010c42040080c79d (.node1
    0x173812775d01000000002111000000000000010c8204008a8b9d .emp .emp) (.node1
    0x7ce859122df2a16448a020000000023510000000000000014450300436f9d .emp .emp))))) (.node1
    0x6e80d40701b803501b020000000017d1000000000000318442050001e0dd (.node1
    0xae81480402b805200f02000000001901000000000000001865030001015d (.node1
    0x12e81d492c4b807524a02000000001a6100000000000062844105001f425d (.node1
    0x8b80ad76b01000000001ca100000000000430882206008c445d (.node1
    0x42e83c121d0bc0f048602000000001f11000000000000020c42040043285d (.node1
    0x82e85cd3c60be1734f0020000000023e1000000000000010c65040048d05d .emp .emp) .emp) (.node1
    0x62e84d12f58b81344bc020000000021810000000000000000a20200470c5d .emp .emp)) (.node1
    0xcb80c866801000000001da1000000000000038822040075c65d (.node1
    0x14b811475301000000002051000000000000110c620500898a5d (.node1
    0x24b818b69f010000000024c10000000000000000e502007cb25d .emp .emp) .emp) (.node1
    0x1cb815250a010000000022a100000000000421884506004a2e5d .emp .emp))) (.node1
    0x1ae8234aa46a408d2a802000000001b61000000000000000861030025835d (.node1
    0x2ae82f91c0ab80be46f02000000001d41000000000000018822040041855d (.node1
    0x12b810477601000000001fc100000000000021886205008da95d (.node1
    0x22b81806ea01000000002451000000000000000085020086115d .emp .emp) .emp) (.node1
    0x1ab013b636010000000021d10000000000000000e202006f8d5d .emp .emp)) (.node1
    0xec00e151401000000001e8100000000000a308c4206004b875d (.node1
    0x16c211d692010000000020b1000000000000001c6203007b0b5d .emp .emp) (.node1
    0x1eb816154d010000000023310000000000000010450300528f5d .emp .emp)))) (.node1
    0xee8198ab43b80662ac020000000019d1000000000046210441070025e1dd (.node1
    0x16e820c5505b808315302000000001af1000000000000038841040012c2dd (.node1
    0x9c00b658001000000001cf100000000000e308822060058e4dd (.node1
    0x46e83d52811be0f549f02000000001f41000000000000030c42040044e8dd (.node1
    0x21b81775b201000000002401000000000000018c6504005f30dd .emp .emp) .emp) (.node1
    0x19b81385c7010000000021b10000000000000000c2020061ccdd .emp .emp)) (.node1
    0xda80da77001000000001e41000000000004308c4206008ce6dd (.node1
    0x15c21186100100000000208100000000000000146203006acadd .emp .emp) (.node1
    0x1dc015d6c301000000002301000000000000000c450300812edd .emp .emp))) (.node1
    0x1ee826c90c7b809b24202000000001be10000000000000018c103001ec3dd (.node1
    0xbc00c162301000000001d6100000000000002082204006d25dd (.node1
    0x13b810b51a0100000000200100000000000051886205004c49dd (.node1
    0x23b81845ff010000000024810000000000000000a5020068d1dd .emp .emp) .emp) (.node1
    0x1bb814568901000000002231000000000000000165020079eddd .emp .emp)) (.node1
    0xfae0e974d01000000001ec1000000000000010c42040088c7dd (.node1
    0x17b812779d01000000002111000000000000010c82040092cbdd .emp .emp) (.node1
    0x1f8216464801000000002351000000000000001445030071cfdd .emp .emp)))))) (.node1
    0x86581e008010000000016e1000000000000618c61050000607d (.node1
    0x5e80ac2a416a02b0a802000000001761000000000000001c6103000a00bd (.node1
    0x25204b03d010000000018c1000000000000000065030004213d (.node1
    0x47807123201000000001a4100000000000422844106001da23d (.node1
    0x9bc0ac57801000000001c91000000000014308822060057e43d (.node1
    0x10820ed5f701000000001ef1000000000000018c42040067c83d (.node1
    0x207816b66d01000000002391000000000000002045030076703d .emp .emp) .emp) (.node1
    0x187813052001000000002161000000000000030c8204004cec3d .emp .emp)) (.node1
    0xc780c56b401000000001d8100000000000002882204007f463d (.node1
    0x14801116eb01000000002031000000000000000c620300862a3d (.node1
    0x248218764e010000000024a10000000000000000c5020072923d .emp .emp) .emp) (.node1
    0x1c8015078e01000000002291000000000000218845050090ee3d .emp .emp))) (.node1
    0x1a002306cc67a08c1b202000000001b51000000000000000461030019033d (.node1
    0xa780ba74b01000000001d11000000000000010822040088853d (.node1
    0x127e1044f201000000001fc1000000000000218862050048e93d (.node1
    0x22781806ca01000000002451000000000000000085020082113d .emp .emp) .emp) (.node1
    0x1a8013b616010000000021d10000000000000000e202006b8d3d .emp .emp)) (.node1
    0xe780de5ad01000000001e61000000000006308c4206005e873d (.node1
    0x167811c6a1010000000020a100000000000000186203007ceb3d .emp .emp) (.node1
    0x1e8016152d0100000000233100000000000000104503004e8f3d .emp .emp)))) (.node1
    0xde81909cc3ba064272020000000019c100000000000021044105002201bd (.node1
    0x15e81f4b8457407d2e002000000001ac100000000000001884104002942bd (.node1
    0x9780b251201000000001cd100000000000a30882206004b44bd (.node1
    0x45f83d12a517a0f44a802000000001f31000000000000028c42040045a8bd (.node1
    0x85f05dd14617a17745002000000002401000000000000018c6504003f70bd .emp .emp) .emp) (.node1
    0x65f04e116997a138459020000000021b10000000000000000c20200400cbd .emp .emp)) (.node1
    0x35f03693a0d7a0da4e702000000001e41000000000004308c4206004826bd (.node1
    0x58300f000000000000110906205006feabd .emp .emp) (.node1
    0x1d8015b580010000000022f1000000000000718845050058eebd .emp .emp))) (.node1
    0x1de82548b077409522b02000000001bb10000000000000008c103001d23bd (.node1
    0x2de8305208b7e0c148102000000001d61000000000000020822040042c5bd (.node1
    0x4de842512937e10944902000000001ff100000000000041886205003ec9bd (.node1
    0x23781845df010000000024810000000000000000a5020064d1bd .emp .emp) .emp) (.node1
    0x1b781406980100000000220100000000000000012202007bcdbd .emp .emp)) (.node1
    0xf780e972d01000000001ec1000000000000010c42040084c7bd (.node1
    0x177812777d01000000002111000000000000010c8204008e8bbd .emp .emp) (.node1
    0x1f781646280100000000235100000000000000144503006dcfbd .emp .emp))))) (.node1
    0x7f80f01201fa03c04702000000001821000000000000000c42030004e0fd (.node1
    0x2f805908d01000000001951000000000000000828030008017d (.node1
    0x13e81d86e44e40761b802000000001a71000000000000008841040019627d (.node1
    0x8f80ad78b01000000001ca1000000000004308822060090847d (.node1
    0x10f80f062601000000001f11000000000000020c4204006d887d (.node1
    0x2100173775010000000023e1000000000000010c6504008d907d .emp .emp) .emp) (.node1
    0x19021346d2010000000021810000000000000000a20200830c7d .emp .emp)) (.node1
    0xcf80cc68901000000001dc1000000000000048822040079e67d (.node1
    0x15001155c001000000002061000000000000001062030060ea7d (.node1
    0x250018c690010000000024d100000000000000010502007ad27d .emp .emp) .emp) (.node1
    0x1cf81545ab010000000022b100000000000031884505005e4e7d .emp .emp))) (.node1
    0x1be8240b8c6f80902e202000000001b81000000000000000c61030029637d (.node1
    0xaf80be5d301000000001d41000000000000018822040063457d (.node1
    0x12f810479601000000001fc1000000000000218862050091e97d (.node1
    0x22f818375201000000002471000000000000008885040089717d .emp .emp) .emp) (.node1
    0x1af813b656010000000021d10000000000000000e20200738d7d .emp .emp)) (.node1
    0xf020e558201000000001ea100000000000e308c42060059277d (.node1
    0x16f8121673010000000020d10000000000000024620300772b7d .emp .emp) (.node1
    0x1ef016156d01000000002331000000000000001045030056af7d .emp .emp)))) (.node1
    0xfe81a45143f8069144020000000019f1000000000004310441060011c1fd (.node1
    0x18002148a85fa08522902000000001b1100000000000001144104001d02fd (.node1
    0x9f80ba70b01000000001d1100000000000001082204008084fd (.node1
    0x11f80f766b01000000001f51000000000000038c4204007628fd (.node1
    0x21f817a51901000000002421000000000000028c6504004c30fd .emp .emp) .emp) (.node1
    0x1a001385e7010000000021b10000000000000000c2020065ccfd .emp .emp)) (.node1
    0xe020da79001000000001e41000000000004308c4206009126fd (.node1
    0x15f81186300100000000208100000000000000146203006ecafd .emp .emp) (.node1
    0x1df015d6e301000000002301000000000000000c450300852efd .emp .emp))) (.node1
    0x20302807747fa0a01dc02000000001c2100000000000000042503001823fd (.node1
    0xbf80c164301000000001d6100000000000002082204007125fd (.node1
    0x4ff04452c53fa1114b002000000002031000000000000000c6203004629fd (.node1
    0x240018760e010000000024a10000000000000000c502006a91fd .emp .emp) .emp) (.node1
    0x1bf814e57b01000000002281000000000000a188450500584dfd .emp .emp)) (.node1
    0xff80ed5b501000000001ef1000000000000018c4204005f87fd (.node1
    0x17f812b59a01000000002131000000000000018c8204005c2bfd .emp .emp) (.node1
    0x7fe85a12b5ff81684ac02000000002371000000000000001845030045effd .emp .emp)))))))))
noncomputable def hTbl_RLL : NatTbl :=
    (.node1 0x4001026000e004097020000000015d1000000000000002861030008c008 (.node1
    0x900184d0020006133020000000015f10000000000043108610600108010 (.node1
    0x4400a01a01000000001611000000000006310861060001c020 (.node1
    0x20804411808001104502000000001661000000000000020861040004c040 (.node1
    0x40007c0380fa01f00d020000000016e1000000000000618c61050000e080 (.node1
    0x1f203c04d01000000001821000000000000000c420300054100 (.node1
    0x3fc06b16201000000001a01000000000000410441050013c200 (.node1
    0x201828078c8000a01e202000000001c210000000000000004250300188400 (.node1
    0x10060ed5b801000000001ef1000000000000018c4204005fe800 (.node1
    0x203416869c0100000000237100000000000000184503007c5000 .emp .emp) .emp) (.node1
    0x17fe12b59d01000000002131000000000000018c8204005c8c00 .emp .emp)) (.node1
    0xbfe0c164601000000001d610000000000000208220400718600 (.node1
    0x13f81114b601000000002031000000000000000c620300468a00 (.node1
    0x23fe187611010000000024a10000000000000000c502006af200 .emp .emp) .emp) (.node1
    0x70005413a9cb01504e9020000000022910000000000002188450500484e00 .emp .emp))) (.node1
    0x18002148c05ea08522f02000000001b1100000000000001144104001d6300 (.node1
    0x9fe0ba70e01000000001d11000000000000010822040080e500 (.node1
    0x48003e52612020f949702000000001f61000000000000040c420400446900 (.node1
    0x21fe17a51c01000000002421000000000000028c6504004c9100 .emp .emp) .emp) (.node1
    0x19fe1385ea010000000021b10000000000000000c20200662d00 .emp .emp)) (.node1
    0xdfe0da79301000000001e41000000000004308c420600918700 (.node1
    0x15fe1186330100000000208100000000000000146203006f2b00 .emp .emp) (.node1
    0x1df415d6e601000000002301000000000000000c450300858f00 .emp .emp)))) (.node1
    0xc0016c2b830405b0ad020000000019610000000000000000480200090180 (.node1
    0x4fe0791f301000000001a91000000000002208841060019a280 (.node1
    0x9060ad78e01000000001ca1000000000004308822060090e480 (.node1
    0x10fe0f062901000000001f11000000000000020c4204006de880 (.node1
    0x20fe173778010000000023e1000000000000010c6504008df080 .emp .emp) .emp) (.node1
    0x18fe1346d5010000000021810000000000000000a20200836c80 .emp .emp)) (.node1
    0xd200cf49401000000001dd10000000000000001420200442680 (.node1
    0x14fe1155c3010000000020610000000000000010620300614a80 (.node1
    0x24fe18c693010000000024d100000000000000010502007b3280 .emp .emp) .emp) (.node1
    0x1cfe1545ae010000000022b100000000000031884505005eae80 .emp .emp))) (.node1
    0x6fe09214301000000001b91000000000000010c61040011a380 (.node1
    0xafe0be5d601000000001d41000000000000018822040063a580 (.node1
    0x12fe10479901000000001fc10000000000002188620500924980 (.node1
    0x22fe18375501000000002471000000000000008885040089d180 .emp .emp) .emp) (.node1
    0x6c004f5245afe13d490020000000021e10000000000000008e2030043ed80 .emp .emp)) (.node1
    0xefe0e558501000000001ea100000000000e308c420600598780 (.node1
    0x16f6121676010000000020d10000000000000024620300778b80 .emp .emp) (.node1
    0x1ef4161570010000000023310000000000000010450300570f80 .emp .emp))))) (.node1
    0x6000b430418202d0c00200000000177100000000000000000c01000a60c0 (.node1
    0x28404c12e010000000018d10000000000000008650300102140 (.node1
    0x12001cc94048407324f02000000001a5100000000000032844105001fa240 (.node1
    0x87e0ab57b01000000001c910000000000143088220600584440 (.node1
    0x107e0ed5fa01000000001ef1000000000000018c420400682840 (.node1
    0x1be816e66e010000000023a10000000000000024450300769040 .emp .emp) .emp) (.node1
    0x187e13052301000000002161000000000000030c8204004d4c40 .emp .emp)) (.node1
    0x3200319280c840c649f02000000001d91000000000000030822040044e640 (.node1
    0x147e1116ee01000000002031000000000000000c620300868a40 (.node1
    0x247e187651010000000024a10000000000000000c5020072f240 .emp .emp) .emp) (.node1
    0x1c7e150791010000000022910000000000002188450500914e40 .emp .emp))) (.node1
    0x1a002306e466a08c1b802000000001b510000000000000004610300196340 (.node1
    0xa7e0ba74e01000000001d11000000000000010822040088e540 (.node1
    0x4a104113e12801044f702000000001fc10000000000002188620500494940 (.node1
    0x227e1806cd010000000024510000000000000000850200827140 .emp .emp) .emp) (.node1
    0x1a7e13b619010000000021d10000000000000000e202006bed40 .emp .emp)) (.node1
    0xe7e0de5b001000000001e61000000000006308c4206005ee740 (.node1
    0x167611c6a4010000000020a100000000000000186203007d4b40 .emp .emp) (.node1
    0x1e7e1615300100000000233100000000000000104503004eef40 .emp .emp)))) (.node1
    0xe601909e4380064278020000000019c100000000000021044105002261c0 (.node1
    0x5b407e14201000000001ad100000000000021884105001182c0 (.node1
    0x97e0b251501000000001cd100000000000a30882206004ba4c0 (.node1
    0xf860f369a01000000001f31000000000000028c4204007c08c0 (.node1
    0x86005dd15e17e17745602000000002401000000000000018c6504003fd0c0 .emp .emp) .emp) (.node1
    0x66104e118198013845f020000000021b10000000000000000c20200406cc0 .emp .emp)) (.node1
    0xd780da4ed01000000001e41000000000004308c4206004886c0 (.node1
    0x560045d1d557e11747402000000002071000000000000119062050041eac0 .emp .emp) (.node1
    0x1d7e15b583010000000022f10000000000007188450500594ec0 .emp .emp))) (.node1
    0x7b409623101000000001bc10000000000000108c104001d83c0 (.node1
    0x2e0030521cb820c148602000000001d6100000000000002082204004325c0 (.node1
    0x135a10a58701000000001ff1000000000000418862050059c9c0 (.node1
    0x237e1845e2010000000024810000000000000000a502006531c0 .emp .emp) .emp) (.node1
    0x104a1425dc010000000022110000000000000188050400646dc0 .emp .emp)) (.node1
    0xf760e973001000000001ec1000000000000010c4204008527c0 (.node1
    0x177e12778001000000002111000000000000010c8204008eebc0 .emp .emp) (.node1
    0x1f7e16462b0100000000235100000000000000144503006e2fc0 .emp .emp)))))) (.node1
    0x3000602780be01809d020000000016a10000000000000308610400094060 (.node1
    0x56802000000000000110946105000760a0 (.node1
    0x90010c2942420430a402000000001861000000000000001442030009c120 (.node1
    0x11081bc7f044006f1fb02000000001a3100000000000022844105001a0220 (.node1
    0x211029c5208400a714702000000001c61000000000000001c250300120420 (.node1
    0x103e0ed5d801000000001ef1000000000000018c42040063e820 (.node1
    0x203e16968d01000000002381000000000000001c4503007a7020 .emp .emp) .emp) (.node1
    0x184812c58e01000000002141000000000000020c8204005aac20 .emp .emp)) (.node1
    0x31103152a4c400c54a802000000001d81000000000000028822040045a620 (.node1
    0x143e1116ce01000000002031000000000000000c620300828a20 (.node1
    0x243e187631010000000024a10000000000000000c502006ef220 .emp .emp) .emp) (.node1
    0x1c3e1507710100000000229100000000000021884505008d0e20 .emp .emp))) (.node1
    0x191822c91c64008b24602000000001b4100000000000003144104001f0320 (.node1
    0xa480ba72e01000000001d11000000000000010822040084e520 (.node1
    0x123e0fd68301000000001f810000000000000028620300792920 (.node1
    0x89106012d62401804b4020000000024510000000000000000850200467120 .emp .emp) .emp) (.node1
    0x1a3e13a606010000000021c1000000000000008cc20400698d20 .emp .emp)) (.node1
    0xd6a0dd44e01000000001e61000000000006308c4206003f2720 (.node1
    0x1634118653010000000020810000000000000014620300732b20 .emp .emp) (.node1
    0x1e3c15f4de01000000002321000000000000110c45050047af20 .emp .emp)))) (.node1
    0xd0018062c33e06018a0200000000199100000000000011044105001661a0 (.node1
    0x53e07b2aa01000000001ab1000000000002310841060025a2a0 (.node1
    0x93e0af50a01000000001cb100000000008430882207004a24a0 (.node1
    0x113e0f064901000000001f11000000000000020c42040071e8a0 (.node1
    0x210c173798010000000023e1000000000000010c6504009230a0 .emp .emp) .emp) (.node1
    0x19081346f5010000000021810000000000000000a20200876ca0 .emp .emp)) (.node1
    0x6d6834d278d400d249d02000000001df1000000000000000182020044c6a0 (.node1
    0x153e1155e4010000000020610000000000000010620300656aa0 .emp .emp) (.node1
    0x1d3e157515010000000022d100000000000051884505004baea0 .emp .emp))) (.node1
    0x1d000ac57073e02b15b02000000001761000000000000001c6103001343a0 (.node1
    0xb480be5f701000000001d41000000000000018822040067c5a0 (.node1
    0x126010759601000000001fe100000000000031886205005ba9a0 (.node1
    0x23d61845c2010000000024810000000000000000a502006131a0 .emp .emp) .emp) (.node1
    0x1b3e13f6aa010000000021f100000000000000010202007e0da0 .emp .emp)) (.node1
    0xf460e971001000000001ec1000000000000010c4204008127a0 (.node1
    0x174612776001000000002111000000000000010c8204008aeba0 .emp .emp) (.node1
    0x1f3e16460b0100000000235100000000000000144503006a2fa0 .emp .emp))))) (.node1
    0x7000d40881b0035021020000000017d100000000000031844205000240e0 (.node1
    0x2c405310f0100000000191100000000000000000601000e2160 (.node1
    0x1dc008000000000000430084106001c8260 (.node1
    0x8be0ad76e01000000001ca100000000000430882206008ca460 (.node1
    0x43003c12350be0f048c02000000001f11000000000000020c420400438860 (.node1
    0x83005cd3da0c21734f5020000000023e1000000000000010c650400493060 .emp .emp) .emp) (.node1
    0x63004d130d8b01344c2020000000021810000000000000000a20200476c60 .emp .emp)) (.node1
    0xcbe0c866b01000000001da10000000000000388220400762660 (.node1
    0x14be11475601000000002051000000000000110c62050089ea60 (.node1
    0x24c818b6a2010000000024c10000000000000000e502007d1260 .emp .emp) .emp) (.node1
    0x1cbe15250d010000000022a100000000000421884506004a8e60 .emp .emp))) (.node1
    0x6be08f2ab01000000001b71000000000000118861050025c360 (.node1
    0xabe0be5b601000000001d4100000000000001882204005fa560 (.node1
    0x12b610477901000000001fc100000000000021886205008e0960 (.node1
    0x22c81806ed010000000024510000000000000000850200867160 .emp .emp) .emp) (.node1
    0x1ab413b639010000000021d10000000000000000e202006fed60 .emp .emp)) (.node1
    0xebe0e151701000000001e8100000000000a308c4206004be760 (.node1
    0x16be11d695010000000020b1000000000000001c6203007b6b60 .emp .emp) (.node1
    0x1ebe16155001000000002331000000000000001045030052ef60 .emp .emp)))) (.node1
    0xf1019cacc3c00672b2020000000019e100000000000031044105002641e0 (.node1
    0x170020c5685ba08315902000000001af100000000000003884104001322e0 (.node1
    0x9be0b658301000000001cf100000000000e30882206005944e0 (.node1
    0x119a0f668b01000000001f41000000000000030c4204007a28e0 (.node1
    0x87005e11361be17844c02000000002411000000000000020c6504003f10e0 .emp .emp) .emp) (.node1
    0x19be1385ca010000000021b10000000000000000c20200622ce0 .emp .emp)) (.node1
    0xdbe0da77301000000001e41000000000004308c4206008d46e0 (.node1
    0x15be1186130100000000208100000000000000146203006b2ae0 .emp .emp) (.node1
    0x1dbe15d6c601000000002301000000000000000c450300818ee0 .emp .emp))) (.node1
    0x1f0026c9247ba09b24802000000001be10000000000000018c103001f23e0 (.node1
    0xbbe0c162601000000001d6100000000000002082204006d85e0 (.node1
    0x4f004350a53c210d4280200000000201100000000000061886205003ca9e0 (.node1
    0x23bc18547201000000002491000000000000008ca5040041b1e0 .emp .emp) .emp) (.node1
    0x1bb214867c010000000022410000000000000001c50200784de0 .emp .emp)) (.node1
    0xfbe0e975001000000001ec1000000000000010c4204008927e0 (.node1
    0x17b61277a001000000002111000000000000010c820400932be0 .emp .emp) (.node1
    0x1fbe16464b010000000023510000000000000014450300722fe0 .emp .emp))))))) (.node1
    0x19003433006000d0cb0200000000163100000000000001886104000b2030 (.node1
    0x28005018809e01406102000000001681000000000000028861040006a050 (.node1
    0x11e0221230100000000171100000000000011106105000f8090 (.node1
    0x8800fc1a821e03f069020000000018410000000000000010420300072110 (.node1
    0x10801ac60441e06b18002000000001a01000000000000410441050015c210 (.node1
    0x20882945988200a516502000000001c510000000000000010250300140410 (.node1
    0x100e0ed5c801000000001ef1000000000000018c42040061e810 (.node1
    0x20261686ac0100000000237100000000000000184503007e5010 .emp .emp) .emp) (.node1
    0x181e12b5ad01000000002131000000000000018c8204005e8c10 .emp .emp)) (.node1
    0xc1e0c165601000000001d610000000000000208220400738610 (.node1
    0x141e1116be01000000002031000000000000000c620300808a10 (.node1
    0x241e187621010000000024a10000000000000000c502006cf210 .emp .emp) .emp) (.node1
    0x1c1e1507610100000000229100000000000021884505008b0e10 .emp .emp))) (.node1
    0x189822499062008926302000000001b310000000000000194410400210310 (.node1
    0xa1e0ba71e01000000001d11000000000000010822040082e510 (.node1
    0x46e83f12792200fb49d02000000001f71000000000000048c42040044c910 (.node1
    0x221e17c57601000000002431000000000000030c65040057d110 .emp .emp) .emp) (.node1
    0x1a1e1385fa010000000021b10000000000000000c20200682d10 .emp .emp)) (.node1
    0xe140da7a301000000001e41000000000004308c420600938710 (.node1
    0x161e118643010000000020810000000000000014620300712b10 .emp .emp) (.node1
    0x1e1e15d6f601000000002301000000000000000c450300878f10 .emp .emp)))) (.node1
    0xc8017c3e832405f0f90200000000198100000000000000000901000ca190 (.node1
    0x14801e8a3851a07a28d02000000001aa1000000000000010841040023c290 (.node1
    0x9280ad79e01000000001ca1000000000004308822060092e490 (.node1
    0x11140f063901000000001f11000000000000020c4204006fe890 (.node1
    0x211e173788010000000023e1000000000000010c650400901090 .emp .emp) .emp) (.node1
    0x191e1346e5010000000021810000000000000000a20200856c90 .emp .emp)) (.node1
    0x3480341260d220d049702000000001de10000000000000001620200446690 (.node1
    0x151e1155d3010000000020610000000000000010620300634a90 (.node1
    0x251e18e666010000000024e10000000000000001250200759290 .emp .emp) .emp) (.node1
    0x1d1e15558f010000000022c100000000000041884505005ace90 .emp .emp))) (.node1
    0x1c800805e471e020178020000000016f10000000000000010610300154390 (.node1
    0xb260be5e701000000001d41000000000000018822040065c590 (.node1
    0x4c8041908531e10642002000000001fd100000000000421886206003c0990 (.node1
    0x8c806111ba31018446d020000000024810000000000000000a50200417190 .emp .emp) .emp) (.node1
    0x192213e69a010000000021f100000000000000010202007c0d90 .emp .emp)) (.node1
    0x3c883a535cf200e94d602000000001ec1000000000000010c420400472790 (.node1
    0x5c8849d3a17201274e702000000002111000000000000010c820400482b90 .emp .emp) (.node1
    0x1f1e16360801000000002341000000000000119045050069cf90 .emp .emp))))) (.node1
    0x6880c44ec1a003113a020000000017b100000000000021844205001100d0 (.node1
    0x29c050015010000000018f1000000000000000c650300016150 (.node1
    0x12801cc9b849a07326d02000000001a51000000000000328441050021a250 (.node1
    0x89e0ad75e01000000001ca100000000000430882206008aa450 (.node1
    0x109e0ef60601000000001f01000000000002318c420600698850 (.node1
    0x209c170458010000000023c1000000000000000c6504003ff050 .emp .emp) .emp) (.node1
    0x18a813258201000000002171000000000000038c820400592c50 .emp .emp)) (.node1
    0xc9e0c669801000000001d9100000000000003082204007bc650 (.node1
    0x149e1116fe01000000002031000000000000000c620300888a50 (.node1
    0x249e18965e010000000024b10000000000000008c50300749250 .emp .emp) .emp) (.node1
    0x1c9e1507a1010000000022910000000000002188450500934e50 .emp .emp))) (.node1
    0x1a80234a4069e08d28f02000000001b61000000000000000861030023e350 (.node1
    0xa9e0bd75901000000001d3100000000000221082206008a4550 (.node1
    0x129e10476901000000001fc100000000000021886205008c0950 (.node1
    0x229e1806dd010000000024510000000000000000850200847150 .emp .emp) .emp) (.node1
    0x1a9e13b629010000000021d10000000000000000e202006ded50 .emp .emp)) (.node1
    0xe9e0df59101000000001e71000000000008308c4206005b0750 (.node1
    0x169e11c6b4010000000020a100000000000000186203007f4b50 .emp .emp) (.node1
    0x1e9e16154001000000002331000000000000001045030050ef50 .emp .emp)))) (.node1
    0xe80190a5c39e064296020000000019c100000000000021044105002461d0 (.node1
    0x16802045dc58808117602000000001ae100000000000002084104001522d0 (.node1
    0x9a80b452401000000001ce100000000000c30882206004d64d0 (.node1
    0x119e0f46aa01000000001f31000000000000028c4204007e08d0 (.node1
    0x219e1775a501000000002401000000000000018c6504005d90d0 .emp .emp) .emp) (.node1
    0x19a81385ba010000000021b10000000000000000c20200602cd0 .emp .emp)) (.node1
    0xd9e0da76301000000001e41000000000004308c4206008b46d0 (.node1
    0x56804612095a411848102000000002081000000000000001462030042cad0 .emp .emp) (.node1
    0x7680575315d9e15d4c402000000002301000000000000000c450300478ed0 .emp .emp))) (.node1
    0x1e8026499878809926502000000001bd1000000000000000cc103002123d0 (.node1
    0xba60c161601000000001d6100000000000002082204006b85d0 (.node1
    0x13c010c4240100000000200100000000000051886205003c49d0 (.node1
    0x239e1845f2010000000024810000000000000000a502006731d0 .emp .emp) .emp) (.node1
    0x1b9414367901000000002221000000000000000145020077edd0 .emp .emp)) (.node1
    0xf9e0e974001000000001ec1000000000000010c4204008727d0 (.node1
    0x17a812779001000000002111000000000000010c820400912bd0 .emp .emp) (.node1
    0x1f9e16463b010000000023510000000000000014450300702fd0 .emp .emp)))))) (.node1
    0x38006c4c00de01b12f020000000016c1000000000000218c610500104070 (.node1
    0x58009c1cc15e02707202000000001741000000000000001861030007c0b0 (.node1
    0x99011c0bc26004702e020000000018910000000000000000450200030130 (.node1
    0x11901bc86846006f21902000000001a3100000000000022844105001c0230 (.node1
    0x85c0aa41a01000000001b81000000000000000c6103003bc430 (.node1
    0x105e0ed5ea01000000001ef1000000000000018c420400662830 (.node1
    0x209a16c66001000000002391000000000000002045030074d030 .emp .emp) .emp) (.node1
    0x186612e51401000000002151000000000000028c8204004b8c30 .emp .emp)) (.node1
    0xc540c56a701000000001d8100000000000002882204007da630 (.node1
    0x145e1116de01000000002031000000000000000c620300848a30 (.node1
    0x245e187641010000000024a10000000000000000c5020070f230 .emp .emp) .emp) (.node1
    0x1c5e1507810100000000229100000000000021884505008f0e30 .emp .emp))) (.node1
    0x198823066866008c19902000000001b510000000000000004610300176330 (.node1
    0xa5e0ba73e01000000001d11000000000000010822040086e530 (.node1
    0x125c1015b301000000001fa100000000000001886205005f4930 (.node1
    0x22681806bd010000000024510000000000000000850200807130 .emp .emp) .emp) (.node1
    0x69804ed235a5e13b48c020000000021d10000000000000000e20200438d30 .emp .emp)) (.node1
    0xe560de5a001000000001e61000000000006308c4206005ce730 (.node1
    0x140411b4a4010000000020a10000000000000018620300454b30 .emp .emp) (.node1
    0x1e581614340100000000233100000000000000104503003d6f30 .emp .emp)))) (.node1
    0xd881806a43600601a80200000000199100000000000011044105001861b0 (.node1
    0x15801f4b2054807d2c702000000001ac1000000000000018841040027a2b0 (.node1
    0x95e0b058f01000000001cc100000000000830882206005ac4b0 (.node1
    0x45803c924515e0f249002000000001f21000000000000220c42050043e8b0 (.node1
    0x215e17541f010000000023f1000000000000210c6505003bf0b0 .emp .emp) .emp) (.node1
    0x2f1075a75b010013517219020000000000000040a20300904cb0 .emp .emp)) (.node1
    0xd5e0d467f01000000001e010000000000000001e2020078a6b0 (.node1
    0x155e1155f4010000000020610000000000000010620300676ab0 .emp .emp) (.node1
    0x1d68159524010000000022e100000000000061884505004d6eb0 .emp .emp))) (.node1
    0x1d8025484c74809521202000000001bb10000000000000008c103001b83b0 (.node1
    0xb5e0c060301000000001d5100000000000231882206006925b0 (.node1
    0x135e1085a601000000001fe100000000000031886205005da9b0 (.node1
    0x235e1845d2010000000024810000000000000000a502006331b0 .emp .emp) .emp) (.node1
    0x1b3a14168b0100000000220100000000000000012202007a2db0 .emp .emp)) (.node1
    0xf5e0e972001000000001ec1000000000000010c4204008327b0 (.node1
    0x174e12777001000000002111000000000000010c8204008cebb0 .emp .emp) (.node1
    0x1f5e16461b0100000000235100000000000000144503006c2fb0 .emp .emp))))) (.node1
    0x7880e03c41e00380f0020000000017f100000000000000084203000bc0f0 (.node1
    0xb9015c1dc2e0057076020000000019410000000000000000280200066170 (.node1
    0x13801d86804de07619f02000000001a71000000000000008841040017c270 (.node1
    0x8de0ad77e01000000001ca100000000000430882206008ea470 (.node1
    0x10de0f061901000000001f11000000000000020c4204006be870 (.node1
    0x20e6173768010000000023e1000000000000010c6504008bf070 .emp .emp) .emp) (.node1
    0x19781346c5010000000021810000000000000000a20200816c70 .emp .emp)) (.node1
    0xcd40ca67901000000001db1000000000000040822040077e670 (.node1
    0x53804551c14de11546f020000000020610000000000000010620300418a70 (.node1
    0x24de18b6b2010000000024c10000000000000000e502007f1270 .emp .emp) .emp) (.node1
    0x1ce815459e010000000022b100000000000031884505005cae70 .emp .emp))) (.node1
    0x1b80240b286da0902c902000000001b81000000000000000c61030027c370 (.node1
    0xade0be5c601000000001d41000000000000018822040061a570 (.node1
    0x12de10478901000000001fc10000000000002188620500902970 (.node1
    0x22d61806fd010000000024510000000000000000850200887170 .emp .emp) .emp) (.node1
    0x1ade13b649010000000021d10000000000000000e2020071ed70 .emp .emp)) (.node1
    0xed60e352601000000001e9100000000000c308c4206004da770 (.node1
    0x16de11f668010000000020c1000000000000002062030075cb70 .emp .emp) (.node1
    0x1ede161560010000000023310000000000000010450300550f70 .emp .emp)))) (.node1
    0xfc819cb443e00672d0020000000019e100000000000031044105002841f0 (.node1
    0x17882148445e008521002000000001b1100000000000001144104001b62f0 (.node1
    0x9e40ba4d301000000001d11000000000000010822040046e4f0 (.node1
    0x12000f849401000000001f51000000000000038c4204004428f0 (.node1
    0x87805e908e1e417a42202000000002421000000000000028c6504003c30f0 .emp .emp) .emp) (.node1
    0x19de1385da010000000021b10000000000000000c20200642cf0 .emp .emp)) (.node1
    0xdde0da78301000000001e41000000000004308c4206008f46f0 (.node1
    0x15e61186230100000000208100000000000000146203006d2af0 .emp .emp) (.node1
    0x1dde15d6d601000000002301000000000000000c450300838ef0 .emp .emp))) (.node1
    0x1f902807147e00a01c402000000001c2100000000000000042503001683f0 (.node1
    0xbd60c163601000000001d6100000000000002082204006f85f0 (.node1
    0x4de84411213e010f4470200000000202100000000000071886205003ea9f0 (.node1
    0x23d818747e010000000024a10000000000000000c502004291f0 .emp .emp) .emp) (.node1
    0x6f20531271be014b49b02000000002261000000000000003445030044adf0 .emp .emp)) (.node1
    0x3f883b5170fe00ed45b02000000001ef1000000000000018c4204004027f0 (.node1
    0x17de12950c01000000002121000000000000210c8205004a6bf0 .emp .emp) (.node1
    0x1fde16665801000000002361000000000000011445040073cff0 .emp .emp)))))))) (.node1
    0x4e007004010000000016010000000000843108610700000018 (.node1
    0x15003003005000c00b0200000000162100000000000c310861060000a028 (.node1
    0x24004415408e01105402000000001661000000000000020861040005c048 (.node1
    0x4400803381040200cd020000000016f100000000000000106103000b4088 (.node1
    0x8400f816820e03e05902000000001831000000000000118c420500062108 (.node1
    0x10401ac5c440e06b17002000000001a01000000000000410441050014c208 (.node1
    0x3ea07e07dc7d40fb8fb0fa41f61f603000a1131c30200000000000008042504001c6408 (.node1
    0x10160ed5c001000000001ef1000000000000018c42040060e808 (.node1
    0x20061686a40100000000237100000000000000184503007d5008 .emp .emp) .emp) (.node1
    0x180e12b5a501000000002131000000000000018c8204005d8c08 .emp .emp)) (.node1
    0xc180c164e01000000001d610000000000000208220400728608 (.node1
    0x504044531540e1114c402000000002031000000000000000c620300478a08 (.node1
    0x240e187619010000000024a10000000000000000c502006bf208 .emp .emp) .emp) (.node1
    0x70505413e1c101504f7020000000022910000000000002188450500494e08 .emp .emp))) (.node1
    0x184822495461008925402000000001b310000000000000194410400200308 (.node1
    0xa0e0ba71601000000001d11000000000000010822040081e508 (.node1
    0x12180f967401000000001f61000000000000040c420400774908 (.node1
    0x220e17c52301000000002431000000000000030c6504004d5108 .emp .emp) .emp) (.node1
    0x1a0e1385f2010000000021b10000000000000000c20200672d08 .emp .emp)) (.node1
    0xe0e0da79b01000000001e41000000000004308c420600928708 (.node1
    0x160e11863b010000000020810000000000000014620300702b08 .emp .emp) (.node1
    0x1e0e15d6ee01000000002301000000000000000c450300868f08 .emp .emp)))) (.node1
    0xc4016c2f030005b0bb0200000000196100000000000000004802000a0188 (.node1
    0x51407a27e01000000001aa1000000000000010841040022c288 (.node1
    0x90e0ad79601000000001ca1000000000004308822060091e488 (.node1
    0x110e0f063101000000001f11000000000000020c4204006ee888 (.node1
    0x210e173780010000000023e1000000000000010c6504008ef088 .emp .emp) .emp) (.node1
    0x190e1346dd010000000021810000000000000000a20200846c88 .emp .emp)) (.node1
    0xd0e0ce66601000000001dd10000000000000001420200758688 (.node1
    0x150e1155cb010000000020610000000000000010620300624a88 (.node1
    0x1b8618f494010000000024e10000000000000001250200443288 .emp .emp) .emp) (.node1
    0x1cea156587010000000022c1000000000000418845050059ce88 .emp .emp))) (.node1
    0x1ca00805a8710020169020000000016f10000000000000010610300144388 (.node1
    0xb0e0be5df01000000001d41000000000000018822040064c588 (.node1
    0x130e1047a101000000001fc10000000000002188620500934988 (.node1
    0x8c5061118231018445f020000000024810000000000000000a50200407188 .emp .emp) .emp) (.node1
    0x1b0e13d65e010000000021e10000000000000008e20300748d88 .emp .emp)) (.node1
    0x3c483a5324f100e94c802000000001ec1000000000000010c420400462788 (.node1
    0x170c124458010000000020f1000000000000000c8204003feb88 .emp .emp) (.node1
    0x7c4058d1d5f0e16347402000000002341000000000000119045050041ef88 .emp .emp))))) (.node1
    0x6500c44b419003112c020000000017b100000000000021844205001000c8 (.node1
    0xa501304f429004c13c020000000018d10000000000000008650300112148 (.node1
    0x49407325e01000000001a51000000000000328441050020a248 (.node1
    0x8940ad4f201000000001ca1000000000004308822060048e448 (.node1
    0x108c0ee47201000000001f01000000000002318c42060041a848 (.node1
    0x208616d676010000000023a10000000000000024450300779048 .emp .emp) .emp) (.node1
    0x188e13057601000000002161000000000000030c82040057cc48 .emp .emp)) (.node1
    0xc960c669001000000001d9100000000000003082204007ac648 (.node1
    0x148e1116f601000000002031000000000000000c620300878a48 (.node1
    0x924062524648e189490020000000024b10000000000000008c5030043f248 .emp .emp) .emp) (.node1
    0x1c8e150799010000000022910000000000002188450500924e48 .emp .emp))) (.node1
    0x1a40234a0068e08d27f02000000001b61000000000000000861030022e348 (.node1
    0xa880bc75101000000001d310000000000022108220600894548 (.node1
    0x128e10476101000000001fc100000000000021886205008b0948 (.node1
    0x228e1806d5010000000024510000000000000000850200837148 .emp .emp) .emp) (.node1
    0x1a8e13b621010000000021d10000000000000000e202006ced48 .emp .emp)) (.node1
    0xe8e0df58901000000001e71000000000008308c4206005a0748 (.node1
    0x169611c6ac010000000020a100000000000000186203007e4b48 .emp .emp) (.node1
    0x1e8e1615380100000000233100000000000000104503004fef48 .emp .emp)))) (.node1
    0xe40190a2038e064287020000000019c100000000000021044105002361c8 (.node1
    0x16502045a059008116702000000001ae100000000000002084104001422c8 (.node1
    0x26402d10a49920b442802000000001ce100000000000c30882206003ca4c8 (.node1
    0x11980f46a201000000001f31000000000000028c4204007d08c8 (.node1
    0x218e17759d01000000002401000000000000018c6504005c90c8 .emp .emp) .emp) (.node1
    0x66404e11b998013846d020000000021b10000000000000000c20200416cc8 .emp .emp)) (.node1
    0x36403693f0d8e0da4fb02000000001e41000000000004308c4206004986c8 (.node1
    0x158e11760801000000002071000000000000119062050069cac8 .emp .emp) (.node1
    0x1d8815d4b601000000002301000000000000000c450300468ec8 .emp .emp))) (.node1
    0x1e5026495c79009925602000000001bd1000000000000000cc103002023c8 (.node1
    0xb960c160e01000000001d6100000000000002082204006a85c8 (.node1
    0x138e10958f01000000001ff100000000000041886205005ac9c8 (.node1
    0x238e1845ea010000000024810000000000000000a502006631c8 .emp .emp) .emp) (.node1
    0x1b8e14367101000000002221000000000000000145020076edc8 .emp .emp)) (.node1
    0xf960e973801000000001ec1000000000000010c4204008627c8 (.node1
    0x178e12778801000000002111000000000000010c820400900bc8 .emp .emp) (.node1
    0x1f8e1646330100000000235100000000000000144503006f2fc8 .emp .emp)))))) (.node1
    0xc2019090010000000016b10000000000000488610400084068 (.node1
    0x54809c19015002706302000000001741000000000000001861030006c0a8 (.node1
    0x94011426024e04509702000000001871000000000000002042030008c128 (.node1
    0x11581bc82c45006f20a02000000001a3100000000000022844105001b0228 (.node1
    0x215829c5608500a715702000000001c61000000000000001c250300130428 (.node1
    0x104e0ed5e201000000001ef1000000000000018c420400652828 (.node1
    0x204e16969501000000002381000000000000001c4503007b7028 .emp .emp) .emp) (.node1
    0x61404b908d85412e42202000000002151000000000000028c8204003c2c28 .emp .emp)) (.node1
    0xc4e0c569f01000000001d8100000000000002882204007ca628 (.node1
    0x144e1116d601000000002031000000000000000c620300838a28 (.node1
    0x2444187639010000000024a10000000000000000c502006ff228 .emp .emp) .emp) (.node1
    0x1c461507790100000000229100000000000021884505008e0e28 .emp .emp))) (.node1
    0x194023062c64e08c18a02000000001b510000000000000004610300166328 (.node1
    0xa4e0ba73601000000001d11000000000000010822040085e528 (.node1
    0x48e04012712500ff49b02000000001f91000000000000003462030044a928 (.node1
    0x894060130e2401804c2020000000024510000000000000000850200477128 .emp .emp) .emp) (.node1
    0x1a4813b47e010000000021d10000000000000000e20200428d28 .emp .emp)) (.node1
    0xe840de59801000000001e61000000000006308c4206005be728 (.node1
    0x164e11a65801000000002091000000000000011462040073cb28 .emp .emp) (.node1
    0x1e4e16075601000000002321000000000000110c45050089ef28 .emp .emp)))) (.node1
    0xd481806683500601990200000000199100000000000011044105001761a8 (.node1
    0x15501f4ae455007d2b802000000001ac1000000000000018841040026a2a8 (.node1
    0x7cb0b158701000000001cc1000000000008308822060059c4a8 (.node1
    0x114e0f065101000000001f11000000000000020c42040072e8a8 (.node1
    0x21461737a0010000000023e1000000000000010c6504009330a8 .emp .emp) .emp) (.node1
    0x19461346fd010000000021810000000000000000a20200886ca8 .emp .emp)) (.node1
    0xd4e0d268701000000001df1000000000000000182020079a6a8 (.node1
    0x154e1155ec010000000020610000000000000010620300666aa8 .emp .emp) (.node1
    0x75405650a5d52159428020000000022e100000000000061884505003caea8 .emp .emp))) (.node1
    0x1d5025481075009520302000000001bb10000000000000008c103001a83a8 (.node1
    0xb4e0be5ff01000000001d41000000000000018822040068c5a8 (.node1
    0x135810859e01000000001fe100000000000031886205005ca9a8 (.node1
    0x234e1845ca010000000024810000000000000000a502006231a8 .emp .emp) .emp) (.node1
    0x1b4e13f6b2010000000021f100000000000000010202007f0da8 .emp .emp)) (.node1
    0xf3e0e971801000000001ec1000000000000010c4204008227a8 (.node1
    0x175612776801000000002111000000000000010c8204008beba8 .emp .emp) (.node1
    0x1f4e1646130100000000235100000000000000144503006b2fa8 .emp .emp))))) (.node1
    0x7500e038c1d00380e2020000000017f100000000000000084203000aa0e8 (.node1
    0xb5014c4782d005311d0200000000191100000000000000000601000f2168 (.node1
    0x13401d86404ce07618f02000000001a71000000000000008841040016c268 (.node1
    0x8ce0ad77601000000001ca100000000000430882206008da468 (.node1
    0x10ce0f061101000000001f11000000000000020c4204006ae868 (.node1
    0x20d6173760010000000023e1000000000000010c6504008af068 .emp .emp) .emp) (.node1
    0x18d81346bd010000000021810000000000000000a20200806c68 .emp .emp)) (.node1
    0xcce0ca67101000000001db1000000000000040822040076e668 (.node1
    0x14c8115461010000000020610000000000000010620300408a68 (.node1
    0x24ce18b6aa010000000024c10000000000000000e502007e1268 .emp .emp) .emp) (.node1
    0x1bf0153596010000000022b100000000000031884505005bae68 .emp .emp))) (.node1
    0x6d40902ba01000000001b81000000000000000c61030026c368 (.node1
    0xace0be5be01000000001d41000000000000018822040060a568 (.node1
    0x12ce10478101000000001fc100000000000021886205008f0968 (.node1
    0x22981806f5010000000024510000000000000000850200877168 .emp .emp) .emp) (.node1
    0x1ace13b641010000000021d10000000000000000e2020070ed68 .emp .emp)) (.node1
    0xd760e451e01000000001e9100000000000c308c4206004ca768 (.node1
    0x170a120660010000000020c1000000000000002062030074cb68 .emp .emp) (.node1
    0x1ece161558010000000023310000000000000010450300540f68 .emp .emp)))) (.node1
    0xf4019cb083bc0672c1020000000019e100000000000031044105002741e8 (.node1
    0x17402148085ce08520102000000001b1100000000000001144104001a62e8 (.node1
    0x9ce0b867f01000000001d01000000000000060822040078a4e8 (.node1
    0x11ce0f569301000000001f41000000000000030c4204007b28e8 (.node1
    0x21d817858e01000000002411000000000000020c6504005ab0e8 .emp .emp) .emp) (.node1
    0x19ce1385d2010000000021b10000000000000000c20200632ce8 .emp .emp)) (.node1
    0xdce0da77b01000000001e41000000000004308c4206008e46e8 (.node1
    0x15ce11861b0100000000208100000000000000146203006c2ae8 .emp .emp) (.node1
    0x1dce15d6ce01000000002301000000000000000c450300828ee8 .emp .emp))) (.node1
    0x11c02788a046e09e22702000000001c0100000000000001162304001ce3e8 (.node1
    0xbce0c162e01000000001d6100000000000002082204006e85e8 (.node1
    0x13d810d5240100000000201100000000000061886205004d69e8 (.node1
    0x23ce18660601000000002491000000000000008ca504006991e8 .emp .emp) .emp) (.node1
    0x1bce149683010000000022510000000000000028450300792de8 .emp .emp)) (.node1
    0xfce0ec75301000000001ee1000000000002210c4206008987e8 (.node1
    0x17ce12941f01000000002121000000000000210c8205003bebe8 .emp .emp) (.node1
    0x1fc4164653010000000023510000000000000014450300732fe8 .emp .emp))))))) (.node1
    0x1504a44a002a0940938050127127030000e0c164020000000000010188610500110038 (.node1
    0x2c00501c40aa01407002000000001681000000000000028861040007a058 (.node1
    0x4d009012013002404702000000001721000000000000001461030004e098 (.node1
    0x8c010423c22e04108e020000000018510000000000000110420400082118 (.node1
    0x10c01b455042e06d15302000000001a11000000000000710441050012c218 (.node1
    0x20d82945d48300a517402000000001c510000000000000010250300150418 (.node1
    0x102e0ed5d001000000001ef1000000000000018c42040062e818 (.node1
    0x202e1686b40100000000237100000000000000184503007f5018 .emp .emp) .emp) (.node1
    0x60c04b113582e12c44c02000000002141000000000000020c8204003f0c18 .emp .emp)) (.node1
    0xc2e0c365b01000000001d710000000000002208220500742618 (.node1
    0x142e1116c601000000002031000000000000000c620300818a18 (.node1
    0x242e187629010000000024a10000000000000000c502006df218 .emp .emp) .emp) (.node1
    0x1c2e1507690100000000229100000000000021884505008c0e18 .emp .emp))) (.node1
    0x18d022c8dc63008b23602000000001b4100000000000003144104001e0318 (.node1
    0xa2e0ba72601000000001d11000000000000010822040083e518 (.node1
    0x122e0fb68701000000001f71000000000000048c42040079a918 (.node1
    0x223817e58201000000002441000000000000038c650400593118 .emp .emp) .emp) (.node1
    0x1a2c139472010000000021c1000000000000008cc2040041ad18 .emp .emp)) (.node1
    0xe2e0dc50701000000001e51000000000084308c42070049c718 (.node1
    0x162e11864b010000000020810000000000000014620300722b18 .emp .emp) (.node1
    0x1e2e15d6fe01000000002301000000000000000c450300888f18 .emp .emp)))) (.node1
    0xcc017c42032005f1070200000000198100000000000000000901000da198 (.node1
    0x14c01e8a7452407a29c02000000001aa1000000000000010841040024c298 (.node1
    0x92e0ad7a601000000001ca1000000000004308822060093e498 (.node1
    0x112e0f064101000000001f11000000000000020c42040070e898 (.node1
    0x2138173790010000000023e1000000000000010c650400913098 .emp .emp) .emp) (.node1
    0x19381346ed010000000021810000000000000000a20200866c98 .emp .emp)) (.node1
    0xd380d067401000000001de10000000000000001620200774698 (.node1
    0x152e1155db010000000020610000000000000010620300644a98 .emp .emp) (.node1
    0x1d50158424010000000022d100000000000051884505003c4e98 .emp .emp))) (.node1
    0x1cc00ac53072e02b14b02000000001761000000000000001c610300124398 (.node1
    0xb2e0be5ef01000000001d41000000000000018822040066c598 (.node1
    0x132e10650d01000000001fd100000000000421886206004a8998 (.node1
    0x23381845ba010000000024810000000000000000a50200603198 .emp .emp) .emp) (.node1
    0x1b3813f6a2010000000021f100000000000000010202007d0d98 .emp .emp)) (.node1
    0xf360e970801000000001ec1000000000000010c420400802798 (.node1
    0x5cc049d3d97321274f502000000002111000000000000010c820400492b98 .emp .emp) (.node1
    0x7cc0591209f3416448102000000002351000000000000001445030042cf98 .emp .emp))))) (.node1
    0x6c00d40501b4035013020000000017d100000000000031844205000140d8 (.node1
    0xac01400902ae050023020000000018f1000000000000000c650300040158 (.node1
    0x12c01d49044a407524002000000001a6100000000000062844105001ea258 (.node1
    0x8ae0ad76601000000001ca100000000000430882206008ba458 (.node1
    0x10a80f047e01000000001f11000000000000020c420400428858 (.node1
    0x82c85cd3a20b01734e7020000000023e1000000000000010c650400483058 .emp .emp) .emp) (.node1
    0x62d04d12d58b01344b4020000000021810000000000000000a20200466c58 .emp .emp)) (.node1
    0xcae0c866301000000001da10000000000000388220400752658 (.node1
    0x14ac1134de01000000002051000000000000110c62050047aa58 (.node1
    0x22b218a69a010000000024c10000000000000000e502007c1258 .emp .emp) .emp) (.node1
    0x72c0549085cae152420020000000022a100000000000421884506003c0e58 .emp .emp))) (.node1
    0x1ac0234a7c6ae08d29e02000000001b61000000000000000861030024e358 (.node1
    0xab40be46601000000001d41000000000000018822040040e558 (.node1
    0x12ae10477101000000001fc100000000000021886205008d0958 (.node1
    0x22ae1806e5010000000024510000000000000000850200857158 .emp .emp) .emp) (.node1
    0x1aae13b631010000000021d10000000000000000e202006eed58 .emp .emp)) (.node1
    0xeea0e250f01000000001e8100000000000a308c4206004ac758 (.node1
    0x16ae11d68d010000000020b1000000000000001c6203007a6b58 .emp .emp) (.node1
    0x1eae16154801000000002331000000000000001045030051ef58 .emp .emp)))) (.node1
    0xec0190a9c3ae0642a6020000000019c100000000000021044105002561d8 (.node1
    0x170820c5285b008314902000000001af100000000000003884104001222d8 (.node1
    0x25282dd1209b00b644702000000001cf100000000000e30882206003ea4d8 (.node1
    0x11ae0f46b201000000001f31000000000000028c4204007f08d8 (.node1
    0x21ae1775ad01000000002401000000000000018c6504005e90d8 .emp .emp) .emp) (.node1
    0x1a461385c2010000000021b10000000000000000c20200612cd8 .emp .emp)) (.node1
    0xdae0da76b01000000001e41000000000004308c4206008c46d8 (.node1
    0x15ae11860b0100000000208100000000000000146203006a2ad8 .emp .emp) (.node1
    0x1dae15d6be01000000002301000000000000000c450300808ed8 .emp .emp))) (.node1
    0x1f0826c8e47b009b23802000000001be10000000000000018c103001e23d8 (.node1
    0xb9e0c161e01000000001d6100000000000002082204006c85d8 (.node1
    0x13ae10b5150100000000200100000000000051886205004ba9d8 (.node1
    0x23ae1845fa010000000024810000000000000000a502006831d8 .emp .emp) .emp) (.node1
    0x1bb6145684010000000022310000000000000001650200794dd8 .emp .emp)) (.node1
    0xfb80e974801000000001ec1000000000000010c4204008827d8 (.node1
    0x177c12779801000000002111000000000000010c820400922bd8 .emp .emp) (.node1
    0x1fae164643010000000023510000000000000014450300712fd8 .emp .emp)))))) (.node1
    0x3c006c4fc0ea01b13e020000000016c1000000000000218c610500114078 (.node1
    0x5c00ac28017402b09f02000000001761000000000000001c6103000960b8 (.node1
    0xbc00500000000000001100450500076138 (.node1
    0x11d81bc8a847006f22902000000001a3100000000000022844105001d0238 (.node1
    0x86e09050201000000001b81000000000000000c6103004a4438 (.node1
    0x106e0ed5f201000000001ef1000000000000018c420400672838 (.node1
    0x206e16b66801000000002391000000000000002045030075d038 .emp .emp) .emp) (.node1
    0x186e12e51c01000000002151000000000000028c8204004c8c38 .emp .emp)) (.node1
    0xc6e0c56af01000000001d8100000000000002882204007ea638 (.node1
    0x14641116e601000000002031000000000000000c620300858a38 (.node1
    0x246e187649010000000024a10000000000000000c5020071f238 .emp .emp) .emp) (.node1
    0x1c6e150789010000000022910000000000002188450500902e38 .emp .emp))) (.node1
    0x19c82306a467008c1a802000000001b510000000000000004610300186338 (.node1
    0xa760ba74601000000001d11000000000000010822040087e538 (.node1
    0x49c04113a93201044e902000000001fc10000000000002188620500484938 (.node1
    0x23081806c5010000000024510000000000000000850200817138 .emp .emp) .emp) (.node1
    0x1a6e13b611010000000021d10000000000000000e202006aed38 .emp .emp)) (.node1
    0xe760de5a801000000001e61000000000006308c4206005de738 (.node1
    0x16a411c69c010000000020a100000000000000186203007c4b38 .emp .emp) (.node1
    0x79c058510de6e1614420200000000233100000000000000104503003e6f38 .emp .emp)))) (.node1
    0xdc01806e435a0601b80200000000199100000000000011044105001961b8 (.node1
    0x15d81f4b5c57007d2d602000000001ac1000000000000018841040028a2b8 (.node1
    0x9900b342401000000001cd100000000000a30882206003c44b8 (.node1
    0x116e0f265e01000000001f21000000000000220c4205007488b8 (.node1
    0x216e17550c010000000023f1000000000000210c6505004a70b8 .emp .emp) .emp) (.node1
    0x196e137755010000000021a10000000000000088a2040089ccb8 .emp .emp)) (.node1
    0xef80d957801000000001e31000000000014308c42060057e6b8 (.node1
    0x15641155fc010000000020610000000000000010620300686ab8 .emp .emp) (.node1
    0x7428571121d7015b447020000000022f100000000000071884505003eaeb8 .emp .emp))) (.node1
    0x1dd825488877009522102000000001bb10000000000000008c103001c83b8 (.node1
    0x2dc83051e4b700c147802000000001d6100000000000002082204004225b8 (.node1
    0x136e1085ae01000000001fe100000000000031886205005ea9b8 (.node1
    0x236e1845da010000000024810000000000000000a502006431b8 .emp .emp) .emp) (.node1
    0x1b6e1406930100000000220100000000000000012202007b2db8 .emp .emp)) (.node1
    0xf6e0e972801000000001ec1000000000000010c4204008427b8 (.node1
    0x176e12777801000000002111000000000000010c8204008debb8 .emp .emp) (.node1
    0x1f761646230100000000235100000000000000144503006d2fb8 .emp .emp))))) (.node1
    0x7c00f00fc21003c03e02000000001821000000000000000c4203000440f8 (.node1
    0xbc815c2142f0057084020000000019410000000000000000280200076178 (.node1
    0x13c01d86bc4ee0761ae02000000001a71000000000000008841040018c278 (.node1
    0x8ee0ad78601000000001ca100000000000430882206008fc478 (.node1
    0x10ee0f062101000000001f11000000000000020c4204006ce878 (.node1
    0x20de173770010000000023e1000000000000010c6504008cf078 .emp .emp) .emp) (.node1
    0x18ee1346cd010000000021810000000000000000a20200826c78 .emp .emp)) (.node1
    0xcf60cc68401000000001dc10000000000000488220400794678 (.node1
    0x14ee1155bb010000000020610000000000000010620300604a78 (.node1
    0x24ca18d68b010000000024d100000000000000010502007a3278 .emp .emp) .emp) (.node1
    0x1cee1545a6010000000022b100000000000031884505005dae78 .emp .emp))) (.node1
    0x1bc0240b646e40902d802000000001b81000000000000000c61030028c378 (.node1
    0xaee0be5ce01000000001d41000000000000018822040062a578 (.node1
    0x12ee10479101000000001fc10000000000002188620500914978 (.node1
    0x423075a75b010018119246020000000000000040850300905178 .emp .emp) .emp) (.node1
    0x1aee13b651010000000021d10000000000000000e2020072ed78 .emp .emp)) (.node1
    0xeee0e557d01000000001ea100000000000e308c420600588778 (.node1
    0x125812266e010000000020d10000000000000024620300768b78 .emp .emp) (.node1
    0x1eee161568010000000023310000000000000010450300560f78 .emp .emp)))) (.node1
    0xfc019cb843ea0672e0020000000019e100000000000031044105002941f8 (.node1
    0x17c82148805f008521f02000000001b1100000000000001144104001c62f8 (.node1
    0x9ee0ba70601000000001d1100000000000001082204007fe4f8 (.node1
    0x11ee0f766601000000001f51000000000000038c4204007588f8 (.node1
    0x21f617a51401000000002421000000000000028c6504004b90f8 .emp .emp) .emp) (.node1
    0x19ee1385e2010000000021b10000000000000000c20200652cf8 .emp .emp)) (.node1
    0xdee0da78b01000000001e41000000000004308c4206009086f8 (.node1
    0x15ee11862b0100000000208100000000000000146203006e2af8 .emp .emp) (.node1
    0x1dee15d6de01000000002301000000000000000c450300848ef8 .emp .emp))) (.node1
    0x1fc02807507d80a01d302000000001c2100000000000000042503001783f8 (.node1
    0xbf60c163e01000000001d6100000000000002082204007085f8 (.node1
    0x13ee10f5830100000000202100000000000071886205005949f8 (.node1
    0x8fc061d2363ee18748c020000000024a10000000000000000c502004391f8 .emp .emp) .emp) (.node1
    0x1bec14d5b30100000000227100000000000001884505005f4df8 .emp .emp)) (.node1
    0x3fc83b51a8ff00ed46902000000001ef1000000000000018c4204004127f8 (.node1
    0x5fc04ad15d7ee12b45602000000002131000000000000018c8204003fcbf8 .emp .emp) (.node1
    0x1d941674a4010000000023710000000000000018450300454ff8 .emp .emp)))))))))
noncomputable def hTbl_RLR : NatTbl :=
    (.node1 0x700184b401800612c020000000015f1000000000004310861060010000c (.node1
    0xa80184ec02800613a020000000015f10000000000043108610600110014 (.node1
    0x12002808803800a021020000000016110000000000063108610600024024 (.node1
    0x7a01104d010000000016610000000000000208610400054044 (.node1
    0x10c0200c6010000000016f100000000000000106103000ac084 (.node1
    0x8200f015420603c05402000000001821000000000000000c42030005c104 (.node1
    0x10801ac5a840806b16902000000001a010000000000004104410500144204 (.node1
    0x20382807ac8080a01ea02000000001c210000000000000004250300190404 (.node1
    0xffe0ed5bc01000000001ef1000000000000018c420400606804 (.node1
    0x200e1686a00100000000237100000000000000184503007cd004 .emp .emp) .emp) (.node1
    0x180612b5a101000000002131000000000000018c8204005d0c04 .emp .emp)) (.node1
    0xc060c164a01000000001d610000000000000208220400720604 (.node1
    0x50204452f54061114bc02000000002031000000000000000c620300470a04 (.node1
    0x23fc187615010000000024a10000000000000000c502006b7204 .emp .emp) .emp) (.node1
    0x70205413c5c0c1504f002000000002291000000000000218845050048ce04 .emp .emp))) (.node1
    0x5c608824e01000000001b3100000000000001944104001f8304 (.node1
    0xaa00ba71201000000001d110000000000000108220400816504 (.node1
    0x12060f967001000000001f61000000000000040c42040076c904 (.node1
    0x220617c51f01000000002431000000000000030c6504004cd104 .emp .emp) .emp) (.node1
    0x19fc1385ee010000000021b10000000000000000c2020066ad04 .emp .emp)) (.node1
    0xe060da79701000000001e41000000000004308c420600920704 (.node1
    0x16061186370100000000208100000000000000146203006fab04 .emp .emp) (.node1
    0x1e0615d6ea01000000002301000000000000000c450300860f04 .emp .emp)))) (.node1
    0x30c05b0b4010000000019610000000000000000480200098184 (.node1
    0x14301e89dc50807a27602000000001aa10000000000000108410400224284 (.node1
    0x8fe0ad79201000000001ca10000000000043088220600916484 (.node1
    0x113c0f062d01000000001f11000000000000020c4204006e6884 (.node1
    0x20fc17377c010000000023e1000000000000010c6504008e7084 .emp .emp) .emp) (.node1
    0x19061346d9010000000021810000000000000000a2020083ec84 .emp .emp)) (.node1
    0xd060ce66201000000001dd10000000000000001420200750684 (.node1
    0x15061155c701000000002061000000000000001062030061ca84 (.node1
    0x24fc18c697010000000024d100000000000000010502007bb284 .emp .emp) .emp) (.node1
    0x1d061545b2010000000022b100000000000031884505005f2e84 .emp .emp))) (.node1
    0x704020162010000000016f1000000000000001061030013c384 (.node1
    0xb060be5da01000000001d410000000000000188220400642584 (.node1
    0x130610479d01000000001fc1000000000000218862050092c984 (.node1
    0x23061837590100000000247100000000000000888504008a5184 .emp .emp) .emp) (.node1
    0x1b0613d65a010000000021e10000000000000008e20300740d84 .emp .emp)) (.node1
    0xf060e767d01000000001eb1000000000000060c420400786784 (.node1
    0x170612167a010000000020d10000000000000024620300780b84 .emp .emp) (.node1
    0x7cc0130000000000001109045050042cf84 .emp .emp))))) (.node1
    0x2400a209e046014013c08c027827011404e04e040002e0e1781200000000000000120203000560c4 (.node1
    0xa201304d827c04c135020000000018d1000000000000000865030010a144 (.node1
    0x12301cc95c48807325602000000001a510000000000003284410500202244 (.node1
    0x22202b53b088c0ad4eb02000000001ca10000000000043088220600486444 (.node1
    0x10860ed5fe01000000001ef1000000000000018c42040068a844 (.node1
    0x208e16d672010000000023a10000000000000024450300771044 .emp .emp) .emp) (.node1
    0x188613052701000000002161000000000000030c8204004dcc44 .emp .emp)) (.node1
    0xc860c668c01000000001d9100000000000003082204007a4644 (.node1
    0x147c1116f201000000002031000000000000000c620300870a44 (.node1
    0x2486187655010000000024a10000000000000000c50200737244 .emp .emp) .emp) (.node1
    0x1c7c15079501000000002291000000000000218845050091ce44 .emp .emp))) (.node1
    0x1a802349e468808d27802000000001b610000000000000008610300226344 (.node1
    0x11d875a75b01000bb141d2020000000000010108220500904544 (.node1
    0x128610475d01000000001fc100000000000021886205008a8944 (.node1
    0x22861806d101000000002451000000000000000085020082f144 .emp .emp) .emp) (.node1
    0x1a8613b61d010000000021d10000000000000000e202006c6d44 .emp .emp)) (.node1
    0xe440e044b01000000001e71000000000008308c4206003ee744 (.node1
    0x166e11c6a8010000000020a100000000000000186203007dcb44 .emp .emp) (.node1
    0x1e7c1615340100000000233100000000000000104503004f6f44 .emp .emp)))) (.node1
    0xe20190a0038606427f020000000019c1000000000000210441050022e1c4 (.node1
    0x162020458458c08116002000000001ae1000000000000020841040013a2c4 (.node1
    0x9860b251901000000001cd100000000000a30882206004c24c4 (.node1
    0x11860f469e01000000001f31000000000000028c4204007c88c4 (.node1
    0x218617759901000000002401000000000000018c6504005c10c4 .emp .emp) .emp) (.node1
    0x198c138466010000000021b10000000000000000c2020040ecc4 .emp .emp)) (.node1
    0x36203693d0d860da4f302000000001e41000000000004308c4206004906c4 (.node1
    0x1586117604010000000020710000000000001190620500694ac4 .emp .emp) (.node1
    0x76285752bdd8815d4ae02000000002301000000000000000c450300460ec4 .emp .emp))) (.node1
    0x1e2026494078c09924f02000000001bd1000000000000000cc103001fa3c4 (.node1
    0xbae0c160a01000000001d6100000000000002082204006a05c4 (.node1
    0x138610958b01000000001ff100000000000041886205005a49c4 (.node1
    0x23861845e6010000000024810000000000000000a5020065b1c4 .emp .emp) .emp) (.node1
    0x6ef8511269b88143499020000000022210000000000000001450200448dc4 .emp .emp)) (.node1
    0xfc00e973401000000001ec1000000000000010c42040085a7c4 (.node1
    0x178c12778401000000002111000000000000010c8204008f6bc4 .emp .emp) (.node1
    0x1f8616462f0100000000235100000000000000144503006eafc4 .emp .emp)))))) (.node1
    0x3200602940ca0180a4020000000016a1000000000000030861040009c064 (.node1
    0x52009c17416602705c0200000000174100000000000000186103000640a4 (.node1
    0x23a044090010000000018710000000000000020420300084124 (.node1
    0x11301bc81044806f20302000000001a3100000000000022844105001a8224 (.node1
    0x213829c5408480a714f02000000001c61000000000000001c250302128424 (.node1
    0x10500ed5de01000000001ef1000000000000018c42040064a824 (.node1
    0x204616969101000000002381000000000000001c4503007af024 .emp .emp) .emp) (.node1
    0x184612c59201000000002141000000000000020c8204005b2c24 .emp .emp)) (.node1
    0xc460c569b01000000001d8100000000000002882204007c2624 (.node1
    0x14501116d201000000002031000000000000000c620300830a24 (.node1
    0x2446187635010000000024a10000000000000000c502006f7224 .emp .emp) .emp) (.node1
    0x1c4e1507750100000000229100000000000021884505008d8e24 .emp .emp))) (.node1
    0x192023060c00688c18202000000001b51000000000000000461030015e324 (.node1
    0xa460ba73201000000001d110000000000000108220400856524 (.node1
    0x12460fd68701000000001f81000000000000002862030079a924 (.node1
    0x224c1804bb01000000002451000000000000000085020046f124 .emp .emp) .emp) (.node1
    0x69284ed1dda4813b476020000000021d10000000000000000e20200420d24 .emp .emp)) (.node1
    0x3920379154e420de45402000000001e61000000000006308c4206003fa724 (.node1
    0x16ca11948e01000000002091000000000000011462040043ab24 .emp .emp) (.node1
    0x1e4616075201000000002321000000000000110c450500896f24 .emp .emp)))) (.node1
    0xd2818064834806019102000000001991000000000000110441050016e1a4 (.node1
    0x15281f4ac454807d2b002000000001ac100000000000001884104002622a4 (.node1
    0x9460af50e01000000001cb100000000008430882207004aa4a4 (.node1
    0x11460f064d01000000001f11000000000000020c4204007268a4 (.node1
    0x214e17379c010000000023e1000000000000010c65040092b0a4 .emp .emp) .emp) (.node1
    0x194e1346f9010000000021810000000000000000a2020087eca4 .emp .emp)) (.node1
    0xd460d268301000000001df100000000000000018202007926a4 (.node1
    0x15461155e801000000002061000000000000001062030065eaa4 .emp .emp) (.node1
    0x1d46157519010000000022d100000000000051884505004c2ea4 .emp .emp))) (.node1
    0x1d282547f07480951fb02000000001bb10000000000000008c103001a03a4 (.node1
    0xb460be5fb01000000001d4100000000000001882204006845a4 (.node1
    0x134610859a01000000001fe100000000000031886205005c29a4 (.node1
    0x23461845c6010000000024810000000000000000a5020061b1a4 .emp .emp) .emp) (.node1
    0x1b5013f6ae010000000021f100000000000000010202007e8da4 .emp .emp)) (.node1
    0xf420e971401000000001ec1000000000000010c42040081a7a4 (.node1
    0x173e12776401000000002111000000000000010c8204008b6ba4 .emp .emp) (.node1
    0x1f4616460f0100000000235100000000000000144503006aafa4 .emp .emp))))) (.node1
    0x7300dc0301c803700b020000000017e1000000000000618442050000a0e4 (.node1
    0xb2014c45c2bc0531160200000000191100000000000000000601000ea164 (.node1
    0x13801d86244c807618802000000001a710000000000000088410400164264 (.node1
    0x8c60ad77201000000001ca100000000000430882206008d2464 (.node1
    0x10c60f060d01000000001f11000000000000020c4204006a6864 (.node1
    0x20ee17375c010000000023e1000000000000010c6504008a7064 .emp .emp) .emp) (.node1
    0x18c61346b9010000000021810000000000000000a202007fec64 .emp .emp)) (.node1
    0x272032d268cc80ca49902000000001db10000000000000408220400448664 (.node1
    0x53284551694c8115459020000000020610000000000000010620300400a64 (.node1
    0x24c618b6a6010000000024c10000000000000000e502007d9264 .emp .emp) .emp) (.node1
    0x7328551145cc8154450020000000022b100000000000031884505003f6e64 .emp .emp))) (.node1
    0x1b30240acc6c80902b202000000001b81000000000000000c610300264364 (.node1
    0xad00be5ba01000000001d410000000000000188220400602564 (.node1
    0x12c610477d01000000001fc100000000000021886205008e8964 (.node1
    0x22c61806f101000000002451000000000000000085020086f164 .emp .emp) .emp) (.node1
    0x1ac613b63d010000000021d10000000000000000e20200706d64 .emp .emp)) (.node1
    0xebc0e151b01000000001e8100000000000a308c4206004c6764 (.node1
    0x16c611d699010000000020b1000000000000001c6203007beb64 .emp .emp) (.node1
    0x1ec0161554010000000023310000000000000010450300538f64 .emp .emp)))) (.node1
    0x3cc0672ba010000000019e1000000000000310441050026c1e4 (.node1
    0x17202147e86060851f902000000001b11000000000000011441040019e2e4 (.node1
    0x33982e52709c80b849b02000000001d01000000000000060822040044a4e4 (.node1
    0x11c60f568f01000000001f41000000000000030c4204007aa8e4 (.node1
    0x21c617858a01000000002411000000000000020c6504005a30e4 .emp .emp) .emp) (.node1
    0x19c61385ce010000000021b10000000000000000c2020062ace4 .emp .emp)) (.node1
    0xdd00da77701000000001e41000000000004308c4206008dc6e4 (.node1
    0x15c61186170100000000208100000000000000146203006baae4 .emp .emp) (.node1
    0x1dc615d6ca01000000002301000000000000000c450300820ee4 .emp .emp))) (.node1
    0x7c609d14301000000001bf1000000000000000002010011a3e4 (.node1
    0xbbc0c162a01000000001d6100000000000002082204006e05e4 (.node1
    0x13c610d5200100000000201100000000000061886205004ce9e4 (.node1
    0x23c618660201000000002491000000000000008ca504006911e4 .emp .emp) .emp) (.node1
    0x80d8529279bc814949d02000000002251000000000000002845030044cde4 .emp .emp)) (.node1
    0xfc60ec4df01000000001ee1000000000002210c42060047c7e4 (.node1
    0x17c61277a401000000002111000000000000010c82040093abe4 .emp .emp) (.node1
    0x1fc616464f01000000002351000000000000001445030072afe4 .emp .emp))))))) (.node1
    0x1a803435406800d0d40200000000163100000000000001886104000bc034 (.node1
    0x2a00501a80a6014069020000000016810000000000000288610400072054 (.node1
    0x4b0090104128024040020000000017210000000000000014610300046094 (.node1
    0x8a00fc1c422203f07002000000001841000000000000001042030007a114 (.node1
    0x10a01b453042606d14b02000000001a110000000000007104410500124214 (.node1
    0x20a02945b882c0a516d02000000001c510000000000000010250300148414 (.node1
    0x10260ed5cc01000000001ef1000000000000018c420400626814 (.node1
    0x201e1686b00100000000237100000000000000184503007ed014 .emp .emp) .emp) (.node1
    0x182612b5b101000000002131000000000000018c8204005f0c14 .emp .emp)) (.node1
    0xcc40c265701000000001d71000000000000220822050073a614 (.node1
    0x141c1116c201000000002031000000000000000c620300810a14 (.node1
    0x2430187625010000000024a10000000000000000c502006d7214 .emp .emp) .emp) (.node1
    0x1c261507650100000000229100000000000021884505008b8e14 .emp .emp))) (.node1
    0x18a02249b061008926b02000000001b310000000000000194410400218314 (.node1
    0xa260ba72201000000001d110000000000000108220400836514 (.node1
    0x12260fb68301000000001f71000000000000048c420400792914 (.node1
    0x222617e57e01000000002441000000000000038c65040058b114 .emp .emp) .emp) (.node1
    0x1a261385fe010000000021b10000000000000000c2020068ad14 .emp .emp)) (.node1
    0xeaa0db41e01000000001e51000000000084308c4207003bc714 (.node1
    0x162611864701000000002081000000000000001462030071ab14 .emp .emp) (.node1
    0x1e2615d6fa01000000002301000000000000000c450300880f14 .emp .emp)))) (.node1
    0x32c05f1000100000000198100000000000000000901000d2194 (.node1
    0x14e81e8a5452807a29402000000001aa10000000000000108410400244294 (.node1
    0x9260ad7a201000000001ca10000000000043088220600936494 (.node1
    0x11260f063d01000000001f11000000000000020c420400706894 (.node1
    0x212617378c010000000023e1000000000000010c65040090b094 .emp .emp) .emp) (.node1
    0x19261346e9010000000021810000000000000000a2020085ec94 .emp .emp)) (.node1
    0xd260d067001000000001de1000000000000000162020076c694 (.node1
    0x15581155d701000000002061000000000000001062030063ca94 (.node1
    0x252618e66a010000000024e10000000000000001250200761294 .emp .emp) .emp) (.node1
    0x1d1c155593010000000022c100000000000041884505005b4e94 .emp .emp))) (.node1
    0x1ca0080604726020180020000000016f1000000000000001061030015c394 (.node1
    0xb1e0be5eb01000000001d410000000000000188220400664594 (.node1
    0x132610650901000000001fd100000000000421886206004a0994 (.node1
    0x23261845b6010000000024810000000000000000a502005fb194 .emp .emp) .emp) (.node1
    0x1b2613f69e010000000021f100000000000000010202007c8d94 .emp .emp)) (.node1
    0xf4e0e970401000000001ec1000000000000010c4204007fa794 (.node1
    0x5ca049d3bd7261274ee02000000002111000000000000010c82040048ab94 .emp .emp) (.node1
    0x7ca05911edfdc16447a020000000023510000000000000014450300424f94 .emp .emp))))) (.node1
    0x1c6032004010000000017c100000000000421844206000000d4 (.node1
    0xaa01400702a605001b020000000018f1000000000000000c65030001e154 (.node1
    0x12e81d48e44a807523802000000001a6100000000000062844105001e2254 (.node1
    0x8b00ad76201000000001ca100000000000430882206008b2454 (.node1
    0x42a83c11dd0a80f047602000000001f11000000000000020c420400420854 (.node1
    0x20a6171579010000000023d1000000000000050c650400581054 .emp .emp) .emp) (.node1
    0x18a613258601000000002171000000000000038c82040059ac54 .emp .emp)) (.node1
    0x32a0321258ca60c849502000000001da10000000000000388220400444654 (.node1
    0x14a611170201000000002031000000000000000c620300890a54 (.node1
    0x92a862d29e4a818b4a6020000000024c10000000000000000e50200459254 .emp .emp) .emp) (.node1
    0x1ca61507a501000000002291000000000000218845050093ce54 .emp .emp))) (.node1
    0x1aa0234a5c6a608d29602000000001b610000000000000008610300246354 (.node1
    0x2ab02f9180aa80be45f02000000001d410000000000000188220400406554 (.node1
    0x12a610476d01000000001fc100000000000021886205008c8954 (.node1
    0x22b01806e101000000002451000000000000000085020084f154 .emp .emp) .emp) (.node1
    0x1adc13b62d010000000021d10000000000000000e202006e6d54 .emp .emp)) (.node1
    0xea60df59501000000001e71000000000008308c4206005b8754 (.node1
    0x166411e4a1010000000020b1000000000000001c620300450b54 .emp .emp) (.node1
    0x1eb0161544010000000023310000000000000010450300516f54 .emp .emp)))) (.node1
    0xea0190a7c3a606429e020000000019c1000000000000210441050024e1d4 (.node1
    0x16a02045fc5a208117e02000000001ae1000000000000020841040015a2d4 (.node1
    0x9a60b452801000000001ce100000000000c30882206004de4d4 (.node1
    0x11b00f46ae01000000001f31000000000000028c4204007e88d4 (.node1
    0x21a61775a901000000002401000000000000018c6504005e10d4 .emp .emp) .emp) (.node1
    0x19a61385be010000000021b10000000000000000c2020060acd4 .emp .emp)) (.node1
    0xd9c0da76701000000001e41000000000004308c4206008bc6d4 (.node1
    0x56b04612255a8118488020000000020810000000000000014620300434ad4 .emp .emp) (.node1
    0x1da615d6ba01000000002301000000000000000c450300800ed4 .emp .emp))) (.node1
    0x1ea02649b87a209926d02000000001bd1000000000000000cc1030021a3d4 (.node1
    0xba20c161a01000000001d6100000000000002082204006c05d4 (.node1
    0x13a610b5110100000000200100000000000051886205004b29d4 (.node1
    0x23a61845f6010000000024810000000000000000a5020067b1d4 .emp .emp) .emp) (.node1
    0x250c14668001000000002231000000000000000165020078cdd4 .emp .emp)) (.node1
    0xfa60e974401000000001ec1000000000000010c42040087a7d4 (.node1
    0x17a612779401000000002111000000000000010c82040091abd4 .emp .emp) (.node1
    0x1fa616463f01000000002351000000000000001445030070afd4 .emp .emp)))))) (.node1
    0x3a006c4e00e601b137020000000016c1000000000000218c61050010c074 (.node1
    0x11602a09901000000001761000000000000001c61030008e0b4 (.node1
    0x9a811c0d8268047035020000000018910000000000000000450202038134 (.node1
    0x11b81bc88846806f22102000000001a3100000000000022844105001c8234 (.node1
    0x8660904fe01000000001b81000000000000000c61030049c434 (.node1
    0x105c0ed5ee01000000001ef1000000000000018c42040066a834 (.node1
    0x206616b664010000000023910000000000000020450300755034 .emp .emp) .emp) (.node1
    0x185e12e51801000000002151000000000000028c8204004c0c34 .emp .emp)) (.node1
    0xc660c56ab01000000001d8100000000000002882204007e2634 (.node1
    0x14661116e201000000002031000000000000000c620300850a34 (.node1
    0x245c187645010000000024a10000000000000000c50200717234 .emp .emp) .emp) (.node1
    0x1c701507850100000000229100000000000021884505008fae34 .emp .emp))) (.node1
    0x65208c1a101000000001b51000000000000000461030017e334 (.node1
    0xa300ba74201000000001d110000000000000108220400876534 (.node1
    0x126610257a01000000001fb1000000000000a188620500582934 (.node1
    0x22661806c101000000002451000000000000000085020080f134 .emp .emp) .emp) (.node1
    0x1a6613b60d010000000021d10000000000000000e202006a6d34 .emp .emp)) (.node1
    0xe4e0de5a401000000001e61000000000006308c4206005d6734 (.node1
    0x59a04712ad66211c4aa020000000020a1000000000000001862030045cb34 .emp .emp) (.node1
    0x79a05850ede6616143a0200000000233100000000000000104503003def34 .emp .emp)))) (.node1
    0xda81806c43680601b002000000001991000000000000110441050018e1b4 (.node1
    0x15b01f4b3c56807d2ce02000000001ac100000000000001884104002822b4 (.node1
    0x95c0b059301000000001cc100000000000830882206005b44b4 (.node1
    0x11660f265a01000000001f21000000000000220c4205007408b4 (.node1
    0x2166175508010000000023f1000000000000210c65050049f0b4 .emp .emp) .emp) (.node1
    0x1960136751010000000021a10000000000000088a20400894cb4 .emp .emp)) (.node1
    0xd640d660001000000001e11000000000004008c4206006486b4 (.node1
    0x15661155f801000000002061000000000000001062030067eab4 .emp .emp) (.node1
    0x1d66159528010000000022e100000000000061884505004deeb4 .emp .emp))) (.node1
    0x1db025486876809521902000000001bb10000000000000008c103001c03b4 (.node1
    0xb660c060701000000001d51000000000002318822060069a5b4 (.node1
    0x13701085aa01000000001fe100000000000031886205005e29b4 (.node1
    0x23661845d6010000000024810000000000000000a5020063b1b4 .emp .emp) .emp) (.node1
    0x1b6614068f0100000000220100000000000000012202007aadb4 .emp .emp)) (.node1
    0xf5c0e972401000000001ec1000000000000010c42040083a7b4 (.node1
    0x176612777401000000002111000000000000010c8204008d6bb4 .emp .emp) (.node1
    0x1f6616461f0100000000235100000000000000144503006cafb4 .emp .emp))))) (.node1
    0xd104a44a01a2094093834012712703000390f1800200000000000008084204001100f4 (.node1
    0xbb015c1f82e805707d02000000001941000000000000000028020006e174 (.node1
    0x13a01d869c4e60761a602000000001a710000000000000088410400184274 (.node1
    0x8e60ad78201000000001ca100000000000430882206008f2474 (.node1
    0x10e60f061d01000000001f11000000000000020c4204006c6874 (.node1
    0x20e217376c010000000023e1000000000000010c6504008c7074 .emp .emp) .emp) (.node1
    0x18e61346c9010000000021810000000000000000a2020081ec74 .emp .emp)) (.node1
    0xca20cd68001000000001dc1000000000000048822040078c674 (.node1
    0x14e61155b70100000000206100000000000000106203005fca74 (.node1
    0x24e618b6b6010000000024c10000000000000000e502007f9274 .emp .emp) .emp) (.node1
    0x1ce61545a2010000000022b100000000000031884505005d2e74 .emp .emp))) (.node1
    0x1be8240b446e80902d002000000001b81000000000000000c610300284374 (.node1
    0xae60be5ca01000000001d410000000000000188220400622574 (.node1
    0x12e610478d01000000001fc1000000000000218862050090c974 (.node1
    0x22e618070101000000002451000000000000000085020088f174 .emp .emp) .emp) (.node1
    0x1ae613b64d010000000021d10000000000000000e20200726d74 .emp .emp)) (.node1
    0xee60e357501000000001e9100000000000c308c42060057a774 (.node1
    0x16dc11f66c010000000020c10000000000000020620300764b74 .emp .emp) (.node1
    0x1ee6161564010000000023310000000000000010450300558f74 .emp .emp)))) (.node1
    0xfa019cb643dc0672d8020000000019e1000000000000310441050028c1f4 (.node1
    0x5d208521801000000001b1100000000000001144104001be2f4 (.node1
    0x27a02e936c9d80ba4da02000000001d1100000000000001082204004764f4 (.node1
    0x11e60f766201000000001f51000000000000038c4204007508f4 (.node1
    0x21e617a51001000000002421000000000000028c6504004b10f4 .emp .emp) .emp) (.node1
    0x19f01385de010000000021b10000000000000000c2020064acf4 .emp .emp)) (.node1
    0xde00da78701000000001e41000000000004308c4206008fe6f4 (.node1
    0x15de1186270100000000208100000000000000146203006daaf4 .emp .emp) (.node1
    0x1e1c15d6da01000000002301000000000000000c450300840ef4 .emp .emp))) (.node1
    0x1fb82807307e80a01cb02000000001c2100000000000000042503001703f4 (.node1
    0xc200c163a01000000001d6100000000000002082204007005f4 (.node1
    0x13e610f57f01000000002021000000000000718862050058c9f4 (.node1
    0x8fa061d2163e6187484020000000024a10000000000000000c502004311f4 .emp .emp) .emp) (.node1
    0x1be614b67f01000000002261000000000000003445030078adf4 .emp .emp)) (.node1
    0x3fa03b518cfe60ed46202000000001ef1000000000000018c42040040a7f4 (.node1
    0x17e612b44f01000000002131000000000000018c8204003f4bf4 .emp .emp) (.node1
    0x1fe616665c010000000023610000000000000114450400744ff4 .emp .emp)))))))) (.node1
    0xe002805003c00a01302000000001611000000000006310861060001401c (.node1
    0x17003431405800d0c40200000000163100000000000001886104000aa02c (.node1
    0x26004c16809601305902000000001671000000000002320861060006204c (.node1
    0x47008035c1180200d6020000000016f100000000000000106103000be08c (.node1
    0x8600fc18821603f06102000000001841000000000000001042030006a10c (.node1
    0x10601ac5e441606b17802000000001a01000000000000410441050015420c (.node1
    0x7fe0a415f01000000001c51000000000000001025030013840c (.node1
    0x10120ed5c401000000001ef1000000000000018c42040061680c (.node1
    0x1ffe1686a80100000000237100000000000000184503007dd00c .emp .emp) .emp) (.node1
    0x181612b5a901000000002131000000000000018c8204005e0c0c .emp .emp)) (.node1
    0xc160c165201000000001d61000000000000020822040073060c (.node1
    0x14161116ba01000000002031000000000000000c620300800a0c (.node1
    0x241618761d010000000024a10000000000000000c502006c720c .emp .emp) .emp) (.node1
    0x1c1615075d0100000000229100000000000021884505008a8e0c .emp .emp))) (.node1
    0x186022497461c08925c02000000001b31000000000000019441040020830c (.node1
    0xa160ba71a01000000001d11000000000000010822040082650c (.node1
    0x12160f967801000000001f61000000000000040c42040077c90c (.node1
    0x221617c52701000000002431000000000000030c6504004dd10c .emp .emp) .emp) (.node1
    0x1a161385f6010000000021b10000000000000000c2020067ad0c .emp .emp)) (.node1
    0xe160da79f01000000001e41000000000004308c42060093070c (.node1
    0x161611863f01000000002081000000000000001462030070ab0c .emp .emp) (.node1
    0x1e0c15d6f201000000002301000000000000000c450300870f0c .emp .emp)))) (.node1
    0xc7017425031805d093020000000019710000000000000000a8020008818c (.node1
    0x14601e8a1850407a28502000000001aa1000000000000010841040023428c (.node1
    0x9160ad79a01000000001ca1000000000004308822060092648c (.node1
    0x11160f063501000000001f11000000000000020c4204006f688c (.node1
    0x211c173784010000000023e1000000000000010c6504008f708c .emp .emp) .emp) (.node1
    0x19201346e1010000000021810000000000000000a2020084ec8c .emp .emp)) (.node1
    0xd160ce66a01000000001dd1000000000000000142020076068c (.node1
    0x15201155cf01000000002061000000000000001062030062ca8c (.node1
    0x251618e662010000000024e1000000000000000125020075128c .emp .emp) .emp) (.node1
    0x1d1615558b010000000022c100000000000041884505005a4e8c .emp .emp))) (.node1
    0x1c600805c4716020170020000000016f1000000000000001061030014c38c (.node1
    0xb500be5e301000000001d41000000000000018822040065458c (.node1
    0x13161047a501000000001fc1000000000000218862050093c98c (.node1
    0x231c184466010000000024810000000000000000a5020040f18c .emp .emp) .emp) (.node1
    0x6c684fd29db1813f4a6020000000021f10000000000000001020200458d8c .emp .emp)) (.node1
    0x3c603a5340f160e94cf02000000001ec1000000000000010c42040046a78c (.node1
    0x171612557901000000002101000000000000050c820400580b8c .emp .emp) (.node1
    0x1f16163604010000000023410000000000001190450500694f8c .emp .emp))))) (.node1
    0x6700c44d0198031133020000000017b100000000000021844205001080cc (.node1
    0x29604e005010000000018e1000000000000010865040000214c (.node1
    0x12601cc99848007326502000000001a51000000000000328441050021224c (.node1
    0x22602b53e88880ad4f902000000001ca1000000000004308822060049644c (.node1
    0x10960ef60201000000001f01000000000002318c42060069084c (.node1
    0x209616d67a010000000023a1000000000000002445030078104c .emp .emp) .emp) (.node1
    0x189613257e01000000002171000000000000038c82040058ac4c .emp .emp)) (.node1
    0xc8e0c669401000000001d9100000000000003082204007b464c (.node1
    0x14961116fa01000000002031000000000000000c620300880a4c (.node1
    0x249618965a010000000024b10000000000000008c5030074124c .emp .emp) .emp) (.node1
    0x1c9615079d01000000002291000000000000218845050092ce4c .emp .emp))) (.node1
    0x1a60234a2069608d28702000000001b61000000000000000861030023634c (.node1
    0xa960bd75501000000001d31000000000002210822060089c54c (.node1
    0x129610476501000000001fc100000000000021886205008b894c (.node1
    0x22961806d901000000002451000000000000000085020083f14c .emp .emp) .emp) (.node1
    0x1aa013b625010000000021d10000000000000000e202006d6d4c .emp .emp)) (.node1
    0xe960df58d01000000001e71000000000008308c4206005a874c (.node1
    0x168e11c6b0010000000020a100000000000000186203007ecb4c .emp .emp) (.node1
    0x1e9616153c010000000023310000000000000010450300506f4c .emp .emp)))) (.node1
    0xe60190a4039606428f020000000019c1000000000000210441050023e1cc (.node1
    0x59c08116f01000000001ae1000000000000020841040014a2cc (.node1
    0x9960b452001000000001ce100000000000c30882206004ce4cc (.node1
    0x11960f46a601000000001f31000000000000028c4204007d88cc (.node1
    0x21961775a101000000002401000000000000018c6504005d10cc .emp .emp) .emp) (.node1
    0x19961385b6010000000021b10000000000000000c202005faccc .emp .emp)) (.node1
    0xd960da75f01000000001e41000000000004308c4206008ac6cc (.node1
    0x56604611ed64c11847a020000000020810000000000000014620300424acc .emp .emp) (.node1
    0x76605752f5d9615d4bc02000000002301000000000000000c450300470ecc .emp .emp))) (.node1
    0x79c09925e01000000001bd1000000000000000cc1030020a3cc (.node1
    0xb8e0c161201000000001d6100000000000002082204006b05cc (.node1
    0x138c10959301000000001ff100000000000041886205005b49cc (.node1
    0x238c1845ee010000000024810000000000000000a5020066b1cc .emp .emp) .emp) (.node1
    0x1b96143675010000000022210000000000000001450200776dcc .emp .emp)) (.node1
    0xf8e0e973c01000000001ec1000000000000010c42040086a7cc (.node1
    0x179612778c01000000002111000000000000010c82040090abcc .emp .emp) (.node1
    0x1f961646370100000000235100000000000000144503006fafcc .emp .emp)))))) (.node1
    0x3600682600d601a097020000000016b1000000000000048861040008c06c (.node1
    0x14a02706b0100000000174100000000000000186103000740ac (.node1
    0x97011c0a025804702702000000001891000000000000000045020002812c (.node1
    0x11601bc84c44006f21202000000001a3100000000000022844105001b822c (.node1
    0x1b824a844401000000001c7100000000000000080103003da42c (.node1
    0x10560ed5e601000000001ef1000000000000018c42040065a82c (.node1
    0x205616969901000000002381000000000000001c4503007bf02c .emp .emp) .emp) (.node1
    0x185612e51001000000002151000000000000028c8204004b0c2c .emp .emp)) (.node1
    0xc560c56a301000000001d8100000000000002882204007d262c (.node1
    0x148c1116da01000000002031000000000000000c620300840a2c (.node1
    0x245618763d010000000024a10000000000000000c5020070722c .emp .emp) .emp) (.node1
    0x1c5615077d0100000000229100000000000021884505008e8e2c .emp .emp))) (.node1
    0x196823064865808c19102000000001b51000000000000000461030016e32c (.node1
    0xa600ba73a01000000001d11000000000000010822040086652c (.node1
    0x12560ff67f01000000001f91000000000000003462030078a92c (.node1
    0x22561806b90100000000245100000000000000008502007ff12c .emp .emp) .emp) (.node1
    0x69604ed215a5613b484020000000021d10000000000000000e20200430d2c .emp .emp)) (.node1
    0xe5e0de59c01000000001e61000000000006308c4206005c672c (.node1
    0x165611a65c010000000020910000000000000114620400744b2c .emp .emp) (.node1
    0x79685850b5e5816142c0200000000233100000000000000104503003cef2c .emp .emp)))) (.node1
    0x3420601a101000000001991000000000000110441050017e1ac (.node1
    0x15781f4b0055807d2bf02000000001ac100000000000001884104002722ac (.node1
    0x9560b058b01000000001cc100000000000830882206005a44ac (.node1
    0x11560f065501000000001f11000000000000020c4204007368ac (.node1
    0x21561737a4010000000023e1000000000000010c65040093b0ac .emp .emp) .emp) (.node1
    0x1956134701010000000021810000000000000000a2020088ecac .emp .emp)) (.node1
    0x3500355270d580d449b02000000001e010000000000000001e2020044a6ac (.node1
    0x15561155f001000000002061000000000000001062030066eaac .emp .emp) (.node1
    0x1d56159520010000000022e100000000000061884505004ceeac .emp .emp))) (.node1
    0x1d7825482c75809520a02000000001bb10000000000000008c103001b03ac (.node1
    0xb560c047301000000001d51000000000002318822060041c5ac (.node1
    0x13561085a201000000001fe100000000000031886205005d29ac (.node1
    0x23561845ce010000000024810000000000000000a5020062b1ac .emp .emp) .emp) (.node1
    0x1b5613f6b6010000000021f100000000000000010202007f8dac .emp .emp)) (.node1
    0xf560e971c01000000001ec1000000000000010c42040082a7ac (.node1
    0x175212776c01000000002111000000000000010c8204008c6bac .emp .emp) (.node1
    0x1f561646170100000000235100000000000000144503006bafac .emp .emp))))) (.node1
    0x7700e03a81d80380e9020000000017f100000000000000084203000b20ec (.node1
    0x2d60551230100000000193100000000000000044603000f816c (.node1
    0x13601d86604d607619702000000001a71000000000000008841040017426c (.node1
    0x8d60ad77a01000000001ca100000000000430882206008e246c (.node1
    0x10cc0f061501000000001f11000000000000020c4204006b686c (.node1
    0x20ce173764010000000023e1000000000000010c6504008b706c .emp .emp) .emp) (.node1
    0x18d61346c1010000000021810000000000000000a2020080ec6c .emp .emp)) (.node1
    0xcd60ca67501000000001db1000000000000040822040077666c (.node1
    0x53604551a14d6115467020000000020610000000000000010620300410a6c (.node1
    0x24e018b6ae010000000024c10000000000000000e502007e926c .emp .emp) .emp) (.node1
    0x1cd615459a010000000022b100000000000031884505005c2e6c .emp .emp))) (.node1
    0x1b60240b086c40902c102000000001b81000000000000000c61030027436c (.node1
    0xb6c0be5c201000000001d41000000000000018822040061256c (.node1
    0x12e010478501000000001fc100000000000021886205008fa96c (.node1
    0x22de1806f901000000002451000000000000000085020087f16c .emp .emp) .emp) (.node1
    0x1acc13b645010000000021d10000000000000000e20200716d6c .emp .emp)) (.node1
    0xede0e352201000000001e9100000000000c308c4206004d276c (.node1
    0x16d611f664010000000020c10000000000000020620300754b6c .emp .emp) (.node1
    0x1ed616155c010000000023310000000000000010450300548f6c .emp .emp)))) (.node1
    0xf6019cb283d20672c9020000000019e1000000000000310441050027c1ec (.node1
    0x17682148245d808520802000000001b1100000000000001144104001ae2ec (.node1
    0x27702e93349d80ba4cc02000000001d1100000000000001082204004664ec (.node1
    0x11cc0f569701000000001f41000000000000030c4204007ba8ec (.node1
    0x21d617859201000000002411000000000000020c6504005b30ec .emp .emp) .emp) (.node1
    0x19d61385d6010000000021b10000000000000000c2020063acec .emp .emp)) (.node1
    0xe080da77f01000000001e41000000000004308c4206008ec6ec (.node1
    0x15d611861f0100000000208100000000000000146203006caaec .emp .emp) (.node1
    0x1de015d6d201000000002301000000000000000c450300830eec .emp .emp))) (.node1
    0x1f682806f47d80a01bc02000000001c2100000000000000042503001603ec (.node1
    0xbde0c163201000000001d6100000000000002082204006f05ec (.node1
    0x13d610d5280100000000201100000000000061886205004de9ec (.node1
    0x8f6861d1de3d8187476020000000024a10000000000000000c502004211ec .emp .emp) .emp) (.node1
    0x1bd614968701000000002251000000000000002845030079adec .emp .emp)) (.node1
    0xfd60ec75701000000001ee1000000000002210c4206008a07ec (.node1
    0x17d612950801000000002121000000000000210c82050049ebec .emp .emp) (.node1
    0x205a16548e01000000002361000000000000011445040043afec .emp .emp))))))) (.node1
    0x1e00440fc09801103e02000000001661000000000000020861040004403c (.node1
    0x2e005823c0b601608e02000000001691000000000000228861050008205c (.node1
    0x4e809013c13802404e02000000001721000000000000001461030005609c (.node1
    0x8e010c27823604309d02000000001861000000000000001442030009411c (.node1
    0x10e01b457043606d15b02000000001a11000000000000710441050013421c (.node1
    0x20e02945f48200a517c02000000001c51000000000000001025030015841c (.node1
    0x102c0ed5d401000000001ef1000000000000018c42040063681c (.node1
    0x1ff416a4a101000000002381000000000000001c45030045101c .emp .emp) .emp) (.node1
    0x183612c58a01000000002141000000000000020c8204005a2c1c .emp .emp)) (.node1
    0xc360c365f01000000001d71000000000000220822050074a61c (.node1
    0x14361116ca01000000002031000000000000000c620300820a1c (.node1
    0x246c18762d010000000024a10000000000000000c502006e721c .emp .emp) .emp) (.node1
    0x1c3615076d0100000000229100000000000021884505008c8e1c .emp .emp))) (.node1
    0x18f822c8fc63808b23e02000000001b4100000000000003144104001e831c (.node1
    0xa360ba72a01000000001d11000000000000010822040084651c (.node1
    0x5a983f92792380fd49d02000000001f81000000000000002862030044c91c (.node1
    0x223617e58601000000002441000000000000038c65040059b11c .emp .emp) .emp) (.node1
    0x1a3613a602010000000021c1000000000000008cc20400690d1c .emp .emp)) (.node1
    0xe360dc50b01000000001e51000000000084308c4207004a471c (.node1
    0x163611864f01000000002081000000000000001462030072ab1c .emp .emp) (.node1
    0x1e3615d70201000000002301000000000000000c450300890f1c .emp .emp)))) (.node1
    0xce018060c37806018202000000001991000000000000110441050015e19c (.node1
    0x14e01e8a9453207a2a402000000001aa1000000000000010841040025429c (.node1
    0x98e0ae50601000000001cb1000000000084308822070049a49c (.node1
    0x112c0f064501000000001f11000000000000020c42040071689c (.node1
    0x2136173794010000000023e1000000000000010c65040091b09c .emp .emp) .emp) (.node1
    0x19361346f1010000000021810000000000000000a2020086ec9c .emp .emp)) (.node1
    0xd360d067801000000001de1000000000000000162020077c69c (.node1
    0x15301155e001000000002061000000000000001062030064ea9c .emp .emp) (.node1
    0x1d36157511010000000022d100000000000051884505004b2e9c .emp .emp))) (.node1
    0x1ce00ac55073602b15302000000001761000000000000001c61030012c39c (.node1
    0xb360be5f301000000001d41000000000000018822040067459c (.node1
    0x4ce842114533810845002000000001fe100000000000031886205003f699c (.node1
    0x23361845be010000000024810000000000000000a5020060b19c .emp .emp) .emp) (.node1
    0x1b3613f6a6010000000021f100000000000000010202007d8d9c .emp .emp)) (.node1
    0xf2e0e970c01000000001ec1000000000000010c42040080a79c (.node1
    0x175e12775c01000000002111000000000000010c8204008a6b9c .emp .emp) (.node1
    0x7cf0591225f38164488020000000023510000000000000014450300434f9c .emp .emp))))) (.node1
    0x1bc03501a010000000017d1000000000000318442050001c0dc (.node1
    0xae01480382b205200d02000000001901000000000000001865030000e15c (.node1
    0x12e01d49244b207524802000000001a6100000000000062844105001f225c (.node1
    0x9480ad76a01000000001ca100000000000430882206008c245c (.node1
    0x42e03c12150b60f048402000000001f11000000000000020c42040043085c (.node1
    0x82e05cd3be0b61734ee020000000023e1000000000000010c65040048b05c .emp .emp) .emp) (.node1
    0x18bc1344bb010000000021810000000000000000a2020046ec5c .emp .emp)) (.node1
    0xcc00c866701000000001da1000000000000038822040075a65c (.node1
    0x14b611475201000000002051000000000000110c620500896a5c (.node1
    0x24b618b69e010000000024c10000000000000000e502007c925c .emp .emp) .emp) (.node1
    0x1cb6152509010000000022a100000000000421884506004a0e5c .emp .emp))) (.node1
    0x1ae0234a9c6b608d2a602000000001b61000000000000000861030025635c (.node1
    0x2ae02f91b8aa80be46d02000000001d41000000000000018822040041655c (.node1
    0x12be10477501000000001fc100000000000021886205008d895c (.node1
    0x22b61806e901000000002451000000000000000085020085f15c .emp .emp) .emp) (.node1
    0x1ab613b635010000000021d10000000000000000e202006f6d5c .emp .emp)) (.node1
    0xeb60e151301000000001e8100000000000a308c4206004b675c (.node1
    0x16b611d691010000000020b1000000000000001c6203007aeb5c .emp .emp) (.node1
    0x1ee816154c010000000023310000000000000010450300526f5c .emp .emp)))) (.node1
    0x3b60662ab010000000019d1000000000046210441070025c1dc (.node1
    0x16e020c5485ac08315102000000001af1000000000000038841040012a2dc (.node1
    0x9b60b657f01000000001cf100000000000e308822060058c4dc (.node1
    0x11b60f46b601000000001f31000000000000028c4204007f88dc (.node1
    0x21b61775b101000000002401000000000000018c6504005f10dc .emp .emp) .emp) (.node1
    0x19b61385c6010000000021b10000000000000000c2020061acdc .emp .emp)) (.node1
    0xdb60da76f01000000001e41000000000004308c4206008cc6dc (.node1
    0x15b611860f0100000000208100000000000000146203006aaadc .emp .emp) (.node1
    0x1dac15d6c201000000002301000000000000000c450300810edc .emp .emp))) (.node1
    0x1ee026c9047ac09b24002000000001be10000000000000018c103001ea3dc (.node1
    0xbb60c162201000000001d6100000000000002082204006d05dc (.node1
    0x13b610b5190100000000200100000000000051886205004c29dc (.node1
    0x23b61845fe010000000024810000000000000000a5020068b1dc .emp .emp) .emp) (.node1
    0x1bae14568801000000002231000000000000000165020079cddc .emp .emp)) (.node1
    0xfb60e974c01000000001ec1000000000000010c42040088a7dc (.node1
    0x17be12779c01000000002111000000000000010c82040092abdc .emp .emp) (.node1
    0x1fb616464701000000002351000000000000001445030071afdc .emp .emp)))))) (.node1
    0x3e007401c0f601d006020000000016d1000000000004218c61060000407c (.node1
    0x5f00ac29c17802b0a602000000001761000000000000001c61030009e0bc (.node1
    0x9e012816827604a059020000000018b1000000000000009045040006213c (.node1
    0x4ac07023101000000001a4100000000000422844106001d823c (.node1
    0x26c02b11188780ab44502000000001c9100000000001430882206003e843c (.node1
    0x10760ed5f601000000001ef1000000000000018c42040067a83c (.node1
    0x206c16b66c01000000002391000000000000002045030076503c .emp .emp) .emp) (.node1
    0x187613051f01000000002161000000000000030c8204004ccc3c .emp .emp)) (.node1
    0xc6c0c56b301000000001d8100000000000002882204007f263c (.node1
    0x14761116ea01000000002031000000000000000c620300860a3c (.node1
    0x247618764d010000000024a10000000000000000c5020072723c .emp .emp) .emp) (.node1
    0x1c7615078d01000000002291000000000000218845050090ce3c .emp .emp))) (.node1
    0x19e82306c467808c1b002000000001b51000000000000000461030018e33c (.node1
    0xa6e0ba74a01000000001d11000000000000010822040088653c (.node1
    0x49e04113c527c1044f002000000001fc1000000000000218862050048c93c (.node1
    0x22761806c901000000002451000000000000000085020081f13c .emp .emp) .emp) (.node1
    0x1a6c13b615010000000021d10000000000000000e202006b6d3c .emp .emp)) (.node1
    0xe6e0de5ac01000000001e61000000000006308c4206005e673c (.node1
    0x167e11c6a0010000000020a100000000000000186203007ccb3c .emp .emp) (.node1
    0x1e7616152c0100000000233100000000000000104503004e6f3c .emp .emp)))) (.node1
    0xde018c7d43760631f4020000000019b1000000000044110441070019c1bc (.node1
    0x15f81f4b7c57807d2de02000000001ac100000000000001884104002922bc (.node1
    0x9760b251101000000001cd100000000000a30882206004b24bc (.node1
    0x45e83d129d1780f44a602000000001f31000000000000028c4204004588bc (.node1
    0x217617744f01000000002401000000000000018c6504003f50bc .emp .emp) .emp) (.node1
    0x1976137759010000000021a10000000000000088a204008a4cbc .emp .emp)) (.node1
    0x35e8369398d780da4e502000000001e41000000000004308c4206004806bc (.node1
    0x56800f0000000000001109062050042cabc .emp .emp) (.node1
    0x1d7615b57f010000000022f1000000000000718845050058cebc .emp .emp))) (.node1
    0x1df82548a877809522902000000001bb10000000000000008c103001d03bc (.node1
    0x2de0305200b760c147f02000000001d61000000000000020822040042a5bc (.node1
    0x13761085b201000000001fe100000000000031886205005f29bc (.node1
    0x23801845de010000000024810000000000000000a5020064b1bc .emp .emp) .emp) (.node1
    0x1b6c1406970100000000220100000000000000012202007badbc .emp .emp)) (.node1
    0xf7e0e972c01000000001ec1000000000000010c42040084a7bc (.node1
    0x176c12777c01000000002111000000000000010c8204008e6bbc .emp .emp) (.node1
    0x1f6e1646270100000000235100000000000000144503006dafbc .emp .emp))))) (.node1
    0x7e80f01181f803c04502000000001821000000000000000c42030004c0fc (.node1
    0x31605808c01000000001951000000000000000828030007e17c (.node1
    0x13e01d86dc4f60761b602000000001a71000000000000008841040019427c (.node1
    0x9300ad78a01000000001ca1000000000004308822060090647c (.node1
    0x11000f062501000000001f11000000000000020c4204006d687c (.node1
    0x20f6173774010000000023e1000000000000010c6504008d707c .emp .emp) .emp) (.node1
    0x18f61346d1010000000021810000000000000000a2020082ec7c .emp .emp)) (.node1
    0xcee0cc68801000000001dc1000000000000048822040079c67c (.node1
    0x14ec1155bf01000000002061000000000000001062030060ca7c (.node1
    0x24f618c68f010000000024d100000000000000010502007ab27c .emp .emp) .emp) (.node1
    0x1d001545aa010000000022b100000000000031884505005e2e7c .emp .emp))) (.node1
    0x1be0240b846f20902e002000000001b81000000000000000c61030029437c (.node1
    0xaf60be5d201000000001d41000000000000018822040063257c (.node1
    0x12ec10479501000000001fc1000000000000218862050091c97c (.node1
    0x22f018275101000000002471000000000000008885040089517c .emp .emp) .emp) (.node1
    0x1af613b655010000000021d10000000000000000e20200736d7c .emp .emp)) (.node1
    0xef60e558101000000001ea100000000000e308c42060059077c (.node1
    0x16fe121672010000000020d10000000000000024620300770b7c .emp .emp) (.node1
    0x1ef616156c010000000023310000000000000010450300568f7c .emp .emp)))) (.node1
    0x3f6069143010000000019f1000000000004310441060011a1fc (.node1
    0x17e82148a05f808522702000000001b1100000000000001144104001ce2fc (.node1
    0xa000ba70a01000000001d1100000000000001082204008064fc (.node1
    0x11f60f766a01000000001f51000000000000038c4204007608fc (.node1
    0x21ee17a51801000000002421000000000000028c6504004c10fc .emp .emp) .emp) (.node1
    0x19f61385e6010000000021b10000000000000000c2020065acfc .emp .emp)) (.node1
    0xdf60da78f01000000001e41000000000004308c4206009106fc (.node1
    0x15f611862f0100000000208100000000000000146203006eaafc .emp .emp) (.node1
    0x1df615d6e201000000002301000000000000000c450300850efc .emp .emp))) (.node1
    0x1ff028076c7f80a01da02000000001c2100000000000000042503001803fc (.node1
    0xbee0c164201000000001d6100000000000002082204007105fc (.node1
    0x4fe84452bd3f81114ae02000000002031000000000000000c6203004609fc (.node1
    0x23f618760d010000000024a10000000000000000c502006a71fc .emp .emp) .emp) (.node1
    0x1bf614e57a01000000002281000000000000a188450500582dfc .emp .emp)) (.node1
    0x101e0ed5b401000000001ef1000000000000018c4204005f67fc (.node1
    0x17f612b59901000000002131000000000000018c8204005c0bfc .emp .emp) (.node1
    0x7fe05a12adff21684aa02000000002371000000000000001845030045cffc .emp .emp)))))))))
noncomputable def hTbl_RRL : NatTbl :=
    (.node1 0x1200503d010000000015e1000000000000310861060004200a (.node1
    0x900184e0022006137020000000015f1000000000004310861060010c012 (.node1
    0x11002807804600a01d020000000016110000000000063108610600020022 (.node1
    0x210044128078011049020000000016610000000000000208610400050042 (.node1
    0x41008030c1240200c2020000000016f100000000000000106103000a8082 (.node1
    0x8200f014420403c05002000000001821000000000000000c420300058102 (.node1
    0x10181ac59840406b16502000000001a010000000000004104410500140202 (.node1
    0x201028079c8020a01e602000000001c21000000000000000425030018c402 (.node1
    0x100c0ed5ba01000000001ef1000000000000018c420400602802 (.node1
    0x200216869e0100000000237100000000000000184503007c9002 .emp .emp) .emp) (.node1
    0x180212b59f01000000002131000000000000018c8204005ccc02 .emp .emp)) (.node1
    0xbcc0c164801000000001d61000000000000020822040071c602 (.node1
    0x50204452e94041114b902000000002031000000000000000c62030046ca02 (.node1
    0x2402187613010000000024a10000000000000000c502006b3202 .emp .emp) .emp) (.node1
    0x1bfc1504ed010000000022910000000000002188450500488e02 .emp .emp))) (.node1
    0x60208723201000000001b2100000000000021144105001da302 (.node1
    0xa0a0ba71001000000001d110000000000000108220400812502 (.node1
    0xf0c0fa66e01000000001f61000000000000040c420400768902 (.node1
    0x82905f50ae20417c42a02000000002431000000000000030c6504003cd102 .emp .emp) .emp) (.node1
    0x1a021385ec010000000021b10000000000000000c20200666d02 .emp .emp)) (.node1
    0xdf80da79501000000001e41000000000004308c42060091c702 (.node1
    0x16021186350100000000208100000000000000146203006f6b02 .emp .emp) (.node1
    0x1e0215d6e801000000002301000000000000000c45030085cf02 .emp .emp)))) (.node1
    0xc1016c2c430205b0b0020000000019610000000000000000480200094182 (.node1
    0x14101e89cc54407a27202000000001aa10000000000000108410400220282 (.node1
    0x90c0ad79001000000001ca10000000000043088220600912482 (.node1
    0x11020f062b01000000001f11000000000000020c4204006e2882 (.node1
    0x210217377a010000000023e1000000000000010c6504008e3082 .emp .emp) .emp) (.node1
    0x18f81346d7010000000021810000000000000000a2020083ac82 .emp .emp)) (.node1
    0xd3e0cf66001000000001dd1000000000000000142020074c682 (.node1
    0x15021155c5010000000020610000000000000010620300618a82 (.node1
    0x250218c695010000000024d100000000000000010502007b7282 .emp .emp) .emp) (.node1
    0x1d021545b0010000000022b100000000000031884505005eee82 .emp .emp))) (.node1
    0x67009315f010000000016f10000000000000010610300138382 (.node1
    0xb020be5d801000000001d41000000000000018822040063e582 (.node1
    0x130210479b01000000001fc10000000000002188620500928982 (.node1
    0x23021837570100000000247100000000000000888504008a1182 .emp .emp) .emp) (.node1
    0x1b0213d658010000000021e10000000000000008e2030073cd82 .emp .emp)) (.node1
    0x48803a1270f040e749b02000000001eb1000000000000060c42040044a782 (.node1
    0x1702121678010000000020d1000000000000002462030077cb82 .emp .emp) (.node1
    0x1f02161572010000000023310000000000000010450300574f82 .emp .emp))))) (.node1
    0x6100b437417e02d0dc0200000000177100000000000000000c01000c40c2 (.node1
    0xa181304c828404c131020000000018d10000000000000008650300106142 (.node1
    0x12101cc94c48207325202000000001a5100000000000032844105001fe242 (.node1
    0x22182b53a08840ad4e702000000001ca10000000000043088220600482442 (.node1
    0x10780ed5fc01000000001ef1000000000000018c420400686842 (.node1
    0x208216d670010000000023a1000000000000002445030076d042 .emp .emp) .emp) (.node1
    0x188213052501000000002161000000000000030c8204004d8c42 .emp .emp)) (.node1
    0x321031928cc820c64a202000000001d910000000000000308220400452642 (.node1
    0x14821116f001000000002031000000000000000c62030086ca42 (.node1
    0x2478187653010000000024a10000000000000000c50200733242 .emp .emp) .emp) (.node1
    0x1c82150793010000000022910000000000002188450500918e42 .emp .emp))) (.node1
    0x1a182349d468408d27402000000001b610000000000000008610300222342 (.node1
    0xa820ba75001000000001d110000000000000108220400892542 (.node1
    0x4a104113f12821044fb02000000001fc10000000000002188620500498942 (.node1
    0x22821806cf01000000002451000000000000000085020082b142 .emp .emp) .emp) (.node1
    0x1a8213b61b010000000021d10000000000000000e202006c2d42 .emp .emp)) (.node1
    0xe820de5b201000000001e61000000000006308c4206005f2742 (.node1
    0x168211c6a6010000000020a100000000000000186203007d8b42 .emp .emp) (.node1
    0x1e821615320100000000233100000000000000104503004f2f42 .emp .emp)))) (.node1
    0xe201909f438406427c020000000019c1000000000000210441050022a1c2 (.node1
    0x16101fc51458207f14402000000001ad1000000000000218841050011c2c2 (.node1
    0x9820b251701000000001cd100000000000a30882206004be4c2 (.node1
    0x11b80f469c01000000001f31000000000000028c4204007c48c2 (.node1
    0x218217759701000000002401000000000000018c6504005bd0c2 .emp .emp) .emp) (.node1
    0x66104e118d982138462020000000021b10000000000000000c2020040acc2 .emp .emp)) (.node1
    0x36103693c4d880da4f002000000001e41000000000004308c42060048c6c2 (.node1
    0x1582117602010000000020710000000000001190620500690ac2 .emp .emp) (.node1
    0x1d8215b585010000000022f10000000000007188450500598ec2 .emp .emp))) (.node1
    0x1e1025c8d078209723302000000001bc10000000000000108c104001dc3c2 (.node1
    0x2e1030522cb740c148a02000000001d6100000000000002082204004365c2 (.node1
    0x138210958901000000001ff100000000000041886205005a09c2 (.node1
    0x23821845e4010000000024810000000000000000a502006571c2 .emp .emp) .emp) (.node1
    0x7b081100000000000004884250504530dc2 .emp .emp)) (.node1
    0xf820e973201000000001ec1000000000000010c4204008567c2 (.node1
    0x178212778201000000002111000000000000010c8204008f2bc2 .emp .emp) (.node1
    0x1fb816462d0100000000235100000000000000144503006e6fc2 .emp .emp)))))) (.node1
    0xc80180a1010000000016a10000000000000308610400098062 (.node1
    0x1420260580100000000173100000000000011946105000600a2 (.node1
    0x91010c2a42340430a80200000000186100000000000000144203000a0122 (.node1
    0x11701bc80044406f1ff02000000001a3100000000000022844105001a4222 (.node1
    0x211029c5308420a714b02000000001c61000000000000001c250300124422 (.node1
    0x10420ed5da01000000001ef1000000000000018c420400642822 (.node1
    0x204216968f01000000002381000000000000001c4503007ab022 .emp .emp) .emp) (.node1
    0x183a12c59001000000002141000000000000020c8204005aec22 .emp .emp)) (.node1
    0x31103152b4c420c54ac02000000001d81000000000000028822040045e622 (.node1
    0x144a1116d001000000002031000000000000000c62030082ca22 (.node1
    0x2442187633010000000024a10000000000000000c502006f3222 .emp .emp) .emp) (.node1
    0x1c421507730100000000229100000000000021884505008d4e22 .emp .emp))) (.node1
    0x191022c92c64208b24a02000000001b4100000000000003144104001f4322 (.node1
    0xa3a0ba73001000000001d110000000000000108220400852522 (.node1
    0x12420fd68501000000001f810000000000000028620300796922 (.node1
    0x89106012e22421804b702000000002451000000000000000085020046b122 .emp .emp) .emp) (.node1
    0x1a4213a608010000000021c1000000000000008cc2040069cd22 .emp .emp)) (.node1
    0x3918379144e440de45002000000001e61000000000006308c4206003f6722 (.node1
    0x1642118655010000000020810000000000000014620300736b22 .emp .emp) (.node1
    0x7910581385e421604e002000000002321000000000000110c45050047ef22 .emp .emp)))) (.node1
    0x34806018e01000000001991000000000000110441050016a1a2 (.node1
    0x15101f0ab454207c2ac02000000001ab1000000000002310841060025e2a2 (.node1
    0x9420af50c01000000001cb100000000008430882207004a64a2 (.node1
    0x11420f064b01000000001f11000000000000020c4204007228a2 (.node1
    0x214217379a010000000023e1000000000000010c6504009270a2 .emp .emp) .emp) (.node1
    0x19421346f7010000000021810000000000000000a2020087aca2 .emp .emp)) (.node1
    0xd420d268101000000001df1000000000000000182020078e6a2 (.node1
    0x15421155e601000000002061000000000000001062030065aaa2 .emp .emp) (.node1
    0x1d42157517010000000022d100000000000051884505004beea2 .emp .emp))) (.node1
    0x6aa09427101000000001ba10000000000000000c1030021e3a2 (.node1
    0xb3a0be5f901000000001d4100000000000001882204006805a2 (.node1
    0x137810859801000000001fe100000000000031886205005be9a2 (.node1
    0x233e1845c4010000000024810000000000000000a502006171a2 .emp .emp) .emp) (.node1
    0x1b4a13f6ac010000000021f100000000000000010202007e4da2 .emp .emp)) (.node1
    0xfdc0e971201000000001ec1000000000000010c4204008167a2 (.node1
    0x174c12776201000000002111000000000000010c8204008b2ba2 .emp .emp) (.node1
    0x1f4216460d0100000000235100000000000000144503006a6fa2 .emp .emp))))) (.node1
    0x1b6036008010000000017e100000000000061844205000060e2 (.node1
    0xb1814c44c2c40531120200000000191100000000000000000601000e6162 (.node1
    0x13181d86144c407618402000000001a710000000000000088410400160262 (.node1
    0x8b20ad77001000000001ca100000000000430882206008ce462 (.node1
    0x10c20f060b01000000001f11000000000000020c4204006a2862 (.node1
    0x83105cd3ea0b41734f9020000000023e1000000000000010c650400497062 .emp .emp) .emp) (.node1
    0x18ea1346b7010000000021810000000000000000a202007fac62 .emp .emp)) (.node1
    0xcc20c866d01000000001da10000000000000388220400766662 (.node1
    0x14c211475801000000002051000000000000110c6205008a2a62 (.node1
    0x24ba18b6a4010000000024c10000000000000000e502007d5262 .emp .emp) .emp) (.node1
    0x1bee15344e010000000022b100000000000031884505003f2e62 .emp .emp))) (.node1
    0x1b10240abc7020902ae02000000001b81000000000000000c610300260362 (.node1
    0xaca0be5b801000000001d4100000000000001882204005fe562 (.node1
    0x12c210477b01000000001fc100000000000021886205008e4962 (.node1
    0x22ba1806ef01000000002451000000000000000085020086b162 .emp .emp) .emp) (.node1
    0x1ac213b63b010000000021d10000000000000000e20200702d62 .emp .emp)) (.node1
    0xec20e151901000000001e8100000000000a308c4206004c2762 (.node1
    0x16b811d697010000000020b1000000000000001c6203007bab62 .emp .emp) (.node1
    0x1ecc161552010000000023310000000000000010450300534f62 .emp .emp)))) (.node1
    0xf1019cadc3c20672b6020000000019e100000000000031044105002681e2 (.node1
    0x171020c5785ae08315d02000000001af100000000000003884104001362e2 (.node1
    0x9c20b658501000000001cf100000000000e30882206005984e2 (.node1
    0x11c20f568d01000000001f41000000000000030c4204007a68e2 (.node1
    0x21c217858801000000002411000000000000020c65040059f0e2 .emp .emp) .emp) (.node1
    0x19c21385cc010000000021b10000000000000000c20200626ce2 .emp .emp)) (.node1
    0xdca0da77501000000001e41000000000004308c4206008d86e2 (.node1
    0x15b81186150100000000208100000000000000146203006b6ae2 .emp .emp) (.node1
    0x1dc215d6c801000000002301000000000000000c45030081cee2 .emp .emp))) (.node1
    0x1f1026c9347ae09b24c02000000001be10000000000000018c103001f63e2 (.node1
    0xbc20c162801000000001d6100000000000002082204006dc5e2 (.node1
    0x126a10e51e0100000000201100000000000061886205004ca9e2 (.node1
    0x8f106191d63c218647402000000002491000000000000008ca5040041f1e2 .emp .emp) .emp) (.node1
    0x1bc214767e010000000022410000000000000001c50200788de2 .emp .emp)) (.node1
    0x1bc475a75b01000ea151ed02000000000001010c4205009047e2 (.node1
    0x17c21277a201000000002111000000000000010c820400936be2 .emp .emp) (.node1
    0x1fc216464d010000000023510000000000000014450300726fe2 .emp .emp))))))) (.node1
    0x19003434006200d0cf0200000000163100000000000001886104000b6032 (.node1
    0x2a00501980a401406502000000001681000000000000028861040006e052 (.node1
    0x49008c4981220231250200000000171100000000000011106105000fc092 (.node1
    0x8980fc1b422403f06c020000000018410000000000000010420300076112 (.node1
    0x10a01b452042406d14702000000001a110000000000007104410500120212 (.node1
    0x20f02945a88240a516902000000001c510000000000000010250300144412 (.node1
    0x10220ed5ca01000000001ef1000000000000018c420400622812 (.node1
    0x202c1686ae0100000000237100000000000000184503007e9012 .emp .emp) .emp) (.node1
    0x181812b5af01000000002131000000000000018c8204005ecc12 .emp .emp)) (.node1
    0xc220c348f01000000001d71000000000000220822050043c612 (.node1
    0x14221116c001000000002031000000000000000c62030080ca12 (.node1
    0x242a187623010000000024a10000000000000000c502006d3212 .emp .emp) .emp) (.node1
    0x1c221507630100000000229100000000000021884505008b4e12 .emp .emp))) (.node1
    0x18902249a062208926702000000001b310000000000000194410400214312 (.node1
    0xa220ba72001000000001d110000000000000108220400832512 (.node1
    0x12220fb68101000000001f71000000000000048c42040078e912 (.node1
    0x21de17f57c01000000002441000000000000038c650400587112 .emp .emp) .emp) (.node1
    0x1a181385fc010000000021b10000000000000000c20200686d12 .emp .emp)) (.node1
    0xe220da7a501000000001e41000000000004308c42060093c712 (.node1
    0x1618118645010000000020810000000000000014620300716b12 .emp .emp) (.node1
    0x1e2215d6f801000000002301000000000000000c45030087cf12 .emp .emp)))) (.node1
    0xc9017c3f432205f0fc0200000000198100000000000000000901000ce192 (.node1
    0x50e07a29101000000001aa10000000000000108410400240292 (.node1
    0x91a0ad7a001000000001ca10000000000043088220600932492 (.node1
    0x11220f063b01000000001f11000000000000020c420400702892 (.node1
    0x215c17378a010000000023e1000000000000010c650400907092 .emp .emp) .emp) (.node1
    0x195c1346e7010000000021810000000000000000a2020085ac92 .emp .emp)) (.node1
    0xd600d166e01000000001de10000000000000001620200768692 (.node1
    0x15221155d5010000000020610000000000000010620300638a92 (.node1
    0x252218e668010000000024e1000000000000000125020075d292 .emp .emp) .emp) (.node1
    0x1d22155591010000000022c100000000000041884505005b0e92 .emp .emp))) (.node1
    0x1c900805f470c02017c020000000016f10000000000000010610300158392 (.node1
    0xb2c0be5e901000000001d410000000000000188220400660592 (.node1
    0x132210650701000000001fd1000000000004218862060049c992 (.node1
    0x234a1845b4010000000024810000000000000000a502005f7192 .emp .emp) .emp) (.node1
    0x1b5813f69c010000000021f100000000000000010202007c4d92 .emp .emp)) (.node1
    0x3c903a536cf140e94da02000000001ec1000000000000010c420400476792 (.node1
    0x5c9049d3b17281274eb02000000002111000000000000010c820400486b92 .emp .emp) (.node1
    0x7c985911ddf24164476020000000023510000000000000014450300420f92 .emp .emp))))) (.node1
    0x6900c44fc19e03113e020000000017b100000000000021844205001140d2 (.node1
    0xa901400642a8050018020000000018f1000000000000000c65030001a152 (.node1
    0x48e07423501000000001a6100000000000062844105001de252 (.node1
    0x8aa0ad76001000000001ca100000000000430882206008ae452 (.node1
    0x10a20ef60801000000001f01000000000002318c42060069c852 (.node1
    0x88885c911a0a4171445020000000023d1000000000000050c6504003e9052 .emp .emp) .emp) (.node1
    0x189a13258401000000002171000000000000038c820400596c52 .emp .emp)) (.node1
    0x329032124cca80c849202000000001da10000000000000388220400440652 (.node1
    0x149811170001000000002031000000000000000c62030088ca52 (.node1
    0x224618a4a4010000000024c10000000000000000e50200455252 .emp .emp) .emp) (.node1
    0x1c981507a3010000000022910000000000002188450500938e52 .emp .emp))) (.node1
    0x1aa0234a4c6a408d29202000000001b610000000000000008610300242352 (.node1
    0x2a982f9170aa40be45b02000000001d410000000000000188220400402552 (.node1
    0x12a210476b01000000001fc100000000000021886205008c4952 (.node1
    0x22aa1806df01000000002451000000000000000085020084b152 .emp .emp) .emp) (.node1
    0x1aa213b62b010000000021d10000000000000000e202006e2d52 .emp .emp)) (.node1
    0xe980df59301000000001e71000000000008308c4206005b4752 (.node1
    0x16a211c6b6010000000020a100000000000000186203007f8b52 .emp .emp) (.node1
    0x1eaa161542010000000023310000000000000010450300512f52 .emp .emp)))) (.node1
    0xea8190a6c3a406429a020000000019c1000000000000210441050024a1d2 (.node1
    0x16982045ec5a408117a02000000001ae100000000000002084104001562d2 (.node1
    0x99a0b452601000000001ce100000000000c30882206004da4d2 (.node1
    0x11aa0f46ac01000000001f31000000000000028c4204007e48d2 (.node1
    0x21a21775a701000000002401000000000000018c6504005dd0d2 .emp .emp) .emp) (.node1
    0x199a1385bc010000000021b10000000000000000c20200606cd2 .emp .emp)) (.node1
    0xda20da76501000000001e41000000000004308c4206008b86d2 (.node1
    0x56904612155a2118484020000000020810000000000000014620300430ad2 .emp .emp) (.node1
    0x1da215d6b801000000002301000000000000000c4503007fced2 .emp .emp))) (.node1
    0x1e982649a87a409926902000000001bd1000000000000000cc103002163d2 (.node1
    0xc380c161801000000001d6100000000000002082204006bc5d2 (.node1
    0x13de10c50f0100000000200100000000000051886205004ac9d2 (.node1
    0x23a21845f4010000000024810000000000000000a502006771d2 .emp .emp) .emp) (.node1
    0x1ba214367b010000000022210000000000000001450200782dd2 .emp .emp)) (.node1
    0xf6c0e974201000000001ec1000000000000010c4204008767d2 (.node1
    0x179a12779201000000002111000000000000010c820400916bd2 .emp .emp) (.node1
    0x1fa216463d010000000023510000000000000014450300706fd2 .emp .emp)))))) (.node1
    0x3a006c4d00e401b133020000000016c1000000000000218c610500108072 (.node1
    0x16202908d0100000000175100000000000001186104000800b2 (.node1
    0x99011c0cc262047032020000000018910000000000000000450200034132 (.node1
    0x11901bc87846206f21d02000000001a3100000000000022844105001c4232 (.node1
    0x219024107486209041c02000000001b81000000000000000c6103003c0432 (.node1
    0x10620ed5ec01000000001ef1000000000000018c420400666832 (.node1
    0x206216b662010000000023910000000000000020450300751032 .emp .emp) .emp) (.node1
    0x186c12e51601000000002151000000000000028c8204004bcc32 .emp .emp)) (.node1
    0xc620c56a901000000001d8100000000000002882204007de632 (.node1
    0x14621116e001000000002031000000000000000c62030084ca32 (.node1
    0x2462187643010000000024a10000000000000000c50200713232 .emp .emp) .emp) (.node1
    0x1c621507830100000000229100000000000021884505008f4e32 .emp .emp))) (.node1
    0x199023067865e08c19d02000000001b51000000000000000461030017a332 (.node1
    0xa620ba74001000000001d110000000000000108220400872532 (.node1
    0x13ec10357801000000001fb1000000000000a18862050057e932 (.node1
    0x225a1806bf01000000002451000000000000000085020080b132 .emp .emp) .emp) (.node1
    0x1a6213b60b010000000021d10000000000000000e202006a2d32 .emp .emp)) (.node1
    0xe620de5a201000000001e61000000000006308c4206005d2732 (.node1
    0x599847129d66411c4a6020000000020a10000000000000018620300458b32 .emp .emp) (.node1
    0x79a05850e1e641614370200000000233100000000000000104503023daf32 .emp .emp)))) (.node1
    0xd901806b43580601ac02000000001991000000000000110441050018a1b2 (.node1
    0x15901f4b3056207d2cb02000000001ac1000000000000018841040027e2b2 (.node1
    0x9620b059101000000001cc100000000000830882206005b04b2 (.node1
    0x11620f265801000000001f21000000000000220c42050073c8b2 (.node1
    0x2200174506010000000023f1000000000000210c65050049b0b2 .emp .emp) .emp) (.node1
    0x19621374df010000000021a10000000000000088a2040047ccb2 .emp .emp)) (.node1
    0x54c80c000000000000048844205006466b2 (.node1
    0x15621155f601000000002061000000000000001062030067aab2 .emp .emp) (.node1
    0x1d5a159526010000000022e100000000000061884505004daeb2 .emp .emp))) (.node1
    0x1d9025485c76209521602000000001bb10000000000000008c103001bc3b2 (.node1
    0xb620c060501000000001d5100000000000231882206006965b2 (.node1
    0x136a1085a801000000001fe100000000000031886205005de9b2 (.node1
    0x23581845d4010000000024810000000000000000a502006371b2 .emp .emp) .emp) (.node1
    0x1b6214068d0100000000220100000000000000012202007a6db2 .emp .emp)) (.node1
    0xf620e972201000000001ec1000000000000010c4204008367b2 (.node1
    0x176212777201000000002111000000000000010c8204008d2bb2 .emp .emp) (.node1
    0x1f6216461d0100000000235100000000000000144503006c6fb2 .emp .emp))))) (.node1
    0x7900e03d41de0380f4020000000017f100000000000000084203000c00f2 (.node1
    0xb9015c1e82e205707902000000001941000000000000000028020006a172 (.node1
    0x13a01d868c4e40761a202000000001a710000000000000088410400180272 (.node1
    0x8e20ad78001000000001ca100000000000430882206008ee472 (.node1
    0x10e20f061b01000000001f11000000000000020c4204006c2872 (.node1
    0x217417376a010000000023e1000000000000010c6504008c3072 .emp .emp) .emp) (.node1
    0x18de1346c7010000000021810000000000000000a2020081ac72 .emp .emp)) (.node1
    0xce20ca67b01000000001db10000000000000408220400782672 (.node1
    0x14e21155b50100000000206100000000000000106203005f8a72 (.node1
    0x24e218b6b4010000000024c10000000000000000e502007f5272 .emp .emp) .emp) (.node1
    0x1cda1545a0010000000022b100000000000031884505005cee72 .emp .emp))) (.node1
    0x6ce0902cd01000000001b81000000000000000c610300280372 (.node1
    0xad20be5c801000000001d41000000000000018822040061e572 (.node1
    0x12e210478b01000000001fc10000000000002188620500908972 (.node1
    0x22e21806ff01000000002451000000000000000085020088b172 .emp .emp) .emp) (.node1
    0x1ae213b64b010000000021d10000000000000000e20200722d72 .emp .emp)) (.node1
    0xee20e352801000000001e9100000000000c308c4206004de772 (.node1
    0x16e211f66a010000000020c10000000000000020620300760b72 .emp .emp) (.node1
    0x1ed8161562010000000023310000000000000010450300554f72 .emp .emp)))) (.node1
    0xf9819cb543e40672d4020000000019e100000000000031044105002881f2 (.node1
    0x17902148545de08521402000000001b1100000000000001144104001ba2f2 (.node1
    0x27982e935c9e40ba4d602000000001d1100000000000001082204004724f2 (.node1
    0x121e0f866001000000001f51000000000000038c42040074c8f2 (.node1
    0x87905e909a1e217a42502000000002421000000000000028c6504003c90f2 .emp .emp) .emp) (.node1
    0x19ea1385dc010000000021b10000000000000000c20200646cf2 .emp .emp)) (.node1
    0xdec0da78501000000001e41000000000004308c4206008fa6f2 (.node1
    0x15ec1186250100000000208100000000000000146203006d6af2 .emp .emp) (.node1
    0x1de215d6d801000000002301000000000000000c45030083cef2 .emp .emp))) (.node1
    0x1f902807207e20a01c702000000001c21000000000000000425030016c3f2 (.node1
    0xbe20c163801000000001d6100000000000002082204006fc5f2 (.node1
    0x13e210f57d0100000000202100000000000071886205005889f2 (.node1
    0x8f9061d20a3e8187481020000000024a10000000000000000c5020042d1f2 .emp .emp) .emp) (.node1
    0x1be214b67d010000000022610000000000000034450300786df2 .emp .emp)) (.node1
    0x3fa03b5180fe40ed45f02000000001ef1000000000000018c4204004067f2 (.node1
    0x17e212950e01000000002121000000000000210c8205004aabf2 .emp .emp) (.node1
    0x1fe216665a010000000023610000000000000114450400740ff2 .emp .emp)))))))) (.node1
    0xd002001c03200800602000000001601000000000084310861070000401a (.node1
    0x15003004005200c00f0200000000162100000000000c310861060001002a (.node1
    0x9201205701000000001671000000000002320861060005e04a (.node1
    0x1060200d3010000000016f100000000000000106103000ba08a (.node1
    0x8600fc17c21403f05e02000000001841000000000000001042030006610a (.node1
    0x10681ac5d441406b17402000000001a01000000000000410441050015020a (.node1
    0x8120a31f301000000001c41000000000000110425050019a40a (.node1
    0x10a60ed5c201000000001ef1000000000000018c42040061280a (.node1
    0x20121686a60100000000237100000000000000184503007d900a .emp .emp) .emp) (.node1
    0x181212b5a701000000002131000000000000018c8204005dcc0a .emp .emp)) (.node1
    0xc0a0c165001000000001d61000000000000020822040072c60a (.node1
    0x14121116b801000000002031000000000000000c6203007fca0a (.node1
    0x241218761b010000000024a10000000000000000c502006c320a .emp .emp) .emp) (.node1
    0x70505413f1c121504fb020000000022910000000000002188450500498e0a .emp .emp))) (.node1
    0x18b022496461408925802000000001b31000000000000019441040020430a (.node1
    0xa020ba71801000000001d11000000000000010822040082250a (.node1
    0x120a0f967601000000001f61000000000000040c42040077890a (.node1
    0x221217c52501000000002431000000000000030c6504004d910a .emp .emp) .emp) (.node1
    0x1a121385f4010000000021b10000000000000000c20200676d0a .emp .emp)) (.node1
    0xe120da79d01000000001e41000000000004308c42060092c70a (.node1
    0x161211863d010000000020810000000000000014620300706b0a .emp .emp) (.node1
    0x1e1215d6f001000000002301000000000000000c45030086cf0a .emp .emp)))) (.node1
    0x30605c090010000000019710000000000000000a8020008418a (.node1
    0x14581e8a0851407a28102000000001aa1000000000000010841040023028a (.node1
    0x8e00ad79801000000001ca1000000000004308822060092248a (.node1
    0x11120f063301000000001f11000000000000020c4204006f288a (.node1
    0x2112173782010000000023e1000000000000010c6504008f308a .emp .emp) .emp) (.node1
    0x191a1346df010000000021810000000000000000a2020084ac8a .emp .emp)) (.node1
    0xd120ce66801000000001dd1000000000000000142020075c68a (.node1
    0x151a1155cd010000000020610000000000000010620300628a8a (.node1
    0x1ba418f660010000000024e1000000000000000125020074d28a .emp .emp) .emp) (.node1
    0x1d12155589010000000022c100000000000041884505005a0e8a .emp .emp))) (.node1
    0x1c500805b871802016d020000000016f1000000000000001061030014838a (.node1
    0xb120be5e101000000001d41000000000000018822040065058a (.node1
    0x13081047a301000000001fc1000000000000218862050093898a (.node1
    0x8c5061118e312184462020000000024810000000000000000a5020040b18a .emp .emp) .emp) (.node1
    0x18b613e4a4010000000021f10000000000000001020200454d8a .emp .emp)) (.node1
    0x3c603a5334f140e94cc02000000001ec1000000000000010c42040046678a (.node1
    0x624849911971412544502000000002101000000000000050c8204003e8b8a .emp .emp) (.node1
    0x1f12163602010000000023410000000000001190450500690f8a .emp .emp))))) (.node1
    0x6500c44c019203112f020000000017b100000000000021844205001040ca (.node1
    0xa5013050429204c140020000000018d1000000000000000865030011614a (.node1
    0x12501cc98849607326102000000001a51000000000000328441050020e24a (.node1
    0x22502b53d88960ad4f502000000001ca1000000000004308822060049244a (.node1
    0x42503bd1d50920ef47402000000001f01000000000002318c42060041e84a (.node1
    0x209216d678010000000023a1000000000000002445030077d04a .emp .emp) .emp) (.node1
    0x184e13357c01000000002171000000000000038c820400586c4a .emp .emp)) (.node1
    0xc9c0c669201000000001d9100000000000003082204007b064a (.node1
    0x14921116f801000000002031000000000000000c62030087ca4a (.node1
    0x2492189658010000000024b10000000000000008c5030073d24a .emp .emp) .emp) (.node1
    0x1c9215079b010000000022910000000000002188450500928e4a .emp .emp))) (.node1
    0x1a68234a1069408d28302000000001b61000000000000000861030023234a (.node1
    0xa920bd75301000000001d31000000000002210822060089854a (.node1
    0x129210476301000000001fc100000000000021886205008b494a (.node1
    0x22881806d701000000002451000000000000000085020083b14a .emp .emp) .emp) (.node1
    0x1a9a13b623010000000021d10000000000000000e202006d2d4a .emp .emp)) (.node1
    0xe920df58b01000000001e71000000000008308c4206005a474a (.node1
    0x169c11c6ae010000000020a100000000000000186203007e8b4a .emp .emp) (.node1
    0x1e9216153a010000000023310000000000000010450300502f4a .emp .emp)))) (.node1
    0xe50190a3037c06428b020000000019c1000000000000210441050023a1ca (.node1
    0x16502045b059208116b02000000001ae100000000000002084104001462ca (.node1
    0x8800b551e01000000001ce100000000000c30882206004ca4ca (.node1
    0x118a0f46a401000000001f31000000000000028c4204007d48ca (.node1
    0x219217759f01000000002401000000000000018c6504005cd0ca .emp .emp) .emp) (.node1
    0x19ba1385b4010000000021b10000000000000000c202005f6cca .emp .emp)) (.node1
    0xd920da75d01000000001e41000000000004308c4206008a86ca (.node1
    0x56584611dd594118476020000000020810000000000000014620300420aca .emp .emp) (.node1
    0x76605752e9d9415d4b902000000002301000000000000000c45030046ceca .emp .emp))) (.node1
    0x1e5026496c79209925a02000000001bd1000000000000000cc103002063ca (.node1
    0xb9c0c161001000000001d6100000000000002082204006ac5ca (.node1
    0x139210959101000000001ff100000000000041886205005b09ca (.node1
    0x23921845ec010000000024810000000000000000a502006671ca .emp .emp) .emp) (.node1
    0x1b92143673010000000022210000000000000001450200772dca .emp .emp)) (.node1
    0xf9c0e973a01000000001ec1000000000000010c4204008667ca (.node1
    0x17cc12778a01000000002111000000000000010c820400906bca .emp .emp) (.node1
    0x1f921646350100000000235100000000000000144503006f6fca .emp .emp)))))) (.node1
    0x3600682500d401a093020000000016b1000000000000048861040008806a (.node1
    0x55009c1a01480270670200000000174100000000000000186103000700aa (.node1
    0x9a0040000000000000088425040403812a (.node1
    0x11501bc83c45206f20e02000000001a3100000000000022844105001b422a (.node1
    0x215029c5708520a715b02000000001c61000000000000001c25030013442a (.node1
    0x10520ed5e401000000001ef1000000000000018c42040065682a (.node1
    0x204816969701000000002381000000000000001c4503007bb02a .emp .emp) .emp) (.node1
    0x61504b909985212e42502000000002151000000000000028c8204003c8c2a .emp .emp)) (.node1
    0xc520c56a101000000001d8100000000000002882204007ce62a (.node1
    0x14521116d801000000002031000000000000000c62030083ca2a (.node1
    0x245218763b010000000024a10000000000000000c5020070322a .emp .emp) .emp) (.node1
    0x1c5215077b0100000000229100000000000021884505008e4e2a .emp .emp))) (.node1
    0x65808c18e01000000001b51000000000000000461030016a32a (.node1
    0xa5a0ba73801000000001d11000000000000010822040086252a (.node1
    0x12520ff67d01000000001f91000000000000003462030078692a (.node1
    0x227a1806b70100000000245100000000000000008502007fb12a .emp .emp) .emp) (.node1
    0x69504ed209a5813b481020000000021d10000000000000000e2020042cd2a .emp .emp)) (.node1
    0xe520de59a01000000001e61000000000006308c4206005c272a (.node1
    0x165211a65a010000000020910000000000000114620400740b2a .emp .emp) (.node1
    0x1e5216075801000000002321000000000000110c4505008a2f2a .emp .emp)))) (.node1
    0xd5018067834e06019d02000000001991000000000000110441050017a1aa (.node1
    0x15501f4af055207d2bb02000000001ac1000000000000018841040026e2aa (.node1
    0x9520b058901000000001cc100000000000830882206005a04aa (.node1
    0x11480f065301000000001f11000000000000020c4204007328aa (.node1
    0x21521737a2010000000023e1000000000000010c6504009370aa .emp .emp) .emp) (.node1
    0x19521346ff010000000021810000000000000000a2020088acaa .emp .emp)) (.node1
    0xd520d268901000000001df1000000000000000182020079e6aa (.node1
    0x15481155ee01000000002061000000000000001062030066aaaa .emp .emp) (.node1
    0x1bfa15a51e010000000022e100000000000061884505004caeaa .emp .emp))) (.node1
    0x1d5025481c75209520602000000001bb10000000000000008c103001ac3aa (.node1
    0x2f980b000000000002211882206006fe5aa (.node1
    0x134a1085a001000000001fe100000000000031886205005ce9aa (.node1
    0x23521845cc010000000024810000000000000000a502006271aa .emp .emp) .emp) (.node1
    0x1b5213f6b4010000000021f100000000000000010202007f4daa .emp .emp)) (.node1
    0xf520e971a01000000001ec1000000000000010c4204008267aa (.node1
    0x17e412776a01000000002111000000000000010c8204008c2baa .emp .emp) (.node1
    0x1f481646150100000000235100000000000000144503006b6faa .emp .emp))))) (.node1
    0x7500e03981d20380e5020000000017f100000000000000084203000ae0ea (.node1
    0xb5014c4882d20531210200000000191100000000000000000601000f616a (.node1
    0x13681d86504d407619302000000001a71000000000000008841040017026a (.node1
    0x8d20ad77801000000001ca100000000000430882206008de46a (.node1
    0x10d20f061301000000001f11000000000000020c4204006b286a (.node1
    0x20dc173762010000000023e1000000000000010c6504008b306a .emp .emp) .emp) (.node1
    0x18ca1346bf010000000021810000000000000000a2020080ac6a .emp .emp)) (.node1
    0xcd20ca67301000000001db1000000000000040822040077266a (.node1
    0x53604551954d411546402000000002061000000000000001062030040ca6a (.node1
    0x24da18b6ac010000000024c10000000000000000e502007e526a .emp .emp) .emp) (.node1
    0x1d08154598010000000022b100000000000031884505005bee6a .emp .emp))) (.node1
    0x1b58240af86d40902bd02000000001b81000000000000000c61030027036a (.node1
    0xada0be5c001000000001d41000000000000018822040060e56a (.node1
    0x12d210478301000000001fc100000000000021886205008f496a (.node1
    0x22d21806f701000000002451000000000000000085020087b16a .emp .emp) .emp) (.node1
    0x1ad213b643010000000021d10000000000000000e20200712d6a .emp .emp)) (.node1
    0xed20e352001000000001e9100000000000c308c4206004ce76a (.node1
    0x16d211f662010000000020c10000000000000020620300750b6a .emp .emp) (.node1
    0x1ed216155a010000000023310000000000000010450300544f6a .emp .emp)))) (.node1
    0xf5819cb183d40672c5020000000019e100000000000031044105002781ea (.node1
    0x5d808520501000000001b1100000000000001144104001aa2ea (.node1
    0x27582e93249d40ba4c802000000001d1100000000000001082204004624ea (.node1
    0x11d20f569501000000001f41000000000000030c4204007b68ea (.node1
    0x21ca17859001000000002411000000000000020c6504005af0ea .emp .emp) .emp) (.node1
    0x19c81385d4010000000021b10000000000000000c20200636cea .emp .emp)) (.node1
    0xdd20da77d01000000001e41000000000004308c4206008e86ea (.node1
    0x15d211861d0100000000208100000000000000146203006c6aea .emp .emp) (.node1
    0x1dda15d6d001000000002301000000000000000c45030082ceea .emp .emp))) (.node1
    0x1f4027c8887ce09f22102000000001c1100000000000021802505001c83ea (.node1
    0xbd20c163001000000001d6100000000000002082204006ec5ea (.node1
    0x13ca10d5260100000000201100000000000061886205004da9ea (.node1
    0x23d218660801000000002491000000000000008ca5040069d1ea .emp .emp) .emp) (.node1
    0x1bd2149685010000000022510000000000000028450300796dea .emp .emp)) (.node1
    0xfd20ec75501000000001ee1000000000002210c42060089c7ea (.node1
    0x187012850601000000002121000000000000210c82050049abea .emp .emp) (.node1
    0x1fd2164655010000000023510000000000000014450300736fea .emp .emp))))))) (.node1
    0x720101240100000000165100000000000221886106000fa03a (.node1
    0xd201508c01000000001691000000000000228861050007e05a (.node1
    0x4d009013013202404b02000000001721000000000000001461030005209a (.node1
    0x8d010c26c23804309a02000000001861000000000000001442030009011a (.node1
    0x10e81b456043406d15702000000001a11000000000000710441050013021a (.node1
    0x20d02945e48320a517802000000001c51000000000000001025030015441a (.node1
    0x10320ed5d201000000001ef1000000000000018c42040063281a (.node1
    0x20321686b60100000000237100000000000000184503007f901a .emp .emp) .emp) (.node1
    0x183212c58801000000002141000000000000020c82040059ec1a .emp .emp)) (.node1
    0xc320c365d01000000001d71000000000000220822050074661a (.node1
    0x14321116c801000000002031000000000000000c62030081ca1a (.node1
    0x243218762b010000000024a10000000000000000c502006e321a .emp .emp) .emp) (.node1
    0x1c3215076b0100000000229100000000000021884505008c4e1a .emp .emp))) (.node1
    0x18d022c8ec63208b23a02000000001b4100000000000003144104001e431a (.node1
    0xa320ba72801000000001d11000000000000010822040084251a (.node1
    0x12320fb68901000000001f71000000000000048c42040079e91a (.node1
    0x222a17e58401000000002441000000000000038c65040059711a .emp .emp) .emp) (.node1
    0x68d04e91d5a3213a474020000000021c1000000000000008cc2040041ed1a .emp .emp)) (.node1
    0xe320dc50901000000001e51000000000084308c4207004a071a (.node1
    0x163211864d010000000020810000000000000014620300726b1a .emp .emp) (.node1
    0x1e2815d70001000000002301000000000000000c45030088cf1a .emp .emp)))) (.node1
    0x17c006000000000008601044107001c619a (.node1
    0x14d81e8a8453407a2a002000000001aa1000000000000010841040025029a (.node1
    0x9320af41f01000000001cb100000000008430882207003be49a (.node1
    0x11320f064301000000001f11000000000000020c42040071289a (.node1
    0x212a173792010000000023e1000000000000010c65040091709a .emp .emp) .emp) (.node1
    0x192a1346ef010000000021810000000000000000a2020086ac9a .emp .emp)) (.node1
    0xd2a0d067601000000001de1000000000000000162020077869a (.node1
    0x153c1155de01000000002061000000000000001062030064aa9a .emp .emp) (.node1
    0x1d6e15850f010000000022d100000000000051884505004ace9a .emp .emp))) (.node1
    0x1ce80ac54073402b14f02000000001761000000000000001c61030012839a (.node1
    0xb000be5f101000000001d41000000000000018822040067059a (.node1
    0x125e10744e01000000001fe100000000000031886205003f299a (.node1
    0x232a1845bc010000000024810000000000000000a5020060719a .emp .emp) .emp) (.node1
    0x1b2a13f6a4010000000021f100000000000000010202007d4d9a .emp .emp)) (.node1
    0xf3c0e970a01000000001ec1000000000000010c42040080679a (.node1
    0x5cd049d3e97241274f902000000002111000000000000010c820400496b9a .emp .emp) (.node1
    0x7cd0591215f32164484020000000023510000000000000014450300430f9a .emp .emp))))) (.node1
    0x6d00d405c1b2035016020000000017d100000000000031844205000180da (.node1
    0xad01480282b605200902000000001901000000000000001865030000815a (.node1
    0x12d81d49144b407524402000000001a6100000000000062844105001ee25a (.node1
    0x8ba0ad76801000000001ca100000000000430882206008be45a (.node1
    0x42d03c12090b80f048102000000001f11000000000000020c42040042c85a (.node1
    0x82d05cd3b20b81734eb020000000023e1000000000000010c65040048705a .emp .emp) .emp) (.node1
    0x62d04d12e18b21344b7020000000021810000000000000000a2020046ac5a .emp .emp)) (.node1
    0xcba0c866501000000001da1000000000000038822040075665a (.node1
    0x52d04513854b21144e002000000002051000000000000110c62050047ea5a (.node1
    0x24e818b69c010000000024c10000000000000000e502007c525a .emp .emp) .emp) (.node1
    0x1cb2152507010000000022a1000000000004218845060049ce5a .emp .emp))) (.node1
    0x1ae8234a8c6b408d2a202000000001b61000000000000000861030025235a (.node1
    0x2ad82f91a8ab40be46902000000001d41000000000000018822040041255a (.node1
    0x12b210477301000000001fc100000000000021886205008d495a (.node1
    0x22ec1806e701000000002451000000000000000085020085b15a .emp .emp) .emp) (.node1
    0x1ab213b633010000000021d10000000000000000e202006f2d5a .emp .emp)) (.node1
    0xeb20e151101000000001e8100000000000a308c4206004b275a (.node1
    0x16b211d68f010000000020b1000000000000001c6203007aab5a .emp .emp) (.node1
    0x1eb216154a010000000023310000000000000010450300522f5a .emp .emp)))) (.node1
    0xf9007000000000044221044107002881da (.node1
    0x16d020c5385b608314d02000000001af100000000000003884104001262da (.node1
    0x9b20b657d01000000001cf100000000000e30882206005884da (.node1
    0x11b20f46b401000000001f31000000000000028c4204007f48da (.node1
    0x21a81775af01000000002401000000000000018c6504005ed0da .emp .emp) .emp) (.node1
    0x19ae1385c4010000000021b10000000000000000c20200616cda .emp .emp)) (.node1
    0xdb20da76d01000000001e41000000000004308c4206008c86da (.node1
    0x15b211860d0100000000208100000000000000146203006a6ada .emp .emp) (.node1
    0x1db215d6c001000000002301000000000000000c45030080ceda .emp .emp))) (.node1
    0x1ed026c8f47b609b23c02000000001be10000000000000018c103001e63da (.node1
    0xbb20c162001000000001d6100000000000002082204006cc5da (.node1
    0x13b210b5170100000000200100000000000051886205004be9da (.node1
    0x23a81845fc010000000024810000000000000000a502006871da .emp .emp) .emp) (.node1
    0x1bbc145686010000000022310000000000000001650200798dda .emp .emp)) (.node1
    0xfaa0e974a01000000001ec1000000000000010c4204008867da (.node1
    0x17b212779a01000000002111000000000000010c820400926bda .emp .emp) (.node1
    0x1fa8164645010000000023510000000000000014450300716fda .emp .emp)))))) (.node1
    0xfc01c004010000000016d1000000000004218c61060000007a (.node1
    0x5d00ac28c17202b0a202000000001761000000000000001c61030009a0ba (.node1
    0x272049057010000000018b1000000000000009045040005e13a (.node1
    0x11d01bc8b847206f22d02000000001a3100000000000022844105001d423a (.node1
    0x87209050401000000001b81000000000000000c6103024a843a (.node1
    0x10720ed5f401000000001ef1000000000000018c42040067683a (.node1
    0x207216b66a01000000002391000000000000002045030076103a .emp .emp) .emp) (.node1
    0x5c504c50ad87413042a02000000002161000000000000030c8204003ccc3a .emp .emp)) (.node1
    0xc720c56b101000000001d8100000000000002882204007ee63a (.node1
    0x14721116e801000000002031000000000000000c62030085ca3a (.node1
    0x247218764b010000000024a10000000000000000c5020072323a .emp .emp) .emp) (.node1
    0x1c7215078b010000000022910000000000002188450500908e3a .emp .emp))) (.node1
    0x19d02306b466808c1ac02000000001b51000000000000000461030018a33a (.node1
    0xa7c0ba74801000000001d11000000000000010822040088253a (.node1
    0x126c1044ed01000000001fc1000000000000218862050048893a (.node1
    0x226e1806c701000000002451000000000000000085020081b13a .emp .emp) .emp) (.node1
    0x1a7213b613010000000021d10000000000000000e202006b2d3a .emp .emp)) (.node1
    0xe7c0de5aa01000000001e61000000000006308c4206005e273a (.node1
    0x167211c69e010000000020a100000000000000186203007c8b3a .emp .emp) (.node1
    0x1e7216152a0100000000233100000000000000104503004e2f3a .emp .emp)))) (.node1
    0x3720621f2010000000019b100000000004411044107001981ba (.node1
    0x15d01f4b6c57207d2da02000000001ac1000000000000018841040028e2ba (.node1
    0x9ae0b350f01000000001cd100000000000a30882206004ac4ba (.node1
    0xf1a0f34a401000000001f31000000000000028c4204004548ba (.node1
    0x217217550e010000000023f1000000000000210c6505004ab0ba .emp .emp) .emp) (.node1
    0x1972137757010000000021a10000000000000088a204008a0cba .emp .emp)) (.node1
    0xd720d857a01000000001e31000000000014308c4206005826ba (.node1
    0x15721155fe01000000002061000000000000001062030068aaba .emp .emp) (.node1
    0x1d7215b57d010000000022f10000000000007188450500588eba .emp .emp))) (.node1
    0x1dd025489877209522502000000001bb10000000000000008c103001cc3ba (.node1
    0x2dd03051f4b780c147c02000000001d6100000000000002082204004265ba (.node1
    0x13721085b001000000001fe100000000000031886205005ee9ba (.node1
    0x237a1845dc010000000024810000000000000000a502006471ba .emp .emp) .emp) (.node1
    0x1b721406950100000000220100000000000000012202007b6dba .emp .emp)) (.node1
    0xf720e972a01000000001ec1000000000000010c4204008467ba (.node1
    0x177212777a01000000002111000000000000010c8204008e2bba .emp .emp) (.node1
    0x1f7c1646250100000000235100000000000000144503006d6fba .emp .emp))))) (.node1
    0x1f803c04201000000001821000000000000000c4203000480fa (.node1
    0xbd015c2242ee05708802000000001941000000000000000028020007a17a (.node1
    0x13e81d86cc4f40761b202000000001a71000000000000008841040019027a (.node1
    0x8f20ad78801000000001ca1000000000004308822060090047a (.node1
    0x10fa0f062301000000001f11000000000000020c4204006d287a (.node1
    0x20f2173772010000000023e1000000000000010c6504008d307a .emp .emp) .emp) (.node1
    0x18f21346cf010000000021810000000000000000a2020082ac7a .emp .emp)) (.node1
    0xcfc0cc68601000000001dc1000000000000048822040079867a (.node1
    0x14f21155bd010000000020610000000000000010620300608a7a (.node1
    0x24f218c68d010000000024d100000000000000010502007a727a .emp .emp) .emp) (.node1
    0x1cfa1545a8010000000022b100000000000031884505005dee7a .emp .emp))) (.node1
    0x1bd8240b746f40902dc02000000001b81000000000000000c61030029037a (.node1
    0xaf20be5d001000000001d41000000000000018822040062e57a (.node1
    0x12f210479301000000001fc1000000000000218862050091897a (.node1
    0x22f21834df01000000002471000000000000008885040047d17a .emp .emp) .emp) (.node1
    0x1ae813b653010000000021d10000000000000000e20200732d7a .emp .emp)) (.node1
    0xef20e557f01000000001ea100000000000e308c42060058c77a (.node1
    0x16f2121670010000000020d1000000000000002462030076cb7a .emp .emp) (.node1
    0x1ef216156a010000000023310000000000000010450300564f7a .emp .emp)))) (.node1
    0xfd019cb943de0672e4020000000019e100000000000031044105002981fa (.node1
    0x17d02148905e808522302000000001b1100000000000001144104001ca2fa (.node1
    0x9fa0ba70801000000001d1100000000000001082204008024fa (.node1
    0x11f20f766801000000001f51000000000000038c42040075c8fa (.node1
    0x21fc17a51601000000002421000000000000028c6504004bd0fa .emp .emp) .emp) (.node1
    0x19f21385e4010000000021b10000000000000000c20200656cfa .emp .emp)) (.node1
    0xdf20da78d01000000001e41000000000004308c42060090c6fa (.node1
    0x162811862d0100000000208100000000000000146203006e6afa .emp .emp) (.node1
    0x1df215d6e001000000002301000000000000000c45030084cefa .emp .emp))) (.node1
    0x1fd02807607f20a01d702000000001c21000000000000000425030017c3fa (.node1
    0xbfc0c164001000000001d61000000000000020822040070c5fa (.node1
    0x13f210f5850100000000202100000000000071886205005989fa (.node1
    0x23f218760b010000000024a10000000000000000c502006a31fa .emp .emp) .emp) (.node1
    0x1d7c14f57801000000002281000000000000a18845050057edfa .emp .emp)) (.node1
    0x3fd03b51b8fe40ed46d02000000001ef1000000000000018c4204004167fa (.node1
    0x17f212b59701000000002131000000000000018c8204005bcbfa .emp .emp) (.node1
    0x7fd85a129dff41684a6020000000023710000000000000018450300458ffa .emp .emp)))))))))
noncomputable def hTbl_RRR : NatTbl :=
    (.node1 0x700184c001a00612f020000000015f1000000000004310861060010400e (.node1
    0xb00184fc02600613e020000000015f10000000000043108610600114016 (.node1
    0x3e00b0080100000000162100000000000c3108610600006026 (.node1
    0x24004414408c011050020000000016610000000000000208610400058046 (.node1
    0x43808032810c0200c9020000000016f100000000000000106103000b0086 (.node1
    0x20a03d05701000000001831000000000000118c42050005e106 (.node1
    0x10301ac5b841006b16d02000000001a010000000000004104410500148206 (.node1
    0x20302807bc80a0a01ee02000000001c210000000000000004250300194406 (.node1
    0x100a0ed5be01000000001ef1000000000000018c42040060a806 (.node1
    0x20141686a20100000000237100000000000000184503007d1006 .emp .emp) .emp) (.node1
    0x180012b5a301000000002131000000000000018c8204005d4c06 .emp .emp)) (.node1
    0xc120c164c01000000001d610000000000000208220400724606 (.node1
    0x504044530540c1114c002000000002031000000000000000c620300474a06 (.node1
    0x240a187617010000000024a10000000000000000c502006bb206 .emp .emp) .emp) (.node1
    0x70305413d1c0a1504f3020000000022910000000000002188450500490e06 .emp .emp))) (.node1
    0x60808925101000000001b3100000000000001944104001fc306 (.node1
    0xa060ba71401000000001d11000000000000010822040081a506 (.node1
    0x12120f967201000000001f61000000000000040c420400770906 (.node1
    0x220a17c52101000000002431000000000000030c6504004d1106 .emp .emp) .emp) (.node1
    0x1a0a1385f0010000000021b10000000000000000c2020066ed06 .emp .emp)) (.node1
    0xe0a0da79901000000001e41000000000004308c420600924706 (.node1
    0x16001186390100000000208100000000000000146203006feb06 .emp .emp) (.node1
    0x1e0a15d6ec01000000002301000000000000000c450300864f06 .emp .emp)))) (.node1
    0xc3016c2e030e05b0b702000000001961000000000000000048020009c186 (.node1
    0x14301e89ec50a07a27a02000000001aa10000000000000108410400228286 (.node1
    0x90a0ad79401000000001ca1000000000004308822060091a486 (.node1
    0x110a0f062f01000000001f11000000000000020c4204006ea886 (.node1
    0x210a17377e010000000023e1000000000000010c6504008eb086 .emp .emp) .emp) (.node1
    0x190a1346db010000000021810000000000000000a20200842c86 .emp .emp)) (.node1
    0xd0a0ce66401000000001dd10000000000000001420200754686 (.node1
    0x150a1155c9010000000020610000000000000010620300620a86 (.node1
    0x250a18c699010000000024d100000000000000010502007bf286 .emp .emp) .emp) (.node1
    0x1cc815644b010000000022c100000000000041884505003eee86 .emp .emp))) (.node1
    0x1c3808059870c020165020000000016f10000000000000010610300140386 (.node1
    0xb100be5dc01000000001d410000000000000188220400646586 (.node1
    0x130a10479f01000000001fc10000000000002188620500930986 (.node1
    0x8c3861117230c18445b020000000024810000000000000000a50200403186 .emp .emp) .emp) (.node1
    0x1b0a13d65c010000000021e10000000000000008e20300744d86 .emp .emp)) (.node1
    0xf0a0e767f01000000001eb1000000000000060c42040078a786 (.node1
    0xaae123471010000000020e1000000000000010082040040cb86 .emp .emp) (.node1
    0x1f0816247201000000002341000000000000119045050041af86 .emp .emp))))) (.node1
    0x18a03003d010000000017a100000000000001844205000420c6 (.node1
    0x27e04c139010000000018d1000000000000000865030010e146 (.node1
    0x12301cc96c48a07325a02000000001a510000000000003284410500206246 (.node1
    0x22302b53bc88a0ad4ee02000000001ca1000000000004308822060048a446 (.node1
    0x42d00d0000000000022118c42060042c846 (.node1
    0x209416d674010000000023a10000000000000024450300775046 .emp .emp) .emp) (.node1
    0x188013057401000000002161000000000000030c820400578c46 .emp .emp)) (.node1
    0xc8a0c668e01000000001d9100000000000003082204007a8646 (.node1
    0x148a1116f401000000002031000000000000000c620300874a46 (.node1
    0x250e18848e010000000024b10000000000000008c5030043b246 .emp .emp) .emp) (.node1
    0x1c8a150797010000000022910000000000002188450500920e46 .emp .emp))) (.node1
    0x1a402349f468c08d27c02000000001b61000000000000000861030022a346 (.node1
    0xa8a0bd4df01000000001d31000000000002210822060047c546 (.node1
    0x128a10475f01000000001fc100000000000021886205008ac946 (.node1
    0x228a1806d3010000000024510000000000000000850200833146 .emp .emp) .emp) (.node1
    0x1a8a13b61f010000000021d10000000000000000e202006cad46 .emp .emp)) (.node1
    0xe660e058701000000001e71000000000008308c42060059c746 (.node1
    0x168a11c6aa010000000020a100000000000000186203007e0b46 .emp .emp) (.node1
    0x1e8a1615360100000000233100000000000000104503004faf46 .emp .emp)))) (.node1
    0xe48190a1038c064283020000000019c100000000000021044105002321c6 (.node1
    0x163020459058a08116302000000001ae1000000000000020841040013e2c6 (.node1
    0x9800b251b01000000001cd100000000000a30882206004c64c6 (.node1
    0x11920f46a001000000001f31000000000000028c4204007cc8c6 (.node1
    0x218a17759b01000000002401000000000000018c6504005c50c6 .emp .emp) .emp) (.node1
    0x66384e11a998c138469020000000021b10000000000000000c20200412cc6 .emp .emp)) (.node1
    0x36403693e0d8c0da4f702000000001e41000000000004308c4206004946c6 (.node1
    0x158a117606010000000020710000000000001190620500698ac6 .emp .emp) (.node1
    0x76305752cde4415d4b202000000002301000000000000000c450300464ec6 .emp .emp))) (.node1
    0x1e3026494c78a09925202000000001bd1000000000000000cc103001fe3c6 (.node1
    0xb8a0c160c01000000001d6100000000000002082204006a45c6 (.node1
    0x138a10958d01000000001ff100000000000041886205005a89c6 (.node1
    0x238a1845e8010000000024810000000000000000a5020065f1c6 .emp .emp) .emp) (.node1
    0x1b8a14366f01000000002221000000000000000145020076adc6 .emp .emp)) (.node1
    0xf8a0e973601000000001ec1000000000000010c42040085e7c6 (.node1
    0x178a12778601000000002111000000000000010c8204008fcbc6 .emp .emp) (.node1
    0x1f8a1646310100000000235100000000000000144503006eefc6 .emp .emp)))))) (.node1
    0x3300602a40bc0180a8020000000016a100000000000003086104000a0066 (.node1
    0x1500270600100000000174100000000000000186103000680a6 (.node1
    0x94011425024c045093020000000018710000000000000020420300088126 (.node1
    0x11301bc81c44a06f20602000000001a3100000000000022844105001ac226 (.node1
    0x213029c55084a0a715302000000001c61000000000000001c25030012c426 (.node1
    0x10460ed5e001000000001ef1000000000000018c42040064e826 (.node1
    0x204a16969301000000002381000000000000001c4503007b3026 .emp .emp) .emp) (.node1
    0x184a12c59401000000002141000000000000020c8204005b6c26 .emp .emp)) (.node1
    0xc4a0c569d01000000001d8100000000000002882204007c6626 (.node1
    0x14421116d401000000002031000000000000000c620300834a26 (.node1
    0x244a187637010000000024a10000000000000000c502006fb226 .emp .emp) .emp) (.node1
    0x1c541507770100000000229100000000000021884505008dce26 .emp .emp))) (.node1
    0x194023061c64c08c18602000000001b510000000000000004610300162326 (.node1
    0xa840ba73401000000001d11000000000000010822040085a526 (.node1
    0x124a0fd68901000000001f81000000000000002862030079e926 (.node1
    0x89386012fe24c1804be020000000024510000000000000000850200473126 .emp .emp) .emp) (.node1
    0x69304ed1edb0013b47a020000000021d10000000000000000e20200424d26 .emp .emp)) (.node1
    0xd6c0dd59601000000001e61000000000006308c4206005ba726 (.node1
    0x593046924564a11a49002000000002091000000000000011462040043eb26 .emp .emp) (.node1
    0x1e4a16075401000000002321000000000000110c45050089af26 .emp .emp)))) (.node1
    0xd301806583380601950200000000199100000000000011044105001721a6 (.node1
    0x15901f4ad454c07d2b402000000001ac100000000000001884104002662a6 (.node1
    0x7cb0b144b01000000001cc100000000000830882206003ee4a6 (.node1
    0x114a0f064f01000000001f11000000000000020c42040072a8a6 (.node1
    0x215417379e010000000023e1000000000000010c65040092f0a6 .emp .emp) .emp) (.node1
    0x19541346fb010000000021810000000000000000a20200882ca6 .emp .emp)) (.node1
    0xd4a0d268501000000001df100000000000000018202007966a6 (.node1
    0x154a1155ea010000000020610000000000000010620300662aa6 .emp .emp) (.node1
    0x1d4015751b010000000022d100000000000051884505004c6ea6 .emp .emp))) (.node1
    0x1d9025480074c0951ff02000000001bb10000000000000008c103001a43a6 (.node1
    0xb4a0be5fd01000000001d4100000000000001882204006885a6 (.node1
    0x135210859c01000000001fe100000000000031886205005c69a6 (.node1
    0x233a1845c8010000000024810000000000000000a5020061f1a6 .emp .emp) .emp) (.node1
    0x1b4213f6b0010000000021f100000000000000010202007ecda6 .emp .emp)) (.node1
    0xf4a0e971601000000001ec1000000000000010c42040081e7a6 (.node1
    0x174a12776601000000002111000000000000010c8204008baba6 .emp .emp) (.node1
    0x1f4a1646110100000000235100000000000000144503006aefa6 .emp .emp))))) (.node1
    0x7300dc0401ca03700f020000000017e100000000000061844205000100e6 (.node1
    0x2be05311a0100000000191100000000000000000601000ee166 (.node1
    0x13401d86344cc07618c02000000001a710000000000000088410400168266 (.node1
    0x8ca0ad77401000000001ca100000000000430882206008d6466 (.node1
    0x10ca0f060f01000000001f11000000000000020c4204006aa866 (.node1
    0x20ca17375e010000000023e1000000000000010c6504008ab066 .emp .emp) .emp) (.node1
    0x18d21346bb010000000021810000000000000000a20200802c66 .emp .emp)) (.node1
    0xcca0ca66f01000000001db1000000000000040822040076a666 (.node1
    0x533045517958011545d020000000020610000000000000010620300404a66 (.node1
    0x24b218b6a8010000000024c10000000000000000e502007dd266 .emp .emp) .emp) (.node1
    0x7330551155cc6154454020000000022b100000000000031884505003fae66 .emp .emp))) (.node1
    0x1b30240adc6ca0902b602000000001b81000000000000000c610300268366 (.node1
    0xac20be5bc01000000001d410000000000000188220400606566 (.node1
    0x12fc10477f01000000001fc100000000000021886205008ec966 (.node1
    0x22ca1806f3010000000024510000000000000000850200873166 .emp .emp) .emp) (.node1
    0x1aca13b63f010000000021d10000000000000000e2020070ad66 .emp .emp)) (.node1
    0x3b3038d0a4ece0e342802000000001e9100000000000c308c4206003ca766 (.node1
    0x16ec120494010000000020c10000000000000020620300442b66 .emp .emp) (.node1
    0x1eca16155601000000002331000000000000001045030053cf66 .emp .emp)))) (.node1
    0xf3819caf83cc0672bd020000000019e100000000000031044105002701e6 (.node1
    0x17402147f85cc0851fd02000000001b1100000000000001144104001a22e6 (.node1
    0x9ca0b867d01000000001d0100000000000006082204007864e6 (.node1
    0x11ca0f569101000000001f41000000000000030c4204007ae8e6 (.node1
    0x21d217858c01000000002411000000000000020c6504005a70e6 .emp .emp) .emp) (.node1
    0x19ca1385d0010000000021b10000000000000000c2020062ece6 .emp .emp)) (.node1
    0xdc20da77901000000001e41000000000004308c4206008e06e6 (.node1
    0x15ca1186190100000000208100000000000000146203006beae6 .emp .emp) (.node1
    0x1dca15d6cc01000000002301000000000000000c450300824ee6 .emp .emp))) (.node1
    0x11a027888046609e21f02000000001c0100000000000001162304001c63e6 (.node1
    0xbca0c162c01000000001d6100000000000002082204006e45e6 (.node1
    0x13d210d5220100000000201100000000000061886205004d29e6 (.node1
    0x23ca18660401000000002491000000000000008ca504006951e6 .emp .emp) .emp) (.node1
    0x1bca14968101000000002251000000000000002845030078ede6 .emp .emp)) (.node1
    0xfc40eb75101000000001ee1000000000002210c4206008947e6 (.node1
    0x17ca1277a601000000002111000000000000010c82040093ebe6 .emp .emp) (.node1
    0x1fca16465101000000002351000000000000001445030072efe6 .emp .emp))))))) (.node1
    0x1b003436406600d0d80200000000163100000000000001886104000c0036 (.node1
    0x2b80501b40ac01406c020000000016810000000000000288610400076056 (.node1
    0x4b009011012a02404302000000001721000000000000001461030004a096 (.node1
    0x24a04008c01000000001851000000000000011042040007e116 (.node1
    0x10c81b454042c06d14f02000000001a110000000000007104410500128216 (.node1
    0x20b02945c482a0a517002000000001c51000000000000001025030014c416 (.node1
    0x102a0ed5ce01000000001ef1000000000000018c42040062a816 (.node1
    0x202a1686b20100000000237100000000000000184503007f1016 .emp .emp) .emp) (.node1
    0x60b04b112983012c44902000000002141000000000000020c8204003ecc16 .emp .emp)) (.node1
    0xc2a0c365901000000001d71000000000000220822050073e616 (.node1
    0x142a1116c401000000002031000000000000000c620300814a16 (.node1
    0x2422187627010000000024a10000000000000000c502006db216 .emp .emp) .emp) (.node1
    0x1c201507670100000000229100000000000021884505008bce16 .emp .emp))) (.node1
    0x18b02249c062a08926f02000000001b31000000000000019441040021c316 (.node1
    0xa200ba72401000000001d11000000000000010822040083a516 (.node1
    0x122a0fb68501000000001f71000000000000048c420400796916 (.node1
    0x223217e58001000000002441000000000000038c65040058f116 .emp .emp) .emp) (.node1
    0x69501000000000000000884c2040042cd16 .emp .emp)) (.node1
    0x38b0371084e2a0dc42002000000001e51000000000084308c4207003c0716 (.node1
    0x162a11864901000000002081000000000000001462030071eb16 .emp .emp) (.node1
    0x1e2a15d6fc01000000002301000000000000000c450300884f16 .emp .emp)))) (.node1
    0xcb017c41032e05f1030200000000198100000000000000000901000d6196 (.node1
    0x14b81e8a6452c07a29802000000001aa10000000000000108410400248296 (.node1
    0x92a0ad7a401000000001ca1000000000004308822060093a496 (.node1
    0x112a0f063f01000000001f11000000000000020c42040070a896 (.node1
    0x213217378e010000000023e1000000000000010c65040090f096 .emp .emp) .emp) (.node1
    0x19321346eb010000000021810000000000000000a20200862c96 .emp .emp)) (.node1
    0xd320d067201000000001de10000000000000001620200770696 (.node1
    0x152a1155d9010000000020610000000000000010620300640a96 (.node1
    0x252018e66c010000000024e10000000000000001250200765296 .emp .emp) .emp) (.node1
    0x1d2a155595010000000022c100000000000041884505005b8e96 .emp .emp))) (.node1
    0x1cc00ac52072c02b14702000000001761000000000000001c610300120396 (.node1
    0xb2a0be5ed01000000001d410000000000000188220400668596 (.node1
    0x132a10650b01000000001fd100000000000421886206004a4996 (.node1
    0x23321845b8010000000024810000000000000000a502005ff196 .emp .emp) .emp) (.node1
    0x1b3213f6a0010000000021f100000000000000010202007ccd96 .emp .emp)) (.node1
    0xf2a0e970601000000001ec1000000000000010c4204007fe796 (.node1
    0x17301274f201000000002111000000000000010c82040048eb96 .emp .emp) (.node1
    0x1f2416447e010000000023510000000000000014450300428f96 .emp .emp))))) (.node1
    0x6b00cc01c1aa033006020000000017c100000000000421844206000040d6 (.node1
    0xac01400802ac05001f020000000018f1000000000000000c650300022156 (.node1
    0x12b01d48f44ae07523c02000000001a6100000000000062844105001e6256 (.node1
    0x8a20ad76401000000001ca100000000000430882206008b6456 (.node1
    0x42b03c11ed1600f047a02000000001f11000000000000020c420400424856 (.node1
    0x20aa17157b010000000023d1000000000000050c650400585056 .emp .emp) .emp) (.node1
    0x62b84d12c58ac1344b0020000000021810000000000000000a20200462c56 .emp .emp)) (.node1
    0xcaa0c866101000000001da1000000000000038822040074e656 (.node1
    0x93c138d38d27c271271a4f84e44e203001121620402000000000000080c62040048ca56 (.node1
    0x92b062d2ae4a618b4aa020000000024c10000000000000000e5020045d256 .emp .emp) .emp) (.node1
    0x1d2e15141e010000000022a100000000000421884506003bce56 .emp .emp))) (.node1
    0x1ac8234a6c6ac08d29a02000000001b61000000000000000861030024a356 (.node1
    0x2ab02f918caaa0be46202000000001d41000000000000018822040040a556 (.node1
    0x12aa10476f01000000001fc100000000000021886205008cc956 (.node1
    0x22a21806e3010000000024510000000000000000850200853156 .emp .emp) .emp) (.node1
    0x1aaa13b62f010000000021d10000000000000000e202006ead56 .emp .emp)) (.node1
    0xecc0e242401000000001e8100000000000a308c4206003c4756 (.node1
    0x168611e68b010000000020b1000000000000001c6203007a2b56 .emp .emp) (.node1
    0x1ea216154601000000002331000000000000001045030051af56 .emp .emp)))) (.node1
    0xec8190a8c3ac0642a2020000000019c100000000000021044105002521d6 (.node1
    0x59608214601000000001af1000000000000038841040011e2d6 (.node1
    0x9aa0b457501000000001ce100000000000c308822060057a4d6 (.node1
    0x11a20f46b001000000001f31000000000000028c4204007ec8d6 (.node1
    0x21aa1775ab01000000002401000000000000018c6504005e50d6 .emp .emp) .emp) (.node1
    0x19b21385c0010000000021b10000000000000000c2020060ecd6 .emp .emp)) (.node1
    0xdaa0da76901000000001e41000000000004308c4206008c06d6 (.node1
    0x56b04612355aa11848c020000000020810000000000000014620300438ad6 .emp .emp) (.node1
    0x1daa15d6bc01000000002301000000000000000c450300804ed6 .emp .emp))) (.node1
    0x79609a23501000000001be10000000000000018c103001de3d6 (.node1
    0xbaa0c161c01000000001d6100000000000002082204006c45d6 (.node1
    0x13aa10b5130100000000200100000000000051886205004b69d6 (.node1
    0x23aa1845f8010000000024810000000000000000a5020067f1d6 .emp .emp) .emp) (.node1
    0x1baa145682010000000022310000000000000001650200790dd6 .emp .emp)) (.node1
    0xfb20e974601000000001ec1000000000000010c42040087e7d6 (.node1
    0x17aa12779601000000002111000000000000010c82040091ebd6 .emp .emp) (.node1
    0x1faa16464101000000002351000000000000001445030070efd6 .emp .emp)))))) (.node1
    0x3b806c4ec0ec01b13a020000000016c1000000000000218c610500110076 (.node1
    0x16802b09c01000000001761000000000000001c6103000920b6 (.node1
    0x9b011c0e826604703902000000001891000000000000000045020003c136 (.node1
    0x11b01bc89846a06f22502000000001a3100000000000022844105001cc236 (.node1
    0x86a09050001000000001b81000000000000000c6103004a0436 (.node1
    0x106a0ed5f001000000001ef1000000000000018c42040066e836 (.node1
    0x206a16b666010000000023910000000000000020450300759036 .emp .emp) .emp) (.node1
    0x186a12e51a01000000002151000000000000028c8204004c4c36 .emp .emp)) (.node1
    0xc6a0c56ad01000000001d8100000000000002882204007e6636 (.node1
    0x146a1116e401000000002031000000000000000c620300854a36 (.node1
    0x246a187647010000000024a10000000000000000c5020071b236 .emp .emp) .emp) (.node1
    0x1c641507870100000000229100000000000021884505008fee36 .emp .emp))) (.node1
    0x19f823069466c08c1a402000000001b510000000000000004610300182336 (.node1
    0xa6a0ba74401000000001d11000000000000010822040087a536 (.node1
    0x49b841139926c1044e502000000001fc10000000000002188620500480936 (.node1
    0x22721806c3010000000024510000000000000000850200813136 .emp .emp) .emp) (.node1
    0x1a6a13b60f010000000021d10000000000000000e202006aad36 .emp .emp)) (.node1
    0xe6a0de5a601000000001e61000000000006308c4206005da736 (.node1
    0x147011b69a010000000020a100000000000000186203007c0b36 .emp .emp) (.node1
    0x79c05850fde6c16143e0200000000233100000000000000104503003e2f36 .emp .emp)))) (.node1
    0xdb01806d43660601b40200000000199100000000000011044105001921b6 (.node1
    0x15b01f4b4c56a07d2d202000000001ac100000000000001884104002862b6 (.node1
    0x96a0b059501000000001cc100000000000830882206005b84b6 (.node1
    0x116a0f265c01000000001f21000000000000220c4205007448b6 (.node1
    0x216a17550a010000000023f1000000000000210c6505004a30b6 .emp .emp) .emp) (.node1
    0x196a137753010000000021a10000000000000088a20400898cb6 .emp .emp)) (.node1
    0xd680d75b301000000001e21000000000000308c4206005f46b6 (.node1
    0x156a1155fa010000000020610000000000000010620300682ab6 .emp .emp) (.node1
    0x1d6a159575010000000022e1000000000000618845050057aeb6 .emp .emp))) (.node1
    0x1db025487876a09521d02000000001bb10000000000000008c103001c43b6 (.node1
    0xb6a0c060901000000001d51000000000002318822060069e5b6 (.node1
    0x13621085ac01000000001fe100000000000031886205005e69b6 (.node1
    0x236a1845d8010000000024810000000000000000a5020063f1b6 .emp .emp) .emp) (.node1
    0x1b6a1406910100000000220100000000000000012202007aedb6 .emp .emp)) (.node1
    0xf6a0e972601000000001ec1000000000000010c42040083e7b6 (.node1
    0x176a12777601000000002111000000000000010c8204008dabb6 .emp .emp) (.node1
    0x1f6a1646210100000000235100000000000000144503006cefb6 .emp .emp))))) (.node1
    0x1ea03b1240100000000181100000000000011084205000fa0f6 (.node1
    0xbb015c2082ea057081020000000019410000000000000000280200072176 (.node1
    0x13c81d86ac4ec0761aa02000000001a710000000000000088410400188276 (.node1
    0x8f00ad78401000000001ca100000000000430882206008f6476 (.node1
    0x10ea0f061f01000000001f11000000000000020c4204006ca876 (.node1
    0x20ea17376e010000000023e1000000000000010c6504008cb076 .emp .emp) .emp) (.node1
    0x18da1346cb010000000021810000000000000000a20200822c76 .emp .emp)) (.node1
    0xcea0cc68201000000001dc10000000000000488220400790676 (.node1
    0x14ea1155b9010000000020610000000000000010620300600a76 (.node1
    0x24a818d4a1010000000024d10000000000000001050200451276 .emp .emp) .emp) (.node1
    0x1cd21545a4010000000022b100000000000031884505005d6e76 .emp .emp))) (.node1
    0x1bb8240b546ec0902d402000000001b81000000000000000c610300288376 (.node1
    0xaea0be5cc01000000001d410000000000000188220400626576 (.node1
    0x12ea10478f01000000001fc10000000000002188620500910976 (.node1
    0x22ea180703010000000024510000000000000000850200893176 .emp .emp) .emp) (.node1
    0x1aea13b64f010000000021d10000000000000000e2020072ad76 .emp .emp)) (.node1
    0x3a18399120eec0e544702000000001ea100000000000e308c4206003ea776 (.node1
    0x5bb04852616ee121497020000000020d10000000000000024620300446b76 .emp .emp) (.node1
    0x1eea16156601000000002331000000000000001045030055cf76 .emp .emp)))) (.node1
    0xfb819cb743ec0672dc020000000019e100000000000031044105002901f6 (.node1
    0x17f82148705ec08521b02000000001b1100000000000001144104001c22f6 (.node1
    0xa120ba70401000000001d1100000000000001082204007fa4f6 (.node1
    0x11ea0f766401000000001f51000000000000038c4204007548f6 (.node1
    0x21ea17a51201000000002421000000000000028c6504004b50f6 .emp .emp) .emp) (.node1
    0x19e21385e0010000000021b10000000000000000c2020064ecf6 .emp .emp)) (.node1
    0xdea0da78901000000001e41000000000004308c4206009026f6 (.node1
    0x15ea1186290100000000208100000000000000146203006deaf6 .emp .emp) (.node1
    0x1dea15d6dc01000000002301000000000000000c450300844ef6 .emp .emp))) (.node1
    0x1fb02807407ea0a01cf02000000001c2100000000000000042503001743f6 (.node1
    0xbea0c163c01000000001d6100000000000002082204007045f6 (.node1
    0x13ea10f5810100000000202100000000000071886205005909f6 (.node1
    0x8fc061d2263ec187488020000000024a10000000000000000c502004351f6 .emp .emp) .emp) (.node1
    0x8dd81200000000000002008450500648df6 .emp .emp)) (.node1
    0xff00ed46601000000001ef1000000000000018c42040040e7f6 (.node1
    0x5fc04ad14d7ec12b45202000000002131000000000000018c8204003f8bf6 .emp .emp) (.node1
    0x1fea16665e010000000023610000000000000114450400748ff6 .emp .emp)))))))) (.node1
    0xf002805c03a00a01602000000001611000000000006310861060001801e (.node1
    0x17003432005a00d0c70200000000163100000000000001886104000ae02e (.node1
    0x28005017c09c01405e02000000001681000000000000028861040006604e (.node1
    0x47008036c11a0200da020000000016f100000000000000106103000c208e (.node1
    0x8800fc19821c03f06502000000001841000000000000001042030006e10e (.node1
    0x10701ac5f440406b17c02000000001a01000000000000410441050015820e (.node1
    0x8180a516201000000001c51000000000000001025030013c40e (.node1
    0x101a0ed5c601000000001ef1000000000000018c42040061a80e (.node1
    0x201a1686aa0100000000237100000000000000184503007e100e .emp .emp) .emp) (.node1
    0x181a12b5ab01000000002131000000000000018c8204005e4c0e .emp .emp)) (.node1
    0xc1a0c165401000000001d61000000000000020822040073460e (.node1
    0x141a1116bc01000000002031000000000000000c620300804a0e (.node1
    0x241a18761f010000000024a10000000000000000c502006cb20e .emp .emp) .emp) (.node1
    0x1c1a15075f0100000000229100000000000021884505008ace0e .emp .emp))) (.node1
    0x187022498061a08925f02000000001b31000000000000019441040020c30e (.node1
    0xa1a0ba71c01000000001d11000000000000010822040082a50e (.node1
    0x121a0f967a01000000001f61000000000000040c42040078090e (.node1
    0x221017c57401000000002431000000000000030c65040057910e .emp .emp) .emp) (.node1
    0x1a1a1385f8010000000021b10000000000000000c2020067ed0e .emp .emp)) (.node1
    0xe1a0da7a101000000001e41000000000004308c42060093470e (.node1
    0x161a11864101000000002081000000000000001462030070eb0e .emp .emp) (.node1
    0x1e1a15d6f401000000002301000000000000000c450300874f0e .emp .emp)))) (.node1
    0xc7017426031a05d097020000000019710000000000000000a8020008c18e (.node1
    0x14781e8a2851c07a28902000000001aa1000000000000010841040023828e (.node1
    0x9220ad79c01000000001ca1000000000004308822060092a48e (.node1
    0x111a0f063701000000001f11000000000000020c4204006fa88e (.node1
    0x211a173786010000000023e1000000000000010c6504008fd08e .emp .emp) .emp) (.node1
    0x19121346e3010000000021810000000000000000a20200852c8e .emp .emp)) (.node1
    0xd100ce66c01000000001dd1000000000000000142020076468e (.node1
    0x15121155d1010000000020610000000000000010620300630a8e (.node1
    0x251a18e664010000000024e1000000000000000125020075528e .emp .emp) .emp) (.node1
    0x1d1a15558d010000000022c100000000000041884505005a8e8e .emp .emp))) (.node1
    0x1c880805d471c020174020000000016f1000000000000001061030015038e (.node1
    0xb1a0be5e501000000001d41000000000000018822040065858e (.node1
    0x139e10541e01000000001fd100000000000421886206003bc98e (.node1
    0x8c786111aa31c184469020000000024810000000000000000a5020041318e .emp .emp) .emp) (.node1
    0x6c704fd2adb1613f4aa020000000021f1000000000000000102020045cd8e .emp .emp)) (.node1
    0xf200e94d301000000001ec1000000000000010c42040046e78e (.node1
    0x171a12557b01000000002101000000000000050c820400584b8e .emp .emp) (.node1
    0x1f1a163606010000000023410000000000001190450500698f8e .emp .emp))))) (.node1
    0x6700c44e019a031137020000000017b1000000000000218442050010c0ce (.node1
    0x27a04f012010000000018f1000000000000000c65030001214e (.node1
    0x12781cc9a849c07326902000000001a51000000000000328441050021624e (.node1
    0x8c20ad75c01000000001ca100000000000430882206008a644e (.node1
    0x109a0ef60401000000001f01000000000002318c42060069484e (.node1
    0x1b7e16f471010000000023b1000000000000010065040040d04e .emp .emp) .emp) (.node1
    0x18a213258001000000002171000000000000038c82040058ec4e .emp .emp)) (.node1
    0xc9a0c669601000000001d9100000000000003082204007b864e (.node1
    0x149a1116fc01000000002031000000000000000c620300884a4e (.node1
    0x249a18965c010000000024b10000000000000008c5030074524e .emp .emp) .emp) (.node1
    0x1c9a15079f010000000022910000000000002188450500930e4e .emp .emp))) (.node1
    0x1a70234a3068408d28b02000000001b61000000000000000861030023a34e (.node1
    0xa9a0bd75701000000001d3100000000000221082206008a054e (.node1
    0x129010476701000000001fc100000000000021886205008bc94e (.node1
    0x229a1806db01000000002451000000000000000085020084314e .emp .emp) .emp) (.node1
    0x1a9213b627010000000021d10000000000000000e202006dad4e .emp .emp)) (.node1
    0xe9a0df58f01000000001e71000000000008308c4206005ac74e (.node1
    0x169a11c6b2010000000020a100000000000000186203007f0b4e .emp .emp) (.node1
    0x1e9a16153e01000000002331000000000000001045030050af4e .emp .emp)))) (.node1
    0xe80190a4c39c064292020000000019c100000000000021044105002421ce (.node1
    0x16702045cc59e08117202000000001ae1000000000000020841040014e2ce (.node1
    0x9a20b452201000000001ce100000000000c30882206004d24ce (.node1
    0x11820f46a801000000001f31000000000000028c4204007dc8ce (.node1
    0x21901775a301000000002401000000000000018c6504005d50ce .emp .emp) .emp) (.node1
    0x19a21385b8010000000021b10000000000000000c202005fecce .emp .emp)) (.node1
    0xd9a0da76101000000001e41000000000004308c4206008b06ce (.node1
    0x159411847e010000000020810000000000000014620300428ace .emp .emp) (.node1
    0x7680575305d9c15d4c002000000002301000000000000000c450300474ece .emp .emp))) (.node1
    0x1e7026498879e09926102000000001bd1000000000000000cc1030020e3ce (.node1
    0xb9a0c161401000000001d6100000000000002082204006b45ce (.node1
    0x139a10959501000000001ff100000000000041886205005b89ce (.node1
    0x239a1845f0010000000024810000000000000000a5020066f1ce .emp .emp) .emp) (.node1
    0x1b9a14367701000000002221000000000000000145020077adce .emp .emp)) (.node1
    0xf9a0e973e01000000001ec1000000000000010c42040086e7ce (.node1
    0x17a212778e01000000002111000000000000010c82040090ebce .emp .emp) (.node1
    0x1f901646390100000000235100000000000000144503006fefce .emp .emp)))))) (.node1
    0x38006c4b40dc01b12c020000000016c1000000000000218c61050010006e (.node1
    0x58009c1bc15c02706e0200000000174100000000000000186103000780ae (.node1
    0x97011c0ac25a04702a02000000001891000000000000000045020002c12e (.node1
    0x11701bc85c45a06f21602000000001a3100000000000022844105001bc22e (.node1
    0x8580a942701000000001c8100000000000000006103003c642e (.node1
    0x105a0ed5e801000000001ef1000000000000018c42040065e82e (.node1
    0x207c16c49401000000002391000000000000002045030044302e .emp .emp) .emp) (.node1
    0x185a12e51201000000002151000000000000028c8204004b4c2e .emp .emp)) (.node1
    0xc5a0c56a501000000001d8100000000000002882204007d662e (.node1
    0x145a1116dc01000000002031000000000000000c620300844a2e (.node1
    0x245a18763f010000000024a10000000000000000c5020070b22e .emp .emp) .emp) (.node1
    0x1c8c15077f0100000000229100000000000021884505008ece2e .emp .emp))) (.node1
    0x197023065864808c19502000000001b51000000000000000461030017232e (.node1
    0xa520ba73c01000000001d11000000000000010822040086a52e (.node1
    0x67980e0000000000000200862050064892e (.node1
    0x22621806bb01000000002451000000000000000085020080312e .emp .emp) .emp) (.node1
    0x69804ed225a5c13b488020000000021d10000000000000000e20200434d2e .emp .emp)) (.node1
    0xe640de59e01000000001e61000000000006308c4206005ca72e (.node1
    0x165a11a65e010000000020910000000000000114620400748b2e .emp .emp) (.node1
    0x79705850c5f101614300200000000233100000000000000104503003d2f2e .emp .emp)))) (.node1
    0xdb818069435c0601a40200000000199100000000000011044105001821ae (.node1
    0x15701f4b1055a07d2c302000000001ac100000000000001884104002762ae (.node1
    0x95a0b058d01000000001cc100000000000830882206005a84ae (.node1
    0x11de0f148e01000000001f21000000000000220c42050043a8ae (.node1
    0x215a1737a6010000000023e1000000000000010c65040093f0ae .emp .emp) .emp) (.node1
    0x195a134703010000000021810000000000000000a20200892cae .emp .emp)) (.node1
    0xd5a0d467d01000000001e010000000000000001e202007866ae (.node1
    0x155a1155f2010000000020610000000000000010620300672aae .emp .emp) (.node1
    0x1d62159522010000000022e100000000000061884505004d2eae .emp .emp))) (.node1
    0x1d7025483c75a09520e02000000001bb10000000000000008c103001b43ae (.node1
    0xb540bf60101000000001d51000000000002318822060068e5ae (.node1
    0x13421085a401000000001fe100000000000031886205005d69ae (.node1
    0x235a1845d0010000000024810000000000000000a5020062f1ae .emp .emp) .emp) (.node1
    0x1b181414a1010000000022010000000000000001220200450dae .emp .emp)) (.node1
    0xf5a0e971e01000000001ec1000000000000010c42040082e7ae (.node1
    0x175a12776e01000000002111000000000000010c8204008cabae .emp .emp) (.node1
    0x1f5a1646190100000000235100000000000000144503006befae .emp .emp))))) (.node1
    0x7700e03b81da0380ed020000000017f100000000000000084203000b60ee (.node1
    0xb701584982da0561250200000000193100000000000000044603000fc16e (.node1
    0x13701d86704c407619b02000000001a71000000000000008841040017826e (.node1
    0x8d00ad77c01000000001ca100000000000430882206008e646e (.node1
    0x10da0f061701000000001f11000000000000020c4204006ba86e (.node1
    0x20da173766010000000023e1000000000000010c6504008bb06e .emp .emp) .emp) (.node1
    0x18e21346c3010000000021810000000000000000a20200812c6e .emp .emp)) (.node1
    0xcda0ca67701000000001db1000000000000040822040077a66e (.node1
    0x53804551b14dc11546b020000000020610000000000000010620300414a6e (.node1
    0x24d218b6b0010000000024c10000000000000000e502007ed26e .emp .emp) .emp) (.node1
    0x1ce215459c010000000022b100000000000031884505005c6e6e .emp .emp))) (.node1
    0x1b78240b186dc0902c502000000001b81000000000000000c61030027836e (.node1
    0xad60be5c401000000001d41000000000000018822040061656e (.node1
    0x12d410478701000000001fc100000000000021886205008fe96e (.node1
    0x22e41806fb01000000002451000000000000000085020088316e .emp .emp) .emp) (.node1
    0x1ada13b647010000000021d10000000000000000e2020071ad6e .emp .emp)) (.node1
    0xee40e352401000000001e9100000000000c308c4206004d676e (.node1
    0x16da11f666010000000020c10000000000000020620300758b6e .emp .emp) (.node1
    0x1eda16155e01000000002331000000000000001045030054cf6e .emp .emp)))) (.node1
    0x3c60672cd010000000019e100000000000031044105002801ee (.node1
    0x17702148345c808520c02000000001b1100000000000001144104001b22ee (.node1
    0x27702e93409da0ba4cf02000000001d11000000000000010822040046a4ee (.node1
    0x11da0f569901000000001f41000000000000030c4204007be8ee (.node1
    0x21da17859401000000002411000000000000020c6504005b70ee .emp .emp) .emp) (.node1
    0x19da1385d8010000000021b10000000000000000c2020063ecee .emp .emp)) (.node1
    0xdda0da78101000000001e41000000000004308c4206008f06ee (.node1
    0x15da1186210100000000208100000000000000146203006ceaee .emp .emp) (.node1
    0x1dd215d6d401000000002301000000000000000c450300834eee .emp .emp))) (.node1
    0x1fd02807047dc0a01c002000000001c2100000000000000042503001643ee (.node1
    0xbe40c163401000000001d6100000000000002082204006f45ee (.node1
    0x13da10d57501000000002011000000000000618862050057a9ee (.node1
    0x8f7061d1ee49018747a020000000024a10000000000000000c502004251ee .emp .emp) .emp) (.node1
    0x1bda14968901000000002251000000000000002845030079edee .emp .emp)) (.node1
    0xfda0ec75901000000001ee1000000000002210c4206008a47ee (.node1
    0x17da12950a01000000002121000000000000210c8205004a2bee .emp .emp) (.node1
    0x7f70599245fda16649002000000002361000000000000011445040043efee .emp .emp))))))) (.node1
    0x8001104201000000001661000000000000020861040004803e (.node1
    0x2f006026c0c001809a020000000016a1000000000000030861040009005e (.node1
    0x4f009014c13602405202000000001721000000000000001461030005a09e (.node1
    0x2400430a101000000001861000000000000001442030009811e (.node1
    0x3a206e27101000000001a21000000000000028441050021e21e (.node1
    0x20f029460483a0a518002000000001c51000000000000001025030015c41e (.node1
    0x103a0ed5d601000000001ef1000000000000018c42040063a81e (.node1
    0x201616a68b01000000002381000000000000001c4503007a301e .emp .emp) .emp) (.node1
    0x184212c58c01000000002141000000000000020c8204005a6c1e .emp .emp)) (.node1
    0xc3a0c54a501000000001d81000000000000028822040045661e (.node1
    0x143a1116cc01000000002031000000000000000c620300824a1e (.node1
    0x243a18762f010000000024a10000000000000000c502006eb21e .emp .emp) .emp) (.node1
    0x1c3a15076f0100000000229100000000000021884505008cce1e .emp .emp))) (.node1
    0x18f022c90c63a08b24202000000001b4100000000000003144104001ec31e (.node1
    0xa420ba72c01000000001d11000000000000010822040084a51e (.node1
    0x123a0fd68101000000001f81000000000000002862030078e91e (.node1
    0x88f86012c623c1804b002000000002451000000000000000085020046311e .emp .emp) .emp) (.node1
    0x1a3a13a604010000000021c1000000000000008cc20400694d1e .emp .emp)) (.node1
    0xe3a0dc50d01000000001e51000000000084308c4207004a871e (.node1
    0x163a11865101000000002081000000000000001462030072eb1e .emp .emp) (.node1
    0xe04138d38dc0c271271b8184e44e2030015e1823102000000000000080c45040048cf1e .emp .emp)))) (.node1
    0xd0018061c33c06018602000000001991000000000000110441050016219e (.node1
    0x14f01e8aa452607a2a802000000001aa1000000000000010841040025829e (.node1
    0x93a0af50801000000001cb1000000000084308822070049e49e (.node1
    0x113a0f064701000000001f11000000000000020c42040071a89e (.node1
    0x213a173796010000000023e1000000000000010c65040091f09e .emp .emp) .emp) (.node1
    0x193a1346f3010000000021810000000000000000a20200872c9e .emp .emp)) (.node1
    0xd3a0d067a01000000001de1000000000000000162020078069e (.node1
    0x153a1155e2010000000020610000000000000010620300652a9e .emp .emp) (.node1
    0x1d3a157513010000000022d100000000000051884505004b6e9e .emp .emp))) (.node1
    0x1d080ac56073c02b15702000000001761000000000000001c61030013039e (.node1
    0xb420be5f501000000001d41000000000000018822040067859e (.node1
    0x4cf042115533610845402000000001fe100000000000031886205003fa99e (.node1
    0x23421845c0010000000024810000000000000000a5020060f19e .emp .emp) .emp) (.node1
    0x1b2213f6a8010000000021f100000000000000010202007dcd9e .emp .emp)) (.node1
    0xf3a0e970e01000000001ec1000000000000010c42040080e79e (.node1
    0x173a12775e01000000002111000000000000010c8204008aab9e .emp .emp) (.node1
    0x7cf0591235f3a16448c020000000023510000000000000014450300438f9e .emp .emp))))) (.node1
    0x6f00d40781be03501d020000000017d100000000000031844205000200de (.node1
    0xaf014c4302dc05310b0200000000191100000000000000000601000de15e (.node1
    0x12f01d49344a607524c02000000001a6100000000000062844105001f625e (.node1
    0x8b60ad76c01000000001ca100000000000430882206008c645e (.node1
    0x43003c12250bc0f048802000000001f11000000000000020c42040043485e (.node1
    0x20c01734f2010000000023e1000000000000010c65040048f05e .emp .emp) .emp) (.node1
    0x62f84d12fd8bc1344be020000000021810000000000000000a20200472c5e .emp .emp)) (.node1
    0xcb20c866901000000001da1000000000000038822040075e65e (.node1
    0x14ba11475401000000002051000000000000110c62050089aa5e (.node1
    0x24c218b6a0010000000024c10000000000000000e502007cd25e .emp .emp) .emp) (.node1
    0x1cba15250b010000000022a100000000000421884506004a4e5e .emp .emp))) (.node1
    0x1bb00a0000000000001108861050028835e (.node1
    0xae20be5b401000000001d4100000000000001882204005f655e (.node1
    0x12c410477701000000001fc100000000000021886205008dc95e (.node1
    0x22c21806eb01000000002451000000000000000085020086315e .emp .emp) .emp) (.node1
    0x1aba13b637010000000021d10000000000000000e202006fad5e .emp .emp)) (.node1
    0xeba0e151501000000001e8100000000000a308c4206004ba75e (.node1
    0x16ba11d693010000000020b1000000000000001c6203007b2b5e .emp .emp) (.node1
    0x1eba16154e01000000002331000000000000001045030052af5e .emp .emp)))) (.node1
    0xef019cabc3fa0672ae020000000019e100000000000031044105002601de (.node1
    0x16f820c5585bc08315502000000001af1000000000000038841040012e2de (.node1
    0x9ba0b658101000000001cf100000000000e30882206005904de (.node1
    0x11780f64a101000000001f41000000000000030c4204004508de (.node1
    0x86f05e112a1c017844902000000002411000000000000020c6504003ed0de .emp .emp) .emp) (.node1
    0x19aa1385c8010000000021b10000000000000000c2020061ecde .emp .emp)) (.node1
    0xdba0da77101000000001e41000000000004308c4206008d06de (.node1
    0x15ba1186110100000000208100000000000000146203006aeade .emp .emp) (.node1
    0x1dba15d6c401000000002301000000000000000c450300814ede .emp .emp))) (.node1
    0x1ef826c9147bc09b24402000000001be10000000000000018c103001ee3de (.node1
    0xbba0c162401000000001d6100000000000002082204006d45de (.node1
    0x13b010b51b0100000000200100000000000051886205004c69de (.node1
    0x8f901400000000000000884a5040042d1de .emp .emp) .emp) (.node1
    0x1bba14568a0100000000223100000000000000016502007a0dde .emp .emp)) (.node1
    0xfba0e974e01000000001ec1000000000000010c42040088e7de (.node1
    0x17c412779e01000000002111000000000000010c82040092ebde .emp .emp) (.node1
    0x1fba16464901000000002351000000000000001445030071efde .emp .emp)))))) (.node1
    0x3f007c0280fe01f009020000000016e1000000000000618c61050000807e (.node1
    0x5f00ac2ac17a02b0aa02000000001761000000000000001c6103000a20be (.node1
    0x9f01304ac29a04c12a020000000018d100000000000000086503000fe13e (.node1
    0x11f01c48d047a07123302000000001a4100000000000422844106001dc23e (.node1
    0x87a0ab57901000000001c91000000000014308822060058043e (.node1
    0x107a0ed5f801000000001ef1000000000000018c42040067e83e (.node1
    0x81f05b526207e16d497020000000023a1000000000000002445030044703e .emp .emp) .emp) (.node1
    0x187a13052101000000002161000000000000030c8204004d0c3e .emp .emp)) (.node1
    0xc7a0c56b501000000001d8100000000000002882204007f663e (.node1
    0x147a1116ec01000000002031000000000000000c620300864a3e (.node1
    0x247a18764f010000000024a10000000000000000c5020072b23e .emp .emp) .emp) (.node1
    0x1c7a15078f010000000022910000000000002188450500910e3e .emp .emp))) (.node1
    0x19f02306d467608c1b402000000001b51000000000000000461030019233e (.node1
    0xa7a0ba74c01000000001d11000000000000010822040088a53e (.node1
    0x49f04113d127a1044f302000000001fc1000000000000218862050049093e (.node1
    0x226a1806cb01000000002451000000000000000085020082313e .emp .emp) .emp) (.node1
    0x1a7a13b617010000000021d10000000000000000e202006bad3e .emp .emp)) (.node1
    0xe7a0de5ae01000000001e61000000000006308c4206005ea73e (.node1
    0x168411c6a2010000000020a100000000000000186203007d0b3e .emp .emp) (.node1
    0x1e7a16152e0100000000233100000000000000104503004eaf3e .emp .emp)))) (.node1
    0xdf81909d437c064274020000000019c100000000000021044105002221be (.node1
    0x15f01f4b8c57a07d2e202000000001ac100000000000001884104002962be (.node1
    0x97a0b251301000000001cd100000000000a30882206004b64be (.node1
    0x45f03d12ad1760f44aa02000000001f31000000000000028c42040045c8be (.node1
    0x86005dd14e17c17745202000000002401000000000000018c6504003f90be .emp .emp) .emp) (.node1
    0x65f84e117197c13845b020000000021b10000000000000000c20200402cbe .emp .emp)) (.node1
    0x35f03693a8e2c0da4e902000000001e41000000000004308c4206004846be (.node1
    0x157811647201000000002071000000000000119062050041aabe .emp .emp) (.node1
    0x1d7a15b581010000000022f10000000000007188450500590ebe .emp .emp))) (.node1
    0x1df02548b877a09522d02000000001bb10000000000000008c103001d43be (.node1
    0xb800c148301000000001d61000000000000020822040042e5be (.node1
    0x133810a44b01000000001ff100000000000041886205003ee9be (.node1
    0x23721845e0010000000024810000000000000000a5020064f1be .emp .emp) .emp) (.node1
    0x1b7a1406990100000000220100000000000000012202007bedbe .emp .emp)) (.node1
    0xf840e972e01000000001ec1000000000000010c42040084e7be (.node1
    0x177a12777e01000000002111000000000000010c8204008eabbe .emp .emp) (.node1
    0x1f7a1646290100000000235100000000000000144503006defbe .emp .emp))))) (.node1
    0x7f00f01281f003c04902000000001821000000000000000c4203000500fe (.node1
    0xbf016423c2fa05908e02000000001951000000000000000828030008217e (.node1
    0x26007e07dc4c00fb8fb097c1f61f60300077121a80200000000000100884105001c627e (.node1
    0x8fa0ad78c01000000001ca1000000000004308822060090a47e (.node1
    0x10f20f062701000000001f11000000000000020c4204006da87e (.node1
    0x20fa173776010000000023e1000000000000010c6504008db07e .emp .emp) .emp) (.node1
    0x18fa1346d3010000000021810000000000000000a20200832c7e .emp .emp)) (.node1
    0xcfa0cc68a01000000001dc100000000000004882204007a067e (.node1
    0x14fa1155c1010000000020610000000000000010620300610a7e (.node1
    0x24fa18c691010000000024d100000000000000010502007af27e .emp .emp) .emp) (.node1
    0x1cf21545ac010000000022b100000000000031884505005e6e7e .emp .emp))) (.node1
    0x1bf0240b946e60902e402000000001b81000000000000000c61030029837e (.node1
    0xaf00be5d401000000001d41000000000000018822040063657e (.node1
    0x12fa10479701000000001fc1000000000000218862050092097e (.node1
    0x22fa18375301000000002471000000000000008885040089917e .emp .emp) .emp) (.node1
    0xcfe13c48e010000000021e10000000000000008e2030043ad7e .emp .emp)) (.node1
    0xefa0e558301000000001ea100000000000e308c42060059477e (.node1
    0x1704121674010000000020d10000000000000024620300774b7e .emp .emp) (.node1
    0x1efa16156e01000000002331000000000000001045030056cf7e .emp .emp)))) (.node1
    0x36006a15f01000000001a0100000000000041044105001381fe (.node1
    0x17f02148b05f608522b02000000001b1100000000000001144104001d22fe (.node1
    0x9f20ba70c01000000001d11000000000000010822040080a4fe (.node1
    0x11f00f766c01000000001f51000000000000038c4204007648fe (.node1
    0x21fa17a51a01000000002421000000000000028c6504004c50fe .emp .emp) .emp) (.node1
    0x19fa1385e8010000000021b10000000000000000c2020065ecfe .emp .emp)) (.node1
    0xdfa0da79101000000001e41000000000004308c4206009146fe (.node1
    0x15fa1186310100000000208100000000000000146203006eeafe .emp .emp) (.node1
    0x1dfa15d6e401000000002301000000000000000c450300854efe .emp .emp))) (.node1
    0x1ff028077c7fa0a01de02000000001c2100000000000000042503001843fe (.node1
    0xbfa0c164401000000001d6100000000000002082204007145fe (.node1
    0x4ff04452cd4b41114b202000000002031000000000000000c6203004649fe (.node1
    0x23fa18760f010000000024a10000000000000000c502006ab1fe .emp .emp) .emp) (.node1
    0x6ff8541399bfc1504e5020000000022910000000000002188450500480dfe .emp .emp)) (.node1
    0xffa0ed5b601000000001ef1000000000000018c4204005fa7fe (.node1
    0x17fa12b59b01000000002131000000000000018c8204005c4bfe .emp .emp) (.node1
    0x1e0016769a0100000000237100000000000000184503007c0ffe .emp .emp)))))))))
noncomputable def hTbl : NatTbl :=
    (.node1 0x254400011010000000015b1000000000000000001020000c000 (.node1
    0x1000010000000015c10000000000000000610200000001 (.node1
    0x1800800c004002002020000000015c10000000000000000610200004003 hTbl_LLL hTbl_LLR) (.node1
    0x2801024800c004091020000000015d10000000000000028610300086005 hTbl_LRL hTbl_LRR)) (.node1
    0x2002001010000000015c10000000000000000610200002002 (.node1
    0x170003090010000000015d10000000000000028610300084004 hTbl_RLL hTbl_RLR) (.node1
    0x4001025000c004093020000000015d10000000000000028610300088006 hTbl_RRL hTbl_RRR)))

def getHNode (hid : ℕ) : Option ℕ :=
  match ntGet hTbl hid with
  | some hn => if hnId hn == hid then some hn else none
  | none => none

def findHCleanCase : List ℕ → ℕ → Option (ℕ × Bool × ℕ × ℕ)
  | [], _ => none
  | w :: ws, sidR =>
      if (w &&& 4095) == sidR then
        some ((w >>> 12) &&& 1023, (((w >>> 22) &&& 1) == 1), (w >>> 23) &&& 3, w >>> 25)
      else findHCleanCase ws sidR

def findHWPair : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, _ => none
  | w :: ws, s1, s2 =>
      if ((w &&& 4095) == s1) && (((w >>> 12) &&& 4095) == s2) then
        some ((w >>> 24) &&& 3, w >>> 26)
      else findHWPair ws s1 s2

def checkHDstCore (cd : ℕ) (isBor : Bool) (lhsToks : List ℕ) (vrNew hnDst : ℕ)
    (tailOk : ℕ → Bool) (ncs hdDst fvs : List ℕ) (lc0 rLnew : ℕ) : Bool :=
  (hnFirstVid hnDst == headVid ncs vrNew) &&
  checkNewCells lc0 ncs vrNew &&
  tailOk rLnew &&
  decide (cd + (if isBor then 3 else 0) ≤ hnCd hnDst + 1) &&
  listNatBeq lhsToks (hdDst ++ fvs)

def checkHDst (cd : ℕ) (isBor : Bool) (lhsToks : List ℕ) (ncId dst vrNew : ℕ) (tailOk : ℕ → Bool) :
    Bool :=
  match getHNode dst with
  | none => false
  | some hnDst =>
      forceListNat (decNewCells ncId) (fun ncs =>
      forceListNat (hnTail hnDst) (fun hdDst =>
      forceListNat (flatVSegs ncs) (fun fvs =>
      forceNat false (endCtx10 0 (hnSeg hnDst)) (fun lc0 =>
      forceNat false (endCtx10 lc0 fvs) (fun rLnew =>
        checkHDstCore cd isBor lhsToks vrNew hnDst tailOk ncs hdDst fvs lc0 rLnew)))))

def checkHNodeCore (hn cd fvid : ℕ) (hd3 : List ℕ) (rLc rTag rFixed : ℕ) : Bool :=
  decide (cd ≤ 2) &&
  if rTag == 0 then
    let htId := rFixed &&& 255
    let isBor := (((rFixed >>> 8) &&& 1) == 1)
    let ncId := (rFixed >>> 9) &&& 3
    let dst := rFixed >>> 11
    match ntGet primHTurnTbl htId with
    | some htw =>
        listNatBeq (decToks (htHd3W htw)) hd3 && (htIb htw == isBor) &&
        checkHDst cd isBor (decToks (htRhtW htw)) ncId dst fvid (fun rLnew => validRel rLc fvid
            rLnew)
    | none => false
  else if rTag == 1 then
    let p1Id := rFixed
    forceListNat (decWords 38 0x3fffffffff (hnRCasesW hn)) (fun cases =>
      match ntGet primP1Tbl p1Id, getSlot rLc fvid with
      | some p1w, some sl0 =>
          (!p1IsLA p1w) &&
          listRTokBeq (decRToks (p1RinW p1w)) bR21 &&
          listNatBeq (decToks (p1SegW p1w)) hd3 &&
          (p1LcOut p1w == rLc) &&
          slAct sl0 &&
          allNat (fun sidR =>
            match ntGet soutTbl sidR, findHCleanCase cases sidR with
            | some swR, some (hp2Id, isBor, ncId, dst) =>
                match ntGet primHP2Tbl hp2Id with
                | some hp2w =>
                    let cpR := seCp swR
                    (hp2CIn hp2w == cpCarry cpR) && (hp2RmW hp2w == p1RmidW p1w) &&
                        (hp2Ib hp2w == isBor) &&
                    checkHDst cd isBor (decToks (hp2NhtW hp2w) ++ cpPush cpR) ncId dst (seVNew swR)
                      (fun rLnew => seHasPost swR rLnew)
                | none => false
            | _, _ => false) (slSoutIds sl0)
      | _, _ => false)
  else if rTag == 2 then
    let lc1 := rFixed &&& 15
    let p1Id := (rFixed >>> 4) &&& 4095
    let mwId := (rFixed >>> 16) &&& 255
    let hp2Id := (rFixed >>> 24) &&& 4095
    let isBor := (((rFixed >>> 36) &&& 1) == 1)
    forceListNat (decWords 39 0x7fffffffff (hnRCasesW hn)) (fun pairs =>
      decide (lc1 < 11) &&
      validRel rLc fvid lc1 &&
      match ntGet primP1Tbl p1Id, ntGet primMidWTbl mwId, ntGet primHP2Tbl hp2Id, getSlot lc1 fvid
          with
      | some p1w, some mww, some hp2w, some sl0 =>
          (!p1IsLA p1w) &&
          listRTokBeq (decRToks (p1RinW p1w)) bR21 &&
          listNatBeq (decToks (p1SegW p1w)) hd3 &&
          (p1LcOut p1w == lc1) && (mwRmW mww == p1RmidW p1w) && (mwLcMid mww == lc1) &&
          (hp2CIn hp2w == 0) && (hp2RmW hp2w == mwRm2W mww) && (hp2Ib hp2w == isBor) &&
          slAct sl0 &&
          allNat (fun sidR1 =>
            match ntGet soutTbl sidR1 with
            | some sw1 =>
                (seCp sw1 == 0) && seHasPost sw1 lc1 &&
                match getSlot lc1 (seVNew sw1) with
                | some sl1 =>
                    slAct sl1 &&
                    allNat (fun sidR2 =>
                      match ntGet soutTbl sidR2, findHWPair pairs sidR1 sidR2 with
                      | some sw2, some (ncId, dst) =>
                          (seCp sw2 == 0) &&
                          checkHDst cd isBor (decToks (hp2NhtW hp2w)) ncId dst (seVNew sw2)
                            (fun rLnew => seHasPost sw2 rLnew)
                      | _, _ => false) (slSoutIds sl1)
                | none => false
            | none => false) (slSoutIds sl0)
      | _, _, _, _ => false)
  else false

def checkHNode (hn : ℕ) : Bool :=
  forceNat false (hnCd hn) (fun cd =>
  forceNat false (hnFirstVid hn) (fun fvid =>
  forceListNat (hnTail hn) (fun hd3 =>
  forceNat false (endCtx10 0 (hnSeg hn)) (fun rLc =>
  forceNat false (hnRTag hn) (fun rTag =>
  forceNat false (hnRFixed hn) (fun rFixed =>
    checkHNodeCore hn cd fvid hd3 rLc rTag rFixed))))))


def checkInitInv : Bool :=
  match getHNode 1083 with
  | some hn =>
      (hnFirstVid hn == 597) &&
      ValidChain (endCtx10 0 (hnSeg hn)) [] 597 &&
      decide (hnCd hn ≤ 2) &&
      decide (8 ≤ 3 * 133 + 1 + hnCd hn) &&
      listLTokBeq cpPref4L (enc19 (hnTail hn) ++ encChain [] 597)
  | none => false


end

end Solution

end BusyBeaver.M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH
