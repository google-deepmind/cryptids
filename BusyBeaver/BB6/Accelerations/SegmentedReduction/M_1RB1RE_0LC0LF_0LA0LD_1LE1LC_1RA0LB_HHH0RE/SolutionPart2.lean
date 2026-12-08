/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE.SolutionPart0

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE

set_option maxHeartbeats 8000000

namespace Solution

theorem defWall_bounce_bound
    (h_hs3_12 :
    (
     (∀ cat < 3, ∀ q < 198, consQZCodeDefWall cat q < 198) ∧
     (∀ (U : List ℕ) (q : ℕ),
       qZCodeDefWall U < 198 ∧ eAnyCodeDefWall q ≤ 3 ∧ eD0CodeDefWall q ≤ 3) ∧
     (∀ U : List ℕ, isBPrefixCodeDefWall (qZCodeDefWall U) = true ↔ bBlkDefWall <+: U) ∧
     (∀ U : List ℕ, psiEvDefWall U ≤ spanZDefWall U) ∧
     (∀ U U' : List ℕ, shallowStepInternalDefWall U = some U' →
       psiEvDefWall U' + eAnyCodeDefWall (qZCodeDefWall U') + 1 ≤
         psiEvDefWall U + eAnyCodeDefWall (qZCodeDefWall U))
    ) ∧ (
     (∀ (isER : Bool) (M Z : List ℕ),
       ∀ (n : ℕ) (isER' : Bool) (M' Z' : List ℕ),
         iterStepDefWall n (isER, M, Z) = some (isER', M', Z') →
         cellSpanDefWall M' Z' ≤ cellSpanDefWall M Z ∨
         ∃ (m : ℕ) (Z₀ Z_m : List ℕ),
           spanZDefWall Z₀ ≤ cellSpanDefWall M Z ∧
           BounceChainDefWall m Z₀ Z_m ∧
           cellSpanDefWall M' Z' ≤ spanZDefWall Z_m + 1) ∧
     (∀ (m : ℕ) (Z₀ Z_m : List ℕ),
       BounceChainDefWall m Z₀ Z_m →
       (m ≤ 3 * spanZDefWall Z₀ + 6 ∧
         ¬ (bBlkDefWall <+: Z_m) ∧ spanZDefWall Z_m ≤ 4 * spanZDefWall Z₀ + 3) ∨
       ∃ (m1 r : ℕ) (Z_ent : List ℕ),
         m = m1 + r ∧
         m1 ≤ 3 * spanZDefWall Z₀ + 7 ∧
         bBlkDefWall <+: Z_ent ∧
         spanZDefWall Z_ent ≤ 4 * spanZDefWall Z₀ + 4 ∧
         BounceChainDefWall r Z_ent Z_m) ∧
     (∀ (k : ℕ) (U Z₁ : List ℕ),
       1 ≤ k → ¬ (bBlkDefWall <+: U) →
       BounceStepDefWall (repBBlkDefWall k U) Z₁ →
       spanZDefWall Z₁ = 9 * k + spanZDefWall U + 1 ∧
       (∀ Z₂ : List ℕ, BounceStepDefWall Z₁ Z₂ →
         ∃ (U' : List ℕ) (dk : ℕ) (isDeep : Bool),
           TCoreStepDefWall U U' dk isDeep ∧ Z₂ = repBBlkDefWall (k + dk) U')) ∧
     (∀ (U U' : List ℕ) (dk : ℕ) (isDeep : Bool),
       TCoreStepDefWall U U' dk isDeep →
       spanZDefWall U' + 9 * dk ≤ spanZDefWall U + 1 ∧
       (isDeep = false → shallowStepInternalDefWall U = some U' ∧ dk = 0) ∧
       (isDeep = true → dk = 0 → ∃ V : List ℕ, U' = 1 :: 1 :: V ∧ shallowStepInternalDefWall U' = none) ∧
       (∀ (V U₂ : List ℕ) (dk₂ : ℕ) (isDeep₂ : Bool),
         U = 1 :: 1 :: V → isDeep = true → dk = 0 →
         TCoreStepDefWall U' U₂ dk₂ isDeep₂ → isDeep₂ = true ∧ 1 ≤ dk₂))
    )
    )
    (m : ℕ) (Z₀ Z_m : List ℕ)
    (hchain : BounceChainDefWall m Z₀ Z_m) :
    m ≤ 51 * spanZDefWall Z₀ + 88 :=
by
 rcases h_hs3_12 with ⟨⟨hcons_lt, hs3_bounds, hisB_iff, s3_psi_le_span, s3_shal_desc⟩, hs12⟩
 have hqZ_lt198 : ∀ Z : List ℕ, qZCodeDefWall Z < 198 := fun Z => (hs3_bounds Z 0).1
 have s3_eAny_le3 : ∀ q : ℕ, eAnyCodeDefWall q ≤ 3 := fun q => (hs3_bounds [] q).2.1
 have hisB_imp : ∀ W : List ℕ, isBPrefixCodeDefWall (qZCodeDefWall W) = true → bBlkDefWall <+: W :=
   fun W h => (hisB_iff W).mp h
 have hs4 :
     ∀ (U U' : List ℕ) (dk : ℕ) (after_d0 : Bool),
       TCoreStepDefWall U U' dk true →
       let e_in := if after_d0 then eD0CodeDefWall (qZCodeDefWall U) else eAnyCodeDefWall (qZCodeDefWall U)
       (dk = 0 → (∃ V, U' = 1 :: 1 :: V) →
         psiEvDefWall U' + eD0CodeDefWall (qZCodeDefWall U') ≤ psiEvDefWall U + e_in) ∧
       (1 ≤ dk →
         psiEvDefWall U' + eAnyCodeDefWall (qZCodeDefWall U') ≤ psiEvDefWall U + e_in + 2 * dk) := by
  have hCore_in : checkS4CoreDefWall = true := by decide +kernel
  have hM0_in : checkMatDAllDefWall mat0DefWall = true := by decide +kernel
  have hM1_in : checkMatDAllDefWall mat1DefWall = true := by decide +kernel
  have hM2_in : checkMatDAllDefWall mat2DefWall = true := by decide +kernel
  have hM3_in : checkMatDAllDefWall mat3DefWall = true := by decide +kernel
  have band_mp : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
    intro a b h; cases a <;> cases b <;> simp at h ⊢
  have extract_allUpTo : ∀ {N : ℕ} {f : ℕ → Bool},
      allUpToDefWall N f = true → ∀ i < N, f i = true := by
    intro N f h
    induction N with
    | zero => intro i hi; omega
    | succ n ih =>
      rcases band_mp h with ⟨hfn, hrest⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih hrest i hlt
      · exact hfn
  have intLeFast_iff : ∀ a b : Int, intLeFastDefWall a b = true ↔ a ≤ b := by
    intro a b
    cases a <;> cases b <;> simp [intLeFastDefWall, Nat.ble_eq] <;> omega
  have natSub100_eq : ∀ wNat : ℕ, natSub100IntDefWall wNat = (wNat : Int) - 100 := by
    intro wNat
    unfold natSub100IntDefWall
    cases h : Nat.ble 100 wNat
    · have hlt : ¬ (100 ≤ wNat) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
      simp; omega
    · have hle : 100 ≤ wNat := Nat.ble_eq.mp h
      simp; omega
  have tropLe_refl : ∀ x : Option Int, tropLeDefWall x x = true := by
    intro x; cases x <;> simp [tropLeDefWall, intLeFast_iff]
  have tropLe_trans : ∀ {x y z : Option Int},
      tropLeDefWall x y = true → tropLeDefWall y z = true → tropLeDefWall x z = true := by
    intro x y z h1 h2
    cases x <;> cases y <;> cases z <;> (simp [tropLeDefWall, intLeFast_iff] at *; try omega)
  have tropAdd_mono_right : ∀ (w : Int) {x y : Option Int},
      tropLeDefWall x y = true →
      tropLeDefWall (tropAddDefWall (some w) x) (tropAddDefWall (some w) y) = true := by
    intro w x y h
    cases x <;> cases y <;> (simp [tropLeDefWall, tropAddDefWall, intLeFast_iff] at *; try omega)
  have tropAdd_assoc_some : ∀ (w1 w2 : Int) (x : Option Int),
      tropAddDefWall (some w1) (tropAddDefWall (some w2) x) = tropAddDefWall (some (w1 + w2)) x := by
    intro w1 w2 x; cases x <;> simp [tropAddDefWall, Int.add_assoc]
  have tropAdd_zero : ∀ x : Option Int, tropAddDefWall (some 0) x = x := by
    intro x; cases x <;> simp [tropAddDefWall]
  have tropMax_none_right : ∀ x : Option Int, tropMaxDefWall x none = x := by
    intro x; cases x <;> rfl
  have tropMax_some : ∀ a b : Int, tropMaxDefWall (some a) (some b) = some (max a b) := by
    intro a b; simp only [tropMaxDefWall]
    cases h : intLeFastDefWall a b with
    | true =>
      have hle : a ≤ b := (intLeFast_iff a b).mp h
      simp only [Option.some.injEq]; exact (max_eq_right hle).symm
    | false =>
      have hgt : ¬ (a ≤ b) := fun hab => by rw [(intLeFast_iff a b).mpr hab] at h; cases h
      have hle : b ≤ a := by omega
      simp only [Option.some.injEq]; exact (max_eq_left hle).symm
  have tropMax_comm : ∀ x y : Option Int, tropMaxDefWall x y = tropMaxDefWall y x := by
    intro x y
    cases x with
    | none => exact (tropMax_none_right y).symm
    | some a =>
      cases y with
      | none => rfl
      | some b => simp only [tropMax_some, _root_.max_comm]
  have tropMax_assoc : ∀ x y z : Option Int,
      tropMaxDefWall (tropMaxDefWall x y) z = tropMaxDefWall x (tropMaxDefWall y z) := by
    intro x y z
    cases x with
    | none => rfl
    | some a =>
      cases y with
      | none => rfl
      | some b =>
        cases z with
        | none => rw [tropMax_none_right, tropMax_none_right]
        | some c => simp only [tropMax_some, _root_.max_assoc]
  have tropAdd_tropMax : ∀ (w : Int) (x y : Option Int),
      tropAddDefWall (some w) (tropMaxDefWall x y) =
      tropMaxDefWall (tropAddDefWall (some w) x) (tropAddDefWall (some w) y) := by
    intro w x y
    cases x with
    | none => rfl
    | some a =>
      cases y with
      | none => rfl
      | some b =>
        simp only [tropMaxDefWall, tropAddDefWall]
        cases hab : intLeFastDefWall a b with
        | true =>
          have hle : a ≤ b := (intLeFast_iff a b).mp hab
          have hwle : intLeFastDefWall (w + a) (w + b) = true := (intLeFast_iff _ _).mpr (by omega)
          rw [hwle]
        | false =>
          have hgt : ¬ (a ≤ b) := fun h => by rw [(intLeFast_iff a b).mpr h] at hab; cases hab
          have hwgt : intLeFastDefWall (w + a) (w + b) = false :=
            Bool.eq_false_iff.mpr (fun h => hgt (by have := (intLeFast_iff _ _).mp h; omega))
          rw [hwgt]
  have tropMax_lub : ∀ {x y z : Option Int},
      tropLeDefWall x z = true → tropLeDefWall y z = true →
      tropLeDefWall (tropMaxDefWall x y) z = true := by
    intro x y z h1 h2
    cases x with
    | none => exact h2
    | some a =>
      cases y with
      | none => exact h1
      | some b =>
        simp only [tropMaxDefWall]
        cases intLeFastDefWall a b <;> [exact h1; exact h2]
  have tropLe_tropMax_left : ∀ x y : Option Int,
      tropLeDefWall x (tropMaxDefWall x y) = true := by
    intro x y
    cases x with
    | none => rfl
    | some a =>
      cases y with
      | none => exact tropLe_refl (some a)
      | some b =>
        simp only [tropMaxDefWall]
        cases h : intLeFastDefWall a b <;> [exact tropLe_refl (some a); exact h]
  have tropLe_tropMax_right : ∀ x y : Option Int,
      tropLeDefWall y (tropMaxDefWall x y) = true := by
    intro x y
    cases x with
    | none => exact tropLe_refl y
    | some a =>
      cases y with
      | none => rfl
      | some b =>
        simp only [tropMaxDefWall]
        cases h : intLeFastDefWall a b with
        | true => exact tropLe_refl (some b)
        | false =>
          simp only [tropLeDefWall, intLeFast_iff]
          have hnab : ¬ (a ≤ b) := fun hab => by rw [(intLeFast_iff a b).mpr hab] at h; cases h
          omega
  have getOptTrie_stepVec : ∀ (mat : RowTrieDefWall) (u : OptTrieDefWall) (c : ℕ),
      getOptTrieDefWall (stepVecDefWall mat u) c = evalRowDefWall (getRowTrieDefWall mat c) u := by
    intro mat u
    induction mat with
    | empty => intro _; rfl
    | leaf row =>
      intro n; simp only [stepVecDefWall, getOptTrieDefWall, getRowTrieDefWall]
      cases Nat.beq n 0 <;> rfl
    | branch l r ihl ihr =>
      intro n; simp only [stepVecDefWall, getOptTrieDefWall, getRowTrieDefWall]
      cases Nat.beq (Nat.mod n 2) 0 <;> [exact ihr (Nat.div n 2); exact ihl (Nat.div n 2)]
  have evalRow_singleton_100 : ∀ (c : ℕ) (u : OptTrieDefWall),
      evalRowDefWall (RowDefWall.cons c 100 RowDefWall.nil) u = getOptTrieDefWall u c := by
    intro c u
    simp only [evalRowDefWall, natSub100_eq, tropMax_none_right]
    have h0 : ((100 : ℕ) : Int) - 100 = 0 := by omega
    rw [h0, tropAdd_zero]
  have evalRow_singleton_add100 : ∀ (c w : ℕ) (u : OptTrieDefWall),
      evalRowDefWall (RowDefWall.cons c (w + 100) RowDefWall.nil) u =
        tropAddDefWall (some (w : Int)) (getOptTrieDefWall u c) := by
    intro c w u
    simp only [evalRowDefWall, natSub100_eq, tropMax_none_right]
    have hw : ((w + 100 : ℕ) : Int) - 100 = (w : Int) := by omega
    rw [hw]
  have domRow2_sound_100 : ∀ (rl rr : RowDefWall) (addL addR : ℕ) (u : OptTrieDefWall),
      domRow2DefWall rl rr addL addR = true →
      tropLeDefWall (tropAddDefWall (some ((addL : Int) - (addR : Int))) (evalRowDefWall rr u))
        (evalRowDefWall rl u) = true := by
    intro rl
    induction rl with
    | nil =>
      intro rr addL addR u h
      cases rr with
      | nil => rfl
      | cons _ _ _ => cases h
    | cons cl vl restl ih =>
      intro rr addL addR u h
      cases rr with
      | nil => rfl
      | cons cr vr restr =>
        simp only [domRow2DefWall] at h
        cases hle1 : Nat.ble cl cr with
        | false => rw [hle1] at h; cases h
        | true =>
          rw [hle1] at h
          cases hle2 : Nat.ble cr cl with
          | false =>
            rw [hle2] at h
            exact tropLe_trans (ih (RowDefWall.cons cr vr restr) addL addR u h)
              (tropLe_tropMax_right _ _)
          | true =>
            rw [hle2] at h
            have hc : cl = cr := Nat.le_antisymm (Nat.ble_eq.mp hle1) (Nat.ble_eq.mp hle2)
            subst hc
            cases hw : Nat.ble (Nat.add addL vr) (Nat.add vl addR) with
            | false => rw [hw] at h; cases h
            | true =>
              rw [hw] at h
              have hw_le : addL + vr ≤ vl + addR := Nat.ble_eq.mp hw
              simp only [evalRowDefWall, natSub100_eq, tropAdd_tropMax, tropAdd_assoc_some]
              apply tropMax_lub
              · apply tropLe_trans _ (tropLe_tropMax_left _ _)
                cases getOptTrieDefWall u cl with
                | none => rfl
                | some ux =>
                  simp only [tropAddDefWall, tropLeDefWall, intLeFast_iff]
                  omega
              · exact tropLe_trans (ih restr addL addR u h) (tropLe_tropMax_right _ _)
  have domRow2_zero_sound : ∀ (rl rr : RowDefWall) (u : OptTrieDefWall),
      domRow2DefWall rl rr 0 0 = true →
      tropLeDefWall (evalRowDefWall rr u) (evalRowDefWall rl u) = true := by
    intro rl rr u h
    have h1 := domRow2_sound_100 rl rr 0 0 u h
    simpa only [Int.ofNat_zero, Int.sub_self, tropAdd_zero] using h1
  have domRow2_sound_200 : ∀ (rl rr : RowDefWall) (wOut wIn : ℕ) (u : OptTrieDefWall),
      domRow2DefWall rl rr wOut (Nat.add wIn 100) = true →
      tropLeDefWall (tropAddDefWall (some ((wOut : Int) - (wIn : Int))) (evalRow200DefWall rr u))
        (evalRowDefWall rl u) = true := by
    intro rl
    induction rl with
    | nil =>
      intro rr wOut wIn u h
      cases rr with
      | nil => rfl
      | cons _ _ _ => cases h
    | cons cl vl restl ih =>
      intro rr wOut wIn u h
      cases rr with
      | nil => rfl
      | cons cr vr restr =>
        simp only [domRow2DefWall] at h
        cases hle1 : Nat.ble cl cr with
        | false => rw [hle1] at h; cases h
        | true =>
          rw [hle1] at h
          cases hle2 : Nat.ble cr cl with
          | false =>
            rw [hle2] at h
            exact tropLe_trans (ih (RowDefWall.cons cr vr restr) wOut wIn u h)
              (tropLe_tropMax_right _ _)
          | true =>
            rw [hle2] at h
            have hc : cl = cr := Nat.le_antisymm (Nat.ble_eq.mp hle1) (Nat.ble_eq.mp hle2)
            subst hc
            cases hw : Nat.ble (Nat.add wOut vr) (Nat.add vl (Nat.add wIn 100)) with
            | false => rw [hw] at h; cases h
            | true =>
              rw [hw] at h
              have hw_le : wOut + vr ≤ vl + (wIn + 100) := by
                have h0 := Nat.ble_eq.mp hw
                simpa only [Nat.add_eq] using h0
              simp only [evalRow200DefWall, evalRowDefWall, natSub100_eq,
                         tropAdd_tropMax, tropAdd_assoc_some]
              apply tropMax_lub
              · apply tropLe_trans _ (tropLe_tropMax_left _ _)
                cases getOptTrieDefWall u cl with
                | none => rfl
                | some ux =>
                  simp only [tropAddDefWall, tropLeDefWall, intLeFast_iff]
                  omega
              · exact tropLe_trans (ih restr wOut wIn u h) (tropLe_tropMax_right _ _)
  -- Soundness of strict evaluation & pairwise tree row-merge
  have strictRow_eq : ∀ r : RowDefWall, strictRowDefWall r = some r := by
    intro r; induction r with
    | nil => rfl
    | cons c w rest ih => simp only [strictRowDefWall, ih]
  have strictTrie_eq : ∀ t : RowTrieDefWall, strictTrieDefWall t = some t := by
    intro t; induction t with
    | empty => rfl
    | leaf r => simp only [strictTrieDefWall, strictRow_eq]
    | branch l r ihl ihr => simp only [strictTrieDefWall, ihl, ihr]
  have strictOptTrie_eq : ∀ t : OptTrieDefWall, strictOptTrieDefWall t = some t := by
    intro t; induction t with
    | empty => rfl
    | leaf o => cases o <;> rfl
    | branch l r ihl ihr => simp only [strictOptTrieDefWall, ihl, ihr]
  have evalRow200_append : ∀ (r1 r2 : RowDefWall) (u : OptTrieDefWall),
      evalRow200DefWall (appendRowDefWall r1 r2) u =
        tropMaxDefWall (evalRow200DefWall r1 u) (evalRow200DefWall r2 u) := by
    intro r1 r2 u; induction r1 with
    | nil => rfl
    | cons c w rest ih => simp only [appendRowDefWall, evalRow200DefWall, ih, tropMax_assoc]
  have evalRow200_shift : ∀ (w1Nat : ℕ) (r : RowDefWall) (u : OptTrieDefWall),
      evalRow200DefWall (shiftRowDefWall w1Nat r) u =
        tropAddDefWall (some ((w1Nat : Int) - 100)) (evalRowDefWall r u) := by
    intro w1Nat r u; induction r with
    | nil => rfl
    | cons c w2Nat rest ih =>
      simp only [shiftRowDefWall, evalRow200DefWall, evalRowDefWall, ih,
                 natSub100_eq, tropAdd_tropMax, tropAdd_assoc_some]
      have hw : ((Nat.add w1Nat w2Nat : ℕ) : Int) - 200 =
          ((w1Nat : Int) - 100) + ((w2Nat : Int) - 100) := by
        simp only [Nat.add_eq]; omega
      rw [hw]
  have evalRow200_merge2 : ∀ (fuel : ℕ) (r1 r2 : RowDefWall) (u : OptTrieDefWall),
      evalRow200DefWall (merge2RowsFuelDefWall fuel r1 r2) u =
        tropMaxDefWall (evalRow200DefWall r1 u) (evalRow200DefWall r2 u) := by
    intro fuel
    induction fuel with
    | zero => intro r1 r2 u; exact evalRow200_append r1 r2 u
    | succ f ih =>
      intro r1 r2 u
      cases r1 with
      | nil => rfl
      | cons c1 w1 rest1 =>
        cases r2 with
        | nil => exact (tropMax_none_right _).symm
        | cons c2 w2 rest2 =>
          simp only [merge2RowsFuelDefWall]
          cases hle1 : Nat.ble c1 c2 with
          | false =>
            simp only [evalRow200DefWall, ih (RowDefWall.cons c1 w1 rest1) rest2 u]
            rw [← tropMax_assoc, tropMax_comm _ (tropMaxDefWall _ _), tropMax_assoc]
          | true =>
            cases hle2 : Nat.ble c2 c1 with
            | false =>
              simp only [evalRow200DefWall, ih rest1 (RowDefWall.cons c2 w2 rest2) u, tropMax_assoc]
            | true =>
              have hc : c1 = c2 := Nat.le_antisymm (Nat.ble_eq.mp hle1) (Nat.ble_eq.mp hle2)
              subst hc
              have hfour : ∀ a₁ a₂ r₁ r₂ : Option Int,
                  tropMaxDefWall (tropMaxDefWall a₁ a₂) (tropMaxDefWall r₁ r₂) =
                  tropMaxDefWall (tropMaxDefWall a₁ r₁) (tropMaxDefWall a₂ r₂) := by
                intro a₁ a₂ r₁ r₂
                rw [tropMax_assoc a₁ a₂ (tropMaxDefWall r₁ r₂),
                    ← tropMax_assoc a₂ r₁ r₂,
                    tropMax_comm a₂ r₁,
                    tropMax_assoc r₁ a₂ r₂,
                    ← tropMax_assoc a₁ r₁ (tropMaxDefWall a₂ r₂)]
              cases hw : Nat.ble w1 w2 with
              | true =>
                have hle_w := Nat.ble_eq.mp hw
                simp only [evalRow200DefWall, ih rest1 rest2 u]
                have hwMax :
                    tropAddDefWall (some ((w2 : Int) - 200)) (getOptTrieDefWall u c1) =
                    tropMaxDefWall
                      (tropAddDefWall (some ((w1 : Int) - 200)) (getOptTrieDefWall u c1))
                      (tropAddDefWall (some ((w2 : Int) - 200)) (getOptTrieDefWall u c1)) := by
                  cases getOptTrieDefWall u c1 with
                  | none => rfl
                  | some _ =>
                    simp only [tropAddDefWall, tropMax_some, Option.some.injEq]
                    exact (_root_.max_eq_right (by omega)).symm
                conv_lhs => rw [hwMax]
                exact hfour _ _ _ _
              | false =>
                have hgt : ¬ (w1 ≤ w2) := fun h => by rw [Nat.ble_eq.mpr h] at hw; cases hw
                simp only [evalRow200DefWall, ih rest1 rest2 u]
                have hwMax :
                    tropAddDefWall (some ((w1 : Int) - 200)) (getOptTrieDefWall u c1) =
                    tropMaxDefWall
                      (tropAddDefWall (some ((w1 : Int) - 200)) (getOptTrieDefWall u c1))
                      (tropAddDefWall (some ((w2 : Int) - 200)) (getOptTrieDefWall u c1)) := by
                  cases getOptTrieDefWall u c1 with
                  | none => rfl
                  | some _ =>
                    simp only [tropAddDefWall, tropMax_some, Option.some.injEq]
                    exact (_root_.max_eq_left (by omega)).symm
                conv_lhs => rw [hwMax]
                exact hfour _ _ _ _
  have evalRow200_flatten : ∀ (rl : RowListDefWall) (u : OptTrieDefWall),
      evalRow200DefWall (flattenRowListDefWall rl) u = evalRowList200DefWall rl u := by
    intro rl u; induction rl with
    | nil => rfl
    | cons r rest ih => simp only [flattenRowListDefWall, evalRowList200DefWall, evalRow200_append, ih]
  have evalRowList200_mergePairs_len : ∀ (n : ℕ) (rl : RowListDefWall) (u : OptTrieDefWall),
      rowListLenDefWall rl ≤ n →
      evalRowList200DefWall (mergePairsDefWall rl) u = evalRowList200DefWall rl u := by
    intro n; induction n with
    | zero =>
      intro rl u hlen
      cases rl with
      | nil => rfl
      | cons _ _ => simp only [rowListLenDefWall] at hlen; omega
    | succ n' ih =>
      intro rl u hlen
      cases rl with
      | nil => rfl
      | cons r1 rest1 =>
        cases rest1 with
        | nil => rfl
        | cons r2 rest2 =>
          simp only [rowListLenDefWall] at hlen
          have hlen2 : rowListLenDefWall rest2 ≤ n' := by omega
          simp only [mergePairsDefWall, evalRowList200DefWall, evalRow200_merge2,
                     ih rest2 u hlen2, tropMax_assoc]
  have evalRow200_mergeTree : ∀ (fuel : ℕ) (rl : RowListDefWall) (u : OptTrieDefWall),
      evalRow200DefWall (mergeTreeFuelDefWall fuel rl) u = evalRowList200DefWall rl u := by
    intro fuel; induction fuel with
    | zero => intro rl u; exact evalRow200_flatten rl u
    | succ f ih =>
      intro rl u
      cases rl with
      | nil => rfl
      | cons r1 rest1 =>
        cases rest1 with
        | nil => exact (tropMax_none_right _).symm
        | cons r2 rest2 =>
          change evalRow200DefWall (mergeTreeFuelDefWall f (mergePairsDefWall (.cons r1 (.cons r2 rest2)))) u = _
          rw [ih, evalRowList200_mergePairs_len _ _ u (Nat.le_refl _)]
  have evalRowList200_mapComp : ∀ (rowA : RowDefWall) (matD : RowTrieDefWall) (u : OptTrieDefWall),
      evalRowList200DefWall (mapRowCompDefWall rowA matD) u =
        evalRowDefWall rowA (stepVecDefWall matD u) := by
    intro rowA matD u; induction rowA with
    | nil => rfl
    | cons k w1Nat rest ih =>
      simp only [mapRowCompDefWall, evalRowList200DefWall, evalRowDefWall,
                 natSub100_eq, evalRow200_shift, getOptTrie_stepVec, ih]
  have evalRow200_compRowTree : ∀ (rowA : RowDefWall) (matD : RowTrieDefWall) (u : OptTrieDefWall),
      evalRow200DefWall (compRowTreeDefWall rowA matD) u =
        evalRowDefWall rowA (stepVecDefWall matD u) := by
    intro rowA matD u
    unfold compRowTreeDefWall
    rw [evalRow200_mergeTree, evalRowList200_mapComp]
  have getRowTrie_compMat : ∀ (matDp matD : RowTrieDefWall) (idx stride limit n : ℕ),
      idx + stride * n < limit →
      getRowTrieDefWall (compMatTrieDefWall matDp matD idx stride limit) n =
        compRowTreeDefWall (getRowTrieDefWall matDp n) matD := by
    intro matDp matD
    induction matDp with
    | empty => intro _ _ _ _ _; rfl
    | leaf rowA =>
      intro idx stride limit n hlt
      have hble : Nat.ble limit idx = false := by
        cases h : Nat.ble limit idx
        · rfl
        · exfalso; have := Nat.ble_eq.mp h; omega
      simp only [compMatTrieDefWall, hble, getRowTrieDefWall]
      cases Nat.beq n 0 <;> rfl
    | branch l r ihl ihr =>
      intro idx stride limit n hlt
      have hble : Nat.ble limit idx = false := by
        cases h : Nat.ble limit idx
        · rfl
        · exfalso; have := Nat.ble_eq.mp h; omega
      simp only [compMatTrieDefWall, hble, getRowTrieDefWall]
      have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have hmod_lt : n % 2 < 2 := Nat.mod_lt n (by omega)
      cases hbeq : Nat.beq (Nat.mod n 2) 0 with
      | false =>
        have hm1 : n % 2 = 1 := by
          have hne : n % 2 ≠ 0 := fun h0 => by
            have hb : Nat.beq (Nat.mod n 2) 0 = true := Nat.beq_eq.mpr h0
            rw [hb] at hbeq; cases hbeq
          omega
        apply ihr (Nat.add idx stride) (Nat.mul 2 stride) limit (Nat.div n 2)
        have heq : Nat.add idx stride + Nat.mul 2 stride * (Nat.div n 2) = idx + stride * n := by
          change idx + stride + 2 * stride * (n / 2) = idx + stride * n
          calc idx + stride + 2 * stride * (n / 2)
            _ = idx + stride * (2 * (n / 2) + 1) := by ring
            _ = idx + stride * n := by rw [← hm1, hdiv]
        omega
      | true =>
        have hm0 : n % 2 = 0 := Nat.beq_eq.mp hbeq
        apply ihl idx (Nat.mul 2 stride) limit (Nat.div n 2)
        have heq : idx + Nat.mul 2 stride * (Nat.div n 2) = idx + stride * n := by
          change idx + 2 * stride * (n / 2) = idx + stride * n
          calc idx + 2 * stride * (n / 2)
            _ = idx + stride * (2 * (n / 2) + 0) := by ring
            _ = idx + stride * n := by rw [← hm0, hdiv]
        omega
  -- Unpack pure-kernel certificate checks
  have hCore : checkS4CoreDefWall = true := hCore_in
  dsimp only [checkS4CoreDefWall] at hCore
  rcases band_mp hCore with ⟨hCore1, hC4⟩
  rcases band_mp hCore1 with ⟨hCore2, hV2V1⟩
  rcases band_mp hCore2 with ⟨hCore3, hVec2⟩
  rcases band_mp hCore3 with ⟨hC1, hVec1⟩
  have hMatAll : ∀ d ≤ 3, checkMatDAllDefWall (matForDigitDefWall d) = true := by
    intro d hd
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
    · exact hM0_in
    · exact hM1_in
    · exact hM2_in
    · exact hM3_in
  -- Prefix split and symbolic category/weight lemmas for qZAndPsiFromDefWall
  have qZFrom_split : ∀ (pfx Z : List ℕ),
      qZCodeDefWall (pfx ++ Z) = (qZAndPsiFromDefWall pfx (qZCodeDefWall Z)).1 ∧
      psiEvDefWall (pfx ++ Z) = psiEvDefWall Z + (qZAndPsiFromDefWall pfx (qZCodeDefWall Z)).2 := by
    intro pfx Z
    induction pfx with
    | nil => exact ⟨rfl, (Nat.add_zero _).symm⟩
    | cons z zs ih =>
      change (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall (zs ++ Z)) = _ ∧
              psiEvDefWall (zs ++ Z) + deltaPsiEvCodeDefWall z (qZCodeDefWall (zs ++ Z)) = _)
      rw [ih.1, ih.2]
      exact ⟨rfl, Nat.add_assoc _ _ _⟩
  have delta_shift : ∀ (k d q : ℕ), 2 ≤ k →
      deltaPsiEvCodeDefWall (d + k) q = deltaPsiEvCodeDefWall k q + d := by
    intro k d q hk
    unfold deltaPsiEvCodeDefWall
    have h1 : ((d + k) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    have h2 : (k == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> [omega; (split <;> omega)]
  have zCat_ge2 : ∀ z : ℕ, 2 ≤ z → zCatDefWall z = 2 := by
    intro z hz
    unfold zCatDefWall
    have h0 : (z == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    have h1 : (z == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [h0, h1]; rfl
  let zCap (z : ℕ) : ℕ := if z < 2 then z else 2
  have hzCap_lt : ∀ z, zCap z < 3 := by intro z; dsimp [zCap]; split <;> omega
  have hzCat_cap : ∀ z, zCatDefWall z = zCatDefWall (zCap z) := by
    intro z; dsimp [zCap]; split
    · rfl
    · rw [zCat_ge2 z (by omega)]; rfl
  have sym_D14 : ∀ (z : ℕ) (Zs : List ℕ),
      let q := qZCodeDefWall Zs
      let qwIn := qZAndPsiFromDefWall [zCap z + 2] q
      let qwOut := qZAndPsiFromDefWall [0, 0, zCap z] q
      qZCodeDefWall ((z + 2) :: Zs) = qwIn.1 ∧
      qZCodeDefWall (0 :: 0 :: z :: Zs) = qwOut.1 ∧
      (psiEvDefWall (0 :: 0 :: z :: Zs) : Int) - (psiEvDefWall ((z + 2) :: Zs) : Int) =
        (qwOut.2 : Int) - (qwIn.2 : Int) := by
    intro z Zs
    have hcat2a : zCatDefWall (z + 2) = 2 := zCat_ge2 (z + 2) (by omega)
    have hcat2b : zCatDefWall (zCap z + 2) = 2 := zCat_ge2 (zCap z + 2) (by omega)
    have hqIn : qZCodeDefWall ((z + 2) :: Zs) = (qZAndPsiFromDefWall [zCap z + 2] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall (zCatDefWall (z + 2)) (qZCodeDefWall Zs) =
        consQZCodeDefWall (zCatDefWall (zCap z + 2)) (qZCodeDefWall Zs)
      rw [hcat2a, hcat2b]
    have hqOut : qZCodeDefWall (0 :: 0 :: z :: Zs) = (qZAndPsiFromDefWall [0, 0, zCap z] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall 0 (consQZCodeDefWall 0 (consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs))) =
        consQZCodeDefWall 0 (consQZCodeDefWall 0 (consQZCodeDefWall (zCatDefWall (zCap z)) (qZCodeDefWall Zs)))
      rw [hzCat_cap z]
    refine ⟨hqIn, hqOut, ?_⟩
    have hpIn : psiEvDefWall ((z + 2) :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall (z + 2) (qZCodeDefWall Zs) := rfl
    have hpOut : psiEvDefWall (0 :: 0 :: z :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall z (qZCodeDefWall Zs) := by
      change psiEvDefWall Zs + deltaPsiEvCodeDefWall z (qZCodeDefWall Zs) + 0 + 0 = _
      omega
    have hwIn : (qZAndPsiFromDefWall [zCap z + 2] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z + 2) (qZCodeDefWall Zs) := by
      change 0 + deltaPsiEvCodeDefWall (zCap z + 2) (qZCodeDefWall Zs) = _; omega
    have hwOut : (qZAndPsiFromDefWall [0, 0, zCap z] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) := by
      change 0 + deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) + 0 + 0 = _; omega
    rw [hpIn, hpOut, hwIn, hwOut]
    dsimp [zCap]; split
    · omega
    · have d1 := delta_shift 2 (z - 2) (qZCodeDefWall Zs) (by omega)
      have d2 := delta_shift 4 (z - 2) (qZCodeDefWall Zs) (by omega)
      have e1 : (z - 2) + 2 = z := by omega
      have e2 : (z - 2) + 4 = z + 2 := by omega
      rw [e1] at d1; rw [e2] at d2
      change _ = ((deltaPsiEvCodeDefWall 2 (qZCodeDefWall Zs) : Int) -
                  (deltaPsiEvCodeDefWall 4 (qZCodeDefWall Zs) : Int))
      omega
  have sym_D10_pos : ∀ (z : ℕ) (Zs : List ℕ),
      let q := qZCodeDefWall Zs
      let qwIn := qZAndPsiFromDefWall [1, 0, 0, zCap z] q
      let qwOut := qZAndPsiFromDefWall [zCap z + 1] q
      qZCodeDefWall (1 :: 0 :: 0 :: z :: Zs) = qwIn.1 ∧
      qZCodeDefWall ((z + 1) :: Zs) = qwOut.1 ∧
      (psiEvDefWall ((z + 1) :: Zs) : Int) - (psiEvDefWall (1 :: 0 :: 0 :: z :: Zs) : Int) =
        (qwOut.2 : Int) - (qwIn.2 : Int) := by
    intro z Zs
    have hq00z : qZCodeDefWall (0 :: 0 :: z :: Zs) =
        (qZAndPsiFromDefWall [0, 0, zCap z] (qZCodeDefWall Zs)).1 := (sym_D14 z Zs).2.1
    have hqIn : qZCodeDefWall (1 :: 0 :: 0 :: z :: Zs) =
        (qZAndPsiFromDefWall [1, 0, 0, zCap z] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall 1 (qZCodeDefWall (0 :: 0 :: z :: Zs)) =
        consQZCodeDefWall 1 (qZAndPsiFromDefWall [0, 0, zCap z] (qZCodeDefWall Zs)).1
      rw [hq00z]
    have hcat1 : zCatDefWall (z + 1) = zCatDefWall (zCap z + 1) := by
      dsimp [zCap]; split
      · rfl
      · rw [zCat_ge2 (z + 1) (by omega)]; rfl
    have hqOut : qZCodeDefWall ((z + 1) :: Zs) =
        (qZAndPsiFromDefWall [zCap z + 1] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall (zCatDefWall (z + 1)) (qZCodeDefWall Zs) =
        consQZCodeDefWall (zCatDefWall (zCap z + 1)) (qZCodeDefWall Zs)
      rw [hcat1]
    refine ⟨hqIn, hqOut, ?_⟩
    have hpIn : psiEvDefWall (1 :: 0 :: 0 :: z :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall z (qZCodeDefWall Zs) +
        deltaPsiEvCodeDefWall 1 (qZCodeDefWall (0 :: 0 :: z :: Zs)) := by
      change psiEvDefWall Zs + deltaPsiEvCodeDefWall z (qZCodeDefWall Zs) + 0 + 0 +
        deltaPsiEvCodeDefWall 1 (qZCodeDefWall (0 :: 0 :: z :: Zs)) = _
      omega
    have hpOut : psiEvDefWall ((z + 1) :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall (z + 1) (qZCodeDefWall Zs) := rfl
    have hwIn : (qZAndPsiFromDefWall [1, 0, 0, zCap z] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) +
        deltaPsiEvCodeDefWall 1 (qZAndPsiFromDefWall [0, 0, zCap z] (qZCodeDefWall Zs)).1 := by
      change 0 + deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) + 0 + 0 +
        deltaPsiEvCodeDefWall 1 (qZAndPsiFromDefWall [0, 0, zCap z] (qZCodeDefWall Zs)).1 = _
      omega
    have hwOut : (qZAndPsiFromDefWall [zCap z + 1] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z + 1) (qZCodeDefWall Zs) := by
      change 0 + deltaPsiEvCodeDefWall (zCap z + 1) (qZCodeDefWall Zs) = _; omega
    rw [hpIn, hpOut, hq00z, hwIn, hwOut]
    set d1 := deltaPsiEvCodeDefWall 1 (qZAndPsiFromDefWall [0, 0, zCap z] (qZCodeDefWall Zs)).1
    dsimp [zCap]; split
    · omega
    · have s1 := delta_shift 2 (z - 2) (qZCodeDefWall Zs) (by omega)
      have s2 := delta_shift 3 (z - 2) (qZCodeDefWall Zs) (by omega)
      have e1 : (z - 2) + 2 = z := by omega
      have e2 : (z - 2) + 3 = z + 1 := by omega
      rw [e1] at s1; rw [e2] at s2
      change _ = ((deltaPsiEvCodeDefWall 3 (qZCodeDefWall Zs) : Int) -
                  ((deltaPsiEvCodeDefWall 2 (qZCodeDefWall Zs) + d1 : ℕ) : Int))
      omega
  have sym_D8 : ∀ (z : ℕ) (Zs : List ℕ),
      let q := qZCodeDefWall Zs
      let qwIn := qZAndPsiFromDefWall [0, zCap z + 2] q
      let qwOut := qZAndPsiFromDefWall [zCap z] q
      qZCodeDefWall (0 :: (z + 2) :: Zs) = qwIn.1 ∧
      qZCodeDefWall (z :: Zs) = qwOut.1 ∧
      (psiEvDefWall (z :: Zs) : Int) - (psiEvDefWall (0 :: (z + 2) :: Zs) : Int) =
        (qwOut.2 : Int) - (qwIn.2 : Int) := by
    intro z Zs
    have hq2 : qZCodeDefWall ((z + 2) :: Zs) =
        (qZAndPsiFromDefWall [zCap z + 2] (qZCodeDefWall Zs)).1 := (sym_D14 z Zs).1
    have hqIn : qZCodeDefWall (0 :: (z + 2) :: Zs) =
        (qZAndPsiFromDefWall [0, zCap z + 2] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall 0 (qZCodeDefWall ((z + 2) :: Zs)) =
        consQZCodeDefWall 0 (qZAndPsiFromDefWall [zCap z + 2] (qZCodeDefWall Zs)).1
      rw [hq2]
    have hqOut : qZCodeDefWall (z :: Zs) =
        (qZAndPsiFromDefWall [zCap z] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall (zCatDefWall z) (qZCodeDefWall Zs) =
        consQZCodeDefWall (zCatDefWall (zCap z)) (qZCodeDefWall Zs)
      rw [hzCat_cap z]
    refine ⟨hqIn, hqOut, ?_⟩
    have hpIn : psiEvDefWall (0 :: (z + 2) :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall (z + 2) (qZCodeDefWall Zs) := by
      change psiEvDefWall Zs + deltaPsiEvCodeDefWall (z + 2) (qZCodeDefWall Zs) + 0 = _; omega
    have hpOut : psiEvDefWall (z :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall z (qZCodeDefWall Zs) := rfl
    have hwIn : (qZAndPsiFromDefWall [0, zCap z + 2] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z + 2) (qZCodeDefWall Zs) := by
      change 0 + deltaPsiEvCodeDefWall (zCap z + 2) (qZCodeDefWall Zs) + 0 = _; omega
    have hwOut : (qZAndPsiFromDefWall [zCap z] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) := by
      change 0 + deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) = _; omega
    rw [hpIn, hpOut, hwIn, hwOut]
    dsimp [zCap]; split
    · omega
    · have s1 := delta_shift 2 (z - 2) (qZCodeDefWall Zs) (by omega)
      have s2 := delta_shift 4 (z - 2) (qZCodeDefWall Zs) (by omega)
      have e1 : (z - 2) + 2 = z := by omega
      have e2 : (z - 2) + 4 = z + 2 := by omega
      rw [e1] at s1; rw [e2] at s2
      change _ = ((deltaPsiEvCodeDefWall 2 (qZCodeDefWall Zs) : Int) -
                  (deltaPsiEvCodeDefWall 4 (qZCodeDefWall Zs) : Int))
      omega
  have sym_D13 : ∀ (z : ℕ) (Zs : List ℕ),
      let q := qZCodeDefWall Zs
      let qwIn := qZAndPsiFromDefWall [1, zCap z + 3] q
      let qwOut := qZAndPsiFromDefWall [zCap z] q
      qZCodeDefWall (1 :: (z + 3) :: Zs) = qwIn.1 ∧
      qZCodeDefWall (z :: Zs) = qwOut.1 ∧
      (psiEvDefWall (z :: Zs) : Int) - (psiEvDefWall (1 :: (z + 3) :: Zs) : Int) =
        (qwOut.2 : Int) - (qwIn.2 : Int) := by
    intro z Zs
    have hc3a : zCatDefWall (z + 3) = 2 := zCat_ge2 (z + 3) (by omega)
    have hc3b : zCatDefWall (zCap z + 3) = 2 := zCat_ge2 (zCap z + 3) (by omega)
    have hq3 : qZCodeDefWall ((z + 3) :: Zs) =
        (qZAndPsiFromDefWall [zCap z + 3] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall (zCatDefWall (z + 3)) (qZCodeDefWall Zs) =
        consQZCodeDefWall (zCatDefWall (zCap z + 3)) (qZCodeDefWall Zs)
      rw [hc3a, hc3b]
    have hqIn : qZCodeDefWall (1 :: (z + 3) :: Zs) =
        (qZAndPsiFromDefWall [1, zCap z + 3] (qZCodeDefWall Zs)).1 := by
      change consQZCodeDefWall 1 (qZCodeDefWall ((z + 3) :: Zs)) =
        consQZCodeDefWall 1 (qZAndPsiFromDefWall [zCap z + 3] (qZCodeDefWall Zs)).1
      rw [hq3]
    have hqOut : qZCodeDefWall (z :: Zs) =
        (qZAndPsiFromDefWall [zCap z] (qZCodeDefWall Zs)).1 := (sym_D8 z Zs).2.1
    refine ⟨hqIn, hqOut, ?_⟩
    have hpIn : psiEvDefWall (1 :: (z + 3) :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall (z + 3) (qZCodeDefWall Zs) +
        deltaPsiEvCodeDefWall 1 (qZCodeDefWall ((z + 3) :: Zs)) := rfl
    have hpOut : psiEvDefWall (z :: Zs) =
        psiEvDefWall Zs + deltaPsiEvCodeDefWall z (qZCodeDefWall Zs) := rfl
    have hwIn : (qZAndPsiFromDefWall [1, zCap z + 3] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z + 3) (qZCodeDefWall Zs) +
        deltaPsiEvCodeDefWall 1 (qZAndPsiFromDefWall [zCap z + 3] (qZCodeDefWall Zs)).1 := by
      change 0 + deltaPsiEvCodeDefWall (zCap z + 3) (qZCodeDefWall Zs) +
        deltaPsiEvCodeDefWall 1 (qZAndPsiFromDefWall [zCap z + 3] (qZCodeDefWall Zs)).1 = _; omega
    have hwOut : (qZAndPsiFromDefWall [zCap z] (qZCodeDefWall Zs)).2 =
        deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) := by
      change 0 + deltaPsiEvCodeDefWall (zCap z) (qZCodeDefWall Zs) = _; omega
    rw [hpIn, hpOut, hq3, hwIn, hwOut]
    set d1 := deltaPsiEvCodeDefWall 1 (qZAndPsiFromDefWall [zCap z + 3] (qZCodeDefWall Zs)).1
    dsimp [zCap]; split
    · omega
    · have s1 := delta_shift 2 (z - 2) (qZCodeDefWall Zs) (by omega)
      have s2 := delta_shift 5 (z - 2) (qZCodeDefWall Zs) (by omega)
      have e1 : (z - 2) + 2 = z := by omega
      have e2 : (z - 2) + 5 = z + 3 := by omega
      rw [e1] at s1; rw [e2] at s2
      change _ = ((deltaPsiEvCodeDefWall 2 (qZCodeDefWall Zs) : Int) -
                  ((deltaPsiEvCodeDefWall 5 (qZCodeDefWall Zs) + d1 : ℕ) : Int))
      omega
  -- Universal rule closure for vecMDefWall bbot Mc
  have vecM_rules : ∀ (bbot : ℕ) (Mc : List ℕ),
      (bbot = 1 ∨ bbot = 2) → (∀ m ∈ Mc, m ≤ 3) →
      let u := vecMDefWall bbot Mc
      let qw100 := qZAndPsiFromDefWall [1, 0, 0] 0
      tropLeDefWall (tropAddDefWall (some (-(qw100.2 : Int))) (getOptTrieDefWall u (scT1DefWall 0)))
        (getOptTrieDefWall u (scFDefWall qw100.1)) = true ∧
      (∀ q < 198,
        let qw6 := qZAndPsiFromDefWall [0, 0] q
        let qw7In := qZAndPsiFromDefWall [0, 1] q
        let qw7Out := qZAndPsiFromDefWall [0] q
        let qw11 := qZAndPsiFromDefWall [1, 1] q
        let qw12In := qZAndPsiFromDefWall [1, 2] q
        let qw12Out := qZAndPsiFromDefWall [0] q
        tropLeDefWall (tropAddDefWall (some (-(qw6.2 : Int)))
          (getOptTrieDefWall (vecMDefWall bbot (0 :: Mc)) (scFDefWall q)))
          (getOptTrieDefWall u (scFDefWall qw6.1)) = true ∧
        tropLeDefWall (tropAddDefWall (some ((qw7Out.2 : Int) - (qw7In.2 : Int)))
          (getOptTrieDefWall (vecMDefWall bbot (0 :: Mc)) (scTDefWall qw7Out.1)))
          (getOptTrieDefWall u (scFDefWall qw7In.1)) = true ∧
        tropLeDefWall (tropAddDefWall (some (-(qw11.2 : Int)))
          (getOptTrieDefWall (vecMDefWall bbot (2 :: Mc)) (scFDefWall q)))
          (getOptTrieDefWall u (scFDefWall qw11.1)) = true ∧
        tropLeDefWall (tropAddDefWall (some ((qw12Out.2 : Int) - (qw12In.2 : Int)))
          (getOptTrieDefWall (vecMDefWall bbot (2 :: Mc)) (scTDefWall qw12Out.1)))
          (getOptTrieDefWall u (scFDefWall qw12In.1)) = true ∧
        ∀ z < 3,
          let qw14In := qZAndPsiFromDefWall [z + 2] q
          let qw14Out := qZAndPsiFromDefWall [0, 0, z] q
          let qw10In := qZAndPsiFromDefWall [1, 0, 0, z] q
          let qw10Out := qZAndPsiFromDefWall [z + 1] q
          let qw8In := qZAndPsiFromDefWall [0, z + 2] q
          let qw8Out := qZAndPsiFromDefWall [z] q
          let qw13In := qZAndPsiFromDefWall [1, z + 3] q
          tropLeDefWall (tropAddDefWall (some ((qw14Out.2 : Int) - (qw14In.2 : Int)))
            (getOptTrieDefWall u (scTDefWall qw14Out.1)))
            (getOptTrieDefWall u (scFDefWall qw14In.1)) = true ∧
          tropLeDefWall (tropAddDefWall (some ((qw10Out.2 : Int) - (qw10In.2 : Int)))
            (getOptTrieDefWall u (scT1DefWall qw10Out.1)))
            (getOptTrieDefWall u (scFDefWall qw10In.1)) = true ∧
          tropLeDefWall (tropAddDefWall (some ((qw8Out.2 : Int) - (qw8In.2 : Int)))
            (getOptTrieDefWall (vecMDefWall bbot (1 :: Mc)) (scFDefWall qw8Out.1)))
            (getOptTrieDefWall u (scFDefWall qw8In.1)) = true ∧
          tropLeDefWall (tropAddDefWall (some ((qw8Out.2 : Int) - (qw13In.2 : Int)))
            (getOptTrieDefWall (vecMDefWall bbot (3 :: Mc)) (scFDefWall qw8Out.1)))
            (getOptTrieDefWall u (scFDefWall qw13In.1)) = true) := by
    intro bbot Mc hbbot hMc
    cases Mc with
    | nil =>
      set u := vecMDefWall bbot []
      have hv : checkVecClosed2DefWall u = true := by
        rcases hbbot with rfl | rfl <;> [exact hVec1; exact hVec2]
      unfold checkVecClosed2DefWall at hv
      rw [strictOptTrie_eq, strictOptTrie_eq, strictOptTrie_eq, strictOptTrie_eq] at hv
      dsimp only at hv
      rcases band_mp hv with ⟨hv100, hv_all⟩
      refine ⟨hv100, fun q hq => ?_⟩
      rcases band_mp (extract_allUpTo hv_all q hq) with ⟨hvq5, hvz_all⟩
      rcases band_mp hvq5 with ⟨hvq4, hv12⟩
      rcases band_mp hvq4 with ⟨hvq3, hv11⟩
      rcases band_mp hvq3 with ⟨hvq2, hv7⟩
      rcases band_mp hvq2 with ⟨_, hv6⟩
      refine ⟨hv6, hv7, hv11, hv12, fun z hz => ?_⟩
      rcases band_mp (extract_allUpTo hvz_all z hz) with ⟨hvz3, hv13⟩
      rcases band_mp hvz3 with ⟨hvz2, hv8⟩
      rcases band_mp hvz2 with ⟨hv14, hv10⟩
      exact ⟨hv14, hv10, hv8, hv13⟩
    | cons d Ms =>
      have hd : d ≤ 3 := hMc d List.mem_cons_self
      set matD := matForDigitDefWall d
      set u' := vecMDefWall bbot Ms
      have hmD := hMatAll d hd
      unfold checkMatDAllDefWall at hmD
      rw [strictTrie_eq, strictTrie_eq, strictTrie_eq, strictTrie_eq] at hmD
      dsimp only at hmD
      rcases band_mp hmD with ⟨hm100, hm_all⟩
      have push_helper : ∀ (dp limitDp cCur cNxt wOut wIn : ℕ),
          cNxt < limitDp →
          domRow2DefWall (getRowTrieDefWall matD cCur)
            (getRowTrieDefWall (compMatTrieDefWall (matForDigitDefWall dp) matD 0 1 limitDp) cNxt)
            wOut (Nat.add wIn 100) = true →
          tropLeDefWall (tropAddDefWall (some ((wOut : Int) - (wIn : Int)))
            (getOptTrieDefWall (vecMDefWall bbot (dp :: d :: Ms)) cNxt))
            (getOptTrieDefWall (vecMDefWall bbot (d :: Ms)) cCur) = true := by
        intro dp limitDp cCur cNxt wOut wIn hcNxt hdom
        have hs := domRow2_sound_200 _ _ wOut wIn u' hdom
        rw [getRowTrie_compMat _ _ 0 1 limitDp cNxt (by omega), evalRow200_compRowTree] at hs
        simpa only [vecMDefWall, getOptTrie_stepVec] using hs
      refine ⟨?_, fun q hq => ?_⟩
      · have hs := domRow2_sound_100 _ _ 0 (qZAndPsiFromDefWall [1, 0, 0] 0).2 u' hm100
        simpa only [vecMDefWall, getOptTrie_stepVec, Int.ofNat_zero, _root_.zero_sub] using hs
      · rcases band_mp (extract_allUpTo hm_all q hq) with ⟨hmq4, hmz_all⟩
        rcases band_mp hmq4 with ⟨hmq3, hm12⟩
        rcases band_mp hmq3 with ⟨hmq2, hm11⟩
        rcases band_mp hmq2 with ⟨hm6, hm7⟩
        have hqw7_lt : (qZAndPsiFromDefWall [0] q).1 < 198 := hcons_lt 0 (by omega) q hq
        have hscF_q : scFDefWall q < 396 := by unfold scFDefWall; omega
        have hscT_7 : scTDefWall (qZAndPsiFromDefWall [0] q).1 < 396 := by unfold scTDefWall; omega
        refine ⟨?_, push_helper 0 396 _ _ _ _ hscT_7 hm7, ?_, push_helper 2 396 _ _ _ _ hscT_7 hm12, fun z hz => ?_⟩
        · have hs := push_helper 0 396 _ _ _ _ hscF_q hm6
          simpa only [Int.ofNat_zero, _root_.zero_sub] using hs
        · have hs := push_helper 2 396 _ _ _ _ hscF_q hm11
          simpa only [Int.ofNat_zero, _root_.zero_sub] using hs
        · rcases band_mp (extract_allUpTo hmz_all z hz) with ⟨hmz3, hm13⟩
          rcases band_mp hmz3 with ⟨hmz2, hm8⟩
          rcases band_mp hmz2 with ⟨hm14, hm10⟩
          have hzCat_lt : zCatDefWall z < 3 := by unfold zCatDefWall; split <;> [omega; (split <;> omega)]
          have hqw8_lt : scFDefWall (qZAndPsiFromDefWall [z] q).1 < 198 := hcons_lt (zCatDefWall z) hzCat_lt q hq
          refine ⟨?_, ?_, push_helper 1 198 _ _ _ _ hqw8_lt hm8, push_helper 3 198 _ _ _ _ hqw8_lt hm13⟩
          · have hs := domRow2_sound_100 _ _ _ _ u' hm14
            simpa only [vecMDefWall, getOptTrie_stepVec] using hs
          · have hs := domRow2_sound_100 _ _ _ _ u' hm10
            simpa only [vecMDefWall, getOptTrie_stepVec] using hs
  -- Bridge from phiMicro true Mc to scT
  have phi_true_le_scT : ∀ (bbot : ℕ) (Mc : List ℕ) (Z : List ℕ),
      tropLeDefWall (phiMicroDefWall true Mc bbot Z)
        (tropAddDefWall (some (psiEvDefWall Z : Int))
          (getOptTrieDefWall (vecMDefWall bbot Mc) (scTDefWall (qZCodeDefWall Z)))) = true := by
    intro bbot Mc Z
    cases Mc with
    | nil => exact tropLe_refl _
    | cons d Ms =>
      cases d with
      | zero => exact tropLe_refl _
      | succ d' =>
        cases d' with
        | succ _ => exact tropLe_refl _
        | zero =>
          have hq := extract_allUpTo hC1 (qZCodeDefWall Z) (hqZ_lt198 Z)
          rcases band_mp hq with ⟨hq7, _⟩
          rcases band_mp hq7 with ⟨hq6, _⟩
          rcases band_mp hq6 with ⟨hq5, _⟩
          rcases band_mp hq5 with ⟨hq4, _⟩
          rcases band_mp hq4 with ⟨hq3, _⟩
          rcases band_mp hq3 with ⟨_, hm1_t⟩
          have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms) hm1_t
          rw [evalRow_singleton_100] at hs
          simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec]
          exact tropAdd_mono_right _ hs
  have iter_add : ∀ (a b : ℕ) (s s_mid : Bool × List ℕ × List ℕ),
      iterStepDefWall a s = some s_mid →
      iterStepDefWall (a + b) s = iterStepDefWall b s_mid := by
    intro a b s s_mid ha
    induction a generalizing s with
    | zero =>
      simp only [iterStepDefWall, Option.some.injEq] at ha
      subst ha; simp only [Nat.zero_add]
    | succ a' ih =>
      simp only [iterStepDefWall] at ha
      cases hs : stepDefaultDefWall s with
      | none => rw [hs] at ha; cases ha
      | some s1 =>
        rw [hs] at ha
        rw [Nat.succ_add, iterStepDefWall, hs]
        exact ih s1 ha
  -- Helper to convert dw-shifted vector inequality into phiMicro inequality
  have shift_tropLe : ∀ (pIn pOut : ℕ) (dw : Int) (vOut vIn : Option Int),
      (pOut : Int) - (pIn : Int) = dw →
      tropLeDefWall (tropAddDefWall (some dw) vOut) vIn = true →
      tropLeDefWall (tropAddDefWall (some (pOut : Int)) vOut)
        (tropAddDefWall (some (pIn : Int)) vIn) = true := by
    intro pIn pOut dw vOut vIn hdw hle
    have h1 := tropAdd_mono_right (pIn : Int) hle
    rw [tropAdd_assoc_some, show (pIn : Int) + dw = (pOut : Int) by omega] at h1
    exact h1
  -- Main micro-step simulation
  intro U U' dk after_d0 htcore e_in
  rcases htcore with ⟨_, hnoB_U', n, Z_end, _, hn, hZend_rep, hmin, _⟩
  have hsim : ∀ (rem : ℕ) (isER : Bool) (Mc : List ℕ) (bbot : ℕ) (Z : List ℕ),
      (bbot = 1 ∨ bbot = 2) →
      (∀ m ∈ Mc, m ≤ 3) →
      iterStepDefWall rem (isER, Mc ++ [bbot, 0, 0], Z) =
        some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) →
      (∀ i < rem, ∀ b_i M_i Z_i,
        iterStepDefWall i (isER, Mc ++ [bbot, 0, 0], Z) = some (b_i, M_i, Z_i) →
        ¬ (b_i = true ∧ M_i = [1, 0, 0])) →
      tropLeDefWall (phiMicroDefWall true [] 1 (0 :: 0 :: 0 :: Z_end))
        (phiMicroDefWall isER Mc bbot Z) = true := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro isER Mc bbot Z hbbot hMc hrem hno
      cases rem with
      | zero =>
        simp only [iterStepDefWall, Option.some.injEq, Prod.mk.injEq] at hrem
        rcases hrem with ⟨rfl, hM_eq, rfl⟩
        have hlen := congrArg List.length hM_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hMc_nil : Mc = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hMc_nil
        simp only [List.nil_append, List.cons.injEq] at hM_eq
        rcases hM_eq with ⟨rfl, _⟩
        exact tropLe_refl _
      | succ r =>
        have hnot_stop : ¬ (isER = true ∧ Mc ++ [bbot, 0, 0] = [1, 0, 0]) :=
          hno 0 (by omega) isER (Mc ++ [bbot, 0, 0]) Z rfl
        have step1_close : ∀ (isER' : Bool) (Mc' : List ℕ) (bbot' : ℕ) (Z' : List ℕ),
            (bbot' = 1 ∨ bbot' = 2) →
            (∀ m ∈ Mc', m ≤ 3) →
            stepDefaultDefWall (isER, Mc ++ [bbot, 0, 0], Z) =
              some (isER', Mc' ++ [bbot', 0, 0], Z') →
            tropLeDefWall (phiMicroDefWall isER' Mc' bbot' Z')
              (phiMicroDefWall isER Mc bbot Z) = true →
            tropLeDefWall (phiMicroDefWall true [] 1 (0 :: 0 :: 0 :: Z_end))
              (phiMicroDefWall isER Mc bbot Z) = true := by
          intro isER' Mc' bbot' Z' hb' hMc' hst hphi
          have hrem' : iterStepDefWall r (isER', Mc' ++ [bbot', 0, 0], Z') =
              some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
            simpa only [iterStepDefWall, hst] using hrem
          have hno' : ∀ i < r, ∀ b_i M_i Z_i,
              iterStepDefWall i (isER', Mc' ++ [bbot', 0, 0], Z') = some (b_i, M_i, Z_i) →
              ¬ (b_i = true ∧ M_i = [1, 0, 0]) := by
            intro i hi b_i M_i Z_i hi_eq
            apply hno (i + 1) (by omega) b_i M_i Z_i
            simpa only [iterStepDefWall, hst] using hi_eq
          exact tropLe_trans (ih r (by omega) isER' Mc' bbot' Z' hb' hMc' hrem' hno') hphi
        cases isER with
        | false =>
          rcases vecM_rules bbot Mc hbbot hMc with ⟨hR100, hRules⟩
          cases Z with
          | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem
          | cons z0 Zs =>
            cases z0 with
            | zero =>
              cases Zs with
              | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem
              | cons z1 Zs1 =>
                have hRq := hRules (qZCodeDefWall Zs1) (hqZ_lt198 Zs1)
                cases z1 with
                | zero =>
                  -- D6: 0 :: 0 :: Zs1 -> (false, 0 :: Mc, Zs1)
                  apply step1_close false (0 :: Mc) bbot Zs1 hbbot
                    (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                    rfl
                  rcases qZFrom_split [0, 0] Zs1 with ⟨hq6, hp6⟩
                  change qZCodeDefWall (0 :: 0 :: Zs1) = _ at hq6
                  change psiEvDefWall (0 :: 0 :: Zs1) = _ at hp6
                  simp only [phiMicroDefWall, hq6]
                  exact shift_tropLe _ _ _ _ _ (by rw [hp6]; omega) hRq.1
                | succ z1' =>
                  cases z1' with
                  | zero =>
                    -- D7: 0 :: 1 :: Zs1 -> (true, 0 :: Mc, 0 :: Zs1)
                    apply step1_close true (0 :: Mc) bbot (0 :: Zs1) hbbot
                      (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                      rfl
                    rcases qZFrom_split [0, 1] Zs1 with ⟨hq7i, hp7i⟩
                    rcases qZFrom_split [0] Zs1 with ⟨hq7o, hp7o⟩
                    change qZCodeDefWall (0 :: 1 :: Zs1) = _ at hq7i
                    change psiEvDefWall (0 :: 1 :: Zs1) = _ at hp7i
                    change qZCodeDefWall (0 :: Zs1) = _ at hq7o
                    change psiEvDefWall (0 :: Zs1) = _ at hp7o
                    simp only [phiMicroDefWall, hq7i, hq7o]
                    exact shift_tropLe (psiEvDefWall (0 :: 1 :: Zs1)) (psiEvDefWall (0 :: Zs1)) _ _ _
                      (by rw [hp7i, hp7o]; omega) hRq.2.1
                  | succ z =>
                    -- D8: 0 :: (z + 2) :: Zs1 -> (false, 1 :: Mc, z :: Zs1)
                    apply step1_close false (1 :: Mc) bbot (z :: Zs1) hbbot
                      (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                      rfl
                    rcases sym_D8 z Zs1 with ⟨hq8i, hq8o, hdw8⟩
                    have hRz := (hRq.2.2.2.2 (zCap z) (hzCap_lt z)).2.2.1
                    simp only [phiMicroDefWall, hq8i, hq8o]
                    exact shift_tropLe _ _ _ _ _ hdw8 hRz
            | succ z0' =>
              cases z0' with
              | zero =>
                cases Zs with
                | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem
                | cons z1 Zs1 =>
                  cases z1 with
                  | zero =>
                    cases Zs1 with
                    | nil => simp [iterStepDefWall, stepDefaultDefWall] at hrem
                    | cons z2 Zs2 =>
                      cases z2 with
                      | succ _ => simp [iterStepDefWall, stepDefaultDefWall] at hrem
                      | zero =>
                        cases Zs2 with
                        | nil =>
                          -- D10_0: [1, 0, 0] -> (true, 1 :: Mc, [])
                          apply step1_close true (1 :: Mc) bbot [] hbbot
                            (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                            rfl
                          rcases qZFrom_split [1, 0, 0] [] with ⟨hq100, hp100⟩
                          change qZCodeDefWall [1, 0, 0] = (qZAndPsiFromDefWall [1, 0, 0] 0).1 at hq100
                          change psiEvDefWall [1, 0, 0] = 0 + (qZAndPsiFromDefWall [1, 0, 0] 0).2 at hp100
                          have hq_nil : qZCodeDefWall [] = 0 := rfl
                          have hp_nil : psiEvDefWall [] = 0 := rfl
                          simp only [phiMicroDefWall, hq100, hq_nil]
                          exact shift_tropLe (psiEvDefWall [1, 0, 0]) (psiEvDefWall []) _ _ _
                            (by rw [hp_nil, hp100]; omega) hR100
                        | cons z3 Zs3 =>
                          -- D10_pos: 1 :: 0 :: 0 :: z3 :: Zs3 -> (true, 1 :: Mc, (z3 + 1) :: Zs3)
                          apply step1_close true (1 :: Mc) bbot ((z3 + 1) :: Zs3) hbbot
                            (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                            rfl
                          rcases sym_D10_pos z3 Zs3 with ⟨hq10i, hq10o, hdw10⟩
                          have hRz := ((hRules (qZCodeDefWall Zs3) (hqZ_lt198 Zs3)).2.2.2.2
                            (zCap z3) (hzCap_lt z3)).2.1
                          simp only [phiMicroDefWall, hq10i, hq10o]
                          exact shift_tropLe _ _ _ _ _ hdw10 hRz
                  | succ z1' =>
                    have hRq := hRules (qZCodeDefWall Zs1) (hqZ_lt198 Zs1)
                    cases z1' with
                    | zero =>
                      -- D11: 1 :: 1 :: Zs1 -> (false, 2 :: Mc, Zs1)
                      apply step1_close false (2 :: Mc) bbot Zs1 hbbot
                        (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                        rfl
                      rcases qZFrom_split [1, 1] Zs1 with ⟨hq11, hp11⟩
                      change qZCodeDefWall (1 :: 1 :: Zs1) = _ at hq11
                      change psiEvDefWall (1 :: 1 :: Zs1) = _ at hp11
                      simp only [phiMicroDefWall, hq11]
                      exact shift_tropLe (psiEvDefWall (1 :: 1 :: Zs1)) (psiEvDefWall Zs1) _ _ _
                        (by rw [hp11]; omega) hRq.2.2.1
                    | succ z1'' =>
                      cases z1'' with
                      | zero =>
                        -- D12: 1 :: 2 :: Zs1 -> (true, 2 :: Mc, 0 :: Zs1)
                        apply step1_close true (2 :: Mc) bbot (0 :: Zs1) hbbot
                          (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                          rfl
                        rcases qZFrom_split [1, 2] Zs1 with ⟨hq12i, hp12i⟩
                        rcases qZFrom_split [0] Zs1 with ⟨hq12o, hp12o⟩
                        change qZCodeDefWall (1 :: 2 :: Zs1) = _ at hq12i
                        change psiEvDefWall (1 :: 2 :: Zs1) = _ at hp12i
                        change qZCodeDefWall (0 :: Zs1) = _ at hq12o
                        change psiEvDefWall (0 :: Zs1) = _ at hp12o
                        simp only [phiMicroDefWall, hq12i, hq12o]
                        exact shift_tropLe (psiEvDefWall (1 :: 2 :: Zs1)) (psiEvDefWall (0 :: Zs1)) _ _ _
                          (by rw [hp12i, hp12o]; omega) hRq.2.2.2.1
                      | succ z =>
                        -- D13: 1 :: (z + 3) :: Zs1 -> (false, 3 :: Mc, z :: Zs1)
                        apply step1_close false (3 :: Mc) bbot (z :: Zs1) hbbot
                          (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMc m hm2)
                          rfl
                        rcases sym_D13 z Zs1 with ⟨hq13i, hq13o, hdw13⟩
                        have hRz := (hRq.2.2.2.2 (zCap z) (hzCap_lt z)).2.2.2
                        simp only [phiMicroDefWall, hq13i, hq13o]
                        exact shift_tropLe _ _ _ _ _ hdw13 hRz
              | succ z =>
                -- D14: (z + 2) :: Zs -> (true, Mc, 0 :: 0 :: z :: Zs)
                apply step1_close true Mc bbot (0 :: 0 :: z :: Zs) hbbot hMc rfl
                rcases sym_D14 z Zs with ⟨hq14i, hq14o, hdw14⟩
                have hRz := ((hRules (qZCodeDefWall Zs) (hqZ_lt198 Zs)).2.2.2.2
                  (zCap z) (hzCap_lt z)).1
                have hscT := shift_tropLe _ _ _ _ _ hdw14 hRz
                rw [← hq14i, ← hq14o] at hscT
                exact tropLe_trans (phi_true_le_scT bbot Mc (0 :: 0 :: z :: Zs)) hscT
        | true =>
          cases Mc with
          | nil =>
            rcases hbbot with rfl | rfl
            · exact False.elim (hnot_stop ⟨rfl, rfl⟩)
            · -- E3 on [2, 0, 0] -> (false, [1, 0, 0], 0 :: Z)
              apply step1_close false [] 1 (0 :: Z) (Or.inl rfl) (by simp) rfl
              rcases qZFrom_split [0] Z with ⟨hq0, hp0⟩
              change qZCodeDefWall (0 :: Z) = _ at hq0
              change psiEvDefWall (0 :: Z) = psiEvDefWall Z + 0 at hp0
              have hv21 := extract_allUpTo hV2V1 (qZCodeDefWall Z) (hqZ_lt198 Z)
              simp only [phiMicroDefWall, vecMDefWall, hq0, hp0, Nat.add_zero]
              exact tropAdd_mono_right _ hv21
          | cons d Ms =>
            have hd : d ≤ 3 := hMc d List.mem_cons_self
            have hMs : ∀ m ∈ Ms, m ≤ 3 := fun m hm => hMc m (List.mem_cons_of_mem _ hm)
            have hqC1 := extract_allUpTo hC1 (qZCodeDefWall Z) (hqZ_lt198 Z)
            rcases band_mp hqC1 with ⟨hqC1_7, hm3_t1⟩
            rcases band_mp hqC1_7 with ⟨hqC1_6, hm3_t⟩
            rcases band_mp hqC1_6 with ⟨hqC1_5, hm2_t1⟩
            rcases band_mp hqC1_5 with ⟨hqC1_4, hm2_t⟩
            rcases band_mp hqC1_4 with ⟨hqC1_3, hm1_t1⟩
            rcases band_mp hqC1_3 with ⟨hqC1_2, _⟩
            rcases band_mp hqC1_2 with ⟨hm0_t, hm0_t1⟩
            rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
            · -- E1: 0 :: Ms -> (true, Ms, 0 :: 0 :: Z)
              apply step1_close true Ms bbot (0 :: 0 :: Z) hbbot hMs rfl
              have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms) hm0_t
              rw [evalRow_singleton_100] at hs
              rcases qZFrom_split [0, 0] Z with ⟨hq00, hp00⟩
              change qZCodeDefWall (0 :: 0 :: Z) = _ at hq00
              change psiEvDefWall (0 :: 0 :: Z) = psiEvDefWall Z + 0 at hp00
              have hsc := phi_true_le_scT bbot Ms (0 :: 0 :: Z)
              rw [hq00, hp00, Nat.add_zero] at hsc
              simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec]
              exact tropLe_trans hsc (tropAdd_mono_right _ hs)
            · -- d = 1: check Ms
              cases Ms with
              | nil =>
                -- 4-step U1pos on [1, bbot, 0, 0] (bbot ∈ {1, 2})
                have h4 : iterStepDefWall 4 (true, [1] ++ [bbot, 0, 0], Z) =
                    some (true, [] ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) := by
                  rcases hbbot with rfl | rfl <;> rfl
                have hr_ge3 : 3 ≤ r := by
                  by_contra hlt
                  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
                    rcases hbbot with rfl | rfl <;>
                    simp [iterStepDefWall, stepDefaultDefWall] at hrem
                have hrem4 : iterStepDefWall (r + 1 - 4) (true, [] ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) =
                    some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
                  have heq : r + 1 = 4 + (r + 1 - 4) := by omega
                  rw [heq, iter_add 4 (r + 1 - 4) _ _ h4] at hrem
                  exact hrem
                have hno4 : ∀ i < r + 1 - 4, ∀ b_i M_i Z_i,
                    iterStepDefWall i (true, [] ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) = some (b_i, M_i, Z_i) →
                    ¬ (b_i = true ∧ M_i = [1, 0, 0]) := by
                  intro i hi b_i M_i Z_i hi_eq
                  apply hno (4 + i) (by omega) b_i M_i Z_i
                  rw [iter_add 4 i _ _ h4]; exact hi_eq
                have hih := ih (r + 1 - 4) (by omega) true [] bbot (0 :: 0 :: 0 :: Z) hbbot (by simp) hrem4 hno4
                apply tropLe_trans hih
                rcases qZFrom_split [0, 0, 0] Z with ⟨hq000, hp000⟩
                change qZCodeDefWall (0 :: 0 :: 0 :: Z) = _ at hq000
                change psiEvDefWall (0 :: 0 :: 0 :: Z) = psiEvDefWall Z + 0 at hp000
                have hv_closed : checkVecClosed2DefWall (vecMDefWall bbot []) = true := by
                  rcases hbbot with rfl | rfl <;> [exact hVec1; exact hVec2]
                unfold checkVecClosed2DefWall at hv_closed
                rw [strictOptTrie_eq, strictOptTrie_eq, strictOptTrie_eq, strictOptTrie_eq] at hv_closed
                dsimp only at hv_closed
                have hu1_q := extract_allUpTo (band_mp hv_closed).2 (qZCodeDefWall Z) (hqZ_lt198 Z)
                have hu1 := (band_mp (band_mp (band_mp (band_mp (band_mp hu1_q).1).1).1).1).1
                simp only [phiMicroDefWall, hq000, hp000, Nat.add_zero]
                exact tropAdd_mono_right _ hu1
              | cons d2 Ms2 =>
                have hd2 : d2 ≤ 3 := hMs d2 List.mem_cons_self
                rcases (by omega : d2 = 0 ∨ d2 = 1 ∨ d2 = 2 ∨ d2 = 3) with rfl | rfl | rfl | rfl
                · -- E2a: 1 :: 0 :: Ms2 -> (true, 1 :: Ms2, 1 :: Z)
                  apply step1_close true (1 :: Ms2) bbot (1 :: Z) hbbot
                    (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMs m (List.mem_cons_of_mem _ hm2))
                    rfl
                  have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms2) hm0_t1
                  rw [evalRow_singleton_add100] at hs
                  rcases qZFrom_split [1] Z with ⟨hq1, hp1⟩
                  change qZCodeDefWall (1 :: Z) = _ at hq1
                  change psiEvDefWall (1 :: Z) = _ at hp1
                  simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec, hq1]
                  exact shift_tropLe _ _ _ _ _ (by rw [hp1]; omega) hs
                · -- U1pos on 1 :: 1 :: Ms2 (4 steps)
                  have h4 : iterStepDefWall 4 (true, (1 :: 1 :: Ms2) ++ [bbot, 0, 0], Z) =
                      some (true, (1 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) := rfl
                  have hr_ge3 : 3 ≤ r := by
                    by_contra hlt
                    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
                      simp [iterStepDefWall, stepDefaultDefWall] at hrem
                  have hrem4 : iterStepDefWall (r + 1 - 4) (true, (1 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) =
                      some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
                    have heq : r + 1 = 4 + (r + 1 - 4) := by omega
                    rw [heq, iter_add 4 (r + 1 - 4) _ _ h4] at hrem; exact hrem
                  have hno4 : ∀ i < r + 1 - 4, ∀ b_i M_i Z_i,
                      iterStepDefWall i (true, (1 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) = some (b_i, M_i, Z_i) →
                      ¬ (b_i = true ∧ M_i = [1, 0, 0]) := by
                    intro i hi b_i M_i Z_i hi_eq
                    apply hno (4 + i) (by omega) b_i M_i Z_i
                    rw [iter_add 4 i _ _ h4]; exact hi_eq
                  have hih := ih (r + 1 - 4) (by omega) true (1 :: Ms2) bbot (0 :: 0 :: 0 :: Z) hbbot hMs hrem4 hno4
                  apply tropLe_trans hih
                  have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms2) hm1_t1
                  rw [evalRow_singleton_100] at hs
                  rcases qZFrom_split [0, 0, 0] Z with ⟨hq000, hp000⟩
                  change qZCodeDefWall (0 :: 0 :: 0 :: Z) = _ at hq000
                  change psiEvDefWall (0 :: 0 :: 0 :: Z) = psiEvDefWall Z + 0 at hp000
                  simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec,
                             hq000, hp000, Nat.add_zero]
                  exact tropAdd_mono_right _ hs
                · -- U1pos on 1 :: 2 :: Ms2 (4 steps)
                  have h4 : iterStepDefWall 4 (true, (1 :: 2 :: Ms2) ++ [bbot, 0, 0], Z) =
                      some (true, (2 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) := rfl
                  have hr_ge3 : 3 ≤ r := by
                    by_contra hlt
                    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
                      simp [iterStepDefWall, stepDefaultDefWall] at hrem
                  have hrem4 : iterStepDefWall (r + 1 - 4) (true, (2 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) =
                      some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
                    have heq : r + 1 = 4 + (r + 1 - 4) := by omega
                    rw [heq, iter_add 4 (r + 1 - 4) _ _ h4] at hrem; exact hrem
                  have hno4 : ∀ i < r + 1 - 4, ∀ b_i M_i Z_i,
                      iterStepDefWall i (true, (2 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) = some (b_i, M_i, Z_i) →
                      ¬ (b_i = true ∧ M_i = [1, 0, 0]) := by
                    intro i hi b_i M_i Z_i hi_eq
                    apply hno (4 + i) (by omega) b_i M_i Z_i
                    rw [iter_add 4 i _ _ h4]; exact hi_eq
                  have hih := ih (r + 1 - 4) (by omega) true (2 :: Ms2) bbot (0 :: 0 :: 0 :: Z) hbbot hMs hrem4 hno4
                  apply tropLe_trans hih
                  have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms2) hm2_t1
                  rcases qZFrom_split [0, 0, 0] Z with ⟨hq000, hp000⟩
                  change qZCodeDefWall (0 :: 0 :: 0 :: Z) = _ at hq000
                  change psiEvDefWall (0 :: 0 :: 0 :: Z) = psiEvDefWall Z + 0 at hp000
                  simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec,
                             hq000, hp000, Nat.add_zero]
                  exact tropAdd_mono_right _ hs
                · -- U1pos on 1 :: 3 :: Ms2 (4 steps)
                  have h4 : iterStepDefWall 4 (true, (1 :: 3 :: Ms2) ++ [bbot, 0, 0], Z) =
                      some (true, (3 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) := rfl
                  have hr_ge3 : 3 ≤ r := by
                    by_contra hlt
                    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
                      simp [iterStepDefWall, stepDefaultDefWall] at hrem
                  have hrem4 : iterStepDefWall (r + 1 - 4) (true, (3 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) =
                      some (true, [1, 0, 0], 0 :: 0 :: 0 :: Z_end) := by
                    have heq : r + 1 = 4 + (r + 1 - 4) := by omega
                    rw [heq, iter_add 4 (r + 1 - 4) _ _ h4] at hrem; exact hrem
                  have hno4 : ∀ i < r + 1 - 4, ∀ b_i M_i Z_i,
                      iterStepDefWall i (true, (3 :: Ms2) ++ [bbot, 0, 0], 0 :: 0 :: 0 :: Z) = some (b_i, M_i, Z_i) →
                      ¬ (b_i = true ∧ M_i = [1, 0, 0]) := by
                    intro i hi b_i M_i Z_i hi_eq
                    apply hno (4 + i) (by omega) b_i M_i Z_i
                    rw [iter_add 4 i _ _ h4]; exact hi_eq
                  have hih := ih (r + 1 - 4) (by omega) true (3 :: Ms2) bbot (0 :: 0 :: 0 :: Z) hbbot hMs hrem4 hno4
                  apply tropLe_trans hih
                  have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms2) hm3_t1
                  rcases qZFrom_split [0, 0, 0] Z with ⟨hq000, hp000⟩
                  change qZCodeDefWall (0 :: 0 :: 0 :: Z) = _ at hq000
                  change psiEvDefWall (0 :: 0 :: 0 :: Z) = psiEvDefWall Z + 0 at hp000
                  simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec,
                             hq000, hp000, Nat.add_zero]
                  exact tropAdd_mono_right _ hs
            · -- E3 on 2 :: Ms -> (false, 1 :: Ms, 0 :: Z)
              apply step1_close false (1 :: Ms) bbot (0 :: Z) hbbot
                (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMs m hm2) rfl
              have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms) hm2_t
              rcases qZFrom_split [0] Z with ⟨hq0, hp0⟩
              change qZCodeDefWall (0 :: Z) = _ at hq0
              change psiEvDefWall (0 :: Z) = psiEvDefWall Z + 0 at hp0
              simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec,
                         hq0, hp0, Nat.add_zero]
              exact tropAdd_mono_right _ hs
            · -- E3 on 3 :: Ms -> (false, 2 :: Ms, 0 :: Z)
              apply step1_close false (2 :: Ms) bbot (0 :: Z) hbbot
                (by intro m hm; rcases List.mem_cons.mp hm with rfl | hm2; omega; exact hMs m hm2) rfl
              have hs := domRow2_zero_sound _ _ (vecMDefWall bbot Ms) hm3_t
              rcases qZFrom_split [0] Z with ⟨hq0, hp0⟩
              change qZCodeDefWall (0 :: Z) = _ at hq0
              change psiEvDefWall (0 :: Z) = psiEvDefWall Z + 0 at hp0
              simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec,
                         hq0, hp0, Nat.add_zero]
              exact tropAdd_mono_right _ hs
  -- Entry & Exit boundary inequalities from hC4
  have hmain := hsim n false [0] 2 (0 :: U) (Or.inr rfl) (by simp) hn hmin
  have hC4_unpack : ∀ q < 198,
      let q0 := (qZAndPsiFromDefWall [0] q).1
      let q000 := (qZAndPsiFromDefWall [0, 0, 0] q).1
      let q11 := (qZAndPsiFromDefWall [1, 1] q).1
      let qwB := qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] q
      tropLeDefWall (evalRowDefWall (getRowTrieDefWall mat0DefWall (scFDefWall q0)) vb2DefWall)
        (some (eD0CodeDefWall q : Int)) = true ∧
      Nat.ble (eD0CodeDefWall q) (eAnyCodeDefWall q) = true ∧
      (if isBPrefixCodeDefWall q then true
       else tropLeDefWall (some (eAnyCodeDefWall q : Int)) (getOptTrieDefWall papDefWall q)) = true ∧
      tropLeDefWall (tropAddDefWall (some (-(qwB.2 : Int) - 2)) (getOptTrieDefWall papDefWall q))
        (getOptTrieDefWall papDefWall qwB.1) = true ∧
      tropLeDefWall (tropAddDefWall (some (-(qwB.2 : Int) - 2)) (getOptTrieDefWall papDefWall q))
        (getOptTrieDefWall pa0DefWall qwB.1) = true ∧
      (if isBPrefixCodeDefWall q11 then true
       else tropLeDefWall (some (eD0CodeDefWall q11 : Int)) (getOptTrieDefWall pa0DefWall q11)) = true ∧
      tropLeDefWall (getOptTrieDefWall pa0DefWall q)
        (getOptTrieDefWall vb1DefWall (scTDefWall q000)) = true := by
    intro q hq
    have hc := extract_allUpTo hC4 q hq
    rcases band_mp hc with ⟨hc6, c7⟩
    rcases band_mp hc6 with ⟨hc5, c6⟩
    rcases band_mp hc5 with ⟨hc4, c5⟩
    rcases band_mp hc4 with ⟨hc3, c4⟩
    rcases band_mp hc3 with ⟨hc2, c3⟩
    rcases band_mp hc2 with ⟨c1, c2⟩
    exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
  -- Upper bound on entry
  have hent_le : tropLeDefWall (phiMicroDefWall false [0] 2 (0 :: U))
      (some ((psiEvDefWall U : Int) + (e_in : Int))) = true := by
    rcases hC4_unpack (qZCodeDefWall U) (hqZ_lt198 U) with ⟨hc_ent, hc_ble, _⟩
    have hd0_le_any : eD0CodeDefWall (qZCodeDefWall U) ≤ eAnyCodeDefWall (qZCodeDefWall U) :=
      Nat.ble_eq.mp hc_ble
    have hd0_le_ein : eD0CodeDefWall (qZCodeDefWall U) ≤ e_in := by
      dsimp [e_in]; split <;> omega
    rcases qZFrom_split [0] U with ⟨hq0U, hp0U⟩
    change qZCodeDefWall (0 :: U) = _ at hq0U
    change psiEvDefWall (0 :: U) = psiEvDefWall U + 0 at hp0U
    have h1 : tropLeDefWall (phiMicroDefWall false [0] 2 (0 :: U))
        (some ((psiEvDefWall U : Int) + (eD0CodeDefWall (qZCodeDefWall U) : Int))) = true := by
      simp only [phiMicroDefWall, vecMDefWall, matForDigitDefWall, getOptTrie_stepVec,
                 hq0U, hp0U, Nat.add_zero]
      exact tropAdd_mono_right (psiEvDefWall U : Int) hc_ent
    apply tropLe_trans h1
    simp only [tropLeDefWall, intLeFast_iff]
    omega
  -- Lower bound at exit via pa0DefWall
  have hpa0_end : tropLeDefWall
      (tropAddDefWall (some (psiEvDefWall Z_end : Int))
        (getOptTrieDefWall pa0DefWall (qZCodeDefWall Z_end)))
      (some ((psiEvDefWall U : Int) + (e_in : Int))) = true := by
    have hc_v1 := (hC4_unpack (qZCodeDefWall Z_end) (hqZ_lt198 Z_end)).2.2.2.2.2.2
    rcases qZFrom_split [0, 0, 0] Z_end with ⟨hq000, hp000⟩
    change qZCodeDefWall (0 :: 0 :: 0 :: Z_end) = _ at hq000
    change psiEvDefWall (0 :: 0 :: 0 :: Z_end) = psiEvDefWall Z_end + 0 at hp000
    have hlow : tropLeDefWall
        (tropAddDefWall (some (psiEvDefWall Z_end : Int))
          (getOptTrieDefWall pa0DefWall (qZCodeDefWall Z_end)))
        (phiMicroDefWall true [] 1 (0 :: 0 :: 0 :: Z_end)) = true := by
      simp only [phiMicroDefWall, vecMDefWall, hq000, hp000, Nat.add_zero]
      exact tropAdd_mono_right (psiEvDefWall Z_end : Int) hc_v1
    exact tropLe_trans hlow (tropLe_trans hmain hent_le)
  have hisB_U' : isBPrefixCodeDefWall (qZCodeDefWall U') = false :=
    Bool.eq_false_iff.mpr (fun hb => hnoB_U' (hisB_imp U' hb))
  refine ⟨fun hdk0 h11 => ?_, fun hdk_pos => ?_⟩
  · -- (1) dk = 0 and U' = 1 :: 1 :: V
    rcases h11 with ⟨V, hU'11⟩
    have hZend_eq : Z_end = U' := by simpa only [hdk0, repBBlkDefWall] using hZend_rep
    rcases qZFrom_split [1, 1] V with ⟨hq11V, _⟩
    change qZCodeDefWall (1 :: 1 :: V) = _ at hq11V
    have hc_d0 := (hC4_unpack (qZCodeDefWall V) (hqZ_lt198 V)).2.2.2.2.2.1
    rw [← hq11V, ← hU'11, hisB_U'] at hc_d0
    simp only [Bool.false_eq_true, ↓reduceIte] at hc_d0
    have hlow := tropAdd_mono_right (psiEvDefWall U' : Int) hc_d0
    rw [hZend_eq] at hpa0_end
    have hfin := tropLe_trans hlow hpa0_end
    simp only [tropAddDefWall, tropLeDefWall, intLeFast_iff] at hfin
    omega
  · -- (2) dk ≥ 1: peel repBBlkDefWall via papDefWall -> pa0DefWall
    have hpap_ind : ∀ m : ℕ,
        tropLeDefWall
          (some ((psiEvDefWall U' : Int) + (eAnyCodeDefWall (qZCodeDefWall U') : Int) - 2 * (m : Int)))
          (tropAddDefWall (some (psiEvDefWall (repBBlkDefWall m U') : Int))
            (getOptTrieDefWall papDefWall (qZCodeDefWall (repBBlkDefWall m U')))) = true := by
      intro m
      induction m with
      | zero =>
        have hc_init := (hC4_unpack (qZCodeDefWall U') (hqZ_lt198 U')).2.2.1
        rw [hisB_U'] at hc_init
        simp only [Bool.false_eq_true, ↓reduceIte] at hc_init
        have h1 := tropAdd_mono_right (psiEvDefWall U' : Int) hc_init
        simpa only [repBBlkDefWall, tropAddDefWall, Int.ofNat_zero, Int.mul_zero, Int.sub_zero] using h1
      | succ m' ihm =>
        set Zm := repBBlkDefWall m' U'
        have hc_step := (hC4_unpack (qZCodeDefWall Zm) (hqZ_lt198 Zm)).2.2.2.1
        rcases qZFrom_split bBlkDefWall Zm with ⟨hqB, hpB⟩
        have hrep_eq : repBBlkDefWall (m' + 1) U' = bBlkDefWall ++ Zm := rfl
        have h1 := tropAdd_mono_right (psiEvDefWall (repBBlkDefWall (m' + 1) U') : Int) hc_step
        rw [hrep_eq, hpB, tropAdd_assoc_some] at h1
        have heq_w : ((psiEvDefWall Zm + (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : ℕ) : Int) +
            (-((qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : Int) - 2) =
            (-2 : Int) + (psiEvDefWall Zm : Int) := by
          omega
        change tropLeDefWall
          (tropAddDefWall
            (some (((psiEvDefWall Zm + (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : ℕ) : Int) +
              (-((qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : Int) - 2)))
            (getOptTrieDefWall papDefWall (qZCodeDefWall Zm)))
          (tropAddDefWall
            (some ((psiEvDefWall Zm + (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : ℕ) : Int))
            (getOptTrieDefWall papDefWall (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).1)) = true at h1
        rw [heq_w, ← tropAdd_assoc_some] at h1
        have h2 := tropAdd_mono_right (-2 : Int) ihm
        have h3 := tropLe_trans h2 h1
        have hsub : (-2 : Int) +
            ((psiEvDefWall U' : Int) + (eAnyCodeDefWall (qZCodeDefWall U') : Int) - 2 * (m' : Int)) =
            (psiEvDefWall U' : Int) + (eAnyCodeDefWall (qZCodeDefWall U') : Int) - 2 * ((m' + 1 : ℕ) : Int) := by
          omega
        rw [hrep_eq, hqB, hpB]
        simpa only [tropAddDefWall, hsub, bBlkDefWall] using h3
    set m0 := dk - 1
    have hdk_eq : dk = m0 + 1 := by omega
    set Zm := repBBlkDefWall m0 U'
    have hc_pa0 := (hC4_unpack (qZCodeDefWall Zm) (hqZ_lt198 Zm)).2.2.2.2.1
    rcases qZFrom_split bBlkDefWall Zm with ⟨hqB, hpB⟩
    have hZend_b : Z_end = bBlkDefWall ++ Zm := by
      rw [hZend_rep, hdk_eq]; rfl
    have h1 := tropAdd_mono_right (psiEvDefWall Z_end : Int) hc_pa0
    rw [hZend_b, hpB, tropAdd_assoc_some] at h1
    have heq_w : ((psiEvDefWall Zm + (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : ℕ) : Int) +
        (-((qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : Int) - 2) =
        (-2 : Int) + (psiEvDefWall Zm : Int) := by
      omega
    change tropLeDefWall
      (tropAddDefWall
        (some (((psiEvDefWall Zm + (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : ℕ) : Int) +
          (-((qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : Int) - 2)))
        (getOptTrieDefWall papDefWall (qZCodeDefWall Zm)))
      (tropAddDefWall
        (some ((psiEvDefWall Zm + (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).2 : ℕ) : Int))
        (getOptTrieDefWall pa0DefWall (qZAndPsiFromDefWall [1, 1, 1, 0, 0, 0] (qZCodeDefWall Zm)).1)) = true at h1
    rw [heq_w, ← tropAdd_assoc_some] at h1
    have h2 := tropAdd_mono_right (-2 : Int) (hpap_ind m0)
    rw [hZend_b, hqB, hpB] at hpa0_end
    dsimp only [bBlkDefWall] at hpa0_end
    have hfin := tropLe_trans h2 (tropLe_trans h1 hpa0_end)
    simp only [tropAddDefWall, tropLeDefWall, intLeFast_iff] at hfin
    rw [hdk_eq]
    omega

 have s1_part2 := hs12.2.1
 have s2_part12 := hs12.2.2.1
 have s2_part3 := hs12.2.2.2
 have s4_deep := hs4
 have spanZ_repBBlk : ∀ (k : ℕ) (U : List ℕ),
     spanZDefWall (repBBlkDefWall k U) = 9 * k + spanZDefWall U := by
   intro k U
   induction k with
   | zero => simp [repBBlkDefWall]
   | succ k' ih =>
     change spanZDefWall (1 :: 1 :: 1 :: 0 :: 0 :: 0 :: repBBlkDefWall k' U) = _
     simp only [spanZDefWall, ih]
     omega
 have peel_bBlk : ∀ (L : ℕ) (W : List ℕ), W.length ≤ L → bBlkDefWall <+: W →
     ∃ (k₀ : ℕ) (U₀ : List ℕ), 1 ≤ k₀ ∧ ¬ (bBlkDefWall <+: U₀) ∧ W = repBBlkDefWall k₀ U₀ := by
   intro L
   induction L with
   | zero =>
     intro W hlen hb
     rcases hb with ⟨R, hW⟩
     have h6 : W.length = 6 + R.length := by rw [← hW]; simp [bBlkDefWall]; omega
     omega
   | succ L' ih =>
     intro W hlen hb
     rcases hb with ⟨R, hW⟩
     have hR_len : R.length ≤ L' := by
       have h6 : W.length = 6 + R.length := by rw [← hW]; simp [bBlkDefWall]; omega
       omega
     by_cases hbR : bBlkDefWall <+: R
     · rcases ih R hR_len hbR with ⟨k₁, U₀, hk₁, hnoB, hR_eq⟩
       refine ⟨k₁ + 1, U₀, by omega, hnoB, ?_⟩
       rw [← hW, hR_eq]; rfl
     · refine ⟨1, R, by omega, hbR, ?_⟩
       rw [← hW]; rfl
 have chain_split : ∀ (a b : ℕ) (Z₀ Z₂ : List ℕ),
     BounceChainDefWall (a + b) Z₀ Z₂ →
     ∃ Z₁ : List ℕ, BounceChainDefWall a Z₀ Z₁ ∧ BounceChainDefWall b Z₁ Z₂ := by
   intro a
   induction a with
   | zero =>
     intro b Z₀ Z₂ h
     simp only [Nat.zero_add] at h
     exact ⟨Z₀, rfl, h⟩
   | succ a' ih =>
     intro b Z₀ Z₂ h
     rw [Nat.succ_add] at h
     rcases h with ⟨Z_mid, hstep, hrest⟩
     rcases ih b Z_mid Z₂ hrest with ⟨Z₁, ha, hb⟩
     exact ⟨Z₁, ⟨Z_mid, hstep, ha⟩, hb⟩
 rcases s1_part2 m Z₀ Z_m hchain with ⟨hm_pre, _, _⟩ | ⟨m1, r, Z_ent, hm_eq, hm1_le, hB_ent, hSent, hr_chain⟩
 · omega
 · rcases peel_bBlk Z_ent.length Z_ent (Nat.le_refl _) hB_ent with
     ⟨k₀, U₀, hk₀, hnoB_U₀, hZent_eq⟩
   have hZent_span : 9 * k₀ + spanZDefWall U₀ ≤ 4 * spanZDefWall Z₀ + 4 := by
     have h1 := spanZ_repBBlk k₀ U₀
     rw [← hZent_eq] at h1
     omega
   have hTCoreInd : ∀ (T : ℕ) (Z_2T : List ℕ),
       BounceChainDefWall (2 * T) (repBBlkDefWall k₀ U₀) Z_2T →
       ∃ (U_T : List ℕ) (K_T S_T D0_T Dp_T mode_T : ℕ),
         ¬ (bBlkDefWall <+: U_T) ∧
         Z_2T = repBBlkDefWall (k₀ + K_T) U_T ∧
         mode_T ≤ 2 ∧
         (mode_T = 1 → ∃ V, U_T = 1 :: 1 :: V ∧ shallowStepInternalDefWall U_T = none) ∧
         (mode_T = 2 → ∃ U_prev V_prev,
           U_prev = 1 :: 1 :: V_prev ∧
           TCoreStepDefWall U_prev U_T 0 true ∧
           shallowStepInternalDefWall U_T = none) ∧
         S_T + D0_T + Dp_T = T ∧
         D0_T ≤ 2 * K_T + mode_T ∧
         Dp_T ≤ K_T ∧
         spanZDefWall U_T + 9 * K_T ≤ spanZDefWall U₀ + S_T + D0_T + Dp_T ∧
         psiEvDefWall U_T +
           (if 1 ≤ mode_T then eD0CodeDefWall (qZCodeDefWall U_T)
            else eAnyCodeDefWall (qZCodeDefWall U_T)) + S_T ≤
           psiEvDefWall U₀ + eAnyCodeDefWall (qZCodeDefWall U₀) + 2 * K_T := by
     intro T
     induction T with
     | zero =>
       intro Z_0 h0
       simp only [BounceChainDefWall] at h0
       refine ⟨U₀, 0, 0, 0, 0, 0, hnoB_U₀, ?_, by omega,
         fun h => by omega, fun h => by omega, by omega, by omega, by omega, by omega, ?_⟩
       · simpa only [Nat.add_zero] using h0.symm
       · simp
     | succ T' ih =>
       intro Z_next hnext
       have heq2 : 2 * (T' + 1) = 2 * T' + 2 := by omega
       rw [heq2] at hnext
       rcases chain_split (2 * T') 2 _ _ hnext with ⟨Z_2T, h2T, h2⟩
       rcases h2 with ⟨Z_odd, hb1, Z_fin, hb2, hfin_eq⟩
       simp only [BounceChainDefWall] at hfin_eq
       rw [hfin_eq] at hb2
       rcases ih Z_2T h2T with
         ⟨U_T, K_T, S_T, D0_T, Dp_T, mode_T,
          hnoB_T, hZ2T_eq, hmode_le, hm1, hm2, hT_sum, hD0_le, hDp_le, hspan_T, hphi_T⟩
       rw [hZ2T_eq] at hb1
       rcases (s2_part12 (k₀ + K_T) U_T Z_odd (by omega) hnoB_T hb1).2 Z_next hb2 with
         ⟨U', dk, isDeep, htc, hZnext_eq⟩
       have hnoB_U' : ¬ (bBlkDefWall <+: U') := htc.2.1
       have hrep_assoc : repBBlkDefWall (k₀ + K_T + dk) U' =
           repBBlkDefWall (k₀ + (K_T + dk)) U' := by
         rw [Nat.add_assoc]
       rw [hrep_assoc] at hZnext_eq
       rcases s2_part3 U_T U' dk isDeep htc with ⟨hsp_step, hsh_step, hd0_step, _⟩
       cases isDeep with
       | false =>
         rcases hsh_step rfl with ⟨hsh_eq, rfl⟩
         have hmode0 : mode_T = 0 := by
           by_contra hne0
           rcases (by omega : mode_T = 1 ∨ mode_T = 2) with h1 | h2
           · rcases hm1 h1 with ⟨_, _, hnone⟩; rw [hsh_eq] at hnone; cases hnone
           · rcases hm2 h2 with ⟨_, _, _, _, hnone⟩; rw [hsh_eq] at hnone; cases hnone
         have hdesc := s3_shal_desc U_T U' hsh_eq
         subst hmode0
         simp only [Nat.add_zero] at hZnext_eq
         simp at hphi_T
         refine ⟨U', K_T, S_T + 1, D0_T, Dp_T, 0,
           hnoB_U', hZnext_eq, by omega,
           fun h => by omega, fun h => by omega,
           by omega, by omega, by omega, by omega, ?_⟩
         simp; omega
       | true =>
         let after_d0 := decide (1 ≤ mode_T)
         have he_in_eq : (if after_d0 then eD0CodeDefWall (qZCodeDefWall U_T)
             else eAnyCodeDefWall (qZCodeDefWall U_T)) =
             (if 1 ≤ mode_T then eD0CodeDefWall (qZCodeDefWall U_T)
              else eAnyCodeDefWall (qZCodeDefWall U_T)) := by
           dsimp [after_d0]; by_cases h1 : 1 ≤ mode_T <;> simp [h1]
         rcases s4_deep U_T U' dk after_d0 htc with ⟨hs4_0, hs4_pos⟩
         cases dk with
         | zero =>
           rcases hd0_step rfl rfl with ⟨V', hU'11, hU'none⟩
           have hs4_0' := hs4_0 rfl ⟨V', hU'11⟩
           rw [he_in_eq] at hs4_0'
           simp only [Nat.add_zero] at hZnext_eq
           have hmode_lt2 : mode_T ≠ 2 := by
             intro hm_eq2
             rcases hm2 hm_eq2 with ⟨U_prev, V_prev, hUp11, htc_prev, _⟩
             have habs := (s2_part3 U_prev U_T 0 true htc_prev).2.2.2
               V_prev U' 0 true hUp11 rfl rfl htc
             omega
           rcases (by omega : mode_T = 0 ∨ mode_T = 1) with hm_eq0 | hm_eq1
           · refine ⟨U', K_T, S_T, D0_T + 1, Dp_T, 1,
               hnoB_U', hZnext_eq, by omega,
               fun _ => ⟨V', hU'11, hU'none⟩, fun h => by omega,
               by omega, by omega, by omega, by omega, ?_⟩
             simp; omega
           · rcases hm1 hm_eq1 with ⟨V_T, hUT11, _⟩
             refine ⟨U', K_T, S_T, D0_T + 1, Dp_T, 2,
               hnoB_U', hZnext_eq, by omega,
               fun h => by omega,
               fun _ => ⟨U_T, V_T, hUT11, htc, hU'none⟩,
               by omega, by omega, by omega, by omega, ?_⟩
             have h2_ge1 : (1 ≤ (2 : ℕ)) := by omega
             rw [if_pos h2_ge1]; omega
         | succ dk' =>
           have hs4_p := hs4_pos (by omega)
           rw [he_in_eq] at hs4_p
           refine ⟨U', K_T + (dk' + 1), S_T, D0_T, Dp_T + 1, 0,
             hnoB_U', hZnext_eq, by omega,
             fun h => by omega, fun h => by omega,
             by omega, by omega, by omega, by omega, ?_⟩
           simp; omega
   set T := r / 2
   set rem := r % 2
   have hr_split : r = 2 * T + rem := by omega
   have hrem_le : rem ≤ 1 := by omega
   rw [hZent_eq, hr_split] at hr_chain
   rcases chain_split (2 * T) rem _ _ hr_chain with ⟨Z_2T, h2T, _⟩
   rcases hTCoreInd T Z_2T h2T with
     ⟨U_T, K_T, S_T, D0_T, Dp_T, mode_T,
      _, _, hmode_le, _, _, hT_sum, hD0_le, hDp_le, hspan_T, hphi_T⟩
   have hpsi0_le : psiEvDefWall U₀ ≤ spanZDefWall U₀ := s3_psi_le_span U₀
   have he0_le : eAnyCodeDefWall (qZCodeDefWall U₀) ≤ 3 := s3_eAny_le3 (qZCodeDefWall U₀)
   omega

end Solution

end BusyBeaver.M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE
