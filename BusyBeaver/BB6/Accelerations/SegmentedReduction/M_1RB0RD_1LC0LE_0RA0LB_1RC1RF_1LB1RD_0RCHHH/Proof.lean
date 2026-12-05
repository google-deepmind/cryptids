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

/-!
# Busy Beaver Machine `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open WordRunStack

private def stepBox (q : Fin 6) (l : ListBlank (Fin 2)) :
    List (Fin 2) → Option (Fin 6 × ListBlank (Fin 2) × List (Fin 2))
  | [] => none
  | h :: rs =>
    match target_tm q h with
    | some (some nq, Stmt.write w Dir.left) =>
        some (nq, l.tail, l.head :: w :: rs)
    | some (some nq, Stmt.write w Dir.right) =>
        match rs with
        | [] => none
        | h' :: rs' => some (nq, ListBlank.cons w l, h' :: rs')
    | _ => none

private def stepBoxN : ℕ → Fin 6 → ListBlank (Fin 2) → List (Fin 2) →
    Option (Fin 6 × ListBlank (Fin 2) × List (Fin 2))
  | 0, q, l, rBox => some (q, l, rBox)
  | n + 1, q, l, rBox =>
    match stepBox q l rBox with
    | none => none
    | some (q', l', rBox') => stepBoxN n q' l' rBox'

private theorem stepBoxN_add : ∀ (a b : ℕ) (q : Fin 6) (l : ListBlank (Fin 2)) (rBox : List (Fin 2)),
    stepBoxN (a + b) q l rBox =
      match stepBoxN a q l rBox with
      | none => none
      | some (q', l', rBox') => stepBoxN b q' l' rBox'
  | 0, b, q, l, rBox => by simp [stepBoxN]
  | a + 1, b, q, l, rBox => by
    rw [Nat.succ_add]
    simp only [stepBoxN]
    rcases stepBox q l rBox with _ | ⟨q1, l1, r1⟩
    · rfl
    · exact stepBoxN_add a b q1 l1 r1

private theorem stepBox_some_trans {k1 k2 : ℕ} {q1 q2 : Fin 6} {l1 l2 : ListBlank (Fin 2)}
    {r1 r2 : List (Fin 2)} {res : Option (Fin 6 × ListBlank (Fin 2) × List (Fin 2))}
    (h1 : stepBoxN k1 q1 l1 r1 = some (q2, l2, r2))
    (h2 : stepBoxN k2 q2 l2 r2 = res) :
    stepBoxN (k1 + k2) q1 l1 r1 = res := by
  rw [stepBoxN_add, h1]
  exact h2

private def runE01 (sub : List (Fin 2) → Option (Fin 6 × List (Fin 2))) :
    List (Fin 2) → Option (Fin 6 × List (Fin 2))
  | [] => none
  | _ :: r3 =>
    match sub (0 :: 0 :: r3) with
    | none => none
    | some (qd, rt) =>
      if qd = 2 then some (4, 0 :: 0 :: rt)
      else
        match rt with
        | _ :: _ :: _ :: w => some (4, 0 :: 0 :: 1 :: 0 :: 1 :: w)
        | _ => none

private def runC0 (sub : List (Fin 2) → Option (Fin 6 × List (Fin 2))) :
    List (Fin 2) → Option (Fin 6 × List (Fin 2))
  | [] => none
  | [_] => none
  | b0 :: b1 :: r2 =>
    if b0 = 0 then
      if b1 = 0 then some (1, 0 :: 1 :: r2)
      else runE01 sub r2
    else
      match sub (b1 :: r2) with
      | none => none
      | some (qd, rt) =>
        if qd = 1 then some (1, 1 :: 0 :: rt)
        else some (2, 1 :: 0 :: rt)

private def unwind1L (sub : List (Fin 2) → Option (Fin 6 × List (Fin 2)))
    (rest : List (Fin 2)) : Option (Fin 6 × List (Fin 2)) :=
  match runC0 sub rest with
  | none => none
  | some (qc, rct) =>
    if qc = 1 then some (2, 1 :: rct)
    else if qc = 4 then some (1, 1 :: rct)
    else
      match rct with
      | _ :: _ :: _ :: w => some (2, 1 :: 1 :: 0 :: 0 :: w)
      | _ => none

private def runDFuel : ℕ → List (Fin 2) → Option (Fin 6 × List (Fin 2))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [_] => none
  | B + 1, b0 :: b1 :: rt =>
    if b0 = 0 then
      if b1 = 1 then some (1, 0 :: rt)
      else unwind1L (runDFuel B) rt
    else
      if b1 = 1 then none
      else
        match rt with
        | [] => none
        | b2 :: u =>
          if b2 = 1 then some (2, 1 :: 0 :: u)
          else
            match runC0 (runDFuel B) u with
            | none => none
            | some (qc, uc) =>
              if qc = 4 then some (2, 1 :: 1 :: uc)
              else if qc = 1 then unwind1L (runDFuel B) (1 :: uc)
              else
                match uc with
                | _ :: _ :: _ :: w => unwind1L (runDFuel B) (1 :: 1 :: 0 :: 0 :: w)
                | _ => none

private def runD (d : List (Fin 2)) : Option (Fin 6 × List (Fin 2)) :=
  runDFuel d.length d

private def OutShapeD (n : ℕ) (qd : Fin 6) (rt : List (Fin 2)) : Prop :=
  rt.length + 1 = n ∧
    ((qd = 1 ∧ ((∃ w, rt = 0 :: w) ∨ (∃ w, rt = 1 :: 0 :: 0 :: w))) ∨
     (qd = 2 ∧ ∃ w, rt = 1 :: w))

private def OutShapeC0 (m : ℕ) (qc : Fin 6) (rct : List (Fin 2)) : Prop :=
  rct.length = m ∧
    (qc = 1 ∨ (qc = 4 ∧ ∃ w, rct = 0 :: 0 :: w) ∨ (qc = 2 ∧ ∃ w, rct = 1 :: 0 :: 1 :: w))

private theorem runC0_congr_and_shape {sub1 sub2 : List (Fin 2) → Option (Fin 6 × List (Fin 2))}
    (rest : List (Fin 2))
    (heq : ∀ x, x.length < rest.length + 2 → sub1 x = sub2 x)
    (hsh : ∀ x qd rt, x.length < rest.length + 2 → sub2 x = some (qd, rt) → OutShapeD x.length qd rt) :
    runC0 sub1 rest = runC0 sub2 rest ∧
      (∀ qc rct, runC0 sub2 rest = some (qc, rct) → OutShapeC0 rest.length qc rct) := by
  rcases rest with _ | ⟨b0, _ | ⟨b1, r2⟩⟩
  · simp [runC0]
  · simp [runC0]
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · refine ⟨rfl, ?_⟩
        intro qc rct h
        simp only [runC0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, Or.inl rfl⟩
      · rcases r2 with _ | ⟨b2, r3⟩
        · simp [runC0, runE01]
        · have hlt : (0 :: 0 :: r3).length < (0 :: 1 :: b2 :: r3).length + 2 := by simp
          have heq3 := heq (0 :: 0 :: r3) hlt
          refine ⟨by simp [runC0, runE01, heq3], ?_⟩
          intro qc rct h
          simp only [runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, runE01] at h
          rcases hs : sub2 (0 :: 0 :: r3) with _ | ⟨qd, rt⟩
          · rw [hs] at h; nomatch h
          · rw [hs] at h; dsimp only at h
            obtain ⟨hlen, hqd⟩ := hsh (0 :: 0 :: r3) qd rt hlt hs
            split_ifs at h with hq2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨by simp at hlen ⊢; omega, Or.inr (Or.inl ⟨rfl, rt, rfl⟩)⟩
            · rcases rt with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, w⟩⟩⟩
              · nomatch h
              · nomatch h
              · nomatch h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ⟨by simp at hlen ⊢; omega, Or.inr (Or.inl ⟨rfl, 1 :: 0 :: 1 :: w, rfl⟩)⟩
    · have hlt : (b1 :: r2).length < (1 :: b1 :: r2).length + 2 := by simp
      have heq1 := heq (b1 :: r2) hlt
      refine ⟨by simp [runC0, heq1], ?_⟩
      intro qc rct h
      simp only [runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte] at h
      rcases hs : sub2 (b1 :: r2) with _ | ⟨qd, rt⟩
      · rw [hs] at h; nomatch h
      · rw [hs] at h; dsimp only at h
        obtain ⟨hlen, hqd⟩ := hsh (b1 :: r2) qd rt hlt hs
        split_ifs at h with hq1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨by simp at hlen ⊢; omega, Or.inl rfl⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases hqd with ⟨hq1', _⟩ | ⟨_, w, rfl⟩
          · exact absurd hq1' hq1
          · exact ⟨by simp at hlen ⊢; omega, Or.inr (Or.inr ⟨rfl, w, rfl⟩)⟩

private theorem unwind1L_congr_and_shape {sub1 sub2 : List (Fin 2) → Option (Fin 6 × List (Fin 2))}
    (rest : List (Fin 2))
    (heq : ∀ x, x.length < rest.length + 2 → sub1 x = sub2 x)
    (hsh : ∀ x qd rt, x.length < rest.length + 2 → sub2 x = some (qd, rt) → OutShapeD x.length qd rt) :
    unwind1L sub1 rest = unwind1L sub2 rest ∧
      (∀ qd rt, unwind1L sub2 rest = some (qd, rt) → OutShapeD (rest.length + 2) qd rt) := by
  obtain ⟨hc_eq, hc_sh⟩ := runC0_congr_and_shape rest heq hsh
  refine ⟨by simp [unwind1L, hc_eq], ?_⟩
  intro qd rt h
  simp only [unwind1L] at h
  rcases hrc : runC0 sub2 rest with _ | ⟨qc, rct⟩
  · rw [hrc] at h; nomatch h
  · rw [hrc] at h; dsimp only at h
    obtain ⟨hlen, hqc⟩ := hc_sh qc rct hrc
    split_ifs at h with h1 h4
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp [hlen], Or.inr ⟨rfl, rct, rfl⟩⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases hqc with hq1 | ⟨_, w, rfl⟩ | ⟨hq2, _⟩
      · exact absurd hq1 h1
      · exact ⟨by simp at hlen ⊢; omega, Or.inl ⟨rfl, Or.inr ⟨w, rfl⟩⟩⟩
      · subst hq2; exact absurd h4 (by decide)
    · rcases rct with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, w⟩⟩⟩
      · nomatch h
      · nomatch h
      · nomatch h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by simp at hlen ⊢; omega, Or.inr ⟨rfl, 1 :: 0 :: 0 :: w, rfl⟩⟩

private theorem runDFuel_stable :
    ∀ (n B : ℕ) (d : List (Fin 2)),
      d.length = n → n ≤ B →
      runDFuel B d = runDFuel n d ∧
        (∀ qd rt, runDFuel n d = some (qd, rt) → OutShapeD n qd rt) := by
  intro n
  refine Nat.strongRecOn n (fun n ih B d hn hle => ?_)
  rcases d with _ | ⟨b0, _ | ⟨b1, rt0⟩⟩
  · subst hn; cases B <;> simp [runDFuel]
  · subst hn; cases B <;> simp [runDFuel]
  · obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by simp at hn; omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hn_eq : rt0.length + 2 = n' + 1 := by simpa using hn
    have hsub_eq : ∀ x : List (Fin 2), x.length < n' + 1 → runDFuel B' x = runDFuel n' x := by
      intro x hx
      have ⟨h1, _⟩ := ih x.length hx B' x rfl (by omega)
      have ⟨h2, _⟩ := ih x.length hx n' x rfl (by omega)
      exact h1.trans h2.symm
    have hsub_sh : ∀ x qd rt, x.length < n' + 1 → runDFuel n' x = some (qd, rt) → OutShapeD x.length qd rt := by
      intro x qd rt hx hs
      have ⟨heqx, hshx⟩ := ih x.length hx n' x rfl (by omega)
      rw [heqx] at hs
      exact hshx qd rt hs
    have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · obtain ⟨hu_eq, hu_sh⟩ := unwind1L_congr_and_shape rt0
          (fun x hx => hsub_eq x (by omega))
          (fun x qd rt hx hs => hsub_sh x qd rt (by omega) hs)
        refine ⟨by simp [runDFuel, hu_eq], ?_⟩
        intro qd rt h
        simp only [runDFuel, ↓reduceIte, show ¬((0 : Fin 2) = 1) by decide] at h
        simpa [hn_eq] using hu_sh qd rt h
      · refine ⟨rfl, ?_⟩
        intro qd rt h
        simp only [runDFuel, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by simp [← hn_eq], Or.inl ⟨rfl, Or.inl ⟨rt0, rfl⟩⟩⟩
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · rcases rt0 with _ | ⟨b2, u⟩
        · simp [runDFuel]
        · have hb2 : b2 = 0 ∨ b2 = 1 := by omega
          rcases hb2 with rfl | rfl
          · have hu_len : u.length + 3 = n' + 1 := by simpa using hn_eq
            obtain ⟨hc_eq, hc_sh⟩ := runC0_congr_and_shape u
              (fun x hx => hsub_eq x (by omega))
              (fun x qd rt hx hs => hsub_sh x qd rt (by omega) hs)
            refine ⟨?_, ?_⟩
            · simp only [runDFuel, show ¬((1 : Fin 2) = 0) by decide, show ¬((0 : Fin 2) = 1) by decide,
                ↓reduceIte, hc_eq]
              rcases hcu : runC0 (runDFuel n') u with _ | ⟨qc, uc⟩
              · rfl
              · dsimp only
                obtain ⟨huc_len, _⟩ := hc_sh qc uc hcu
                split_ifs with hq4 hq1
                · rfl
                · exact (unwind1L_congr_and_shape (1 :: uc)
                    (fun x hx => hsub_eq x (by simp [huc_len] at hx; omega))
                    (fun x qd rt hx hs => hsub_sh x qd rt (by simp [huc_len] at hx; omega) hs)).1
                · rcases uc with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, w⟩⟩⟩
                  · rfl
                  · rfl
                  · rfl
                  · exact (unwind1L_congr_and_shape (1 :: 1 :: 0 :: 0 :: w)
                      (fun x hx => hsub_eq x (by simp at huc_len hx; omega))
                      (fun x qd rt hx hs => hsub_sh x qd rt (by simp at huc_len hx; omega) hs)).1
            · intro qd rt h
              simp only [runDFuel, show ¬((1 : Fin 2) = 0) by decide, show ¬((0 : Fin 2) = 1) by decide,
                ↓reduceIte] at h
              rcases hcu : runC0 (runDFuel n') u with _ | ⟨qc, uc⟩
              · rw [hcu] at h; nomatch h
              · rw [hcu] at h; dsimp only at h
                obtain ⟨huc_len, _⟩ := hc_sh qc uc hcu
                split_ifs at h with hq4 hq1
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨by simp [huc_len, ← hu_len], Or.inr ⟨rfl, 1 :: uc, rfl⟩⟩
                · have hsh1 := (unwind1L_congr_and_shape (1 :: uc)
                    (fun x hx => hsub_eq x (by simp [huc_len] at hx; omega))
                    (fun x qd rt hx hs => hsub_sh x qd rt (by simp [huc_len] at hx; omega) hs)).2 qd rt h
                  have hlen_eq : (1 :: uc).length + 2 = n' + 1 := by simp [huc_len]; omega
                  rwa [hlen_eq] at hsh1
                · rcases uc with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, w⟩⟩⟩
                  · nomatch h
                  · nomatch h
                  · nomatch h
                  · have hsh2 := (unwind1L_congr_and_shape (1 :: 1 :: 0 :: 0 :: w)
                      (fun x hx => hsub_eq x (by simp at huc_len hx; omega))
                      (fun x qd rt hx hs => hsub_sh x qd rt (by simp at huc_len hx; omega) hs)).2 qd rt h
                    have hlen_eq : (1 :: 1 :: 0 :: 0 :: w).length + 2 = n' + 1 := by simp at huc_len ⊢; omega
                    rwa [hlen_eq] at hsh2
          · refine ⟨rfl, ?_⟩
            intro qd rt h
            simp only [runDFuel, show ¬((1 : Fin 2) = 0) by decide, show ¬((0 : Fin 2) = 1) by decide,
              ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨by simp at hn_eq ⊢; omega, Or.inr ⟨rfl, 0 :: u, rfl⟩⟩
      · simp [runDFuel]

private theorem runD_spec (d : List (Fin 2)) {qd : Fin 6} {rt : List (Fin 2)}
    (h : runD d = some (qd, rt)) : OutShapeD d.length qd rt :=
  (runDFuel_stable d.length d.length d rfl (Nat.le_refl _)).2 qd rt h

private theorem runD_00 (rt0 : List (Fin 2)) :
    runD (0 :: 0 :: rt0) = unwind1L runD rt0 := by
  unfold runD
  simp only [List.length_cons, runDFuel, ↓reduceIte, show ¬((0 : Fin 2) = 1) by decide]
  exact (unwind1L_congr_and_shape rt0
    (fun x hx => (runDFuel_stable x.length (rt0.length + 1) x rfl (by omega)).1)
    (fun x qd rt _ hs => runD_spec x hs)).1

private theorem runD_01 (rt0 : List (Fin 2)) :
    runD (0 :: 1 :: rt0) = some (1, 0 :: rt0) := by
  simp [runD, List.length_cons, runDFuel]

private theorem runD_11 (rt0 : List (Fin 2)) :
    runD (1 :: 1 :: rt0) = none := by
  simp [runD, List.length_cons, runDFuel]

private theorem runD_101 (u : List (Fin 2)) :
    runD (1 :: 0 :: 1 :: u) = some (2, 1 :: 0 :: u) := by
  simp [runD, List.length_cons, runDFuel]

private theorem runD_100 (u : List (Fin 2)) :
    runD (1 :: 0 :: 0 :: u) =
      match runC0 runD u with
      | none => none
      | some (qc, uc) =>
        if qc = 4 then some (2, 1 :: 1 :: uc)
        else if qc = 1 then unwind1L runD (1 :: uc)
        else
          match uc with
          | _ :: _ :: _ :: w => unwind1L runD (1 :: 1 :: 0 :: 0 :: w)
          | _ => none := by
  conv_lhs =>
    unfold runD
    simp only [List.length_cons, runDFuel, show ¬((1 : Fin 2) = 0) by decide,
      show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte]
  obtain ⟨hc_eq, hc_sh⟩ := runC0_congr_and_shape (sub1 := runDFuel (u.length + 2)) (sub2 := runD) u
    (fun x hx => (runDFuel_stable x.length (u.length + 2) x rfl (by omega)).1)
    (fun x qd rt _ hs => runD_spec x hs)
  rw [hc_eq]
  rcases hcu : runC0 runD u with _ | ⟨qc, uc⟩
  · rfl
  · dsimp only
    obtain ⟨huc_len, _⟩ := hc_sh qc uc hcu
    split_ifs with hq4 hq1
    · rfl
    · exact (unwind1L_congr_and_shape (sub1 := runDFuel (u.length + 2)) (sub2 := runD) (1 :: uc)
        (fun x hx => (runDFuel_stable x.length (u.length + 2) x rfl (by simp [huc_len] at hx; omega)).1)
        (fun x qd rt _ hs => runD_spec x hs)).1
    · rcases uc with _ | ⟨_, _ | ⟨_, _ | ⟨_, w⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · exact (unwind1L_congr_and_shape (sub1 := runDFuel (u.length + 2)) (sub2 := runD) (1 :: 1 :: 0 :: 0 :: w)
          (fun x hx => (runDFuel_stable x.length (u.length + 2) x rfl (by simp at huc_len hx; omega)).1)
          (fun x qd rt _ hs => runD_spec x hs)).1

private theorem unwind1L_head_one {rest : List (Fin 2)} {qd : Fin 6} {rt : List (Fin 2)}
    (h : unwind1L runD rest = some (qd, rt)) : ∃ y, rt = 1 :: y := by
  simp only [unwind1L] at h
  rcases hrc : runC0 runD rest with _ | ⟨qc, rct⟩
  · rw [hrc] at h; nomatch h
  · rw [hrc] at h; dsimp only at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨rct, h.2.symm⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨rct, h.2.symm⟩
    · rcases rct with _ | ⟨_, _ | ⟨_, _ | ⟨_, w'⟩⟩⟩
      · nomatch h
      · nomatch h
      · nomatch h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨1 :: 0 :: 0 :: w', h.2.symm⟩

private def BoxMatchesRunD (d : List (Fin 2)) : Prop :=
  ∀ l : ListBlank (Fin 2),
    match runD d with
    | none => ∃ K, stepBoxN K 3 l d = none
    | some (qd, rt) => ∃ K, stepBoxN K 3 l d = some (qd, l, 1 :: rt)

private theorem runE01_sound {r2 : List (Fin 2)}
    (ih : ∀ x, x.length < r2.length + 3 → x ≠ [] → BoxMatchesRunD x)
    (l : ListBlank (Fin 2)) :
    match runE01 runD r2 with
    | none => ∃ K, stepBoxN K 4 (ListBlank.cons 0 l) (1 :: 0 :: r2) = none
    | some (qc, rct) => ∃ K, stepBoxN K 4 (ListBlank.cons 0 l) (1 :: 0 :: r2) = some (qc, l, 0 :: rct) := by
  rcases r2 with _ | ⟨b2, r3⟩
  · exact ⟨2, by simp [stepBoxN, stepBox, target_tm]⟩
  · simp only [runE01]
    have hlt : (0 :: 0 :: r3).length < (b2 :: r3).length + 3 := by simp
    have hb2 : b2 = 0 ∨ b2 = 1 := by omega
    have h_entry : ∃ k0, stepBoxN k0 4 (ListBlank.cons 0 l) (1 :: 0 :: b2 :: r3) =
        some (3, ListBlank.cons 1 (ListBlank.cons 0 l), 0 :: 0 :: r3) := by
      rcases hb2 with rfl | rfl
      · exact ⟨1, by simp [stepBoxN, stepBox, target_tm]⟩
      · exact ⟨5, by simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
    obtain ⟨k0, hk0⟩ := h_entry
    let l1 := ListBlank.cons 1 (ListBlank.cons 0 l)
    have ih3 := ih (0 :: 0 :: r3) hlt (by simp) l1
    rcases hd : runD (0 :: 0 :: r3) with _ | ⟨qd, rt⟩
    · rw [hd] at ih3; dsimp only at ih3 ⊢
      obtain ⟨K1, hK1⟩ := ih3
      exact ⟨k0 + K1, stepBox_some_trans hk0 hK1⟩
    · rw [hd] at ih3; dsimp only at ih3 ⊢
      obtain ⟨K1, hK1⟩ := ih3
      obtain ⟨hlen, hsh⟩ := runD_spec (0 :: 0 :: r3) hd
      by_cases hq2 : qd = 2
      · rw [if_pos hq2]; subst hq2
        have hout : stepBoxN 2 2 l1 (1 :: rt) = some (4, l, 0 :: 0 :: 0 :: rt) := by
          simp [l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
        exact ⟨k0 + (K1 + 2), stepBox_some_trans hk0 (stepBox_some_trans hK1 hout)⟩
      · rw [if_neg hq2]
        rcases hsh with ⟨rfl, h1cases⟩ | ⟨hq2', _⟩
        · rcases h1cases with ⟨w0, rfl⟩ | ⟨w, rfl⟩
          · rw [runD_00] at hd
            obtain ⟨_, hcontra⟩ := unwind1L_head_one hd
            nomatch hcontra
          · dsimp only
            have hout : stepBoxN 14 1 l1 (1 :: 1 :: 0 :: 0 :: w) =
                some (4, l, 0 :: 0 :: 0 :: 1 :: 0 :: 1 :: w) := by
              simp [l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
            exact ⟨k0 + (K1 + 14), stepBox_some_trans hk0 (stepBox_some_trans hK1 hout)⟩
        · exact absurd hq2' hq2

private theorem runC0_sound {rest : List (Fin 2)}
    (ih : ∀ x, x.length < rest.length + 2 → x ≠ [] → BoxMatchesRunD x)
    (l : ListBlank (Fin 2)) :
    match runC0 runD rest with
    | none => ∃ K, stepBoxN K 2 l (0 :: rest) = none
    | some (qc, rct) => ∃ K, stepBoxN K 2 l (0 :: rest) = some (qc, l, 0 :: rct) := by
  rcases rest with _ | ⟨b0, _ | ⟨b1, r2⟩⟩
  · exact ⟨1, rfl⟩
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl <;> exact ⟨2, by simp [stepBoxN, stepBox, target_tm]⟩
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · exact ⟨4, by simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
      · simp only [runC0, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide]
        have h_in : stepBoxN 3 2 l (0 :: 0 :: 1 :: r2) =
            some (4, ListBlank.cons 0 l, 1 :: 0 :: r2) := by
          simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
        have he01 := runE01_sound (r2 := r2) (fun x hx hne => ih x (by simp at hx ⊢; omega) hne) l
        rcases hr : runE01 runD r2 with _ | ⟨qc, rct⟩
        · rw [hr] at he01; obtain ⟨K1, hK1⟩ := he01; exact ⟨3 + K1, stepBox_some_trans h_in hK1⟩
        · rw [hr] at he01; obtain ⟨K1, hK1⟩ := he01; exact ⟨3 + K1, stepBox_some_trans h_in hK1⟩
    · simp only [runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
      let l1 := ListBlank.cons 0 (ListBlank.cons 0 l)
      have h_in : stepBoxN 2 2 l (0 :: 1 :: b1 :: r2) = some (3, l1, b1 :: r2) := by
        simp [l1, stepBoxN, stepBox, target_tm]
      have ih1 := ih (b1 :: r2) (by simp) (by simp) l1
      rcases hd : runD (b1 :: r2) with _ | ⟨qd, rt⟩
      · rw [hd] at ih1; dsimp only at ih1 ⊢
        obtain ⟨K1, hK1⟩ := ih1; exact ⟨2 + K1, stepBox_some_trans h_in hK1⟩
      · rw [hd] at ih1; dsimp only at ih1 ⊢
        obtain ⟨K1, hK1⟩ := ih1
        obtain ⟨_, hsh⟩ := runD_spec (b1 :: r2) hd
        split_ifs with hq1
        · subst hq1
          have hout : stepBoxN 2 1 l1 (1 :: rt) = some (1, l, 0 :: 1 :: 0 :: rt) := by
            simp [l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
          exact ⟨2 + (K1 + 2), stepBox_some_trans h_in (stepBox_some_trans hK1 hout)⟩
        · rcases hsh with ⟨hq1', _⟩ | ⟨rfl, _⟩
          · exact absurd hq1' hq1
          · have hout : stepBoxN 2 2 l1 (1 :: rt) = some (2, l, 0 :: 1 :: 0 :: rt) := by
              simp [l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
            exact ⟨2 + (K1 + 2), stepBox_some_trans h_in (stepBox_some_trans hK1 hout)⟩

private theorem unwind1L_sound {rest : List (Fin 2)}
    (ih : ∀ x, x.length < rest.length + 2 → x ≠ [] → BoxMatchesRunD x)
    (l : ListBlank (Fin 2)) :
    match unwind1L runD rest with
    | none => ∃ K, stepBoxN K 2 (ListBlank.cons 1 l) (0 :: rest) = none
    | some (qd, rt) => ∃ K, stepBoxN K 2 (ListBlank.cons 1 l) (0 :: rest) = some (qd, l, 1 :: rt) := by
  simp only [unwind1L]
  let l1 := ListBlank.cons 1 l
  have hc0 := runC0_sound ih l1
  have hc0_sh := (runC0_congr_and_shape rest (fun _ _ => rfl) (fun x qd rt _ hs => runD_spec x hs)).2
  rcases hrc : runC0 runD rest with _ | ⟨qc, rct⟩
  · rw [hrc] at hc0; exact hc0
  · rw [hrc] at hc0; dsimp only at hc0 ⊢
    obtain ⟨K1, hK1⟩ := hc0
    obtain ⟨_, hsh⟩ := hc0_sh qc rct hrc
    split_ifs with h1 h4
    · subst h1
      have hout : stepBoxN 1 1 l1 (0 :: rct) = some (2, l, 1 :: 1 :: rct) := by
        simp [l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
      exact ⟨K1 + 1, stepBox_some_trans hK1 hout⟩
    · subst h4
      have hout : stepBoxN 1 4 l1 (0 :: rct) = some (1, l, 1 :: 1 :: rct) := by
        simp [l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
      exact ⟨K1 + 1, stepBox_some_trans hK1 hout⟩
    · rcases hsh with hq1 | ⟨hq4, _⟩ | ⟨rfl, w, rfl⟩
      · exact absurd hq1 h1
      · exact absurd hq4 h4
      · dsimp only
        have hout : stepBoxN 7 2 l1 (0 :: 1 :: 0 :: 1 :: w) =
            some (2, l, 1 :: 1 :: 1 :: 0 :: 0 :: w) := by
          simp [l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
        exact ⟨K1 + 7, stepBox_some_trans hK1 hout⟩

private theorem runD_sound_aux :
    ∀ (n : ℕ) (d : List (Fin 2)), d.length = n → d ≠ [] → BoxMatchesRunD d := by
  intro n
  refine Nat.strongRecOn n (fun n ih d hn hne l => ?_)
  rcases d with _ | ⟨b0, _ | ⟨b1, rt0⟩⟩
  · exact absurd rfl hne
  · subst hn
    have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl <;> exact ⟨1, by simp [stepBoxN, stepBox, target_tm]⟩
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · rw [runD_00]
        have h_in : stepBoxN 1 3 l (0 :: 0 :: rt0) = some (2, ListBlank.cons 1 l, 0 :: rt0) := by
          simp [stepBoxN, stepBox, target_tm]
        have hu := unwind1L_sound (rest := rt0)
          (fun x hx hne' => ih x.length (by simp at hn; omega) x rfl hne') l
        rcases hr : unwind1L runD rt0 with _ | ⟨qd, rt⟩
        · rw [hr] at hu; obtain ⟨K1, hK1⟩ := hu; exact ⟨1 + K1, stepBox_some_trans h_in hK1⟩
        · rw [hr] at hu; obtain ⟨K1, hK1⟩ := hu; exact ⟨1 + K1, stepBox_some_trans h_in hK1⟩
      · rw [runD_01]
        exact ⟨2, by simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · rcases rt0 with _ | ⟨b2, u⟩
        · exact ⟨2, by simp [stepBoxN, stepBox, target_tm]⟩
        · have hb2 : b2 = 0 ∨ b2 = 1 := by omega
          rcases hb2 with rfl | rfl
          · rw [runD_100]
            let l2 := ListBlank.cons 0 (ListBlank.cons 1 l)
            have h_in : stepBoxN 2 3 l (1 :: 0 :: 0 :: u) = some (2, l2, 0 :: u) := by
              simp [l2, stepBoxN, stepBox, target_tm]
            have hc0 := runC0_sound (rest := u)
              (fun x hx hne' => ih x.length (by simp at hn; omega) x rfl hne') l2
            have hc0_sh := (runC0_congr_and_shape u (fun _ _ => rfl) (fun x qd rt _ hs => runD_spec x hs)).2
            rcases hcu : runC0 runD u with _ | ⟨qc, uc⟩
            · rw [hcu] at hc0; obtain ⟨K1, hK1⟩ := hc0; exact ⟨2 + K1, stepBox_some_trans h_in hK1⟩
            · rw [hcu] at hc0; dsimp only at hc0 ⊢
              obtain ⟨K1, hK1⟩ := hc0
              obtain ⟨huc_len, hsh⟩ := hc0_sh qc uc hcu
              split_ifs with hq4 hq1
              · subst hq4
                have hout : stepBoxN 2 4 l2 (0 :: uc) = some (2, l, 1 :: 1 :: 1 :: uc) := by
                  simp [l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                exact ⟨2 + (K1 + 2), stepBox_some_trans h_in (stepBox_some_trans hK1 hout)⟩
              · subst hq1
                have hmid : stepBoxN 1 1 l2 (0 :: uc) = some (2, ListBlank.cons 1 l, 0 :: 1 :: uc) := by
                  simp [l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                have hu1 := unwind1L_sound (rest := 1 :: uc)
                  (fun x hx hne' => ih x.length (by simp [huc_len] at hx; simp at hn; omega) x rfl hne') l
                rcases hru : unwind1L runD (1 :: uc) with _ | ⟨qd, rt⟩
                · rw [hru] at hu1; obtain ⟨K2, hK2⟩ := hu1
                  exact ⟨2 + (K1 + (1 + K2)), stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans hmid hK2))⟩
                · rw [hru] at hu1; obtain ⟨K2, hK2⟩ := hu1
                  exact ⟨2 + (K1 + (1 + K2)), stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans hmid hK2))⟩
              · rcases hsh with hq1' | ⟨hq4', _⟩ | ⟨rfl, w, rfl⟩
                · exact absurd hq1' hq1
                · exact absurd hq4' hq4
                · dsimp only
                  have hmid : stepBoxN 7 2 l2 (0 :: 1 :: 0 :: 1 :: w) =
                      some (2, ListBlank.cons 1 l, 0 :: 1 :: 1 :: 0 :: 0 :: w) := by
                    simp [l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                  have hu2 := unwind1L_sound (rest := 1 :: 1 :: 0 :: 0 :: w)
                    (fun x hx hne' => ih x.length (by simp at huc_len hx hn; omega) x rfl hne') l
                  rcases hru : unwind1L runD (1 :: 1 :: 0 :: 0 :: w) with _ | ⟨qd, rt⟩
                  · rw [hru] at hu2; obtain ⟨K2, hK2⟩ := hu2
                    exact ⟨2 + (K1 + (7 + K2)), stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans hmid hK2))⟩
                  · rw [hru] at hu2; obtain ⟨K2, hK2⟩ := hu2
                    exact ⟨2 + (K1 + (7 + K2)), stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans hmid hK2))⟩
          · rw [runD_101]
            exact ⟨4, by simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
      · rw [runD_11]
        exact ⟨2, by simp [stepBoxN, stepBox, target_tm]⟩

-- ============================================================================
-- Part B1: `e00`, `iterE00`, `iterE00_pow4`, `g`, `h`, and Master Identities
-- ============================================================================

private def e00 (z : List (Fin 2)) : Option (Fin 6 × List (Fin 2)) :=
  match unwind1L runD z with
  | some (qd, _ :: y) => some (qd, y)
  | _ => none

private theorem runD_00_eq_e00 (z : List (Fin 2)) :
    runD (0 :: 0 :: z) = (e00 z).map (fun p => (p.1, 1 :: p.2)) := by
  rw [runD_00]
  unfold e00
  rcases h : unwind1L runD z with _ | ⟨qd, rt⟩
  · rfl
  · obtain ⟨y, rfl⟩ := unwind1L_head_one h
    rfl

private theorem e00_spec {z : List (Fin 2)} {qd : Fin 6} {y : List (Fin 2)}
    (h : e00 z = some (qd, y)) :
    y.length = z.length ∧
      ((qd = 1 ∧ ∃ w, y = 0 :: 0 :: w) ∨ qd = 2) := by
  have hd : runD (0 :: 0 :: z) = some (qd, 1 :: y) := by
    rw [runD_00_eq_e00, h]; rfl
  obtain ⟨hlen, hsh⟩ := runD_spec (0 :: 0 :: z) hd
  refine ⟨by simp at hlen; exact hlen, ?_⟩
  rcases hsh with ⟨rfl, h1⟩ | ⟨rfl, _⟩
  · rcases h1 with ⟨_, hc⟩ | ⟨w, hc⟩
    · nomatch hc
    · simp only [List.cons.injEq] at hc
      exact Or.inl ⟨rfl, w, hc.2⟩
  · exact Or.inr rfl

private theorem e00_00 (r2 : List (Fin 2)) :
    e00 (0 :: 0 :: r2) = some (2, 0 :: 1 :: r2) := by
  rfl

private theorem e00_01 (b : Fin 2) (r3 : List (Fin 2)) :
    e00 (0 :: 1 :: b :: r3) =
      match e00 r3 with
      | none => none
      | some (qd, y) =>
        if qd = 2 then some (1, 0 :: 0 :: 1 :: y)
        else
          match y with
          | _ :: _ :: w => some (1, 0 :: 0 :: 1 :: 0 :: 1 :: w)
          | _ => none := by
  conv_lhs =>
    unfold e00 unwind1L runC0 runE01
    simp only [↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, runD_00_eq_e00]
  rcases he : e00 r3 with _ | ⟨qd, y⟩
  · simp
  · simp only [Option.map_some]
    split_ifs with hq2
    · simp
    · obtain ⟨_, hsh⟩ := e00_spec he
      rcases hsh with ⟨_, w, rfl⟩ | hq2'
      · simp
      · exact absurd hq2' hq2

private theorem e00_101 (v : List (Fin 2)) :
    e00 (1 :: 0 :: 1 :: v) = some (2, 1 :: 0 :: 0 :: v) := by
  simp [e00, unwind1L, runC0, runD_01]

private theorem e00_100 (v : List (Fin 2)) :
    e00 (1 :: 0 :: 0 :: v) =
      (e00 v).map (fun p => (2, 1 :: 0 :: (if p.1 = 1 then 1 else 0) :: p.2)) := by
  conv_lhs =>
    unfold e00 unwind1L runC0
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, runD_00_eq_e00]
  rcases he : e00 v with _ | ⟨qd, y⟩
  · simp
  · simp only [Option.map_some]
    by_cases hq1 : qd = 1
    · subst hq1; simp
    · obtain ⟨_, hsh⟩ := e00_spec he
      rcases hsh with ⟨h1, _⟩ | rfl
      · exact absurd h1 hq1
      · simp

private theorem e00_1101 (v : List (Fin 2)) :
    e00 (1 :: 1 :: 0 :: 1 :: v) = some (2, 1 :: 0 :: 0 :: 0 :: v) := by
  simp [e00, unwind1L, runC0, runD_101]

private theorem e00_one_step {b1 b2 : Fin 2} {r3 : List (Fin 2)} {qd : Fin 6} {y : List (Fin 2)}
    (h : e00 (1 :: b1 :: b2 :: r3) = some (qd, y)) :
    qd = 2 ∧ ∃ b' v', y = 1 :: 0 :: b' :: v' ∧ v'.length = r3.length := by
  have hlen := (e00_spec h).1
  unfold e00 unwind1L runC0 at h
  simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte] at h
  rcases hd : runD (b1 :: b2 :: r3) with _ | ⟨qd0, rt0⟩
  · rw [hd] at h; nomatch h
  · rw [hd] at h; dsimp only at h
    split_ifs at h with hq1
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases rt0 with _ | ⟨b', v'⟩
      · have h0 := (runD_spec (b1 :: b2 :: r3) hd).1; simp at h0
      · exact ⟨rfl, b', v', rfl, by simp at hlen; omega⟩
    · obtain ⟨_, hsh0⟩ := runD_spec (b1 :: b2 :: r3) hd
      rcases hsh0 with ⟨hq1', _⟩ | ⟨_, w, rfl⟩
      · exact absurd hq1' hq1
      · simp only [show ¬((2 : Fin 6) = 1) by decide, show ¬((2 : Fin 6) = 4) by decide,
          ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, 0, w, rfl, by simp at hlen; omega⟩

private def iterE00 : ℕ → List (Fin 2) → Option (List (Fin 2))
  | 0, z => some z
  | c + 1, z =>
    match e00 z with
    | none => none
    | some (_, y) => iterE00 c y

private theorem iterE00_add : ∀ (a b : ℕ) (z : List (Fin 2)),
    iterE00 (a + b) z = (iterE00 a z).bind (iterE00 b)
  | 0, _, _ => by simp [iterE00]
  | a + 1, b, z => by
    rw [Nat.succ_add]
    simp only [iterE00]
    rcases e00 z with _ | ⟨_, y⟩
    · rfl
    · exact iterE00_add a b y

private theorem iterE00_mono {a b : ℕ} {z : List (Fin 2)}
    (hle : a ≤ b) (h : iterE00 a z = none) : iterE00 b z = none := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rw [iterE00_add, h]
  rfl

private theorem iterE00_len : ∀ (c : ℕ) {z y : List (Fin 2)},
    iterE00 c z = some y → y.length = z.length
  | 0, _, _, h => by simp [iterE00] at h; subst h; rfl
  | c + 1, z, y, h => by
    simp only [iterE00] at h
    rcases he : e00 z with _ | ⟨qd, z1⟩
    · rw [he] at h; nomatch h
    · rw [he] at h
      exact (iterE00_len c h).trans (e00_spec he).1

private theorem iterE00_zero3 : ∀ (c : ℕ) (r3 : List (Fin 2)),
    iterE00 c r3 = none → ∀ b1 b2, iterE00 (2 * c + 2) (0 :: b1 :: b2 :: r3) = none
  | 0, _, h, _, _ => nomatch h
  | c + 1, r3, h, b1, b2 => by
    have h01 : ∀ b, iterE00 (2 * c + 3) (0 :: 1 :: b :: r3) = none := by
      intro b
      rw [show 2 * c + 3 = 1 + (2 * c + 2) by omega, iterE00_add 1 (2 * c + 2)]
      simp only [iterE00, e00_01]
      rcases he : e00 r3 with _ | ⟨qd, y⟩
      · rfl
      · have hy_none : iterE00 c y = none := by simpa [iterE00, he] using h
        dsimp only
        split_ifs with hq2
        · simp only [Option.bind_some]
          exact iterE00_zero3 c y hy_none 0 1
        · obtain ⟨_, hsh⟩ := e00_spec he
          rcases hsh with ⟨_, w, rfl⟩ | hq2'
          · simp only [Option.bind_some]
            cases c with
            | zero => nomatch hy_none
            | succ c' =>
              have hw_none : iterE00 c' (0 :: 1 :: w) = none := by
                simpa [iterE00, e00_00] using hy_none
              have hsub := iterE00_zero3 c' (0 :: 1 :: w) hw_none 0 1
              exact iterE00_mono (a := 2 * c' + 2) (b := 2 * (c' + 1) + 2) (by omega) hsub
          · exact absurd hq2' hq2
    have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    rcases hb1 with rfl | rfl
    · rw [show 2 * (c + 1) + 2 = 1 + (2 * c + 3) by omega, iterE00_add 1 (2 * c + 3)]
      simp only [iterE00, e00_00, Option.bind_some]
      exact h01 b2
    · exact iterE00_mono (by omega) (h01 b2)

private theorem iterE00_10b : ∀ (c : ℕ) (v : List (Fin 2)),
    iterE00 c v = none → ∀ b, iterE00 (2 * c + 1) (1 :: 0 :: b :: v) = none
  | 0, _, h, _ => nomatch h
  | c + 1, v, h, b => by
    have h100 : iterE00 (2 * c + 2) (1 :: 0 :: 0 :: v) = none := by
      rw [show 2 * c + 2 = 1 + (2 * c + 1) by omega, iterE00_add 1 (2 * c + 1)]
      simp only [iterE00, e00_100]
      rcases he : e00 v with _ | ⟨qd, y⟩
      · rfl
      · have hy_none : iterE00 c y = none := by simpa [iterE00, he] using h
        simp only [Option.map_some, Option.bind_some]
        exact iterE00_10b c y hy_none (if qd = 1 then 1 else 0)
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · exact iterE00_mono (by omega) h100
    · rw [show 2 * (c + 1) + 1 = 1 + (2 * c + 2) by omega, iterE00_add 1 (2 * c + 2)]
      simp only [iterE00, e00_101, Option.bind_some]
      exact h100

private theorem iterE00_pow4 : ∀ (n : ℕ) (z : List (Fin 2)),
    z.length = n → iterE00 (4 ^ n) z = none := by
  intro n
  refine Nat.strongRecOn n (fun n ih z hn => ?_)
  rcases z with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, r3⟩⟩⟩
  · subst hn; exact iterE00_mono (by decide) (rfl : iterE00 1 [] = none)
  · subst hn
    have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl <;> exact iterE00_mono (by decide) (rfl : iterE00 1 _ = none)
  · subst hn
    have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
      exact iterE00_mono (by decide) (rfl : iterE00 2 _ = none)
  · have hlt : r3.length < n := by simp at hn; omega
    have hn_eq : n = r3.length + 3 := by simp at hn; omega
    have hr3 := ih r3.length hlt r3 rfl
    have hp1 : 1 ≤ 4 ^ r3.length := Nat.one_le_pow _ _ (by decide)
    have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · have hz := iterE00_zero3 (4 ^ r3.length) r3 hr3 b1 b2
      rw [hn_eq]
      exact iterE00_mono (by simp [Nat.pow_succ]; omega) hz
    · have h1 : iterE00 (2 * 4 ^ r3.length + 2) (1 :: b1 :: b2 :: r3) = none := by
        rw [show 2 * 4 ^ r3.length + 2 = 1 + (2 * 4 ^ r3.length + 1) by omega,
          iterE00_add 1 (2 * 4 ^ r3.length + 1)]
        simp only [iterE00]
        rcases he : e00 (1 :: b1 :: b2 :: r3) with _ | ⟨qd, y⟩
        · rfl
        · obtain ⟨_, b', v', rfl, hv'⟩ := e00_one_step he
          have hv_none := ih v'.length (by omega) v' rfl
          rw [hv'] at hv_none
          exact iterE00_10b (4 ^ r3.length) v' hv_none b'
      rw [hn_eq]
      exact iterE00_mono (by simp [Nat.pow_succ]; omega) h1

private theorem runC0_qd1_not_00 {u uc : List (Fin 2)}
    (h : runC0 runD u = some (1, uc)) :
    ∀ w, uc ≠ 0 :: 0 :: w := by
  intro w hcontra
  rcases u with _ | ⟨b0, _ | ⟨b1, r2⟩⟩
  · nomatch h
  · nomatch h
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · simp only [runC0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2] at hcontra; nomatch hcontra
      · simp only [runC0, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, runE01] at h
        rcases r2 with _ | ⟨_, r3⟩
        · nomatch h
        · dsimp only at h
          rcases hd0 : runD (0 :: 0 :: r3) with _ | ⟨qd, rt⟩
          · rw [hd0] at h; nomatch h
          · rw [hd0] at h; dsimp only at h
            split_ifs at h
            · nomatch h
            · rcases rt with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> nomatch h
    · simp only [runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte] at h
      rcases hd0 : runD (b1 :: r2) with _ | ⟨qd, rt⟩
      · rw [hd0] at h; nomatch h
      · rw [hd0] at h; dsimp only at h
        split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h
        · rw [← h.2] at hcontra; nomatch hcontra
        · nomatch h.1

private theorem runD_100_shape :
    ∀ (n : ℕ) (u : List (Fin 2)), u.length = n →
      ∀ qd rt, runD (1 :: 0 :: 0 :: u) = some (qd, rt) →
        qd = 2 ∧ ∃ gu, rt = 1 :: 1 :: 0 :: 0 :: gu ∧ gu.length + 2 = n := by
  intro n
  refine Nat.strongRecOn n (fun n ih u hn qd rt h => ?_)
  rw [runD_100] at h
  have hc0_sh := (runC0_congr_and_shape u (fun _ _ => rfl) (fun x qd0 rt0 _ hs => runD_spec x hs)).2
  rcases hcu : runC0 runD u with _ | ⟨qc, uc⟩
  · rw [hcu] at h; nomatch h
  · rw [hcu] at h; dsimp only at h
    obtain ⟨huc_len, hsh⟩ := hc0_sh qc uc hcu
    split_ifs at h with hq4 hq1
    · rcases hsh with h1 | ⟨_, w, rfl⟩ | ⟨h2, _⟩
      · subst h1; nomatch hq4
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, w, rfl, by simp at huc_len; omega⟩
      · subst h2; nomatch hq4
    · subst hq1
      have hnot00 := runC0_qd1_not_00 hcu
      rcases uc with _ | ⟨b1, r2⟩
      · simp [unwind1L, runC0] at h
      · simp only [unwind1L, runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte] at h
        rcases hd : runD (b1 :: r2) with _ | ⟨qd1, rt1⟩
        · rw [hd] at h; nomatch h
        · rw [hd] at h; dsimp only at h
          obtain ⟨hrt1_len, hsh1⟩ := runD_spec (b1 :: r2) hd
          split_ifs at h with hqd1
          · subst hqd1
            rcases hsh1 with ⟨_, hcases⟩ | ⟨h2, _⟩
            · rcases hcases with ⟨w, rfl⟩ | ⟨w, rfl⟩
              · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ⟨rfl, w, rfl, by simp at hrt1_len huc_len; omega⟩
              · -- `rt1 = 1 :: 0 :: 0 :: w` with `qd1 = 1` ONLY occurs when `b1 :: r2 = 0 :: 0 :: ...`, impossible by `hnot00`!
                have hb00 : ∃ z, b1 :: r2 = 0 :: 0 :: z := by
                  rcases r2 with _ | ⟨b2, r3⟩
                  · nomatch hd
                  · have hb1_or : b1 = 0 ∨ b1 = 1 := by omega
                    have hb2_or : b2 = 0 ∨ b2 = 1 := by omega
                    rcases hb1_or with rfl | rfl
                    · rcases hb2_or with rfl | rfl
                      · exact ⟨r3, rfl⟩
                      · rw [runD_01] at hd; nomatch hd
                    · rcases hb2_or with rfl | rfl
                      · rcases r3 with _ | ⟨b3, u3⟩
                        · simp [runD, List.length_cons, runDFuel] at hd
                        · have hb3_or : b3 = 0 ∨ b3 = 1 := by omega
                          rcases hb3_or with rfl | rfl
                          · obtain ⟨hqd_2, _⟩ := ih u3.length (by simp at huc_len; omega) u3 rfl 1 (1 :: 0 :: 0 :: w) hd
                            nomatch hqd_2
                          · rw [runD_101] at hd; nomatch hd
                      · rw [runD_11] at hd; nomatch hd
                obtain ⟨z, hz⟩ := hb00
                exact absurd hz (hnot00 z)
            · nomatch h2
          · rcases hsh1 with ⟨h1, _⟩ | ⟨rfl, w, rfl⟩
            · exact absurd h1 hqd1
            · simp only [show ¬((2 : Fin 6) = 1) by decide, show ¬((2 : Fin 6) = 4) by decide,
                ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨rfl, w, rfl, by simp at hrt1_len huc_len; omega⟩
    · rcases hsh with h1 | ⟨h4, _⟩ | ⟨rfl, w, rfl⟩
      · exact absurd h1 hq1
      · exact absurd h4 hq4
      · dsimp only at h
        simp only [unwind1L, runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte] at h
        rcases hd : runD (1 :: 0 :: 0 :: w) with _ | ⟨qd1, rt1⟩
        · rw [hd] at h; nomatch h
        · rw [hd] at h; dsimp only at h
          obtain ⟨rfl, gw, rfl, hgw_len⟩ := ih w.length (by simp at huc_len; omega) w rfl qd1 rt1 hd
          simp only [show ¬((2 : Fin 6) = 1) by decide, show ¬((2 : Fin 6) = 4) by decide,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, 1 :: 0 :: 0 :: gw, rfl, by simp at huc_len ⊢; omega⟩

private def g (u : List (Fin 2)) : Option (List (Fin 2)) :=
  match runD (1 :: 0 :: 0 :: u) with
  | some (_, _ :: _ :: _ :: _ :: gu) => some gu
  | _ => none

private def h (z : List (Fin 2)) : Option (List (Fin 2)) :=
  (g z).map (fun gz => 1 :: 0 :: 0 :: gz)

private theorem runD_100_eq_g (u : List (Fin 2)) :
    runD (1 :: 0 :: 0 :: u) = (g u).map (fun gu => (2, 1 :: 1 :: 0 :: 0 :: gu)) := by
  unfold g
  rcases hd : runD (1 :: 0 :: 0 :: u) with _ | ⟨qd, rt⟩
  · rfl
  · obtain ⟨rfl, gu, rfl, _⟩ := runD_100_shape u.length u rfl qd rt hd
    rfl

private theorem g_len {u gu : List (Fin 2)} (hg : g u = some gu) :
    gu.length + 2 = u.length := by
  have hd : runD (1 :: 0 :: 0 :: u) = some (2, 1 :: 1 :: 0 :: 0 :: gu) := by
    rw [runD_100_eq_g, hg]; rfl
  have hlen := (runD_spec _ hd).1
  simp at hlen; omega

private theorem g_00 (w : List (Fin 2)) : g (0 :: 0 :: w) = some w := by
  have hd : runD (1 :: 0 :: 0 :: 0 :: 0 :: w) = some (2, 1 :: 1 :: 0 :: 0 :: w) := by
    rw [runD_100]
    simp [runC0, unwind1L, runD_01]
  have h1 := runD_100_eq_g (0 :: 0 :: w)
  rw [hd] at h1
  rcases hg : g (0 :: 0 :: w) with _ | gu
  · rw [hg] at h1; nomatch h1
  · rw [hg] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, true_and] at h1
    rw [h1.symm]

private theorem g_101 (y : List (Fin 2)) :
    g (1 :: 0 :: 1 :: y) = (g y).map (fun gy => 1 :: 0 :: 0 :: gy) := by
  have hd : runD (1 :: 0 :: 0 :: 1 :: 0 :: 1 :: y) =
      (g y).map (fun gy => (2, 1 :: 1 :: 0 :: 0 :: 1 :: 0 :: 0 :: gy)) := by
    rw [runD_100]
    simp only [runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, runD_01,
      unwind1L, runD_100_eq_g]
    rcases g y with _ | gy <;> rfl
  have h1 := runD_100_eq_g (1 :: 0 :: 1 :: y)
  rw [hd] at h1
  rcases hg : g (1 :: 0 :: 1 :: y) with _ | gu <;> rcases hgy : g y with _ | gy <;>
    simp [hg, hgy] at h1 ⊢
  exact h1.symm

private theorem g_100 (x : List (Fin 2)) :
    g (1 :: 0 :: 0 :: x) =
      match e00 x with
      | none => none
      | some (qd, y) =>
        if qd = 1 then some (0 :: y)
        else (g y).map (fun gy => 1 :: 0 :: 0 :: gy) := by
  have hd : runD (1 :: 0 :: 0 :: 1 :: 0 :: 0 :: x) =
      (match e00 x with
       | none => none
       | some (qd, y) =>
         if qd = 1 then some (0 :: y)
         else (g y).map (fun gy => 1 :: 0 :: 0 :: gy)).map (fun gu => (2, 1 :: 1 :: 0 :: 0 :: gu)) := by
    rw [runD_100]
    simp only [runC0, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, runD_00_eq_e00]
    rcases he : e00 x with _ | ⟨qd, y⟩
    · rfl
    · simp only [Option.map_some]
      split_ifs with hq1
      · subst hq1
        simp [unwind1L, runC0, runD_101]
      · obtain ⟨_, hsh⟩ := e00_spec he
        rcases hsh with ⟨h1, _⟩ | rfl
        · exact absurd h1 hq1
        · simp only [show ¬((2 : Fin 6) = 1) by decide, show ¬((2 : Fin 6) = 4) by decide,
            ↓reduceIte, unwind1L, runC0, runD_100_eq_g]
          rcases g y with _ | gy <;> rfl
  have h1 := runD_100_eq_g (1 :: 0 :: 0 :: x)
  rw [hd] at h1
  set rhs := match e00 x with
    | none => none
    | some (qd, y) => if qd = 1 then some (0 :: y) else (g y).map (fun gy => 1 :: 0 :: 0 :: gy)
  rcases hg : g (1 :: 0 :: 0 :: x) with _ | gu <;> rcases hr : rhs with _ | rgu <;>
    simp [hg, hr] at h1 ⊢
  exact h1.symm

private theorem e00_1100 (v : List (Fin 2)) :
    e00 (1 :: 1 :: 0 :: 0 :: v) = (h v).map (fun hv => (2, 1 :: 0 :: 0 :: hv)) := by
  unfold e00 unwind1L runC0 h
  simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, runD_100_eq_g]
  rcases g v with _ | gv <;> rfl

-- ============================================================================
-- Part B2: `rep100`, `rep10b`, `K3/L3/P4/Q4` Semigroup Conjugacy & `iterGen_terminates`
-- ============================================================================

private theorem h_len {z hz : List (Fin 2)} (hh : h z = some hz) :
    hz.length = z.length + 1 := by
  unfold h at hh
  rcases hg : g z with _ | gz
  · rw [hg] at hh; nomatch hh
  · rw [hg] at hh
    simp only [Option.map_some, Option.some.injEq] at hh
    subst hh
    have := g_len hg
    simp; omega

private def rep100 : ℕ → List (Fin 2) → List (Fin 2)
  | 0, x => x
  | k + 1, x => 1 :: 0 :: 0 :: rep100 k x

private theorem rep100_add : ∀ (a b : ℕ) (x : List (Fin 2)),
    rep100 (a + b) x = rep100 a (rep100 b x)
  | 0, _, _ => by simp [rep100]
  | a + 1, b, x => by
    rw [Nat.succ_add]
    simp [rep100, rep100_add a b x]

private theorem rep100_snoc : ∀ (m : ℕ) (x : List (Fin 2)),
    rep100 m (1 :: 0 :: 0 :: x) = rep100 (m + 1) x := by
  intro m x; simpa [rep100] using (rep100_add m 1 x).symm

private theorem rep100_len : ∀ (m : ℕ) (x : List (Fin 2)),
    (rep100 m x).length = 3 * m + x.length
  | 0, _ => by simp [rep100]
  | m + 1, x => by simp [rep100, rep100_len m x]; omega

private def rep10b : List (Fin 2) → List (Fin 2) → List (Fin 2)
  | [], x => x
  | b :: bs, x => 1 :: 0 :: b :: rep10b bs x

private theorem rep100_eq_rep10b : ∀ (k : ℕ) (x : List (Fin 2)),
    rep100 k x = rep10b (List.replicate k 0) x
  | 0, _ => rfl
  | k + 1, x => by simp [List.replicate_succ, rep100, rep10b, rep100_eq_rep10b k x]

private def countZeros : List (Fin 2) → ℕ
  | [] => 0
  | b :: bs => (if b = 0 then 1 else 0) + countZeros bs

private def countOnes : List (Fin 2) → ℕ
  | [] => 0
  | b :: bs => (if b = 0 then 0 else 1) + countOnes bs

private theorem countZeros_add_countOnes : ∀ bs : List (Fin 2),
    countZeros bs + countOnes bs = bs.length
  | [] => rfl
  | b :: bs => by
    have ih := countZeros_add_countOnes bs
    simp only [countZeros, countOnes, List.length_cons]
    split_ifs <;> omega

private theorem countZeros_append : ∀ (a b : List (Fin 2)),
    countZeros (a ++ b) = countZeros a + countZeros b
  | [], _ => by simp [countZeros]
  | x :: xs, b => by
    simp only [List.cons_append, countZeros, countZeros_append xs b]
    omega

private theorem countOnes_replicate_zero : ∀ k : ℕ, countOnes (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, countOnes, countOnes_replicate_zero k]

private def split10b : List (Fin 2) → List (Fin 2) × List (Fin 2)
  | [] => ([], [])
  | [b0] => ([], [b0])
  | [b0, b1] => ([], [b0, b1])
  | b0 :: b1 :: b2 :: rest =>
    if b0 = 1 ∧ b1 = 0 then
      let sp := split10b rest
      (b2 :: sp.1, sp.2)
    else ([], b0 :: b1 :: b2 :: rest)

private theorem rep10b_split10b : ∀ z : List (Fin 2),
    rep10b (split10b z).1 (split10b z).2 = z
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | b0 :: b1 :: b2 :: rest => by
    simp only [split10b]
    by_cases h10 : b0 = 1 ∧ b1 = 0
    · rw [if_pos h10]
      rcases h10 with ⟨rfl, rfl⟩
      simp [rep10b, rep10b_split10b rest]
    · rw [if_neg h10]; rfl

private theorem split10b_len : ∀ z : List (Fin 2),
    3 * (split10b z).1.length + (split10b z).2.length = z.length
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | b0 :: b1 :: b2 :: rest => by
    simp only [split10b]
    by_cases h10 : b0 = 1 ∧ b1 = 0
    · rw [if_pos h10]
      have ih := split10b_len rest
      simp; omega
    · rw [if_neg h10]; simp

private theorem split10b_rep10b_eq : ∀ (bs y : List (Fin 2)),
    split10b (rep10b bs y) = (bs ++ (split10b y).1, (split10b y).2)
  | [], _ => by simp [rep10b]
  | b :: bs, y => by
    simp [rep10b, split10b, split10b_rep10b_eq bs y]

private theorem split10b_rep10b_ge (bs y : List (Fin 2)) :
    bs.length ≤ (split10b (rep10b bs y)).1.length := by
  rw [split10b_rep10b_eq]
  simp

private theorem e00_rep10b_ne_nil : ∀ (bs : List (Fin 2)) (y : List (Fin 2)),
    bs ≠ [] →
    ∀ qd z', e00 (rep10b bs y) = some (qd, z') →
      qd = 2 ∧ ∃ bs' y', bs'.length = bs.length ∧
        countOnes bs' ≤ countOnes bs + 1 ∧ y'.length = y.length ∧ z' = rep10b bs' y'
  | [], _, hne, _, _, _ => absurd rfl hne
  | [b], y, _, qd, z', he => by
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · simp only [rep10b, e00_100] at he
      rcases he0 : e00 y with _ | ⟨qdy, yy⟩
      · rw [he0] at he; simp at he
      · rw [he0] at he
        have hy_len := (e00_spec he0).1
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        refine ⟨rfl, [if qdy = 1 then 1 else 0], yy, rfl, ?_, hy_len, rfl⟩
        simp only [countOnes]; split_ifs <;> omega
    · simp only [rep10b, e00_101, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      exact ⟨rfl, [0], y, rfl, by simp [countOnes], rfl, rfl⟩
  | b :: b2 :: bst, y, _, qd, z', he => by
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · simp only [rep10b, e00_100] at he
      rcases he0 : e00 (1 :: 0 :: b2 :: rep10b bst y) with _ | ⟨qdy, yy⟩
      · rw [he0] at he; simp at he
      · obtain ⟨rfl, bs1, y1, hbs1, hones1, hy1, rfl⟩ :=
          e00_rep10b_ne_nil (b2 :: bst) y (by simp) qdy yy he0
        rw [he0] at he
        simp only [Option.map_some, show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        exact ⟨rfl, 0 :: bs1, y1, by simp [hbs1],
          by simp only [countOnes, ↓reduceIte, Nat.zero_add]; exact hones1, hy1, rfl⟩
    · simp only [rep10b, e00_101, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      exact ⟨rfl, 0 :: b2 :: bst, y, rfl, by simp [countOnes]; omega, rfl, rfl⟩

private theorem iterE00_rep10b_ne_nil : ∀ (p : ℕ) {bs y z' : List (Fin 2)},
    bs ≠ [] → iterE00 p (rep10b bs y) = some z' →
    ∃ bs' y', bs'.length = bs.length ∧ countOnes bs' ≤ countOnes bs + p ∧
      y'.length = y.length ∧ z' = rep10b bs' y'
  | 0, bs, y, _, _, h => by
    simp [iterE00] at h; subst h; exact ⟨bs, y, rfl, by omega, rfl, rfl⟩
  | p + 1, bs, y, z', hne, h => by
    simp only [iterE00] at h
    rcases he : e00 (rep10b bs y) with _ | ⟨qd, z1⟩
    · rw [he] at h; nomatch h
    · rw [he] at h
      obtain ⟨_, bs1, y1, hbs1, hones1, hy1, rfl⟩ := e00_rep10b_ne_nil bs y hne qd z1 he
      have hne1 : bs1 ≠ [] := by
        intro hc; simp [hc] at hbs1; exact hne (List.eq_nil_of_length_eq_zero hbs1.symm)
      obtain ⟨bs2, y2, hbs2, hones2, hy2, rfl⟩ := iterE00_rep10b_ne_nil p hne1 h
      exact ⟨bs2, y2, hbs2.trans hbs1, by omega, hy2.trans hy1, rfl⟩

private theorem iterE00_rep100_10b : ∀ (m k : ℕ) (b : Fin 2) (v : List (Fin 2)),
    iterE00 m (rep100 k (1 :: 0 :: b :: v)) = (iterE00 m (1 :: 0 :: b :: v)).map (rep100 k) := by
  intro m
  induction m with
  | zero => intro k _ _; simp [iterE00]
  | succ m' ih =>
    intro k b v
    have hek : e00 (rep100 k (1 :: 0 :: b :: v)) =
        (e00 (1 :: 0 :: b :: v)).map (fun qz => (2, rep100 k qz.2)) := by
      induction k with
      | zero =>
        rcases he0 : e00 (1 :: 0 :: b :: v) with _ | ⟨qd0, y0⟩
        · simp [rep100, he0]
        · obtain ⟨rfl, _⟩ := e00_one_step he0; simp [rep100, he0]
      | succ k' ihk =>
        change e00 (1 :: 0 :: 0 :: rep100 k' (1 :: 0 :: b :: v)) = _
        rw [e00_100, ihk]
        rcases e00 (1 :: 0 :: b :: v) with _ | ⟨_, _⟩ <;> rfl
    simp only [iterE00, hek]
    rcases he0 : e00 (1 :: 0 :: b :: v) with _ | ⟨qd0, y0⟩
    · rfl
    · obtain ⟨_, b1, v1, rfl, _⟩ := e00_one_step he0
      exact ih k b1 v1

private theorem iterE00_rep100_succ : ∀ (p c : ℕ) (w : List (Fin 2)),
    iterE00 p (rep100 (c + 1) w) = (iterE00 p (1 :: 0 :: 0 :: w)).map (rep100 c)
  | 0, c, w => by simp [iterE00, rep100_snoc]
  | p + 1, 0, w => by
    simp only [rep100, iterE00]
    rcases e00 (1 :: 0 :: 0 :: w) with _ | ⟨_, z1⟩
    · rfl
    · change iterE00 p z1 = (iterE00 p z1).map (fun x => x)
      rcases iterE00 p z1 with _ | _ <;> rfl
  | p + 1, c + 1, w => by
    have hstep : e00 (rep100 (c + 2) w) = (e00 (1 :: 0 :: 0 :: w)).map (fun qz => (2, rep100 (c + 1) qz.2)) := by
      induction c with
      | zero =>
        change e00 (1 :: 0 :: 0 :: 1 :: 0 :: 0 :: w) = _
        rw [e00_100]
        rcases he : e00 (1 :: 0 :: 0 :: w) with _ | ⟨qd, z1⟩
        · rfl
        · obtain ⟨rfl, _⟩ := e00_one_step he
          rfl
      | succ c' ih =>
        change e00 (1 :: 0 :: 0 :: rep100 (c' + 2) w) = _
        rw [e00_100, ih]
        rcases e00 (1 :: 0 :: 0 :: w) with _ | ⟨_, _⟩ <;> rfl
    simp only [iterE00, hstep]
    rcases he : e00 (1 :: 0 :: 0 :: w) with _ | ⟨qd, z1⟩
    · rfl
    · simp only [Option.map_some]
      obtain ⟨_, b', v', rfl, _⟩ := e00_one_step he
      exact iterE00_rep100_10b p (c + 1) b' v'

private theorem g_rep100_101 : ∀ (k : ℕ) (w : List (Fin 2)),
    g (rep100 k (1 :: 0 :: 1 :: w)) = (g (rep100 k w)).map (fun y => 1 :: 0 :: 0 :: y)
  | 0, w => g_101 w
  | k + 1, w => by
    have hek : e00 (rep100 k (1 :: 0 :: 1 :: w)) = some (2, rep100 k (1 :: 0 :: 0 :: w)) := by
      induction k with
      | zero => exact e00_101 w
      | succ k' ihk =>
        change e00 (1 :: 0 :: 0 :: rep100 k' (1 :: 0 :: 1 :: w)) = _
        rw [e00_100, ihk]; rfl
    change g (1 :: 0 :: 0 :: rep100 k (1 :: 0 :: 1 :: w)) = _
    rw [g_100, hek]
    simp [rep100_snoc]

private theorem g_rep10b_aux : ∀ (bs : List (Fin 2)) (k : ℕ) (x : List (Fin 2)),
    g (rep100 k (rep10b bs x)) = (g (rep100 (k + countZeros bs) x)).map (rep100 (countOnes bs))
  | [], k, x => by
    simp only [rep10b, countZeros, countOnes, Nat.add_zero]
    rcases g (rep100 k x) with _ | _ <;> rfl
  | b :: bs, k, x => by
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · simp only [rep10b, countZeros, countOnes, ↓reduceIte, Nat.zero_add, rep100_snoc]
      rw [show k + (1 + countZeros bs) = (k + 1) + countZeros bs by omega]
      exact g_rep10b_aux bs (k + 1) x
    · simp only [rep10b, countZeros, countOnes, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte,
        Nat.zero_add, g_rep100_101, g_rep10b_aux bs k x, Option.map_map]
      rcases g (rep100 (k + countZeros bs) x) with _ | y
      · rfl
      · simp [Nat.add_comm 1 (countOnes bs), rep100]

private theorem g_rep10b (bs x : List (Fin 2)) :
    g (rep10b bs x) = (g (rep100 (countZeros bs) x)).map (rep100 (countOnes bs)) := by
  simpa [rep100] using g_rep10b_aux bs 0 x

private theorem g_rep100_step2 (k : ℕ) (x : List (Fin 2)) :
    g (rep100 (k + 2) x) =
      match e00 x with
      | none => none
      | some (qd, y) =>
        if qd = 1 then (g (rep100 k y)).map (rep100 2)
        else (g (rep100 (k + 1) y)).map (rep100 1) := by
  induction k with
  | zero =>
    change g (1 :: 0 :: 0 :: 1 :: 0 :: 0 :: x) = _
    rw [g_100, e00_100]
    rcases he : e00 x with _ | ⟨qd, y⟩
    · rfl
    · simp only [Option.map_some, show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte]
      split_ifs with hq1
      · simp only [rep100, g_101]; rcases g y with _ | _ <;> rfl
      · rfl
  | succ k' _ =>
    have he1 : e00 (rep100 (k' + 2) x) =
        (e00 (1 :: 0 :: 0 :: x)).map (fun qz => (2, rep100 (k' + 1) qz.2)) := by
      have h1 := iterE00_rep100_succ 1 (k' + 1) x
      simp only [iterE00] at h1
      rcases he0 : e00 (rep100 (k' + 2) x) with _ | ⟨qd0, z0⟩ <;>
        rcases he2 : e00 (1 :: 0 :: 0 :: x) with _ | ⟨qd2, z2⟩
      · rfl
      · rw [he0, he2] at h1; simp at h1
      · rw [he0, he2] at h1; simp at h1
      · rw [he0, he2] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        obtain ⟨rfl, _⟩ := e00_one_step he0
        rw [h1]; rfl
    change g (1 :: 0 :: 0 :: rep100 (k' + 2) x) = _
    rw [g_100, he1, e00_100]
    rcases he : e00 x with _ | ⟨qd, y⟩
    · rfl
    · simp only [Option.map_some, show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte]
      split_ifs with hq1
      · simp only [g_rep100_101, Option.map_map]
        rcases g (rep100 (k' + 1) y) with _ | _ <;> rfl
      · rw [rep100_snoc]
        rcases g (rep100 (k' + 2) y) with _ | _ <;> rfl

private theorem g_rep100_none_of_iterE00 : ∀ (m : ℕ) (w : List (Fin 2)),
    iterE00 m w = none → ∀ k, 2 * m ≤ k → g (rep100 k w) = none
  | 0, _, h, _, _ => nomatch h
  | m + 1, w, h, k, hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [g_rep100_step2]
    rcases he : e00 w with _ | ⟨qd, y⟩
    · rfl
    · have hy : iterE00 m y = none := by simpa [iterE00, he] using h
      dsimp only
      split_ifs with hq1
      · rw [g_rep100_none_of_iterE00 m y hy k' (by omega)]; rfl
      · rw [g_rep100_none_of_iterE00 m y hy (k' + 1) (by omega)]; rfl

private abbrev K3 : List (Fin 2) := [0, 0, 1]
private abbrev L3 : List (Fin 2) := [0, 1, 1]
private abbrev P4 : List (Fin 2) := [0, 0, 0, 1]
private abbrev Q4 : List (Fin 2) := [0, 1, 0, 1]
private abbrev A6 : List (Fin 2) := [0, 0, 0, 1, 0, 1]
private abbrev A6p : List (Fin 2) := [0, 1, 0, 1, 0, 1]

private theorem e00_qd1_shape {z y : List (Fin 2)} (h1 : e00 z = some (1, y)) :
    (∃ u, 0 :: y = A6 ++ u ∧ u.length + 5 = z.length) ∨
    (∃ (b : Fin 2) (u : List (Fin 2)), 0 :: y = P4 ++ (1 :: 0 :: b :: u) ∧ u.length + 6 = z.length) := by
  have hz_len := (e00_spec h1).1
  rcases z with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, r3⟩⟩⟩
  · nomatch h1
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl <;> nomatch h1
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> nomatch h1
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      rcases hb1 with rfl | rfl
      · rw [e00_00] at h1; nomatch h1
      · rw [e00_01] at h1
        rcases he3 : e00 r3 with _ | ⟨qd3, y3⟩
        · rw [he3] at h1; nomatch h1
        · rw [he3] at h1; dsimp only at h1
          have hy3_len := (e00_spec he3).1
          split_ifs at h1 with hq2
          · subst hq2
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨_, rfl⟩
            rcases r3 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, r6⟩⟩⟩
            · nomatch he3
            · have hc0 : c0 = 0 ∨ c0 = 1 := by omega
              rcases hc0 with rfl | rfl <;> nomatch he3
            · have hc0 : c0 = 0 ∨ c0 = 1 := by omega
              have hc1 : c1 = 0 ∨ c1 = 1 := by omega
              rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl
              · rw [e00_00] at he3
                simp only [Option.some.injEq, Prod.mk.injEq] at he3
                rcases he3 with ⟨_, rfl⟩
                exact Or.inl ⟨[], rfl, rfl⟩
              · nomatch he3
              · nomatch he3
              · nomatch he3
            · have hc0 : c0 = 0 ∨ c0 = 1 := by omega
              rcases hc0 with rfl | rfl
              · have hc1 : c1 = 0 ∨ c1 = 1 := by omega
                rcases hc1 with rfl | rfl
                · rw [e00_00] at he3
                  simp only [Option.some.injEq, Prod.mk.injEq] at he3
                  rcases he3 with ⟨_, rfl⟩
                  exact Or.inl ⟨c2 :: r6, rfl, by simp⟩
                · rw [e00_01] at he3
                  rcases he6 : e00 r6 with _ | ⟨qd6, y6⟩
                  · rw [he6] at he3; nomatch he3
                  · rw [he6] at he3; dsimp only at he3
                    split_ifs at he3
                    · nomatch he3
                    · rcases y6 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> nomatch he3
              · obtain ⟨_, b', v', rfl, hv'⟩ := e00_one_step he3
                exact Or.inr ⟨b', v', rfl, by simp [hv']⟩
          · rcases y3 with _ | ⟨a0, _ | ⟨a1, u⟩⟩
            · nomatch h1
            · nomatch h1
            · simp only [Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨_, rfl⟩
              exact Or.inl ⟨u, rfl, by simp at hy3_len ⊢; omega⟩
    · obtain ⟨hqd2, _⟩ := e00_one_step h1
      nomatch hqd2

private theorem g_rep100_dichotomy : ∀ (k : ℕ) (x : List (Fin 2)),
    1 ≤ k →
    g (rep100 k x) = none ∨
    (∃ gy, g (rep100 k x) = some (rep100 k gy) ∧ gy.length + 2 = x.length) ∨
    (∃ w y, w.length = x.length ∧ e00 w = some (1, y) ∧ g (rep100 k x) = some (rep100 (k - 1) (0 :: y))) := by
  intro k
  refine Nat.strongRecOn k (fun k ih x hk => ?_)
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.sub_self, rep100, g_100]
    rcases he : e00 x with _ | ⟨qd, y⟩
    · exact Or.inl rfl
    · dsimp only
      split_ifs with hq1
      · subst hq1
        exact Or.inr (Or.inr ⟨x, y, rfl, he, rfl⟩)
      · rcases hgy : g y with _ | gy
        · exact Or.inl (by simp)
        · have hylen := (e00_spec he).1
          exact Or.inr (Or.inl ⟨gy, by simp, by have := g_len hgy; omega⟩)
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [g_rep100_step2]
    rcases he : e00 x with _ | ⟨qd, y⟩
    · exact Or.inl rfl
    · have hylen := (e00_spec he).1
      dsimp only
      split_ifs with hq1
      · subst hq1
        by_cases hk'0 : k' = 0
        · subst hk'0
          rcases hgy : g y with _ | gy
          · exact Or.inl (by simp [rep100, hgy])
          · exact Or.inr (Or.inl ⟨gy, by simp [rep100, hgy], by have := g_len hgy; omega⟩)
        · rcases ih k' (by omega) y (by omega) with h0 | ⟨gy, hgy, hgylen⟩ | ⟨w, y2, hw, he2, hgy⟩
          · exact Or.inl (by simp [h0])
          · refine Or.inr (Or.inl ⟨gy, ?_, by omega⟩)
            rw [hgy, Option.map_some, ← rep100_add 2 k' gy, show 2 + k' = k' + 2 by omega]
          · refine Or.inr (Or.inr ⟨w, y2, by omega, he2, ?_⟩)
            rw [hgy, Option.map_some, ← rep100_add 2 (k' - 1), show 2 + (k' - 1) = (k' + 2) - 1 by omega]
      · rcases ih (k' + 1) (by omega) y (by omega) with h0 | ⟨gy, hgy, hgylen⟩ | ⟨w, y2, hw, he2, hgy⟩
        · exact Or.inl (by simp [h0])
        · refine Or.inr (Or.inl ⟨gy, ?_, by omega⟩)
          rw [hgy, Option.map_some, ← rep100_add 1 (k' + 1) gy, show 1 + (k' + 1) = k' + 2 by omega]
        · refine Or.inr (Or.inr ⟨w, y2, by omega, he2, ?_⟩)
          simp only [Nat.add_sub_cancel] at hgy
          rw [hgy, Option.map_some, ← rep100_add 1 k', show 1 + k' = k' + 2 - 1 by omega]

private def genStep (p : ℕ) (z : List (Fin 2)) : Option (List (Fin 2)) :=
  (h z).bind (iterE00 p)

private def iterGen : ℕ → ℕ → List (Fin 2) → Option (List (Fin 2))
  | 0, _, z => some z
  | M + 1, p, z =>
    match genStep p z with
    | none => none
    | some z' => iterGen M p z'

private theorem iterGen_add : ∀ (a b p : ℕ) (z : List (Fin 2)),
    iterGen (a + b) p z = (iterGen a p z).bind (iterGen b p)
  | 0, _, _, _ => by simp [iterGen]
  | a + 1, b, p, z => by
    rw [Nat.succ_add]
    simp only [iterGen]
    rcases genStep p z with _ | z'
    · rfl
    · exact iterGen_add a b p z'

private theorem e00_K3 (b : Fin 2) (u : List (Fin 2)) :
    e00 (K3 ++ (1 :: 0 :: b :: u)) = some (2, L3 ++ (1 :: 0 :: b :: u)) := rfl

private theorem e00_L3 (b : Fin 2) (u : List (Fin 2)) :
    e00 (L3 ++ (1 :: 0 :: b :: u)) =
      (iterE00 1 (1 :: 0 :: b :: u)).map (fun w1 => (1, K3 ++ w1)) := by
  change e00 (0 :: 1 :: 1 :: (1 :: 0 :: b :: u)) = _
  rw [e00_01]
  simp only [iterE00]
  rcases he : e00 (1 :: 0 :: b :: u) with _ | ⟨qd, y⟩
  · rfl
  · obtain ⟨rfl, _⟩ := e00_one_step he
    rfl

private theorem g_K3 (w : List (Fin 2)) : g (K3 ++ w) = some (1 :: w) := g_00 (1 :: w)

private theorem g_L3 (b : Fin 2) (u : List (Fin 2)) :
    g (L3 ++ (1 :: 0 :: b :: u)) = (iterE00 1 (1 :: 0 :: b :: u)).map (fun w1 => 1 :: w1) := by
  have hd : runD (1 :: 0 :: 0 :: (L3 ++ (1 :: 0 :: b :: u))) =
      (iterE00 1 (1 :: 0 :: b :: u)).map (fun w1 => (2, 1 :: 1 :: 0 :: 0 :: 1 :: w1)) := by
    change runD (1 :: 0 :: 0 :: 0 :: 1 :: 1 :: 1 :: 0 :: b :: u) = _
    rw [runD_100]
    simp only [runC0, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, runE01, runD_00_eq_e00, iterE00]
    rcases he : e00 (1 :: 0 :: b :: u) with _ | ⟨qd, y⟩
    · rfl
    · obtain ⟨rfl, _⟩ := e00_one_step he
      rfl
  have h1 := runD_100_eq_g (L3 ++ (1 :: 0 :: b :: u))
  rw [hd] at h1
  rcases hg : g (L3 ++ (1 :: 0 :: b :: u)) with _ | gu <;>
    rcases hi : iterE00 1 (1 :: 0 :: b :: u) with _ | w1
  · rfl
  · rw [hg, hi] at h1; simp at h1
  · rw [hg, hi] at h1; simp at h1
  · rw [hg, hi] at h1; simp at h1; exact congrArg some h1.symm

private theorem iterE00_10b_shape : ∀ (q : ℕ) {b : Fin 2} {u wq : List (Fin 2)},
    iterE00 q (1 :: 0 :: b :: u) = some wq →
    ∃ bq uq, wq = 1 :: 0 :: bq :: uq ∧ uq.length = u.length
  | 0, b, u, _, h => by simp [iterE00] at h; subst h; exact ⟨b, u, rfl, rfl⟩
  | q + 1, b, u, wq, h => by
    simp only [iterE00] at h
    rcases he : e00 (1 :: 0 :: b :: u) with _ | ⟨qd, y⟩
    · rw [he] at h; nomatch h
    · rw [he] at h
      obtain ⟨_, b1, u1, rfl, hu1⟩ := e00_one_step he
      obtain ⟨bq, uq, rfl, huq⟩ := iterE00_10b_shape q h
      exact ⟨bq, uq, rfl, huq.trans hu1⟩

private theorem g_rep100_K3_add3 : ∀ (q m : ℕ) (b : Fin 2) (u : List (Fin 2)),
    g (rep100 (3 * q + m) (K3 ++ (1 :: 0 :: b :: u))) =
      ((iterE00 q (1 :: 0 :: b :: u)).bind (fun wq => g (rep100 m (K3 ++ wq)))).map (rep100 (3 * q))
  | 0, m, b, u => by
    simp only [Nat.zero_add, Nat.mul_zero, iterE00, Option.bind_some]
    rcases g (rep100 m (K3 ++ (1 :: 0 :: b :: u))) with _ | _ <;> rfl
  | q + 1, m, b, u => by
    have hstep : ∀ m0, g (rep100 (m0 + 3) (K3 ++ (1 :: 0 :: b :: u))) =
        ((iterE00 1 (1 :: 0 :: b :: u)).bind (fun w1 => g (rep100 m0 (K3 ++ w1)))).map (rep100 3) := by
      intro m0
      rw [show m0 + 3 = (m0 + 1) + 2 by omega, g_rep100_step2, e00_K3]
      simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, g_rep100_step2, e00_L3]
      rcases hi : iterE00 1 (1 :: 0 :: b :: u) with _ | w1
      · rfl
      · simp only [Option.map_some, ↓reduceIte, Option.bind_some, Option.map_map]
        rcases g (rep100 m0 (K3 ++ w1)) with _ | _ <;> rfl
    rw [show 3 * (q + 1) + m = (3 * q + m) + 3 by omega,
      hstep (3 * q + m), show q + 1 = 1 + q by omega, iterE00_add 1 q]
    rcases hi : iterE00 1 (1 :: 0 :: b :: u) with _ | w1
    · rfl
    · obtain ⟨b1, u1, rfl, _⟩ := iterE00_10b_shape 1 hi
      simp only [Option.bind_some, g_rep100_K3_add3 q m b1 u1, Option.map_map]
      rcases (iterE00 q (1 :: 0 :: b1 :: u1)).bind (fun wq => g (rep100 m (K3 ++ wq))) with _ | y
      · rfl
      · simp only [Option.map_some, Function.comp_apply]
        rw [← rep100_add 3 (3 * q), show 3 + 3 * q = 3 * (1 + q) by omega]

private def stepW (w : List (Fin 2)) : Option (List (Fin 2)) :=
  (e00 (1 :: w)).map Prod.snd

private theorem stepW_shape {b : Fin 2} {u y : List (Fin 2)}
    (hs : stepW (1 :: 0 :: b :: u) = some y) :
    ∃ by0 uy0, y = 1 :: 0 :: by0 :: uy0 ∧ uy0.length = u.length + 1 := by
  unfold stepW at hs
  rcases he : e00 (1 :: 1 :: 0 :: b :: u) with _ | ⟨qd, z⟩
  · rw [he] at hs; nomatch hs
  · rw [he] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    obtain ⟨_, b', v', rfl, hv'⟩ := e00_one_step he
    exact ⟨b', v', rfl, by simp at hv'; omega⟩

private theorem bridge_10b (b : Fin 2) (u : List (Fin 2)) :
    (iterE00 1 (1 :: 0 :: b :: u)).bind stepW = h (1 :: 0 :: b :: u) := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · simp only [iterE00, e00_100]
    rcases he : e00 u with _ | ⟨qdu, yu⟩
    · simp [h, g_100, he]
    · simp only [Option.map_some, Option.bind_some, stepW, h, g_100, he]
      split_ifs with hq1
      · simp [e00_1101]
      · simp only [e00_1100, h]
        rcases g yu with _ | _ <;> rfl
  · simp only [iterE00, e00_101, Option.bind_some, stepW, e00_1100, h, g_101]
    rcases g u with _ | _ <;> rfl

private theorem e00_P4 (b : Fin 2) (u : List (Fin 2)) :
    e00 (P4 ++ (1 :: 0 :: b :: u)) = some (2, Q4 ++ (1 :: 0 :: b :: u)) := rfl

private theorem e00_Q4 (b : Fin 2) (u : List (Fin 2)) :
    e00 (Q4 ++ (1 :: 0 :: b :: u)) =
      (stepW (1 :: 0 :: b :: u)).map (fun y => (1, K3 ++ y)) := by
  change e00 (0 :: 1 :: 0 :: (1 :: 1 :: 0 :: b :: u)) = _
  rw [e00_01]
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · simp only [stepW, e00_1100]
    rcases h u with _ | _ <;> rfl
  · simp [stepW, e00_1101]

private theorem iterE00_3r_101_K3 : ∀ (r : ℕ) (b : Fin 2) (u : List (Fin 2)),
    iterE00 (3 * r) (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: b :: u))) =
      (iterE00 r (1 :: 0 :: b :: u)).map (fun wr => 1 :: 0 :: 1 :: (K3 ++ wr))
  | 0, _, _ => rfl
  | r + 1, b, u => by
    have h3 : iterE00 3 (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: b :: u))) =
        (iterE00 1 (1 :: 0 :: b :: u)).map (fun w1 => 1 :: 0 :: 1 :: (K3 ++ w1)) := by
      simp only [iterE00, e00_101, e00_100, e00_K3, Option.map_some,
        show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, e00_L3]
      rcases e00 (1 :: 0 :: b :: u) with _ | ⟨_, _⟩ <;> rfl
    rw [show 3 * (r + 1) = 3 + 3 * r by omega, iterE00_add 3 (3 * r), h3,
      show r + 1 = 1 + r by omega, iterE00_add 1 r]
    rcases hi1 : iterE00 1 (1 :: 0 :: b :: u) with _ | w1
    · rfl
    · obtain ⟨b1, u1, rfl, _⟩ := iterE00_10b_shape 1 hi1
      simp only [Option.map_some, Option.bind_some]
      exact iterE00_3r_101_K3 r b1 u1

private def stepInner (q r : ℕ) (w : List (Fin 2)) : Option (List (Fin 2)) :=
  (iterE00 q w).bind (genStep r)

private theorem genStep_10b_shape {r : ℕ} {v w : List (Fin 2)}
    (hg : genStep r v = some w) :
    ∃ b' u', w = 1 :: 0 :: b' :: u' := by
  unfold genStep h at hg
  rcases hgv : g v with _ | gv
  · rw [hgv] at hg; simp at hg
  · rw [hgv] at hg
    simp only [Option.map_some, Option.bind_some] at hg
    obtain ⟨bs', y', hbs', _, _, rfl⟩ := iterE00_rep10b_ne_nil r (bs := [0]) (by simp) hg
    rcases bs' with _ | ⟨b', _ | _⟩
    · simp at hbs'
    · exact ⟨b', y', rfl⟩
    · simp at hbs'

private theorem iterGen_conj_stepInner {p q r : ℕ} (wrap : List (Fin 2) → List (Fin 2))
    (h1 : ∀ (b : Fin 2) (u : List (Fin 2)),
      genStep p (wrap (1 :: 0 :: b :: u)) = (stepInner q r (1 :: 0 :: b :: u)).map wrap) :
    ∀ (M : ℕ) (b : Fin 2) (u : List (Fin 2)),
      iterGen (M + 1) p (wrap (1 :: 0 :: b :: u)) =
        ((iterE00 q (1 :: 0 :: b :: u)).bind (fun v1 => (iterGen M (r + q) v1).bind (genStep r))).map wrap
  | 0, b, u => by
    simp only [iterGen, h1 b u, stepInner]
    rcases hi : iterE00 q (1 :: 0 :: b :: u) with _ | v1
    · simp
    · simp only [Option.bind_some]
      rcases genStep r v1 with _ | _ <;> simp
  | M + 1, b, u => by
    rw [show M + 1 + 1 = 1 + (M + 1) by omega, iterGen_add 1 (M + 1)]
    have hstep1 : iterGen 1 p (wrap (1 :: 0 :: b :: u)) = (stepInner q r (1 :: 0 :: b :: u)).map wrap := by
      simp only [iterGen, h1 b u]
      rcases stepInner q r (1 :: 0 :: b :: u) with _ | _ <;> rfl
    rw [hstep1]
    unfold stepInner
    rcases hv1 : iterE00 q (1 :: 0 :: b :: u) with _ | v1
    · rfl
    · simp only [Option.bind_some]
      rcases hw1 : genStep r v1 with _ | w1
      · have hcomb0 : genStep (r + q) v1 = none := by
          unfold genStep at hw1 ⊢
          rcases hh : h v1 with _ | hv
          · rfl
          · rw [hh] at hw1
            simp only [Option.bind_some] at hw1 ⊢
            rw [iterE00_add r q hv, hw1]; rfl
        simp [iterGen, hcomb0]
      · obtain ⟨b1, u1, rfl⟩ := genStep_10b_shape hw1
        simp only [Option.map_some, Option.bind_some, iterGen_conj_stepInner wrap h1 M b1 u1]
        have hcomb : genStep (r + q) v1 = iterE00 q (1 :: 0 :: b1 :: u1) := by
          unfold genStep at hw1 ⊢
          rcases hh : h v1 with _ | hv
          · rw [hh] at hw1; simp at hw1
          · rw [hh] at hw1
            simp only [Option.bind_some] at hw1 ⊢
            rw [iterE00_add r q hv, hw1]; rfl
        simp only [iterGen, hcomb]
        rcases iterE00 q (1 :: 0 :: b1 :: u1) with _ | v2
        · rfl
        · rfl

private theorem h_rep100_K3_2 (q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    h (rep100 (2 + 3 * q) (K3 ++ (1 :: 0 :: b :: u))) =
      (iterE00 (q + 1) (1 :: 0 :: b :: u)).map (fun w' => rep100 (2 + 3 * q) (P4 ++ w')) := by
  unfold h
  rw [show 2 + 3 * q = 3 * q + 2 by omega, g_rep100_K3_add3 q 2 b u, iterE00_add q 1]
  rcases hq : iterE00 q (1 :: 0 :: b :: u) with _ | wq
  · rfl
  · obtain ⟨bq, uq, rfl, _⟩ := iterE00_10b_shape q hq
    simp only [Option.bind_some]
    rw [g_rep100_step2 0, e00_K3]
    simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, rep100, g_100, e00_L3]
    rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w'
    · rfl
    · simp only [Option.map_some, ↓reduceIte, rep100_snoc]
      rfl

private theorem iterE00_2_P4_after_1 (b0 : Fin 2) (u0 : List (Fin 2)) :
    (iterE00 1 (1 :: 0 :: b0 :: u0)).bind (fun w' => iterE00 2 (1 :: 0 :: 0 :: (P4 ++ w'))) =
      (h (1 :: 0 :: b0 :: u0)).map (fun hw => 1 :: 0 :: 1 :: (K3 ++ hw)) := by
  have hb : ∀ w', (∃ bw uw, w' = 1 :: 0 :: bw :: uw) →
      iterE00 2 (1 :: 0 :: 0 :: (P4 ++ w')) = (stepW w').map (fun y => 1 :: 0 :: 1 :: (K3 ++ y)) := by
    rintro _ ⟨bw, uw, rfl⟩
    simp only [iterE00, e00_100, e00_P4, Option.map_some, show ¬((2 : Fin 6) = 1) by decide,
      ↓reduceIte, e00_Q4]
    rcases stepW (1 :: 0 :: bw :: uw) with _ | _ <;> rfl
  rcases hi : iterE00 1 (1 :: 0 :: b0 :: u0) with _ | w'
  · have hbr := bridge_10b b0 u0
    rw [hi] at hbr; simp at hbr
    rw [← hbr]; rfl
  · obtain ⟨bw, uw, rfl, _⟩ := iterE00_10b_shape 1 hi
    simp only [Option.bind_some, hb _ ⟨bw, uw, rfl⟩]
    have hbr := bridge_10b b0 u0
    rw [hi] at hbr; simp only [Option.bind_some] at hbr
    rw [hbr]

private theorem comm_K3 (r q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    genStep (3 * (r + 1)) (rep100 (2 + 3 * q) (K3 ++ (1 :: 0 :: b :: u))) =
      (stepInner q r (1 :: 0 :: b :: u)).map (fun w' => rep100 (2 + 3 * q) (K3 ++ w')) := by
  unfold genStep stepInner
  rw [h_rep100_K3_2, iterE00_add q 1]
  rcases hq : iterE00 q (1 :: 0 :: b :: u) with _ | wq
  · rfl
  · obtain ⟨bq, uq, rfl, _⟩ := iterE00_10b_shape q hq
    simp only [Option.bind_some]
    have hbind : ((iterE00 1 (1 :: 0 :: bq :: uq)).map (fun w' => rep100 (2 + 3 * q) (P4 ++ w'))).bind
        (iterE00 (3 * (r + 1))) =
        ((iterE00 1 (1 :: 0 :: bq :: uq)).bind
          (fun w' => iterE00 (3 * (r + 1)) (1 :: 0 :: 0 :: (P4 ++ w')))).map (rep100 (1 + 3 * q)) := by
      rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w'
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        rw [show 2 + 3 * q = (1 + 3 * q) + 1 by omega, iterE00_rep100_succ]
    rw [hbind, show 3 * (r + 1) = 2 + (3 * r + 1) by omega]
    have hsplit : (iterE00 1 (1 :: 0 :: bq :: uq)).bind
        (fun w' => iterE00 (2 + (3 * r + 1)) (1 :: 0 :: 0 :: (P4 ++ w'))) =
        ((iterE00 1 (1 :: 0 :: bq :: uq)).bind
          (fun w' => iterE00 2 (1 :: 0 :: 0 :: (P4 ++ w')))).bind (iterE00 (3 * r + 1)) := by
      rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w'
      · rfl
      · simp [iterE00_add 2 (3 * r + 1)]
    rw [hsplit, iterE00_2_P4_after_1, genStep]
    rcases hh : h (1 :: 0 :: bq :: uq) with _ | hw
    · rfl
    · have hhw : ∃ uh, hw = 1 :: 0 :: 0 :: uh := by
        unfold h at hh; simp only [Option.map_eq_some_iff] at hh
        obtain ⟨gw, _, rfl⟩ := hh; exact ⟨gw, rfl⟩
      obtain ⟨uh, rfl⟩ := hhw
      simp only [Option.map_some, Option.bind_some]
      rw [iterE00_add (3 * r) 1, iterE00_3r_101_K3]
      rcases iterE00 r (1 :: 0 :: 0 :: uh) with _ | wr
      · rfl
      · simp only [Option.map_some, Option.bind_some, iterE00, e00_101]
        change some (rep100 (1 + 3 * q) (1 :: 0 :: 0 :: (K3 ++ wr))) = _
        rw [rep100_snoc, show 1 + 3 * q + 1 = 2 + 3 * q by omega]

private theorem comm_101_K3 (r q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    genStep (2 + 3 * r) (rep100 (2 + 3 * q) (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: b :: u)))) =
      (stepInner q r (1 :: 0 :: b :: u)).map (fun w' => rep100 (2 + 3 * q) (1 :: 0 :: 1 :: (K3 ++ w'))) := by
  have hh_eq : h (rep100 (2 + 3 * q) (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: b :: u)))) =
      (h (rep100 (2 + 3 * q) (K3 ++ (1 :: 0 :: b :: u)))).map (rep100 1) := by
    unfold h
    rw [g_rep100_101]
    rcases g (rep100 (2 + 3 * q) (K3 ++ (1 :: 0 :: b :: u))) with _ | _ <;> rfl
  unfold genStep stepInner
  rw [hh_eq, h_rep100_K3_2, iterE00_add q 1]
  rcases hq : iterE00 q (1 :: 0 :: b :: u) with _ | wq
  · rfl
  · obtain ⟨bq, uq, rfl, _⟩ := iterE00_10b_shape q hq
    simp only [Option.bind_some]
    have hbind : (((iterE00 1 (1 :: 0 :: bq :: uq)).map
        (fun w' => rep100 (2 + 3 * q) (P4 ++ w'))).map (rep100 1)).bind (iterE00 (2 + 3 * r)) =
        ((iterE00 1 (1 :: 0 :: bq :: uq)).bind
          (fun w' => iterE00 (2 + 3 * r) (1 :: 0 :: 0 :: (P4 ++ w')))).map (rep100 (2 + 3 * q)) := by
      rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w'
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        rw [← rep100_add 1 (2 + 3 * q), show 1 + (2 + 3 * q) = (2 + 3 * q) + 1 by omega, iterE00_rep100_succ]
    rw [hbind]
    have hsplit : (iterE00 1 (1 :: 0 :: bq :: uq)).bind
        (fun w' => iterE00 (2 + 3 * r) (1 :: 0 :: 0 :: (P4 ++ w'))) =
        ((iterE00 1 (1 :: 0 :: bq :: uq)).bind
          (fun w' => iterE00 2 (1 :: 0 :: 0 :: (P4 ++ w')))).bind (iterE00 (3 * r)) := by
      rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w'
      · rfl
      · simp [iterE00_add 2 (3 * r)]
    rw [hsplit, iterE00_2_P4_after_1, genStep]
    rcases hh : h (1 :: 0 :: bq :: uq) with _ | hw
    · rfl
    · have hhw : ∃ uh, hw = 1 :: 0 :: 0 :: uh := by
        unfold h at hh; simp only [Option.map_eq_some_iff] at hh
        obtain ⟨gw, _, rfl⟩ := hh; exact ⟨gw, rfl⟩
      obtain ⟨uh, rfl⟩ := hhw
      simp only [Option.map_some, Option.bind_some, iterE00_3r_101_K3]
      rcases iterE00 r (1 :: 0 :: 0 :: uh) with _ | _ <;> rfl

private theorem h_rep100_L3_1 (q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    h (rep100 (1 + 3 * q) (L3 ++ (1 :: 0 :: b :: u))) =
      (iterE00 (q + 1) (1 :: 0 :: b :: u)).map (fun w' => rep100 (1 + 3 * q) (P4 ++ w')) := by
  cases q with
  | zero =>
    unfold h
    simp only [Nat.mul_zero, Nat.add_zero, show rep100 1 (L3 ++ (1 :: 0 :: b :: u)) =
      1 :: 0 :: 0 :: (L3 ++ (1 :: 0 :: b :: u)) by rfl, g_100, e00_L3]
    rcases iterE00 1 (1 :: 0 :: b :: u) with _ | w1 <;> rfl
  | succ q' =>
    have hgL : g (rep100 (1 + 3 * (q' + 1)) (L3 ++ (1 :: 0 :: b :: u))) =
        ((iterE00 1 (1 :: 0 :: b :: u)).bind (fun w1 => g (rep100 (2 + 3 * q') (K3 ++ w1)))).map (rep100 2) := by
      rw [show 1 + 3 * (q' + 1) = (2 + 3 * q') + 2 by omega, g_rep100_step2, e00_L3]
      rcases iterE00 1 (1 :: 0 :: b :: u) with _ | w1 <;> rfl
    unfold h
    rw [hgL, show q' + 1 + 1 = 1 + (q' + 1) by omega, iterE00_add 1 (q' + 1)]
    rcases hi1 : iterE00 1 (1 :: 0 :: b :: u) with _ | w1
    · rfl
    · obtain ⟨b1, u1, rfl, _⟩ := iterE00_10b_shape 1 hi1
      simp only [Option.bind_some]
      have hhK := h_rep100_K3_2 q' b1 u1
      unfold h at hhK
      rcases hgK : g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: b1 :: u1))) with _ | gk <;>
        rcases hiq : iterE00 (q' + 1) (1 :: 0 :: b1 :: u1) with _ | w'
      · rfl
      · rw [hgK, hiq] at hhK; simp at hhK
      · rw [hgK, hiq] at hhK; simp at hhK
      · rw [hgK, hiq] at hhK
        simp only [Option.map_some, Option.some.injEq] at hhK
        simp only [Option.map_some, Option.some.injEq]
        change 1 :: 0 :: 0 :: rep100 2 gk = rep100 (1 + 3 * (q' + 1)) (P4 ++ w')
        have h3 : 1 :: 0 :: 0 :: rep100 2 gk = rep100 2 (1 :: 0 :: 0 :: gk) := rfl
        rw [h3, hhK, ← rep100_add 2 (2 + 3 * q'), show 2 + (2 + 3 * q') = 1 + 3 * (q' + 1) by omega]

private theorem comm_L3 (r q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    genStep (1 + 3 * (r + 1)) (rep100 (1 + 3 * q) (L3 ++ (1 :: 0 :: b :: u))) =
      (stepInner q r (1 :: 0 :: b :: u)).map (fun w' => rep100 (1 + 3 * q) (L3 ++ w')) := by
  unfold genStep stepInner
  rw [h_rep100_L3_1, iterE00_add q 1]
  rcases hq : iterE00 q (1 :: 0 :: b :: u) with _ | wq
  · rfl
  · obtain ⟨bq, uq, rfl, _⟩ := iterE00_10b_shape q hq
    simp only [Option.bind_some]
    have hbind : ((iterE00 1 (1 :: 0 :: bq :: uq)).map
        (fun w' => rep100 (1 + 3 * q) (P4 ++ w'))).bind (iterE00 (1 + 3 * (r + 1))) =
        ((iterE00 1 (1 :: 0 :: bq :: uq)).bind
          (fun w' => iterE00 (1 + 3 * (r + 1)) (1 :: 0 :: 0 :: (P4 ++ w')))).map (rep100 (3 * q)) := by
      rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w'
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        rw [show 1 + 3 * q = (3 * q) + 1 by omega, iterE00_rep100_succ]
    rw [hbind, show 1 + 3 * (r + 1) = 2 + (3 * r + 2) by omega]
    have hsplit : (iterE00 1 (1 :: 0 :: bq :: uq)).bind
        (fun w' => iterE00 (2 + (3 * r + 2)) (1 :: 0 :: 0 :: (P4 ++ w'))) =
        ((iterE00 1 (1 :: 0 :: bq :: uq)).bind
          (fun w' => iterE00 2 (1 :: 0 :: 0 :: (P4 ++ w')))).bind (iterE00 (3 * r + 2)) := by
      rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w'
      · rfl
      · simp [iterE00_add 2 (3 * r + 2)]
    rw [hsplit, iterE00_2_P4_after_1, genStep]
    rcases hh : h (1 :: 0 :: bq :: uq) with _ | hw
    · rfl
    · have hhw : ∃ uh, hw = 1 :: 0 :: 0 :: uh := by
        unfold h at hh; simp only [Option.map_eq_some_iff] at hh
        obtain ⟨gw, _, rfl⟩ := hh; exact ⟨gw, rfl⟩
      obtain ⟨uh, rfl⟩ := hhw
      simp only [Option.map_some, Option.bind_some]
      rw [iterE00_add (3 * r) 2, iterE00_3r_101_K3]
      rcases hi : iterE00 r (1 :: 0 :: 0 :: uh) with _ | wr
      · rfl
      · obtain ⟨br, ur, rfl, _⟩ := iterE00_10b_shape r hi
        simp only [Option.map_some, Option.bind_some, iterE00, e00_101, e00_100, e00_K3,
          show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte]
        change some (rep100 (3 * q) (1 :: 0 :: 0 :: (L3 ++ (1 :: 0 :: br :: ur)))) = _
        rw [rep100_snoc, show 3 * q + 1 = 1 + 3 * q by omega]

private theorem h_rep100_P4_2 (q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    h (rep100 (2 + 3 * q) (P4 ++ (1 :: 0 :: b :: u))) =
      ((stepW (1 :: 0 :: b :: u)).bind (iterE00 q)).map (fun w' => rep100 (2 + 3 * q) (P4 ++ w')) := by
  cases q with
  | zero =>
    unfold h
    rw [show 2 + 3 * 0 = 0 + 2 by rfl, g_rep100_step2, e00_P4]
    simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, rep100, g_100, e00_Q4, iterE00]
    rcases stepW (1 :: 0 :: b :: u) with _ | y <;> rfl
  | succ q' =>
    have hgP : g (rep100 (2 + 3 * (q' + 1)) (P4 ++ (1 :: 0 :: b :: u))) =
        ((stepW (1 :: 0 :: b :: u)).bind (fun y => g (rep100 (2 + 3 * q') (K3 ++ y)))).map (rep100 3) := by
      rw [show 2 + 3 * (q' + 1) = (3 + 3 * q') + 2 by omega, g_rep100_step2, e00_P4]
      simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte,
        show 3 + 3 * q' + 1 = (2 + 3 * q') + 2 by omega, g_rep100_step2, e00_Q4]
      rcases stepW (1 :: 0 :: b :: u) with _ | y
      · rfl
      · simp only [Option.map_some, ↓reduceIte, Option.bind_some, Option.map_map]
        rcases g (rep100 (2 + 3 * q') (K3 ++ y)) with _ | _ <;> rfl
    unfold h
    rw [hgP]
    rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
    · rfl
    · obtain ⟨by0, uy0, rfl, _⟩ := stepW_shape hs
      simp only [Option.bind_some]
      have hhK := h_rep100_K3_2 q' by0 uy0
      unfold h at hhK
      rcases hgK : g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: by0 :: uy0))) with _ | gk <;>
        rcases hiq : iterE00 (q' + 1) (1 :: 0 :: by0 :: uy0) with _ | w'
      · rfl
      · rw [hgK, hiq] at hhK; simp at hhK
      · rw [hgK, hiq] at hhK; simp at hhK
      · rw [hgK, hiq] at hhK
        simp only [Option.map_some, Option.some.injEq] at hhK ⊢
        change 1 :: 0 :: 0 :: rep100 3 gk = rep100 (2 + 3 * (q' + 1)) (P4 ++ w')
        have h3 : 1 :: 0 :: 0 :: rep100 3 gk = rep100 3 (1 :: 0 :: 0 :: gk) := rfl
        rw [h3, hhK, ← rep100_add 3 (2 + 3 * q'), show 3 + (2 + 3 * q') = 2 + 3 * (q' + 1) by omega]

private theorem h_rep100_Q4_1 (q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    h (rep100 (1 + 3 * q) (Q4 ++ (1 :: 0 :: b :: u))) =
      ((stepW (1 :: 0 :: b :: u)).bind (iterE00 q)).map (fun w' => rep100 (1 + 3 * q) (P4 ++ w')) := by
  cases q with
  | zero =>
    unfold h
    simp only [Nat.mul_zero, Nat.add_zero, show rep100 1 (Q4 ++ (1 :: 0 :: b :: u)) =
      1 :: 0 :: 0 :: (Q4 ++ (1 :: 0 :: b :: u)) by rfl, g_100, e00_Q4, iterE00]
    rcases stepW (1 :: 0 :: b :: u) with _ | y <;> rfl
  | succ q' =>
    have hgQ : g (rep100 (1 + 3 * (q' + 1)) (Q4 ++ (1 :: 0 :: b :: u))) =
        ((stepW (1 :: 0 :: b :: u)).bind (fun y => g (rep100 (2 + 3 * q') (K3 ++ y)))).map (rep100 2) := by
      rw [show 1 + 3 * (q' + 1) = (2 + 3 * q') + 2 by omega, g_rep100_step2, e00_Q4]
      rcases stepW (1 :: 0 :: b :: u) with _ | y <;> rfl
    unfold h
    rw [hgQ]
    rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
    · rfl
    · obtain ⟨by0, uy0, rfl, _⟩ := stepW_shape hs
      simp only [Option.bind_some]
      have hhK := h_rep100_K3_2 q' by0 uy0
      unfold h at hhK
      rcases hgK : g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: by0 :: uy0))) with _ | gk <;>
        rcases hiq : iterE00 (q' + 1) (1 :: 0 :: by0 :: uy0) with _ | w'
      · rfl
      · rw [hgK, hiq] at hhK; simp at hhK
      · rw [hgK, hiq] at hhK; simp at hhK
      · rw [hgK, hiq] at hhK
        simp only [Option.map_some, Option.some.injEq] at hhK ⊢
        change 1 :: 0 :: 0 :: rep100 2 gk = rep100 (1 + 3 * (q' + 1)) (P4 ++ w')
        have h3 : 1 :: 0 :: 0 :: rep100 2 gk = rep100 2 (1 :: 0 :: 0 :: gk) := rfl
        rw [h3, hhK, ← rep100_add 2 (2 + 3 * q'), show 2 + (2 + 3 * q') = 1 + 3 * (q' + 1) by omega]

private theorem genStep_P4 (q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    genStep 0 (rep100 (2 + 3 * q) (P4 ++ (1 :: 0 :: b :: u))) =
      ((stepW (1 :: 0 :: b :: u)).bind (iterE00 q)).map (fun w' => rep100 (2 + 3 * q) (P4 ++ w')) := by
  unfold genStep
  rw [h_rep100_P4_2]
  rcases (stepW (1 :: 0 :: b :: u)).bind (iterE00 q) with _ | _ <;> rfl

private theorem genStep_Q4 (q : ℕ) (b : Fin 2) (u : List (Fin 2)) :
    genStep 1 (rep100 (1 + 3 * q) (Q4 ++ (1 :: 0 :: b :: u))) =
      ((stepW (1 :: 0 :: b :: u)).bind (iterE00 q)).map (fun w' => rep100 (1 + 3 * q) (Q4 ++ w')) := by
  unfold genStep
  rw [h_rep100_Q4_1]
  rcases hw : (stepW (1 :: 0 :: b :: u)).bind (iterE00 q) with _ | w'
  · rfl
  · have hw' : ∃ bw uw, w' = 1 :: 0 :: bw :: uw := by
      rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
      · rw [hs] at hw; simp at hw
      · rw [hs] at hw
        obtain ⟨by0, uy0, rfl, _⟩ := stepW_shape hs
        obtain ⟨bw, uw, rfl, _⟩ := iterE00_10b_shape q hw
        exact ⟨bw, uw, rfl⟩
    obtain ⟨bw, uw, rfl⟩ := hw'
    simp only [Option.map_some, Option.bind_some]
    rw [show 1 + 3 * q = (3 * q) + 1 by omega, iterE00_rep100_succ 1 (3 * q)]
    simp only [iterE00, e00_100, e00_P4, Option.map_some, show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte]
    change some (rep100 (3 * q) (1 :: 0 :: 0 :: (Q4 ++ (1 :: 0 :: bw :: uw)))) = _
    rw [rep100_snoc, show 3 * q + 1 = 1 + 3 * q by omega]

private theorem iterGen_PQ4_succ {p q' : ℕ} (wrap : List (Fin 2) → List (Fin 2))
    (h1 : ∀ (b : Fin 2) (u : List (Fin 2)),
      genStep p (wrap (1 :: 0 :: b :: u)) =
        ((stepW (1 :: 0 :: b :: u)).bind (iterE00 (q' + 1))).map wrap) :
    ∀ (M : ℕ) (b0 : Fin 2) (u0 : List (Fin 2)),
      ((iterE00 1 (1 :: 0 :: b0 :: u0)).map wrap).bind (iterGen M p) =
        ((iterGen M q' (1 :: 0 :: b0 :: u0)).bind (iterE00 1)).map wrap
  | 0, b0, u0 => by
    simp only [iterGen, Option.bind_some]
    rcases iterE00 1 (1 :: 0 :: b0 :: u0) with _ | _ <;> rfl
  | M + 1, b0, u0 => by
    rw [show M + 1 = 1 + M by omega]
    have hbind : ((iterE00 1 (1 :: 0 :: b0 :: u0)).map wrap).bind (iterGen (1 + M) p) =
        (((iterE00 1 (1 :: 0 :: b0 :: u0)).map wrap).bind (genStep p)).bind (iterGen M p) := by
      rcases iterE00 1 (1 :: 0 :: b0 :: u0) with _ | w1
      · rfl
      · simp only [Option.map_some, Option.bind_some, iterGen_add 1 M p (wrap w1), iterGen]
        rcases genStep p (wrap w1) with _ | _ <;> rfl
    rw [hbind]
    have hstep1 : ((iterE00 1 (1 :: 0 :: b0 :: u0)).map wrap).bind (genStep p) =
        ((genStep q' (1 :: 0 :: b0 :: u0)).bind (iterE00 1)).map wrap := by
      rcases hi1 : iterE00 1 (1 :: 0 :: b0 :: u0) with _ | w1
      · have hbr := bridge_10b b0 u0
        rw [hi1] at hbr; simp at hbr
        simp [genStep, ← hbr]
      · obtain ⟨bw, uw, rfl, _⟩ := iterE00_10b_shape 1 hi1
        simp only [Option.map_some, Option.bind_some, h1 bw uw]
        have hbr := bridge_10b b0 u0
        rw [hi1] at hbr; simp only [Option.bind_some] at hbr
        simp only [genStep, ← hbr]
        rcases stepW (1 :: 0 :: bw :: uw) with _ | y
        · rfl
        · simp [iterE00_add q' 1 y]
    rw [hstep1, iterGen_add 1 M q', iterGen]
    rcases hgq : genStep q' (1 :: 0 :: b0 :: u0) with _ | v1
    · rfl
    · obtain ⟨bv, uv, rfl⟩ := genStep_10b_shape hgq
      simp only [Option.bind_some]
      exact iterGen_PQ4_succ wrap h1 M bv uv

private theorem iterGen_PQ7_zero {p : ℕ} (wrap : List (Fin 2) → List (Fin 2))
    (h1 : ∀ u : List (Fin 2),
      genStep p (wrap (1 :: 0 :: 0 :: u)) =
        (stepW (1 :: 0 :: 0 :: u)).map wrap) :
    ∀ (M : ℕ) (u : List (Fin 2)),
      iterGen M p (wrap (1 :: 0 :: 0 :: u)) =
        (iterGen M 0 u).map (fun u' => wrap (1 :: 0 :: 0 :: u'))
  | 0, _ => rfl
  | M + 1, u => by
    have hsw : stepW (1 :: 0 :: 0 :: u) = (genStep 0 u).map (fun u' => 1 :: 0 :: 0 :: u') := by
      simp only [stepW, e00_1100, genStep, iterE00]
      rcases h u with _ | _ <;> rfl
    simp only [iterGen, h1 u, hsw]
    rcases genStep 0 u with _ | u1
    · rfl
    · exact iterGen_PQ7_zero wrap h1 M u1

-- ============================================================================
-- Part B3: Non-Commutator `c + 1` Progress, `iterGen_terminates`, & `peel_l_to_frontier`
-- ============================================================================

private theorem e00_A6 (u : List (Fin 2)) :
    e00 (A6 ++ u) = some (2, A6p ++ u) := rfl

private theorem e00_A6p (u : List (Fin 2)) :
    e00 (A6p ++ u) = some (1, K3 ++ (1 :: 0 :: 0 :: u)) := by
  change e00 (0 :: 1 :: 0 :: (1 :: 0 :: 1 :: u)) = _
  rw [e00_01, e00_101]
  rfl

private theorem g_A6p (u : List (Fin 2)) :
    g (A6p ++ u) = some (1 :: 1 :: 0 :: 0 :: u) := by
  have hd : runD (1 :: 0 :: 0 :: (A6p ++ u)) = some (2, 1 :: 1 :: 0 :: 0 :: 1 :: 1 :: 0 :: 0 :: u) := by
    change runD (1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 1 :: 0 :: 1 :: u) = _
    rw [runD_100]
    simp only [runC0, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, runE01, runD_00_eq_e00, e00_101]
    rfl
  have h1 := runD_100_eq_g (A6p ++ u)
  rw [hd] at h1
  rcases hg : g (A6p ++ u) with _ | gu
  · rw [hg] at h1; simp at h1
  · rw [hg] at h1; simp at h1; exact congrArg some h1.symm

private theorem g_Q4 (b : Fin 2) (u : List (Fin 2)) :
    g (Q4 ++ (1 :: 0 :: b :: u)) = (stepW (1 :: 0 :: b :: u)).map (1 :: ·) := by
  have hd : runD (1 :: 0 :: 0 :: (Q4 ++ (1 :: 0 :: b :: u))) =
      (stepW (1 :: 0 :: b :: u)).map (fun y => (2, 1 :: 1 :: 0 :: 0 :: 1 :: y)) := by
    change runD (1 :: 0 :: 0 :: 0 :: 1 :: 0 :: 1 :: 1 :: 0 :: b :: u) = _
    rw [runD_100]
    simp only [runC0, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, runE01, runD_00_eq_e00, stepW]
    rcases he : e00 (1 :: 1 :: 0 :: b :: u) with _ | ⟨qd, y⟩
    · rfl
    · obtain ⟨rfl, _⟩ := e00_one_step he
      rfl
  have h1 := runD_100_eq_g (Q4 ++ (1 :: 0 :: b :: u))
  rw [hd] at h1
  rcases hg : g (Q4 ++ (1 :: 0 :: b :: u)) with _ | gu <;>
    rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
  · rfl
  · rw [hg, hs] at h1; simp at h1
  · rw [hg, hs] at h1; simp at h1
  · rw [hg, hs] at h1; simp at h1; exact congrArg some h1.symm

private theorem h_rep100_K3_noncomm (k : ℕ) (b : Fin 2) (u : List (Fin 2)) (hnc : k % 3 ≠ 2) :
    h (rep100 k (K3 ++ (1 :: 0 :: b :: u))) = none ∨
    ∃ t, h (rep100 k (K3 ++ (1 :: 0 :: b :: u))) = some (rep100 (k + 1) t) := by
  have hmod : k = 3 * (k / 3) + 0 ∨ k = 3 * (k / 3) + 1 := by omega
  rcases hmod with hk0 | hk1
  · unfold h
    rw [hk0, g_rep100_K3_add3 (k / 3) 0 b u]
    rcases iterE00 (k / 3) (1 :: 0 :: b :: u) with _ | wq
    · exact Or.inl rfl
    · simp only [Option.bind_some, rep100, g_K3, Option.map_some]
      exact Or.inr ⟨1 :: wq, rfl⟩
  · unfold h
    rw [hk1, g_rep100_K3_add3 (k / 3) 1 b u]
    rcases hq : iterE00 (k / 3) (1 :: 0 :: b :: u) with _ | wq
    · exact Or.inl rfl
    · obtain ⟨bq, uq, rfl, _⟩ := iterE00_10b_shape (k / 3) hq
      simp only [Option.bind_some, show rep100 1 (K3 ++ (1 :: 0 :: bq :: uq)) =
        1 :: 0 :: 0 :: (K3 ++ (1 :: 0 :: bq :: uq)) by rfl, g_100, e00_K3,
        show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, g_L3]
      rcases iterE00 1 (1 :: 0 :: bq :: uq) with _ | w1
      · exact Or.inl rfl
      · simp only [Option.map_some, rep100_snoc]
        exact Or.inr ⟨1 :: w1, rfl⟩

private theorem inc_c_of_h {p c nx : ℕ} {z1 t : List (Fin 2)}
    (hlen : z1.length = 3 * c + nx + 1)
    (hh : h z1 = some (rep100 (c + 1) t)) :
    genStep p z1 = none ∨
    ∃ z2, genStep p z1 = some z2 ∧ c + 1 ≤ (split10b z2).1.length ∧ (split10b z2).2.length ≤ nx := by
  have hhz_len := h_len hh
  unfold genStep
  rw [hh]
  simp only [Option.bind_some]
  rcases hi : iterE00 p (rep100 (c + 1) t) with _ | z2
  · exact Or.inl rfl
  · have hz2_len := iterE00_len p hi
    rw [rep100_eq_rep10b] at hi
    obtain ⟨bs2, y2, hbs2, _, _, rfl⟩ :=
      iterE00_rep10b_ne_nil p (bs := List.replicate (c + 1) 0) (by simp) hi
    have hge := split10b_rep10b_ge bs2 y2
    have hsp := split10b_len (rep10b bs2 y2)
    simp only [List.length_replicate] at hbs2
    exact Or.inr ⟨rep10b bs2 y2, rfl, by omega, by omega⟩

private theorem h_A6_2 (q : ℕ) (u : List (Fin 2)) :
    h (rep100 (2 + 3 * q) (A6 ++ u)) =
      (iterE00 q (1 :: 0 :: 0 :: u)).map (fun w' => rep100 (2 + 3 * q) (P4 ++ w')) := by
  cases q with
  | zero =>
    unfold h
    rw [show 2 + 3 * 0 = 0 + 2 by rfl, g_rep100_step2, e00_A6]
    simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte,
      show rep100 1 (A6p ++ u) = 1 :: 0 :: 0 :: (A6p ++ u) by rfl, g_100, e00_A6p, iterE00]
    rfl
  | succ q' =>
    have hgA : g (rep100 (2 + 3 * (q' + 1)) (A6 ++ u)) =
        (g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: 0 :: u)))).map (rep100 3) := by
      rw [show 2 + 3 * (q' + 1) = (3 + 3 * q') + 2 by omega, g_rep100_step2, e00_A6]
      simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte,
        show 3 + 3 * q' + 1 = (2 + 3 * q') + 2 by omega, g_rep100_step2, e00_A6p, Option.map_map]
      rcases g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: 0 :: u))) with _ | _ <;> rfl
    unfold h
    rw [hgA]
    have hhK := h_rep100_K3_2 q' 0 u
    unfold h at hhK
    rcases hgK : g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: 0 :: u))) with _ | gk <;>
      rcases hiq : iterE00 (q' + 1) (1 :: 0 :: 0 :: u) with _ | w'
    · rfl
    · rw [hgK, hiq] at hhK; simp at hhK
    · rw [hgK, hiq] at hhK; simp at hhK
    · rw [hgK, hiq] at hhK
      simp only [Option.map_some, Option.some.injEq] at hhK ⊢
      change 1 :: 0 :: 0 :: rep100 3 gk = rep100 (2 + 3 * (q' + 1)) (P4 ++ w')
      have h3 : 1 :: 0 :: 0 :: rep100 3 gk = rep100 3 (1 :: 0 :: 0 :: gk) := rfl
      rw [h3, hhK, ← rep100_add 3 (2 + 3 * q'), show 3 + (2 + 3 * q') = 2 + 3 * (q' + 1) by omega]

private theorem h_A6p_1 (q : ℕ) (u : List (Fin 2)) :
    h (rep100 (1 + 3 * q) (A6p ++ u)) =
      (iterE00 q (1 :: 0 :: 0 :: u)).map (fun w' => rep100 (1 + 3 * q) (P4 ++ w')) := by
  cases q with
  | zero =>
    unfold h
    simp only [Nat.mul_zero, Nat.add_zero, show rep100 1 (A6p ++ u) =
      1 :: 0 :: 0 :: (A6p ++ u) by rfl, g_100, e00_A6p, ↓reduceIte, iterE00]
    rfl
  | succ q' =>
    have hgA : g (rep100 (1 + 3 * (q' + 1)) (A6p ++ u)) =
        (g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: 0 :: u)))).map (rep100 2) := by
      rw [show 1 + 3 * (q' + 1) = (2 + 3 * q') + 2 by omega, g_rep100_step2, e00_A6p]
      rfl
    unfold h
    rw [hgA]
    have hhK := h_rep100_K3_2 q' 0 u
    unfold h at hhK
    rcases hgK : g (rep100 (2 + 3 * q') (K3 ++ (1 :: 0 :: 0 :: u))) with _ | gk <;>
      rcases hiq : iterE00 (q' + 1) (1 :: 0 :: 0 :: u) with _ | w'
    · rfl
    · rw [hgK, hiq] at hhK; simp at hhK
    · rw [hgK, hiq] at hhK; simp at hhK
    · rw [hgK, hiq] at hhK
      simp only [Option.map_some, Option.some.injEq] at hhK ⊢
      change 1 :: 0 :: 0 :: rep100 2 gk = rep100 (1 + 3 * (q' + 1)) (P4 ++ w')
      have h3 : 1 :: 0 :: 0 :: rep100 2 gk = rep100 2 (1 :: 0 :: 0 :: gk) := rfl
      rw [h3, hhK, ← rep100_add 2 (2 + 3 * q'), show 2 + (2 + 3 * q') = 1 + 3 * (q' + 1) by omega]

private theorem midword_p_ge2 {n p' k nx : ℕ} {b0 : Fin 2} {u0 : List (Fin 2)}
    (ih_n : ∀ m < n, ∀ p z, z.length ≤ m → ∃ M, iterGen M p z = none)
    (hnx : nx ≤ n)
    (hu0 : u0.length + 5 = nx) :
    (∃ M, (iterE00 p' (rep100 k (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: b0 :: u0))))).bind (iterGen M (2 + p')) = none) ∨
    (∃ z2, (iterE00 p' (rep100 k (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: b0 :: u0))))).bind (genStep (2 + p')) = some z2 ∧
      k + 2 ≤ (split10b z2).1.length ∧ (split10b z2).2.length ≤ nx) := by
  have hp_mod : (∃ r, p' = 3 * r) ∨ (∃ r, p' = 1 + 3 * r) ∨ (∃ r, p' = 2 + 3 * r) := by
    have : p' % 3 = 0 ∨ p' % 3 = 1 ∨ p' % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · exact Or.inl ⟨p' / 3, by omega⟩
    · exact Or.inr (Or.inl ⟨p' / 3, by omega⟩)
    · exact Or.inr (Or.inr ⟨p' / 3, by omega⟩)
  rcases hp_mod with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [iterE00_rep100_10b (3 * r) k, iterE00_3r_101_K3]
    rcases hr : iterE00 r (1 :: 0 :: b0 :: u0) with _ | wr
    · exact Or.inl ⟨0, rfl⟩
    · obtain ⟨br, ur, rfl, hur⟩ := iterE00_10b_shape r hr
      simp only [Option.map_some, Option.bind_some]
      by_cases hk2 : k % 3 = 2
      · obtain ⟨q, rfl⟩ : ∃ q, k = 2 + 3 * q := ⟨k / 3, by omega⟩
        rcases hq : iterE00 q (1 :: 0 :: br :: ur) with _ | v1
        · refine Or.inl ⟨1, ?_⟩
          rw [iterGen_conj_stepInner (fun w' => rep100 (2 + 3 * q) (1 :: 0 :: 1 :: (K3 ++ w')))
            (comm_101_K3 r q) 0 br ur, hq]; rfl
        · have hv1_lt : v1.length < n := by have := iterE00_len q hq; simp [hur] at this; omega
          obtain ⟨M0, hM0⟩ := ih_n v1.length hv1_lt (r + q) v1 (le_refl _)
          refine Or.inl ⟨M0 + 1, ?_⟩
          rw [iterGen_conj_stepInner (fun w' => rep100 (2 + 3 * q) (1 :: 0 :: 1 :: (K3 ++ w')))
            (comm_101_K3 r q) M0 br ur, hq, Option.bind_some, hM0]; rfl
      · have hh_eq : h (rep100 k (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: br :: ur)))) =
            (h (rep100 k (K3 ++ (1 :: 0 :: br :: ur)))).map (rep100 1) := by
          unfold h; rw [g_rep100_101]
          rcases g (rep100 k (K3 ++ (1 :: 0 :: br :: ur))) with _ | _ <;> rfl
        rcases h_rep100_K3_noncomm k br ur hk2 with hnone | ⟨t, ht⟩
        · refine Or.inl ⟨1, ?_⟩
          unfold iterGen genStep; rw [hh_eq, hnone]; rfl
        · have htot : h (rep100 k (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: br :: ur)))) =
              some (rep100 (k + 2) t) := by
            rw [hh_eq, ht, Option.map_some, ← rep100_add 1 (k + 1), show 1 + (k + 1) = k + 2 by omega]
          have hz1_len : (rep100 k (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: br :: ur)))).length =
              3 * (k + 1) + nx + 1 := by
            rw [rep100_len]; simp [hur]; omega
          rcases inc_c_of_h (p := 2 + 3 * r) hz1_len htot with hg0 | ⟨z2, hgz2, hc2, hx2⟩
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
          · exact Or.inr ⟨z2, hgz2, hc2, hx2⟩
  · rw [iterE00_add 1 (3 * r), iterE00_rep100_10b 1 k]
    simp only [iterE00, e00_101, Option.map_some, Option.bind_some, rep100_snoc]
    have hstep3r : ∀ (r0 : ℕ) (bb : Fin 2) (uu : List (Fin 2)),
        iterE00 (3 * r0) (rep100 (k + 1) (K3 ++ (1 :: 0 :: bb :: uu))) =
          (iterE00 r0 (1 :: 0 :: bb :: uu)).map (fun wr => rep100 (k + 1) (K3 ++ wr)) := by
      intro r0
      induction r0 with
      | zero => intro _ _; simp [iterE00]
      | succ r' ihr =>
        intro bb uu
        have h3 : iterE00 3 (rep100 (k + 1) (K3 ++ (1 :: 0 :: bb :: uu))) =
            (iterE00 1 (1 :: 0 :: bb :: uu)).map (fun w1 => rep100 (k + 1) (K3 ++ w1)) := by
          rw [iterE00_rep100_succ 3 k]
          simp only [iterE00, e00_100, e00_K3, Option.map_some,
            show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, e00_L3]
          rcases he0 : e00 (1 :: 0 :: bb :: uu) with _ | ⟨qd0, y0⟩
          · rfl
          · obtain ⟨_, b1, u1, rfl, _⟩ := e00_one_step he0
            simp [e00_101, rep100_snoc]
        rw [show 3 * (r' + 1) = 3 + 3 * r' by omega, iterE00_add 3 (3 * r'), h3,
          show r' + 1 = 1 + r' by omega, iterE00_add 1 r']
        rcases hi1 : iterE00 1 (1 :: 0 :: bb :: uu) with _ | w1
        · rfl
        · obtain ⟨b1, u1, rfl, _⟩ := iterE00_10b_shape 1 hi1
          simp only [Option.map_some, Option.bind_some]
          exact ihr b1 u1
    rw [hstep3r r b0 u0]
    rcases hr : iterE00 r (1 :: 0 :: b0 :: u0) with _ | wr
    · exact Or.inl ⟨0, rfl⟩
    · obtain ⟨br, ur, rfl, hur⟩ := iterE00_10b_shape r hr
      simp only [Option.map_some, Option.bind_some, show 2 + (1 + 3 * r) = 3 * (r + 1) by omega]
      by_cases hc2 : (k + 1) % 3 = 2
      · obtain ⟨q, hq_eq⟩ : ∃ q, k + 1 = 2 + 3 * q := ⟨(k + 1) / 3, by omega⟩
        rw [hq_eq]
        rcases hq : iterE00 q (1 :: 0 :: br :: ur) with _ | v1
        · refine Or.inl ⟨1, ?_⟩
          rw [iterGen_conj_stepInner (fun w' => rep100 (2 + 3 * q) (K3 ++ w'))
            (comm_K3 r q) 0 br ur, hq]; rfl
        · have hv1_lt : v1.length < n := by have := iterE00_len q hq; simp [hur] at this; omega
          obtain ⟨M0, hM0⟩ := ih_n v1.length hv1_lt (r + q) v1 (le_refl _)
          refine Or.inl ⟨M0 + 1, ?_⟩
          rw [iterGen_conj_stepInner (fun w' => rep100 (2 + 3 * q) (K3 ++ w'))
            (comm_K3 r q) M0 br ur, hq, Option.bind_some, hM0]; rfl
      · rcases h_rep100_K3_noncomm (k + 1) br ur hc2 with hnone | ⟨t, ht⟩
        · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hnone]; rfl
        · have hz1_len : (rep100 (k + 1) (K3 ++ (1 :: 0 :: br :: ur))).length =
              3 * (k + 1) + nx + 1 := by
            rw [rep100_len]; simp [hur]; omega
          rcases inc_c_of_h (p := 3 * (r + 1)) hz1_len ht with hg0 | ⟨z2, hgz2, hc2', hx2⟩
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
          · exact Or.inr ⟨z2, hgz2, hc2', hx2⟩
  · rw [show 2 + 3 * r = (3 * r) + 2 by omega, iterE00_add (3 * r) 2,
      iterE00_rep100_10b (3 * r) k, iterE00_3r_101_K3]
    rcases hr : iterE00 r (1 :: 0 :: b0 :: u0) with _ | wr
    · exact Or.inl ⟨0, rfl⟩
    · obtain ⟨br, ur, rfl, hur⟩ := iterE00_10b_shape r hr
      simp only [Option.map_some, Option.bind_some]
      rw [iterE00_rep100_10b 2 k]
      simp only [iterE00, e00_101, e00_100, e00_K3, Option.map_some,
        show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte,
        rep100_snoc, Option.bind_some, show 2 + (3 * r + 2) = 1 + 3 * (r + 1) by omega]
      by_cases hc1 : (k + 1) % 3 = 1
      · obtain ⟨q, hq_eq⟩ : ∃ q, k + 1 = 1 + 3 * q := ⟨(k + 1) / 3, by omega⟩
        rw [hq_eq]
        rcases hq : iterE00 q (1 :: 0 :: br :: ur) with _ | v1
        · refine Or.inl ⟨1, ?_⟩
          rw [iterGen_conj_stepInner (fun w' => rep100 (1 + 3 * q) (L3 ++ w'))
            (comm_L3 r q) 0 br ur, hq]; rfl
        · have hv1_lt : v1.length < n := by have := iterE00_len q hq; simp [hur] at this; omega
          obtain ⟨M0, hM0⟩ := ih_n v1.length hv1_lt (r + q) v1 (le_refl _)
          refine Or.inl ⟨M0 + 1, ?_⟩
          rw [iterGen_conj_stepInner (fun w' => rep100 (1 + 3 * q) (L3 ++ w'))
            (comm_L3 r q) M0 br ur, hq, Option.bind_some, hM0]; rfl
      · obtain ⟨m, hm_eq⟩ : ∃ m, k + 1 = m + 2 := ⟨k - 1, by omega⟩
        have hm2 : m % 3 ≠ 2 := by omega
        rw [hm_eq]
        have hhL : h (rep100 (m + 2) (L3 ++ (1 :: 0 :: br :: ur))) =
            ((iterE00 1 (1 :: 0 :: br :: ur)).bind (fun w1 => h (rep100 m (K3 ++ w1)))).map (rep100 2) := by
          unfold h; rw [g_rep100_step2, e00_L3]
          rcases iterE00 1 (1 :: 0 :: br :: ur) with _ | w1
          · rfl
          · simp only [Option.map_some, ↓reduceIte, Option.bind_some, Option.map_map]
            rcases g (rep100 m (K3 ++ w1)) with _ | gk
            · rfl
            · simp [Function.comp_apply, rep100]
        rcases hi1 : iterE00 1 (1 :: 0 :: br :: ur) with _ | w1
        · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhL, hi1]; rfl
        · obtain ⟨b1, u1, rfl, _⟩ := iterE00_10b_shape 1 hi1
          rcases h_rep100_K3_noncomm m b1 u1 hm2 with hnone | ⟨t, ht⟩
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhL, hi1, Option.bind_some, hnone]; rfl
          · have htot : h (rep100 (m + 2) (L3 ++ (1 :: 0 :: br :: ur))) =
                some (rep100 (m + 3) t) := by
              rw [hhL, hi1, Option.bind_some, ht, Option.map_some,
                ← rep100_add 2 (m + 1), show 2 + (m + 1) = m + 3 by omega]
            have hz1_len : (rep100 (m + 2) (L3 ++ (1 :: 0 :: br :: ur))).length =
                3 * (m + 2) + nx + 1 := by
              rw [rep100_len]; simp [hur]; omega
            rcases inc_c_of_h (p := 1 + 3 * (r + 1)) hz1_len htot with hg0 | ⟨z2, hgz2, hc2', hx2⟩
            · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
            · exact Or.inr ⟨z2, hgz2, by omega, hx2⟩

private theorem pq4_close {n p q c : ℕ} (X4 : List (Fin 2))
    (ih_n : ∀ m < n, ∀ p z, z.length ≤ m → ∃ M, iterGen M p z = none)
    (hstep : ∀ (b : Fin 2) (u : List (Fin 2)),
      genStep p (rep100 c (X4 ++ (1 :: 0 :: b :: u))) =
        ((stepW (1 :: 0 :: b :: u)).bind (iterE00 q)).map (fun w' => rep100 c (X4 ++ w')))
    (b : Fin 2) (u : List (Fin 2)) (hu_lt : (1 :: 0 :: b :: u).length + 1 < n) :
    ∃ M, iterGen M p (rep100 c (X4 ++ (1 :: 0 :: b :: u))) = none := by
  cases q with
  | zero =>
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · obtain ⟨M0, hM0⟩ := ih_n u.length (by simp at hu_lt; omega) 0 u (le_refl _)
      refine ⟨M0, ?_⟩
      rw [iterGen_PQ7_zero (fun w' => rep100 c (X4 ++ w'))
        (fun u' => by simpa [iterE00] using hstep 0 u') M0 u, hM0]; rfl
    · have h1 : genStep p (rep100 c (X4 ++ (1 :: 0 :: 1 :: u))) =
          some (rep100 c (X4 ++ (1 :: 0 :: 0 :: (0 :: u)))) := by
        rw [hstep 1 u]
        simp [stepW, e00_1101, iterE00]
      obtain ⟨M0, hM0⟩ := ih_n (0 :: u).length (by simp at hu_lt ⊢; omega) 0 (0 :: u) (le_refl _)
      refine ⟨M0 + 1, ?_⟩
      simp only [iterGen, h1]
      rw [iterGen_PQ7_zero (fun w' => rep100 c (X4 ++ w'))
        (fun u' => by simpa [iterE00] using hstep 0 u') M0 (0 :: u), hM0]; rfl
  | succ q' =>
    have h1 : genStep p (rep100 c (X4 ++ (1 :: 0 :: b :: u))) =
        (((stepW (1 :: 0 :: b :: u)).bind (iterE00 q')).bind (iterE00 1)).map
          (fun w' => rep100 c (X4 ++ w')) := by
      rw [hstep b u]
      rcases stepW (1 :: 0 :: b :: u) with _ | y
      · rfl
      · simp [iterE00_add q' 1 y]
    rcases hsq : (stepW (1 :: 0 :: b :: u)).bind (iterE00 q') with _ | v0
    · refine ⟨1, ?_⟩; unfold iterGen; rw [h1, hsq]; rfl
    · have hv0 : ∃ b0 u0, v0 = 1 :: 0 :: b0 :: u0 ∧ (1 :: 0 :: b0 :: u0).length < n := by
        rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
        · rw [hs] at hsq; simp at hsq
        · rw [hs] at hsq; simp only [Option.bind_some] at hsq
          obtain ⟨by0, uy0, rfl, huy0⟩ := stepW_shape hs
          obtain ⟨b0, u0, rfl, hu0⟩ := iterE00_10b_shape q' hsq
          exact ⟨b0, u0, rfl, by simp at hu_lt ⊢; omega⟩
      obtain ⟨b0, u0, rfl, hv0_lt⟩ := hv0
      obtain ⟨M0, hM0⟩ := ih_n (1 :: 0 :: b0 :: u0).length hv0_lt q' (1 :: 0 :: b0 :: u0) (le_refl _)
      refine ⟨1 + M0, ?_⟩
      rw [iterGen_add 1 M0]
      have hg1 : iterGen 1 p (rep100 c (X4 ++ (1 :: 0 :: b :: u))) =
          (iterE00 1 (1 :: 0 :: b0 :: u0)).map (fun w' => rep100 c (X4 ++ w')) := by
        simp only [iterGen, h1, hsq, Option.bind_some]
        rcases iterE00 1 (1 :: 0 :: b0 :: u0) with _ | _ <;> rfl
      rw [hg1, iterGen_PQ4_succ (fun w' => rep100 c (X4 ++ w')) hstep M0 b0 u0, hM0]
      rfl

private theorem a6_pq_close {n p q c : ℕ} (X4 AX u : List (Fin 2))
    (ih_n : ∀ m < n, ∀ p z, z.length ≤ m → ∃ M, iterGen M p z = none)
    (hAX : genStep p (rep100 c (AX ++ u)) =
      (iterE00 q (1 :: 0 :: 0 :: u)).map (fun w' => rep100 c (X4 ++ w')))
    (hstep : ∀ (b : Fin 2) (u' : List (Fin 2)),
      genStep p (rep100 c (X4 ++ (1 :: 0 :: b :: u'))) =
        ((stepW (1 :: 0 :: b :: u')).bind (iterE00 q)).map (fun w' => rep100 c (X4 ++ w')))
    (hu_lt : (1 :: 0 :: 0 :: u).length < n) :
    ∃ M, iterGen M p (rep100 c (AX ++ u)) = none := by
  cases q with
  | zero =>
    obtain ⟨M0, hM0⟩ := ih_n u.length (by simp at hu_lt; omega) 0 u (le_refl _)
    refine ⟨M0 + 1, ?_⟩
    simp only [iterGen, hAX, iterE00, Option.map_some]
    rw [iterGen_PQ7_zero (fun w' => rep100 c (X4 ++ w'))
      (fun u' => by simpa [iterE00] using hstep 0 u') M0 u, hM0]; rfl
  | succ q' =>
    have h1 : genStep p (rep100 c (AX ++ u)) =
        ((iterE00 q' (1 :: 0 :: 0 :: u)).bind (iterE00 1)).map (fun w' => rep100 c (X4 ++ w')) := by
      rw [hAX, iterE00_add q' 1]
    rcases hq : iterE00 q' (1 :: 0 :: 0 :: u) with _ | v0
    · refine ⟨1, ?_⟩; unfold iterGen; rw [h1, hq]; rfl
    · obtain ⟨b0, u0, rfl, hu0⟩ := iterE00_10b_shape q' hq
      have hv0_lt : (1 :: 0 :: b0 :: u0).length < n := by simp [hu0] at hu_lt ⊢; exact hu_lt
      obtain ⟨M0, hM0⟩ := ih_n (1 :: 0 :: b0 :: u0).length hv0_lt q' (1 :: 0 :: b0 :: u0) (le_refl _)
      refine ⟨1 + M0, ?_⟩
      rw [iterGen_add 1 M0]
      have hg1 : iterGen 1 p (rep100 c (AX ++ u)) =
          (iterE00 1 (1 :: 0 :: b0 :: u0)).map (fun w' => rep100 c (X4 ++ w')) := by
        simp only [iterGen, h1, hq, Option.bind_some]
        rcases iterE00 1 (1 :: 0 :: b0 :: u0) with _ | _ <;> rfl
      rw [hg1, iterGen_PQ4_succ (fun w' => rep100 c (X4 ++ w')) hstep M0 b0 u0, hM0]
      rfl

private theorem midword_step_or_term {n p c nx : ℕ} {y : List (Fin 2)}
    (ih_n : ∀ m < n, ∀ p z, z.length ≤ m → ∃ M, iterGen M p z = none)
    (hc1 : 1 ≤ c) (hnx : nx ≤ n)
    (hy : (∃ u, 0 :: y = A6 ++ u ∧ u.length + 5 = nx) ∨
          (∃ (b : Fin 2) (u : List (Fin 2)), 0 :: y = P4 ++ (1 :: 0 :: b :: u) ∧ u.length + 6 = nx)) :
    (∃ M, (iterE00 p (rep100 c (0 :: y))).bind (iterGen M p) = none) ∨
    (∃ z2, (iterE00 p (rep100 c (0 :: y))).bind (genStep p) = some z2 ∧
      c + 1 ≤ (split10b z2).1.length ∧ (split10b z2).2.length ≤ nx) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  cases p with
  | zero =>
    simp only [iterE00, Option.bind_some]
    rcases hy with ⟨u, hA6, hu⟩ | ⟨b, u, hP4, hu⟩
    · rw [hA6]
      by_cases hk1 : (k + 1) % 3 = 2
      · obtain ⟨q, hq_eq⟩ : ∃ q, k + 1 = 2 + 3 * q := ⟨(k + 1) / 3, by omega⟩
        rw [hq_eq]
        refine Or.inl (a6_pq_close P4 A6 u ih_n ?_ (genStep_P4 q) (by simp; omega))
        unfold genStep; rw [h_A6_2]; rcases iterE00 q (1 :: 0 :: 0 :: u) with _ | _ <;> rfl
      · by_cases hk0 : k = 0
        · subst hk0
          have htot : h (rep100 1 (A6 ++ u)) = some (rep100 2 (1 :: 1 :: 0 :: 0 :: u)) := by
            unfold h
            simp only [show rep100 1 (A6 ++ u) = 1 :: 0 :: 0 :: (A6 ++ u) by rfl,
              g_100, e00_A6, show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, g_A6p]
            rfl
          rcases inc_c_of_h (p := 0) (c := 1) (nx := nx)
              (by rw [rep100_len]; simp; omega) htot with hg0 | ⟨z2, hgz2, hc2, hx2⟩
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
          · exact Or.inr ⟨z2, hgz2, hc2, hx2⟩
        · obtain ⟨m, hm_eq⟩ : ∃ m, k + 1 = m + 3 := ⟨k - 2, by omega⟩
          have hm2 : m % 3 ≠ 2 := by omega
          rw [hm_eq]
          have hhA : h (rep100 (m + 3) (A6 ++ u)) =
              (h (rep100 m (K3 ++ (1 :: 0 :: 0 :: u)))).map (rep100 3) := by
            unfold h
            rw [show m + 3 = (m + 1) + 2 by omega, g_rep100_step2, e00_A6]
            simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, g_rep100_step2, e00_A6p, Option.map_map]
            rcases g (rep100 m (K3 ++ (1 :: 0 :: 0 :: u))) with _ | gk
            · rfl
            · simp [Function.comp_apply, rep100]
          rcases h_rep100_K3_noncomm m 0 u hm2 with hnone | ⟨t, ht⟩
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhA, hnone]; rfl
          · have htot : h (rep100 (m + 3) (A6 ++ u)) = some (rep100 (m + 4) t) := by
              rw [hhA, ht, Option.map_some, ← rep100_add 3 (m + 1), show 3 + (m + 1) = m + 4 by omega]
            rcases inc_c_of_h (p := 0) (c := m + 3) (nx := nx)
                (by rw [rep100_len]; simp; omega) htot with hg0 | ⟨z2, hgz2, hc2, hx2⟩
            · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
            · exact Or.inr ⟨z2, hgz2, hc2, hx2⟩
    · rw [hP4]
      by_cases hk1 : (k + 1) % 3 = 2
      · obtain ⟨q, hq_eq⟩ : ∃ q, k + 1 = 2 + 3 * q := ⟨(k + 1) / 3, by omega⟩
        rw [hq_eq]
        exact Or.inl (pq4_close P4 ih_n (genStep_P4 q) b u (by simp; omega))
      · by_cases hk0 : k = 0
        · subst hk0
          have hhP1 : h (rep100 1 (P4 ++ (1 :: 0 :: b :: u))) =
              (stepW (1 :: 0 :: b :: u)).map (fun y => rep100 2 (1 :: y)) := by
            unfold h
            simp only [show rep100 1 (P4 ++ (1 :: 0 :: b :: u)) =
              1 :: 0 :: 0 :: (P4 ++ (1 :: 0 :: b :: u)) by rfl,
              g_100, e00_P4, show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, g_Q4]
            rcases stepW (1 :: 0 :: b :: u) with _ | _ <;> rfl
          rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhP1, hs]; rfl
          · have htot : h (rep100 1 (P4 ++ (1 :: 0 :: b :: u))) = some (rep100 2 (1 :: y)) := by
              rw [hhP1, hs]; rfl
            rcases inc_c_of_h (p := 0) (c := 1) (nx := nx)
                (by rw [rep100_len]; simp; omega) htot with hg0 | ⟨z2, hgz2, hc2, hx2⟩
            · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
            · exact Or.inr ⟨z2, hgz2, hc2, hx2⟩
        · obtain ⟨m, hm_eq⟩ : ∃ m, k + 1 = m + 3 := ⟨k - 2, by omega⟩
          have hm2 : m % 3 ≠ 2 := by omega
          rw [hm_eq]
          have hhP : h (rep100 (m + 3) (P4 ++ (1 :: 0 :: b :: u))) =
              ((stepW (1 :: 0 :: b :: u)).bind (fun y => h (rep100 m (K3 ++ y)))).map (rep100 3) := by
            unfold h
            rw [show m + 3 = (m + 1) + 2 by omega, g_rep100_step2, e00_P4]
            simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, g_rep100_step2, e00_Q4]
            rcases stepW (1 :: 0 :: b :: u) with _ | y
            · rfl
            · simp only [Option.map_some, ↓reduceIte, Option.bind_some, Option.map_map]
              rcases g (rep100 m (K3 ++ y)) with _ | _
              · rfl
              · simp [Function.comp_apply, rep100]
          rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhP, hs]; rfl
          · obtain ⟨by0, uy0, rfl, _⟩ := stepW_shape hs
            rcases h_rep100_K3_noncomm m by0 uy0 hm2 with hnone | ⟨t, ht⟩
            · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhP, hs, Option.bind_some, hnone]; rfl
            · have htot : h (rep100 (m + 3) (P4 ++ (1 :: 0 :: b :: u))) = some (rep100 (m + 4) t) := by
                rw [hhP, hs, Option.bind_some, ht, Option.map_some,
                  ← rep100_add 3 (m + 1), show 3 + (m + 1) = m + 4 by omega]
              rcases inc_c_of_h (p := 0) (c := m + 3) (nx := nx)
                  (by rw [rep100_len]; simp; omega) htot with hg0 | ⟨z2, hgz2, hc2, hx2⟩
              · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
              · exact Or.inr ⟨z2, hgz2, hc2, hx2⟩
  | succ p0 =>
    cases p0 with
    | zero =>
      rw [iterE00_rep100_succ 1 k]
      rcases hy with ⟨u, hA6, hu⟩ | ⟨b, u, hP4, hu⟩
      · rw [hA6]
        simp only [iterE00, e00_100, e00_A6, Option.map_some, show ¬((2 : Fin 6) = 1) by decide,
          ↓reduceIte, rep100_snoc, Option.bind_some]
        by_cases hk1 : (k + 1) % 3 = 1
        · obtain ⟨q, hq_eq⟩ : ∃ q, k + 1 = 1 + 3 * q := ⟨(k + 1) / 3, by omega⟩
          rw [hq_eq]
          refine Or.inl (a6_pq_close Q4 A6p u ih_n ?_ (genStep_Q4 q) (by simp; omega))
          unfold genStep; rw [h_A6p_1]
          rcases hq : iterE00 q (1 :: 0 :: 0 :: u) with _ | w'
          · rfl
          · obtain ⟨bw, uw, rfl, _⟩ := iterE00_10b_shape q hq
            simp only [Option.map_some, Option.bind_some]
            rw [show 1 + 3 * q = (3 * q) + 1 by omega, iterE00_rep100_succ 1 (3 * q)]
            simp only [iterE00, e00_100, e00_P4, Option.map_some, show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte]
            rw [rep100_snoc, show 3 * q + 1 = 1 + 3 * q by omega]
        · obtain ⟨m, hm_eq⟩ : ∃ m, k + 1 = m + 2 := ⟨k - 1, by omega⟩
          have hm2 : m % 3 ≠ 2 := by omega
          rw [hm_eq]
          have hhA : h (rep100 (m + 2) (A6p ++ u)) =
              (h (rep100 m (K3 ++ (1 :: 0 :: 0 :: u)))).map (rep100 2) := by
            unfold h; rw [g_rep100_step2, e00_A6p]
            simp only [↓reduceIte, Option.map_map]
            rcases g (rep100 m (K3 ++ (1 :: 0 :: 0 :: u))) with _ | _
            · rfl
            · simp [Function.comp_apply, rep100]
          rcases h_rep100_K3_noncomm m 0 u hm2 with hnone | ⟨t, ht⟩
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhA, hnone]; rfl
          · have htot : h (rep100 (m + 2) (A6p ++ u)) = some (rep100 (m + 3) t) := by
              rw [hhA, ht, Option.map_some, ← rep100_add 2 (m + 1), show 2 + (m + 1) = m + 3 by omega]
            rcases inc_c_of_h (p := 1) (c := m + 2) (nx := nx)
                (by rw [rep100_len]; simp; omega) htot with hg0 | ⟨z2, hgz2, hc2, hx2⟩
            · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
            · exact Or.inr ⟨z2, hgz2, hc2, hx2⟩
      · rw [hP4]
        simp only [iterE00, e00_100, e00_P4, Option.map_some, show ¬((2 : Fin 6) = 1) by decide,
          ↓reduceIte, rep100_snoc, Option.bind_some]
        by_cases hk1 : (k + 1) % 3 = 1
        · obtain ⟨q, hq_eq⟩ : ∃ q, k + 1 = 1 + 3 * q := ⟨(k + 1) / 3, by omega⟩
          rw [hq_eq]
          exact Or.inl (pq4_close Q4 ih_n (genStep_Q4 q) b u (by simp; omega))
        · obtain ⟨m, hm_eq⟩ : ∃ m, k + 1 = m + 2 := ⟨k - 1, by omega⟩
          have hm2 : m % 3 ≠ 2 := by omega
          rw [hm_eq]
          have hhQ : h (rep100 (m + 2) (Q4 ++ (1 :: 0 :: b :: u))) =
              ((stepW (1 :: 0 :: b :: u)).bind (fun y => h (rep100 m (K3 ++ y)))).map (rep100 2) := by
            unfold h; rw [g_rep100_step2, e00_Q4]
            rcases stepW (1 :: 0 :: b :: u) with _ | y
            · rfl
            · simp only [Option.map_some, ↓reduceIte, Option.bind_some, Option.map_map]
              rcases g (rep100 m (K3 ++ y)) with _ | _
              · rfl
              · simp [Function.comp_apply, rep100]
          rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
          · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhQ, hs]; rfl
          · obtain ⟨by0, uy0, rfl, _⟩ := stepW_shape hs
            rcases h_rep100_K3_noncomm m by0 uy0 hm2 with hnone | ⟨t, ht⟩
            · refine Or.inl ⟨1, ?_⟩; unfold iterGen genStep; rw [hhQ, hs, Option.bind_some, hnone]; rfl
            · have htot : h (rep100 (m + 2) (Q4 ++ (1 :: 0 :: b :: u))) = some (rep100 (m + 3) t) := by
                rw [hhQ, hs, Option.bind_some, ht, Option.map_some,
                  ← rep100_add 2 (m + 1), show 2 + (m + 1) = m + 3 by omega]
              rcases inc_c_of_h (p := 1) (c := m + 2) (nx := nx)
                  (by rw [rep100_len]; simp; omega) htot with hg0 | ⟨z2, hgz2, hc2, hx2⟩
              · refine Or.inl ⟨1, ?_⟩; unfold iterGen; rw [hg0]
              · exact Or.inr ⟨z2, hgz2, hc2, hx2⟩
    | succ p' =>
      rw [show p' + 1 + 1 = 2 + p' by omega, iterE00_add 2 p', iterE00_rep100_succ 2 k]
      rcases hy with ⟨u, hA6, hu⟩ | ⟨b, u, hP4, hu⟩
      · rw [hA6]
        have he2 : iterE00 2 (1 :: 0 :: 0 :: (A6 ++ u)) =
            some (1 :: 0 :: 1 :: (K3 ++ (1 :: 0 :: 0 :: u))) := by
          simp only [iterE00, e00_100, e00_A6, Option.map_some,
            show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, e00_A6p]
        rw [he2, Option.map_some, Option.bind_some]
        exact midword_p_ge2 ih_n hnx hu
      · rw [hP4]
        have he2 : iterE00 2 (1 :: 0 :: 0 :: (P4 ++ (1 :: 0 :: b :: u))) =
            (stepW (1 :: 0 :: b :: u)).map (fun y => 1 :: 0 :: 1 :: (K3 ++ y)) := by
          simp only [iterE00, e00_100, e00_P4, Option.map_some,
            show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte, e00_Q4]
          rcases stepW (1 :: 0 :: b :: u) with _ | _ <;> rfl
        rw [he2]
        rcases hs : stepW (1 :: 0 :: b :: u) with _ | y
        · exact Or.inl ⟨0, rfl⟩
        · obtain ⟨b0, u0, rfl, hu0⟩ := stepW_shape hs
          simp only [Option.map_some, Option.bind_some]
          exact midword_p_ge2 ih_n hnx (by omega)

private theorem iterGen_terminates_inner {n p B : ℕ}
    (ih_n : ∀ m < n, ∀ p z, z.length ≤ m → ∃ M, iterGen M p z = none)
    (hB : B = 2 * 4 ^ (n + 1) + p + 1) :
    ∀ (rem : ℕ) (z : List (Fin 2)),
      B - (split10b z).1.length ≤ rem → (split10b z).2.length ≤ n →
      ∃ M, iterGen M p z = none := by
  have hp4_pos : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
  intro rem
  refine Nat.strongRecOn rem (fun rem ih_rem z hrem hx_le => ?_)
  rcases hsp_z : split10b z with ⟨bs, x⟩
  have hbs_eq : (split10b z).1 = bs := by rw [hsp_z]
  have hx_eq : (split10b z).2 = x := by rw [hsp_z]
  rw [hbs_eq] at hrem
  rw [hx_eq] at hx_le
  have hz_eq : z = rep10b bs x := by
    have h1 := rep10b_split10b z
    rw [hbs_eq, hx_eq] at h1
    exact h1.symm
  have hzo := countZeros_add_countOnes bs
  by_cases hc0 : bs.length = 0
  · rcases hgz : g z with _ | gz
    · exact ⟨1, by simp [iterGen, genStep, h, hgz]⟩
    · have hgz_len := g_len hgz
      have hz_len : z.length ≤ n := by
        have hsp := split10b_len z
        rw [hbs_eq, hx_eq] at hsp; omega
      have h1 : genStep p z = iterE00 p (rep100 1 gz) := by
        simp [genStep, h, hgz, rep100]
      rcases hi : iterE00 p (rep100 1 gz) with _ | z1
      · exact ⟨1, by simp [iterGen, h1, hi]⟩
      · have hi_b : iterE00 p (rep10b [0] gz) = some z1 := by
          simpa [rep100, rep10b] using hi
        obtain ⟨bs1, y1, hbs1, _, hy1, rfl⟩ :=
          iterE00_rep10b_ne_nil p (bs := [0]) (by simp) hi_b
        have hge := split10b_rep10b_ge bs1 y1
        simp only [List.length_cons, List.length_nil] at hbs1
        have hx1_le : (split10b (rep10b bs1 y1)).2.length ≤ n := by
          rw [split10b_rep10b_eq]; dsimp only
          have := split10b_len y1; omega
        obtain ⟨M0, hM0⟩ := ih_rem (B - (split10b (rep10b bs1 y1)).1.length)
          (by omega) (rep10b bs1 y1) (le_refl _) hx1_le
        exact ⟨M0 + 1, by simp [iterGen, h1, hi, hM0]⟩
  have hc1 : 1 ≤ bs.length := by omega
  have h_one_step_inc : ∀ t, t.length + 2 = x.length → h z = some (rep100 (bs.length + 1) t) →
      ∃ M, iterGen M p z = none := by
    intro t ht_len hhz
    have h1 : genStep p z = iterE00 p (rep100 (bs.length + 1) t) := by simp [genStep, hhz]
    rcases hi : iterE00 p (rep100 (bs.length + 1) t) with _ | z1
    · exact ⟨1, by simp [iterGen, h1, hi]⟩
    · have hi_b : iterE00 p (rep10b (List.replicate (bs.length + 1) 0) t) = some z1 := by
        rwa [← rep100_eq_rep10b]
      obtain ⟨bs1, y1, hbs1, hones1, hy1, rfl⟩ :=
        iterE00_rep10b_ne_nil p (bs := List.replicate (bs.length + 1) 0) (by simp) hi_b
      simp only [List.length_replicate, countOnes_replicate_zero, Nat.zero_add] at hbs1 hones1
      by_cases hcB : B ≤ bs.length
      · have hg1 : g (rep10b bs1 y1) = none := by
          rw [← rep10b_split10b (rep10b bs1 y1), g_rep10b, split10b_rep10b_eq]
          have hcz1 : 2 * 4 ^ (n + 1) ≤ countZeros (bs1 ++ (split10b y1).1) := by
            rw [countZeros_append]
            have := countZeros_add_countOnes bs1
            have : 2 * 4 ^ (n + 1) + p + 1 ≤ bs.length := by rw [← hB]; exact hcB
            omega
          have hy2_le : (split10b y1).2.length ≤ n + 1 := by
            have := split10b_len y1; omega
          have hpow := iterE00_pow4 (split10b y1).2.length (split10b y1).2 rfl
          have hpow' : iterE00 (4 ^ (n + 1)) (split10b y1).2 = none :=
            iterE00_mono (Nat.pow_le_pow_right (by decide) hy2_le) hpow
          dsimp only
          rw [g_rep100_none_of_iterE00 (4 ^ (n + 1)) (split10b y1).2 hpow' _ hcz1]; rfl
        refine ⟨2, ?_⟩
        change (match genStep p z with
          | none => none
          | some z' => match genStep p z' with | none => none | some z'' => some z'') = none
        rw [h1, hi]
        simp [genStep, h, hg1]
      · have hge := split10b_rep10b_ge bs1 y1
        have hx1_le : (split10b (rep10b bs1 y1)).2.length ≤ n := by
          rw [split10b_rep10b_eq]; dsimp only
          have := split10b_len y1; omega
        obtain ⟨M0, hM0⟩ := ih_rem (B - (split10b (rep10b bs1 y1)).1.length)
          (by omega) (rep10b bs1 y1) (le_refl _) hx1_le
        refine ⟨M0 + 1, ?_⟩
        unfold iterGen; rw [h1, hi]; exact hM0
  by_cases hcz0 : countZeros bs = 0
  · have hco : countOnes bs = bs.length := by omega
    have hgz_eq : g z = (g x).map (rep100 bs.length) := by
      conv_lhs => rw [hz_eq]
      rw [g_rep10b, hcz0, hco]; rfl
    rcases hgx : g x with _ | gx
    · exact ⟨1, by simp [iterGen, genStep, h, hgz_eq, hgx]⟩
    · refine h_one_step_inc gx (g_len hgx) ?_
      unfold h; rw [hgz_eq, hgx]; rfl
  · have hcz1 : 1 ≤ countZeros bs := by omega
    have hgz_eq : g z = (g (rep100 (countZeros bs) x)).map (rep100 (countOnes bs)) := by
      conv_lhs => rw [hz_eq]
      exact g_rep10b bs x
    rcases g_rep100_dichotomy (countZeros bs) x hcz1 with hgn | ⟨gy, hgy, hgy_len⟩ | ⟨w, y, hw_len, hew, hgy⟩
    · exact ⟨1, by simp [iterGen, genStep, h, hgz_eq, hgn]⟩
    · refine h_one_step_inc gy hgy_len ?_
      unfold h
      rw [hgz_eq, hgy, Option.map_some, Option.map_some, ← rep100_add,
        show countOnes bs + countZeros bs = bs.length by omega]
      rfl
    · have hhz : h z = some (rep100 bs.length (0 :: y)) := by
        unfold h
        rw [hgz_eq, hgy, Option.map_some, Option.map_some, ← rep100_add]
        change some (1 :: 0 :: 0 :: rep100 (countOnes bs + (countZeros bs - 1)) (0 :: y)) = _
        rw [show countOnes bs + (countZeros bs - 1) = bs.length - 1 by omega]
        change some (rep100 ((bs.length - 1) + 1) (0 :: y)) = _
        rw [show bs.length - 1 + 1 = bs.length by omega]
      by_cases hcB : B ≤ bs.length
      · have h1 : genStep p z = iterE00 p (rep100 bs.length (0 :: y)) := by simp [genStep, hhz]
        rcases hi : iterE00 p (rep100 bs.length (0 :: y)) with _ | z1
        · exact ⟨1, by simp [iterGen, h1, hi]⟩
        · have hi_b : iterE00 p (rep10b (List.replicate bs.length 0) (0 :: y)) = some z1 := by
            rwa [← rep100_eq_rep10b]
          have hrep_ne : List.replicate bs.length (0 : Fin 2) ≠ [] := by
            cases bs with
            | nil => nomatch hc1
            | cons _ _ => simp [List.replicate_succ]
          obtain ⟨bs1, y1, hbs1, hones1, hy1, rfl⟩ :=
            iterE00_rep10b_ne_nil p hrep_ne hi_b
          simp only [List.length_replicate, countOnes_replicate_zero, Nat.zero_add] at hbs1 hones1
          have hy_len := (e00_spec hew).1
          have hg1 : g (rep10b bs1 y1) = none := by
            rw [← rep10b_split10b (rep10b bs1 y1), g_rep10b, split10b_rep10b_eq]
            have hcz1' : 2 * 4 ^ (n + 1) ≤ countZeros (bs1 ++ (split10b y1).1) := by
              rw [countZeros_append]
              have := countZeros_add_countOnes bs1
              have : 2 * 4 ^ (n + 1) + p + 1 ≤ bs.length := by rw [← hB]; exact hcB
              omega
            have hy2_le : (split10b y1).2.length ≤ n + 1 := by
              have := split10b_len y1; simp [hy_len, hw_len] at hy1; omega
            have hpow := iterE00_pow4 (split10b y1).2.length (split10b y1).2 rfl
            have hpow' : iterE00 (4 ^ (n + 1)) (split10b y1).2 = none :=
              iterE00_mono (Nat.pow_le_pow_right (by decide) hy2_le) hpow
            dsimp only
            rw [g_rep100_none_of_iterE00 (4 ^ (n + 1)) (split10b y1).2 hpow' _ hcz1']; rfl
          refine ⟨2, ?_⟩
          change (match genStep p z with
            | none => none
            | some z' => match genStep p z' with | none => none | some z'' => some z'') = none
          rw [h1, hi]
          simp [genStep, h, hg1]
      · have hy_sh := e00_qd1_shape hew
        rw [hw_len] at hy_sh
        have h1 : genStep p z = iterE00 p (rep100 bs.length (0 :: y)) := by simp [genStep, hhz]
        rcases midword_step_or_term ih_n hc1 hx_le hy_sh with ⟨M0, hM0⟩ | ⟨z2, hz2, hc2, hx2⟩
        · refine ⟨1 + M0, ?_⟩
          rw [iterGen_add 1 M0]
          rcases hi : iterE00 p (rep100 bs.length (0 :: y)) with _ | z1
          · simp [iterGen, h1, hi]
          · rw [hi] at hM0; simp [iterGen, h1, hi, hM0]
        · have hrem_lt : B - (split10b z2).1.length < rem :=
            Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_not_ge hcB) hc2) hrem
          obtain ⟨M0, hM0⟩ := ih_rem (B - (split10b z2).1.length)
            hrem_lt z2 (le_refl _) (Nat.le_trans hx2 hx_le)
          refine ⟨2 + M0, ?_⟩
          rw [iterGen_add 2 M0]
          rcases hi : iterE00 p (rep100 bs.length (0 :: y)) with _ | z1
          · rw [hi] at hz2; simp at hz2
          · rw [hi] at hz2; simp only [Option.bind_some] at hz2
            simp [iterGen, h1, hi, hz2, hM0]

private theorem iterGen_terminates : ∀ (n p : ℕ) (z : List (Fin 2)),
    z.length ≤ n → ∃ M, iterGen M p z = none := by
  intro n
  refine Nat.strongRecOn n (fun n ih_n p z hzn => ?_)
  have hsp := split10b_len z
  exact iterGen_terminates_inner ih_n rfl
    (2 * 4 ^ (n + 1) + p + 1 - (split10b z).1.length) z (le_refl _) (by omega)

-- ============================================================================
-- Part B4: `stepD`, `iterD_terminates`, and `peel_l_to_frontier`
-- ============================================================================

private def stepD (r : List (Fin 2)) : Option (List (Fin 2)) :=
  match runD r with
  | none => none
  | some (qd, rt) =>
    if qd = 1 then some (1 :: 0 :: rt)
    else some (0 :: rt)

private def iterD : ℕ → List (Fin 2) → Option (List (Fin 2))
  | 0, r => some r
  | k + 1, r =>
    match stepD r with
    | none => none
    | some r' => iterD k r'

private theorem iterD_add : ∀ (a b : ℕ) (r : List (Fin 2)),
    iterD (a + b) r = (iterD a r).bind (iterD b)
  | 0, _, _ => by simp [iterD]
  | a + 1, b, r => by
    rw [Nat.succ_add]
    simp only [iterD]
    rcases stepD r with _ | r'
    · rfl
    · exact iterD_add a b r'

private theorem iterD_two_100 (z : List (Fin 2)) :
    iterD 2 (1 :: 0 :: 0 :: z) = (h z).map (fun hz => 1 :: 0 :: 0 :: hz) := by
  simp only [iterD, stepD, runD_100_eq_g]
  rcases hg : g z with _ | gz
  · simp [h, hg]
  · simp [h, hg, show ¬((2 : Fin 6) = 1) by decide, runD_01]

private theorem iterD_even_100 : ∀ (M : ℕ) (z : List (Fin 2)),
    iterD (2 * M) (1 :: 0 :: 0 :: z) = (iterGen M 0 z).map (fun zm => 1 :: 0 :: 0 :: zm)
  | 0, _ => rfl
  | M + 1, z => by
    rw [show 2 * (M + 1) = 2 + 2 * M by omega, iterD_add 2 (2 * M), iterD_two_100]
    simp only [iterGen, genStep, iterE00]
    rcases h z with _ | hz
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      exact iterD_even_100 M hz

private theorem frontier_to_100 (r : List (Fin 2)) :
    (∃ k, iterD k r = none) ∨ (∃ k z, iterD k r = some (1 :: 0 :: 0 :: z)) := by
  rcases r with _ | ⟨b0, _ | ⟨b1, u⟩⟩
  · exact Or.inl ⟨1, rfl⟩
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl <;> exact Or.inl ⟨1, rfl⟩
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    rcases hb0 with rfl | rfl
    · rcases hb1 with rfl | rfl
      · rcases he : e00 u with _ | ⟨qd, y⟩
        · refine Or.inl ⟨1, ?_⟩
          simp [iterD, stepD, runD_00_eq_e00, he]
        · obtain ⟨_, hsh⟩ := e00_spec he
          rcases hsh with ⟨rfl, _⟩ | rfl
          · refine Or.inr ⟨3, 0 :: y, ?_⟩
            simp [iterD, stepD, runD_00_eq_e00, he, runD_101, runD_01]
          · refine Or.inr ⟨2, y, ?_⟩
            simp [iterD, stepD, runD_00_eq_e00, he, show ¬((2 : Fin 6) = 1) by decide, runD_01]
      · refine Or.inr ⟨1, u, ?_⟩
        simp [iterD, stepD, runD_01]
    · rcases hb1 with rfl | rfl
      · rcases u with _ | ⟨b2, v⟩
        · exact Or.inl ⟨1, rfl⟩
        · have hb2 : b2 = 0 ∨ b2 = 1 := by omega
          rcases hb2 with rfl | rfl
          · exact Or.inr ⟨0, v, rfl⟩
          · refine Or.inr ⟨2, 0 :: v, ?_⟩
            simp [iterD, stepD, runD_101, runD_01]
      · refine Or.inl ⟨1, ?_⟩
        simp [iterD, stepD, runD_11]

private theorem iterD_terminates (r : List (Fin 2)) : ∃ N, iterD N r = none := by
  rcases frontier_to_100 r with ⟨k, hk⟩ | ⟨k, z, hk⟩
  · exact ⟨k, hk⟩
  · obtain ⟨M, hM⟩ := iterGen_terminates z.length 0 z (le_refl _)
    refine ⟨k + 2 * M, ?_⟩
    rw [iterD_add k (2 * M), hk, Option.bind_some, iterD_even_100 M z, hM]
    rfl

private theorem stepD_sound (r : List (Fin 2)) :
    match stepD r with
    | none => ∃ K, stepBoxN K 3 default r = none
    | some r' => ∃ K, stepBoxN K 3 default r = some (3, default, r') := by
  rcases r with _ | ⟨b0, rt0⟩
  · exact ⟨1, rfl⟩
  · have hsnd := runD_sound_aux (b0 :: rt0).length (b0 :: rt0) rfl (by simp) default
    unfold stepD
    rcases hd : runD (b0 :: rt0) with _ | ⟨qd, rt⟩
    · rw [hd] at hsnd; exact hsnd
    · rw [hd] at hsnd; dsimp only at hsnd ⊢
      obtain ⟨K1, hK1⟩ := hsnd
      obtain ⟨_, hsh⟩ := runD_spec (b0 :: rt0) hd
      rcases hsh with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp only [↓reduceIte]
        have hout : stepBoxN 5 1 default (1 :: rt) = some (3, default, 1 :: 0 :: rt) := by
          simp [stepBoxN, stepBox, target_tm,
            ListBlank.head_default_fin, ListBlank.tail_default, ListBlank.cons_zero_default]
        exact ⟨K1 + 5, stepBox_some_trans hK1 hout⟩
      · simp only [show ¬((2 : Fin 6) = 1) by decide, ↓reduceIte]
        have hout : stepBoxN 4 2 default (1 :: rt) = some (3, default, 0 :: rt) := by
          simp [stepBoxN, stepBox, target_tm,
            ListBlank.head_default_fin, ListBlank.tail_default, ListBlank.cons_zero_default]
        exact ⟨K1 + 4, stepBox_some_trans hK1 hout⟩

private theorem iterD_sound : ∀ (N : ℕ) (r : List (Fin 2)),
    iterD N r = none → ∃ K, stepBoxN K 3 default r = none
  | 0, _, h => nomatch h
  | N + 1, r, h => by
    simp only [iterD] at h
    have hs := stepD_sound r
    rcases hsd : stepD r with _ | r'
    · rw [hsd] at hs; exact hs
    · rw [hsd] at hs h
      obtain ⟨K1, hK1⟩ := hs
      obtain ⟨K2, hK2⟩ := iterD_sound N r' h
      exact ⟨K1 + K2, stepBox_some_trans hK1 hK2⟩

private theorem pop_q3 (l : ListBlank (Fin 2)) {r : List (Fin 2)} (hr : r ≠ []) :
    (∃ K, stepBoxN K 3 l r = none) ∨
    (∃ K q' r', (q' = 1 ∨ q' = 4) ∧ r' ≠ [] ∧ stepBoxN K 3 l r = some (q', l.tail, r')) := by
  have hsnd := runD_sound_aux r.length r rfl hr l
  rcases hd : runD r with _ | ⟨qd, rt⟩
  · rw [hd] at hsnd; exact Or.inl hsnd
  · rw [hd] at hsnd; obtain ⟨K1, hK1⟩ := hsnd
    obtain ⟨_, hsh⟩ := runD_spec r hd
    rcases hsh with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hout : stepBoxN 1 1 l (1 :: rt) = some (4, l.tail, l.head :: 0 :: rt) := by
        simp [stepBoxN, stepBox, target_tm]
      exact Or.inr ⟨K1 + 1, 4, l.head :: 0 :: rt, Or.inr rfl, by simp, stepBox_some_trans hK1 hout⟩
    · have hout : stepBoxN 1 2 l (1 :: rt) = some (1, l.tail, l.head :: 0 :: rt) := by
        simp [stepBoxN, stepBox, target_tm]
      exact Or.inr ⟨K1 + 1, 1, l.head :: 0 :: rt, Or.inl rfl, by simp, stepBox_some_trans hK1 hout⟩

private theorem runD_one_qd2 {u : List (Fin 2)} {qd : Fin 6} {rt : List (Fin 2)}
    (hd : runD (1 :: u) = some (qd, rt)) : qd = 2 := by
  rcases u with _ | ⟨b1, r2⟩
  · simp [runD, runDFuel] at hd
  · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    rcases hb1 with rfl | rfl
    · rcases r2 with _ | ⟨b2, r3⟩
      · simp [runD, List.length_cons, runDFuel] at hd
      · have hb2 : b2 = 0 ∨ b2 = 1 := by omega
        rcases hb2 with rfl | rfl
        · rw [runD_100_eq_g] at hd
          rcases hg : g r3 with _ | _ <;> simp [hg] at hd
          exact hd.1.symm
        · rw [runD_101] at hd; simp at hd; exact hd.1.symm
    · rw [runD_11] at hd; nomatch hd

private theorem pop_from_E00 (l : ListBlank (Fin 2)) (u : List (Fin 2)) :
    (∃ K, stepBoxN K 4 l (1 :: 0 :: 0 :: u) = none) ∨
    (∃ K r', stepBoxN K 4 l (1 :: 0 :: 0 :: u) = some (4, l.tail, l.head :: 0 :: r')) := by
  have h_in : stepBoxN 1 4 l (1 :: 0 :: 0 :: u) = some (3, ListBlank.cons 1 l, 0 :: 0 :: u) := by
    simp [stepBoxN, stepBox, target_tm]
  have hsnd := runD_sound_aux (0 :: 0 :: u).length (0 :: 0 :: u) rfl (by simp) (ListBlank.cons 1 l)
  rw [runD_00_eq_e00] at hsnd
  rcases he : e00 u with _ | ⟨qd, y⟩
  · rw [he] at hsnd; obtain ⟨K1, hK1⟩ := hsnd
    exact Or.inl ⟨1 + K1, stepBox_some_trans h_in hK1⟩
  · rw [he] at hsnd; simp only [Option.map_some] at hsnd
    obtain ⟨K1, hK1⟩ := hsnd
    obtain ⟨_, hsh⟩ := e00_spec he
    rcases hsh with ⟨rfl, w, rfl⟩ | rfl
    · have hout : stepBoxN 14 1 (ListBlank.cons 1 l) (1 :: 1 :: 0 :: 0 :: w) =
          some (4, l.tail, l.head :: 0 :: 0 :: 1 :: 0 :: 1 :: w) := by
        simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
      exact Or.inr ⟨1 + (K1 + 14), 0 :: 1 :: 0 :: 1 :: w,
        stepBox_some_trans h_in (stepBox_some_trans hK1 hout)⟩
    · have hout : stepBoxN 2 2 (ListBlank.cons 1 l) (1 :: 1 :: y) =
          some (4, l.tail, l.head :: 0 :: 0 :: 1 :: y) := by
        simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
      exact Or.inr ⟨1 + (K1 + 2), 0 :: 1 :: y,
        stepBox_some_trans h_in (stepBox_some_trans hK1 hout)⟩

private theorem pop_from_E1 (l : ListBlank (Fin 2)) (rs : List (Fin 2)) :
    (∃ K, stepBoxN K 4 l (1 :: rs) = none) ∨
    (∃ K r', stepBoxN K 4 l (1 :: rs) = some (4, l.tail, l.head :: 0 :: r')) := by
  rcases rs with _ | ⟨b1, rs1⟩
  · exact Or.inl ⟨1, rfl⟩
  · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    rcases hb1 with rfl | rfl
    · rcases rs1 with _ | ⟨b2, u⟩
      · exact Or.inl ⟨2, rfl⟩
      · have hb2 : b2 = 0 ∨ b2 = 1 := by omega
        rcases hb2 with rfl | rfl
        · exact pop_from_E00 l u
        · have h4 : stepBoxN 4 4 l (1 :: 0 :: 1 :: u) = some (4, l, 1 :: 0 :: 0 :: u) := by
            simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
          rcases pop_from_E00 l u with ⟨K1, hK1⟩ | ⟨K1, r', hK1⟩
          · exact Or.inl ⟨4 + K1, stepBox_some_trans h4 hK1⟩
          · exact Or.inr ⟨4 + K1, r', stepBox_some_trans h4 hK1⟩
    · have h_in : stepBoxN 1 4 l (1 :: 1 :: rs1) = some (3, ListBlank.cons 1 l, 1 :: rs1) := by
        simp [stepBoxN, stepBox, target_tm]
      have hsnd := runD_sound_aux (1 :: rs1).length (1 :: rs1) rfl (by simp) (ListBlank.cons 1 l)
      rcases hd : runD (1 :: rs1) with _ | ⟨qd, rt⟩
      · rw [hd] at hsnd; obtain ⟨K1, hK1⟩ := hsnd
        exact Or.inl ⟨1 + K1, stepBox_some_trans h_in hK1⟩
      · rw [hd] at hsnd; obtain ⟨K1, hK1⟩ := hsnd
        obtain rfl := runD_one_qd2 hd
        have hout : stepBoxN 2 2 (ListBlank.cons 1 l) (1 :: rt) =
            some (4, l.tail, l.head :: 0 :: 0 :: rt) := by
          simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
        exact Or.inr ⟨1 + (K1 + 2), 0 :: rt,
          stepBox_some_trans h_in (stepBox_some_trans hK1 hout)⟩

private theorem pop_q134 (q : Fin 6) (hq : q = 1 ∨ q = 3 ∨ q = 4)
    (l : ListBlank (Fin 2)) {r : List (Fin 2)} (hr : r ≠ []) :
    (∃ K, stepBoxN K q l r = none) ∨
    (∃ K q' r', (q' = 1 ∨ q' = 3 ∨ q' = 4) ∧ r' ≠ [] ∧
      (stepBoxN K q l r = some (q', l.tail, r') ∨
       stepBoxN K q l r = some (q', l.tail.tail, r'))) := by
  rcases hq with rfl | rfl | rfl
  · rcases r with _ | ⟨b, rs⟩
    · exact absurd rfl hr
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl
      · have h1 : stepBoxN 1 1 l (0 :: rs) = some (2, l.tail, l.head :: 1 :: rs) := by
          simp [stepBoxN, stepBox, target_tm]
        have hlh : l.head = 0 ∨ l.head = 1 := by omega
        rcases hlh with hl0 | hl1
        · rw [hl0] at h1
          rcases rs with _ | ⟨b2, rs2⟩
          · have h3 : stepBoxN 2 2 l.tail [0, 1] = none := by
              simp [stepBoxN, stepBox, target_tm]
            exact Or.inl ⟨1 + 2, stepBox_some_trans h1 h3⟩
          · let l2 := ListBlank.cons 0 (ListBlank.cons 0 l.tail)
            have h2 : stepBoxN 2 2 l.tail (0 :: 1 :: b2 :: rs2) = some (3, l2, b2 :: rs2) := by
              simp [l2, stepBoxN, stepBox, target_tm]
            have hsnd := runD_sound_aux (b2 :: rs2).length (b2 :: rs2) rfl (by simp) l2
            rcases hd : runD (b2 :: rs2) with _ | ⟨qd, rt⟩
            · rw [hd] at hsnd; obtain ⟨K1, hK1⟩ := hsnd
              exact Or.inl ⟨1 + (2 + K1), stepBox_some_trans h1 (stepBox_some_trans h2 hK1)⟩
            · rw [hd] at hsnd; obtain ⟨K1, hK1⟩ := hsnd
              obtain ⟨_, hsh⟩ := runD_spec (b2 :: rs2) hd
              rcases hsh with ⟨rfl, _⟩ | ⟨rfl, w, rfl⟩
              · have hout : stepBoxN 2 1 l2 (1 :: rt) = some (1, l.tail, 0 :: 1 :: 0 :: rt) := by
                  simp [l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                exact Or.inr ⟨1 + (2 + (K1 + 2)), 1, 0 :: 1 :: 0 :: rt, Or.inl rfl, by simp,
                  Or.inl (stepBox_some_trans h1 (stepBox_some_trans h2 (stepBox_some_trans hK1 hout)))⟩
              · have hout : stepBoxN 8 2 l2 (1 :: 1 :: w) = some (1, l.tail, 0 :: 1 :: 0 :: 0 :: w) := by
                  simp [l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                exact Or.inr ⟨1 + (2 + (K1 + 8)), 1, 0 :: 1 :: 0 :: 0 :: w, Or.inl rfl, by simp,
                  Or.inl (stepBox_some_trans h1 (stepBox_some_trans h2 (stepBox_some_trans hK1 hout)))⟩
        · rw [hl1] at h1
          have h2 : stepBoxN 1 2 l.tail (1 :: 1 :: rs) =
              some (1, l.tail.tail, l.tail.head :: 0 :: 1 :: rs) := by
            simp [stepBoxN, stepBox, target_tm]
          exact Or.inr ⟨1 + 1, 1, l.tail.head :: 0 :: 1 :: rs, Or.inl rfl, by simp,
            Or.inr (stepBox_some_trans h1 h2)⟩
      · have h1 : stepBoxN 1 1 l (1 :: rs) = some (4, l.tail, l.head :: 0 :: rs) := by
          simp [stepBoxN, stepBox, target_tm]
        exact Or.inr ⟨1, 4, l.head :: 0 :: rs, Or.inr (Or.inr rfl), by simp, Or.inl h1⟩
  · rcases pop_q3 l hr with hnone | ⟨K1, q', r', hq', hr', hK1⟩
    · exact Or.inl hnone
    · refine Or.inr ⟨K1, q', r', ?_, hr', Or.inl hK1⟩
      rcases hq' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · rcases r with _ | ⟨b, rs⟩
    · exact absurd rfl hr
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl
      · have h1 : stepBoxN 1 4 l (0 :: rs) = some (1, l.tail, l.head :: 1 :: rs) := by
          simp [stepBoxN, stepBox, target_tm]
        exact Or.inr ⟨1, 1, l.head :: 1 :: rs, Or.inl rfl, by simp, Or.inl h1⟩
      · rcases pop_from_E1 l rs with hnone | ⟨K1, r', hK1⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨K1, 4, l.head :: 0 :: r', Or.inr (Or.inr rfl), by simp, Or.inl hK1⟩

private theorem default_q134_terminates (q : Fin 6) (hq : q = 1 ∨ q = 3 ∨ q = 4)
    {r : List (Fin 2)} (hr : r ≠ []) :
    ∃ K, stepBoxN K q default r = none := by
  have h10 : ∀ rs : List (Fin 2), ∃ K, stepBoxN K 1 default (0 :: rs) = none := by
    intro rs
    rcases rs with _ | ⟨b2, rs2⟩
    · exact ⟨3, by simp [stepBoxN, stepBox, target_tm, ListBlank.head_default_fin,
        ListBlank.tail_default, ListBlank.cons_zero_default]⟩
    · have h_to3 : stepBoxN 3 1 default (0 :: b2 :: rs2) = some (3, default, b2 :: rs2) := by
        simp [stepBoxN, stepBox, target_tm, ListBlank.head_default_fin,
          ListBlank.tail_default, ListBlank.cons_zero_default]
      obtain ⟨N, hN⟩ := iterD_terminates (b2 :: rs2)
      obtain ⟨K2, hK2⟩ := iterD_sound N (b2 :: rs2) hN
      exact ⟨3 + K2, stepBox_some_trans h_to3 hK2⟩
  rcases hq with rfl | rfl | rfl
  · rcases r with _ | ⟨b, rs⟩
    · exact absurd rfl hr
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl
      · exact h10 rs
      · have h2 : stepBoxN 2 1 default (1 :: rs) = some (1, default, 0 :: 1 :: 0 :: rs) := by
          simp [stepBoxN, stepBox, target_tm, ListBlank.head_default_fin, ListBlank.tail_default]
        obtain ⟨K1, hK1⟩ := h10 (1 :: 0 :: rs)
        exact ⟨2 + K1, stepBox_some_trans h2 hK1⟩
  · obtain ⟨N, hN⟩ := iterD_terminates r
    exact iterD_sound N r hN
  · rcases r with _ | ⟨b, rs⟩
    · exact absurd rfl hr
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl
      · have h1 : stepBoxN 1 4 default (0 :: rs) = some (1, default, 0 :: 1 :: rs) := by
          simp [stepBoxN, stepBox, target_tm, ListBlank.head_default_fin, ListBlank.tail_default]
        obtain ⟨K1, hK1⟩ := h10 (1 :: rs)
        exact ⟨1 + K1, stepBox_some_trans h1 hK1⟩
      · rcases pop_from_E1 default rs with hnone | ⟨K1, r', hK1⟩
        · exact hnone
        · simp only [ListBlank.head_default_fin, ListBlank.tail_default] at hK1
          have h2 : stepBoxN 1 4 default (0 :: 0 :: r') = some (1, default, 0 :: 1 :: 0 :: r') := by
            simp [stepBoxN, stepBox, target_tm, ListBlank.head_default_fin, ListBlank.tail_default]
          obtain ⟨K2, hK2⟩ := h10 (1 :: 0 :: r')
          exact ⟨K1 + (1 + K2), stepBox_some_trans hK1 (stepBox_some_trans h2 hK2)⟩

private theorem peel_l_to_frontier : ∀ (n : ℕ) (xs : List (Fin 2)),
    xs.length = n → ∀ (q : Fin 6), (q = 1 ∨ q = 3 ∨ q = 4) →
    ∀ (r : List (Fin 2)), r ≠ [] →
    ∃ K, stepBoxN K q (ListBlank.append xs default) r = none := by
  intro n
  refine Nat.strongRecOn n (fun n ih xs hlen q hq r hr => ?_)
  rcases xs with _ | ⟨b0, xst⟩
  · simp only [ListBlank.append_nil]
    exact default_q134_terminates q hq hr
  · rcases pop_q134 q hq (ListBlank.append (b0 :: xst) default) hr with
      hnone | ⟨K1, q', r', hq', hr', htail⟩
    · exact hnone
    · rcases htail with ht1 | ht2
      · simp only [ListBlank.append_cons, ListBlank.tail_cons] at ht1
        obtain ⟨K2, hK2⟩ := ih xst.length (by simp at hlen; omega) xst rfl q' hq' r' hr'
        exact ⟨K1 + K2, stepBox_some_trans ht1 hK2⟩
      · rcases xst with _ | ⟨b1, xst2⟩
        · simp only [ListBlank.append_cons, ListBlank.tail_cons, ListBlank.append_nil,
            ListBlank.tail_default] at ht2
          obtain ⟨K2, hK2⟩ := default_q134_terminates q' hq' hr'
          exact ⟨K1 + K2, stepBox_some_trans ht2 hK2⟩
        · simp only [ListBlank.append_cons, ListBlank.tail_cons] at ht2
          obtain ⟨K2, hK2⟩ := ih xst2.length (by simp at hlen; omega) xst2 rfl q' hq' r' hr'
          exact ⟨K1 + K2, stepBox_some_trans ht2 hK2⟩

-- ============================================================================
-- Part C: 2-Mode Outer Segmented System (`.B0`, `.C0`), Bilateral `NoFactor`,
--         `List Tok`-Inductive `[1, 0]` Sweep, and `box_return` Closure
-- ============================================================================

inductive SegMode where
  | B0
  | C0
  deriving DecidableEq

inductive TokKind where
  | z
  | o
  | w10
  | w01
  deriving DecidableEq

abbrev Tok := TokKind × ℕ

abbrev SegState := SegMode × ℕ × List Tok × List Tok

def repWord (w : List (Fin 2)) : ℕ → List (Fin 2) → List (Fin 2)
  | 0, rest => rest
  | k + 1, rest => w ++ repWord w k rest

def tokWord : TokKind → List (Fin 2)
  | .z => [0]
  | .o => [1]
  | .w10 => [1, 0]
  | .w01 => [0, 1]

def expand : List Tok → List (Fin 2)
  | [] => []
  | (k, c) :: xs => repWord (tokWord k) (c + 1) (expand xs)

def tokRunPair (tc : Tok) : List (Fin 2) × ℕ :=
  (tokWord tc.1, tc.2 + 1)

def restoreL (b : ℕ) (initL : List Tok) : List Tok :=
  match b with
  | 0 => initL
  | b' + 1 => initL ++ [(.o, b')]

def splitBotOnes : List Tok → ℕ × List Tok
  | [] => (0, [])
  | [(.o, c)] => (c + 1, [])
  | [x] => (0, [x])
  | x :: y :: xs =>
      let res := splitBotOnes (y :: xs)
      (res.1, x :: res.2)

def mkSegState (m : SegMode) (L R : List Tok) : SegState :=
  let sp := splitBotOnes L
  (m, sp.1, sp.2, R)

def modeOf (s : SegState) : SegMode := s.1

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (s.2.2.1.map tokRunPair), .reg [1] s.2.1]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (s.2.2.2.map tokRunPair)]

def encSegL (s : SegState) : ListBlank (Fin 2) :=
  ListBlank.append (expand (restoreL s.2.1 s.2.2.1)) default

def encSegR (s : SegState) : ListBlank (Fin 2) :=
  ListBlank.append (expand s.2.2.2) default

def modeQ : SegMode → Fin 6
  | .B0 => 1
  | .C0 => 2

def modeSpec : SegMode → SegModeSpec (Fin 2) (Fin 6)
  | .B0 => { q := 1, dir := .mid, vL := .id [], vR := .id [] }
  | .C0 => { q := 2, dir := .mid, vL := .id [], vR := .id [] }

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg modeSpec modeOf encSegL encSegR s

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

def pop : List (Fin 2) → Fin 2 × List (Fin 2)
  | [] => (0, [])
  | b :: xs => (b, xs)

-- 3-state `R`-oblivious DFA `runL` (`NoFactor [1, 1, 1]`) & 2-state `runR` (`NoFactor [1, 1]`)
def stepL (b : Fin 2) (c : Fin 3) : Option (Fin 3) :=
  if b = 0 then some 0
  else if c = 0 then some 1
  else if c = 1 then some 2
  else none

def runL : List (Fin 2) → Option (Fin 3)
  | [] => some 0
  | b :: xs => (runL xs).bind (stepL b)

def validQ (q : Fin 6) (h : Fin 2) (c : Fin 3) : Bool :=
  match q.val with
  | 0 => c.val == 0
  | 1 => h.val == 0 || c.val != 2
  | 2 => true
  | 3 => c.val != 2
  | 4 => h.val == 0 || c.val == 0
  | 5 => c.val != 0
  | _ => false

def InvLCfg (q : Fin 6) (h : Fin 2) (l : List (Fin 2)) : Prop :=
  ∃ c : Fin 3, runL l = some c ∧ validQ q h c = true

def stepR (b : Fin 2) (q : Fin 2) : Option (Fin 2) :=
  if b = 0 then some 0
  else if q = 0 then some 1
  else none

def runR : List (Fin 2) → Option (Fin 2)
  | [] => some 0
  | b :: xs => (runR xs).bind (stepR b)

def ValidRMode : SegMode → List (Fin 2) → Prop
  | .B0, r => runR r = some 0
  | .C0, r => ∃ r', r = 1 :: r' ∧ runR r' = some 0

def ValidSeg (s : SegState) : Prop :=
  InvLCfg (modeQ s.1) 0 (expand (restoreL s.2.1 s.2.2.1)) ∧
    ValidRMode s.1 (expand s.2.2.2)

private abbrev patL : List (Fin 2) := [1, 1, 1]
private abbrev patR : List (Fin 2) := [1, 1]

private def top2MatchL (c : Fin 3) (b0 b1 : Fin 2) : Bool :=
  match c.val with
  | 0 => b0.val == 0
  | 1 => b0.val == 1 && b1.val == 0
  | _ => b0.val == 1 && b1.val == 1

private theorem stepL_top2_and_diff : ∀ (b : Fin 2) (c0 c : Fin 3) (b0 b1 : Fin 2),
    top2MatchL c0 b0 b1 = true → stepL b c0 = some c →
    top2MatchL c b b0 = true ∧ (b ≠ 1 ∨ b0 ≠ 1 ∨ b1 ≠ 1) := by
  decide

private theorem runL_spec : ∀ (l : List (Fin 2)) {c : Fin 3},
    runL l = some c →
    let t := ListBlank.append l default
    NoFactor patL t ∧ top2MatchL c (t.nth 0) (t.nth 1) = true
  | [], c, h => by
      simp only [runL, Option.some.injEq] at h
      subst h
      refine ⟨noFactor_default patL 0 (by decide) (by decide), ?_⟩
      dsimp only [ListBlank.append]
      rw [nth_default, nth_default]
      rfl
  | b :: xs, c, h => by
      simp only [runL] at h
      rcases hxs : runL xs with _ | c0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        obtain ⟨hnf, htop0⟩ := runL_spec xs hxs
        let tx := ListBlank.append xs default
        obtain ⟨htop', hdiff⟩ := stepL_top2_and_diff b c0 c (tx.nth 0) (tx.nth 1) htop0 h
        let t' := b >> tx
        have htop_t' : top2MatchL c (t'.nth 0) (t'.nth 1) = true := by
          simpa [t', nth_cons_zero, nth_cons_one] using htop'
        have hnf' : NoFactor patL t' := by
          rcases hdiff with d0 | d1 | d2
          · exact noFactor_cons_of_nth_ne patL b tx hnf 0 (by decide) (by simpa [t', nth_cons_zero] using d0)
          · exact noFactor_cons_of_nth_ne patL b tx hnf 1 (by decide) (by simpa [t', nth_cons_one] using d1)
          · exact noFactor_cons_of_nth_ne patL b tx hnf 2 (by decide) (by simpa [t', nth_cons_two] using d2)
        exact ⟨hnf', htop_t'⟩

private def top1MatchR (q : Fin 2) (b0 : Fin 2) : Bool :=
  b0.val == q.val

private theorem stepR_top1_and_diff : ∀ (b : Fin 2) (q0 q : Fin 2) (b0 : Fin 2),
    top1MatchR q0 b0 = true → stepR b q0 = some q →
    top1MatchR q b = true ∧ (b ≠ 1 ∨ b0 ≠ 1) := by
  decide

private theorem runR_spec : ∀ (r : List (Fin 2)) {q : Fin 2},
    runR r = some q →
    let t := ListBlank.append r default
    NoFactor patR t ∧ top1MatchR q (t.nth 0) = true
  | [], q, h => by
      simp only [runR, Option.some.injEq] at h
      subst h
      refine ⟨noFactor_default patR 0 (by decide) (by decide), ?_⟩
      dsimp only [ListBlank.append]
      rw [nth_default]
      rfl
  | b :: xs, q, h => by
      simp only [runR] at h
      rcases hxs : runR xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        obtain ⟨hnf, htop0⟩ := runR_spec xs hxs
        let tx := ListBlank.append xs default
        obtain ⟨htop', hdiff⟩ := stepR_top1_and_diff b q0 q (tx.nth 0) htop0 h
        let t' := b >> tx
        have htop_t' : top1MatchR q (t'.nth 0) = true := by
          simpa [t', nth_cons_zero] using htop'
        have hnf' : NoFactor patR t' := by
          rcases hdiff with d0 | d1
          · exact noFactor_cons_of_nth_ne patR b tx hnf 0 (by decide) (by simpa [t', nth_cons_zero] using d0)
          · exact noFactor_cons_of_nth_ne patR b tx hnf 1 (by decide) (by simpa [t', nth_cons_one] using d1)
        exact ⟨hnf', htop_t'⟩

private theorem pow_append_eq_repWord (w : List (Fin 2)) :
    ∀ (m : ℕ) (rest : List (Fin 2)), (w ^ m) ++ rest = repWord w m rest
  | 0, _ => rfl
  | m + 1, rest => by
      rw [Counter.pow_succ_list, List.append_assoc, pow_append_eq_repWord w m rest]
      rfl

private theorem evalSegRegion_wordRun_eq :
    ∀ xs : List Tok, evalSegRegion (.wordRun (xs.map tokRunPair)) = expand xs
  | [] => by simp [evalSegRegion, expand]
  | (k, c) :: xs => by
      simp only [List.map_cons, tokRunPair, evalSegRegion, expand]
      rw [evalSegRegion_wordRun_eq xs, pow_append_eq_repWord]

private theorem repWord_one_eq_pow :
    ∀ b : ℕ, repWord [1] b [] = ([1] : List (Fin 2)) ^ b
  | 0 => rfl
  | b + 1 => by
      simp only [repWord, Counter.pow_succ_list, repWord_one_eq_pow b]

private theorem expand_append_o :
    ∀ (xs : List Tok) (c : ℕ), expand (xs ++ [(.o, c)]) = expand xs ++ ([1] : List (Fin 2)) ^ (c + 1)
  | [], c => by
      simp only [List.nil_append, expand, tokWord, List.nil_append]
      exact repWord_one_eq_pow (c + 1)
  | (k, m) :: xs, c => by
      have h_app : ∀ (w : List (Fin 2)) (n : ℕ) (u v : List (Fin 2)),
          repWord w n (u ++ v) = repWord w n u ++ v := by
        intro w n u v
        induction n with
        | zero => rfl
        | succ n ih => simp only [repWord, ih, List.append_assoc]
      simp only [List.cons_append, expand, expand_append_o xs c, h_app]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encSegL s := by
  rcases s with ⟨_, b, initL, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion, evalSegRegion_wordRun_eq, encSegL, restoreL]
  cases b with
  | zero =>
      change expand initL +> ([] +> default) = expand initL +> default
      rfl
  | succ b' =>
      rw [expand_append_o initL b', append_assoc_blank]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encSegR s := by
  rcases s with ⟨_, _, _, R⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion_wordRun_eq, encSegR]

theorem expand_restoreL_splitBotOnes :
    ∀ L : List Tok, expand (restoreL (splitBotOnes L).1 (splitBotOnes L).2) = expand L
  | [] => rfl
  | [(.z, _)] => rfl
  | [(.o, _)] => rfl
  | [(.w10, _)] => rfl
  | [(.w01, _)] => rfl
  | x :: y :: xs => by
      have ih := expand_restoreL_splitBotOnes (y :: xs)
      simp only [splitBotOnes]
      cases hb : (splitBotOnes (y :: xs)).1 with
      | zero =>
          rw [hb] at ih
          simp only [restoreL] at ih ⊢
          simp only [expand, ih]
      | succ b' =>
          rw [hb] at ih
          simp only [restoreL, List.cons_append] at ih ⊢
          simp only [expand, ih]

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  refine isNowhereDenseHalf_of_family evalSegmentedHalf_segsL
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegL patL ?_)
  rintro ⟨_, b, initL, _⟩ ⟨⟨c, hL, _⟩, _⟩
  exact (runL_spec (expand (restoreL b initL)) hL).1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  refine isNowhereDenseHalf_of_family evalSegmentedHalf_segsR
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegR patR ?_)
  rintro ⟨m, _, _, R⟩ ⟨_, hR⟩
  cases m with
  | B0 => exact (runR_spec (expand R) hR).1
  | C0 =>
      obtain ⟨r', hr', hR0⟩ := hR
      have hR1 : runR (expand R) = some 1 := by simp [hr', runR, hR0, stepR]
      exact (runR_spec (expand R) hR1).1

def pushMerge (k : TokKind) (c : ℕ) : List Tok → List Tok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
      if k = k0 then (k0, c + 1 + c0) :: xs
      else (k, c) :: (k0, c0) :: xs

def toToksL : List (Fin 2) → List Tok
  | [] => []
  | [b] => [((if b = 1 then .o else .z), 0)]
  | b0 :: b1 :: xs =>
      if b0 = 1 ∧ b1 = 0 then pushMerge .w10 0 (toToksL xs)
      else pushMerge (if b0 = 1 then .o else .z) 0 (toToksL (b1 :: xs))

def toToksR01 : List (Fin 2) → List Tok
  | [] => []
  | [b] => [((if b = 1 then .o else .z), 0)]
  | b0 :: b1 :: xs =>
      if b0 = 0 ∧ b1 = 1 then pushMerge .w01 0 (toToksR01 xs)
      else pushMerge (if b0 = 1 then .o else .z) 0 (toToksR01 (b1 :: xs))

def sweepB0Go : List Tok → ℕ → List Tok → ℕ × List Tok × List Tok
  | [], acc, R => (acc, [], R)
  | (.w10, c) :: Lt, acc, R =>
      sweepB0Go Lt (acc + 2 * (c + 1)) (pushMerge .w01 c R)
  | tc :: Lt, acc, R => (acc, tc :: Lt, R)

private theorem repWord_add (w : List (Fin 2)) : ∀ (a b : ℕ) (rest : List (Fin 2)),
    repWord w (a + b) rest = repWord w a (repWord w b rest)
  | 0, _, _ => by simp [repWord]
  | a + 1, b, rest => by
      simp only [Nat.succ_add, repWord, repWord_add w a b rest]

private theorem repWord_snoc (w : List (Fin 2)) (k : ℕ) (rest : List (Fin 2)) :
    repWord w k (w ++ rest) = repWord w (k + 1) rest := by
  simpa [repWord] using (repWord_add w k 1 rest).symm

@[simp]
private theorem expand_pushMerge (k : TokKind) (c : ℕ) (xs : List Tok) :
    expand (pushMerge k c xs) = repWord (tokWord k) (c + 1) (expand xs) := by
  rcases xs with _ | ⟨⟨k0, c0⟩, xs'⟩
  · rfl
  · simp only [pushMerge]
    split_ifs with h
    · subst h
      simp only [expand]
      rw [show c + 1 + c0 + 1 = (c + 1) + (c0 + 1) by omega, repWord_add]
    · rfl

@[simp]
private theorem expand_toToksL : ∀ l : List (Fin 2), expand (toToksL l) = l
  | [] => rfl
  | [b] => by
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> rfl
  | b0 :: b1 :: xs => by
      simp only [toToksL]
      by_cases h10 : b0 = 1 ∧ b1 = 0
      · rw [if_pos h10]
        rcases h10 with ⟨rfl, rfl⟩
        simp [expand_pushMerge, tokWord, repWord, expand_toToksL xs]
      · rw [if_neg h10]
        have hb0 : b0 = 0 ∨ b0 = 1 := by omega
        rcases hb0 with rfl | rfl <;>
          simp [expand_pushMerge, tokWord, repWord, expand_toToksL (b1 :: xs)]

@[simp]
private theorem expand_toToksR01 : ∀ r : List (Fin 2), expand (toToksR01 r) = r
  | [] => rfl
  | [b] => by
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> rfl
  | b0 :: b1 :: xs => by
      simp only [toToksR01]
      by_cases h01 : b0 = 0 ∧ b1 = 1
      · rw [if_pos h01]
        rcases h01 with ⟨rfl, rfl⟩
        simp [expand_pushMerge, tokWord, repWord, expand_toToksR01 xs]
      · rw [if_neg h01]
        have hb0 : b0 = 0 ∨ b0 = 1 := by omega
        rcases hb0 with rfl | rfl <;>
          simp [expand_pushMerge, tokWord, repWord, expand_toToksR01 (b1 :: xs)]

private theorem evalCfg_mkSegState (m : SegMode) (L R : List Tok) :
    evalCfg (mkSegState m L R) = mkCfg (modeQ m) 0 (expand L) (expand R) := by
  cases m <;>
    simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, mkSegState,
      encSegL, encSegR, expand_restoreL_splitBotOnes, applyView, mkCfg, modeQ]

private theorem evalCfg_eq_mkCfg (m : SegMode) (b : ℕ) (initL R : List Tok) :
    evalCfg (m, b, initL, R) = mkCfg (modeQ m) 0 (expand (restoreL b initL)) (expand R) := by
  cases m <;>
    simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, encSegL, encSegR,
      applyView, mkCfg, modeQ]

private theorem append_eq_cons_pop (xs : List (Fin 2)) :
    ListBlank.append xs default =
      ListBlank.cons (pop xs).1 (ListBlank.append (pop xs).2 default) := by
  cases xs with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons _ _ => rfl

private theorem step_mkCfg_right {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (pop r).1 (b :: l) (pop r).2) := by
  unfold mkCfg
  rw [append_eq_cons_pop r]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_left {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (pop l).1 (pop l).2 (b :: r)) := by
  unfold mkCfg
  rw [append_eq_cons_pop l]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_none {q : Fin 6} {h : Fin 2}
    (hM : target_tm q h = none) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = none := by
  simp [mkCfg, step, hM]

private theorem reachesIn_trans_eq {n m k : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : ReachesIn target_tm n c₁ c₂) (h₂ : ReachesIn target_tm m c₂ c₃)
    (hk : n + m = k) : ReachesIn target_tm k c₁ c₃ :=
  hk ▸ ReachesIn.trans h₁ h₂

-- Universal 1-micro-step `InvLCfg` preservation (`R`-oblivious!)
private theorem dfa_right_ok : ∀ (q : Fin 6) (h nh : Fin 2) (c : Fin 3),
    (match target_tm q h with
     | some (some nq, Stmt.write w Dir.right) =>
       if validQ q h c then
         match stepL w c with
         | some nc => validQ nq nh nc
         | none => false
       else true
     | _ => true) = true := by
  decide

private theorem dfa_left_ok : ∀ (q : Fin 6) (h nh : Fin 2) (c0 : Fin 3),
    (match target_tm q h with
     | some (some nq, Stmt.write _ Dir.left) =>
       match stepL nh c0 with
       | some c => if validQ q h c then validQ nq nh c0 else true
       | none => true
     | _ => true) = true := by
  decide

private theorem runL_pop (l : List (Fin 2)) {c : Fin 3} (h : runL l = some c) :
    ∃ c0 : Fin 3, runL (pop l).2 = some c0 ∧ stepL (pop l).1 c0 = some c := by
  cases l with
  | nil =>
      simp only [runL, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, rfl⟩
  | cons b xs =>
      simp only [runL, pop] at h ⊢
      rcases hxs : runL xs with _ | c0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        exact ⟨c0, rfl, h⟩

private theorem invL_step_right {q nq : Fin 6} {h w : Fin 2}
    (hM : target_tm q h = some (some nq, Stmt.write w Dir.right))
    {l : List (Fin 2)} (nh : Fin 2) (hv : InvLCfg q h l) :
    InvLCfg nq nh (w :: l) := by
  obtain ⟨c, hL, hval⟩ := hv
  have hchk := dfa_right_ok q h nh c
  simp only [hM, hval, ↓reduceIte] at hchk
  rcases hst : stepL w c with _ | nc
  · rw [hst] at hchk; nomatch hchk
  · rw [hst] at hchk
    exact ⟨nc, by simp [runL, hL, hst], hchk⟩

private theorem invL_step_left {q nq : Fin 6} {h w : Fin 2}
    (hM : target_tm q h = some (some nq, Stmt.write w Dir.left))
    {l : List (Fin 2)} (hv : InvLCfg q h l) :
    InvLCfg nq (pop l).1 (pop l).2 := by
  obtain ⟨c, hL, hval⟩ := hv
  obtain ⟨c0, hL0, hst⟩ := runL_pop l hL
  have hchk := dfa_left_ok q h (pop l).1 c0
  simp only [hM, hst, hval, ↓reduceIte] at hchk
  exact ⟨c0, hL0, hchk⟩

-- Inductive `[1, 0]` -> `[0, 1]` sweep in `.B0` (`List Tok` induction)
private theorem reach_B0_w10_one (l r : List (Fin 2)) :
    ReachesIn target_tm 2 (mkCfg 1 0 (1 :: 0 :: l) r) (mkCfg 1 0 l (0 :: 1 :: r)) := by
  have s1 := step_mkCfg_left (q := 1) (q' := 2) (h := 0) (b := 1) rfl (1 :: 0 :: l) r
  have s2 := step_mkCfg_left (q := 2) (q' := 1) (h := 1) (b := 0) rfl (0 :: l) (1 :: r)
  simp only [pop] at s1 s2
  exact ReachesIn.step_left s1 (ReachesIn.step_left s2 (ReachesIn.zero target_tm _))

private theorem reach_B0_w10_rep : ∀ (n : ℕ) (l r : List (Fin 2)),
    ReachesIn target_tm (2 * n)
      (mkCfg 1 0 (repWord [1, 0] n l) r)
      (mkCfg 1 0 l (repWord [0, 1] n r))
  | 0, _, _ => ReachesIn.zero target_tm _
  | n + 1, l, r => by
      simp only [repWord, List.cons_append, List.nil_append]
      have h1 := reach_B0_w10_one (repWord [1, 0] n l) r
      have hih := reach_B0_w10_rep n l (0 :: 1 :: r)
      have hsn : repWord [0, 1] n (0 :: 1 :: r) = 0 :: 1 :: repWord [0, 1] n r := by
        simpa [repWord] using repWord_snoc [0, 1] n r
      rw [hsn] at hih
      exact reachesIn_trans_eq h1 hih (by omega)

private theorem reach_sweepB0Go (L : List Tok) :
    ∀ (acc : ℕ) (R : List Tok) (c0 : Cfg (Fin 2) (Fin 6)),
      ReachesIn target_tm acc c0 (mkCfg 1 0 (expand L) (expand R)) →
      acc ≤ (sweepB0Go L acc R).1 ∧
        ReachesIn target_tm (sweepB0Go L acc R).1 c0
          (mkCfg 1 0 (expand (sweepB0Go L acc R).2.1) (expand (sweepB0Go L acc R).2.2)) := by
  induction L with
  | nil =>
      intro acc _ _ hacc
      exact ⟨Nat.le_refl acc, hacc⟩
  | cons tc Lt ih =>
      intro acc R c0 hacc
      rcases tc with ⟨k, c⟩
      cases k with
      | z => exact ⟨Nat.le_refl acc, hacc⟩
      | o => exact ⟨Nat.le_refl acc, hacc⟩
      | w01 => exact ⟨Nat.le_refl acc, hacc⟩
      | w10 =>
          simp only [sweepB0Go]
          have hs := reach_B0_w10_rep (c + 1) (expand Lt) (expand R)
          have h1 : ReachesIn target_tm (acc + 2 * (c + 1)) c0
              (mkCfg 1 0 (expand Lt) (expand (pushMerge .w01 c R))) := by
            simpa [expand, tokWord, expand_pushMerge] using reachesIn_trans_eq hacc hs rfl
          obtain ⟨hle, hr⟩ := ih (acc + 2 * (c + 1)) (pushMerge .w01 c R) c0 h1
          exact ⟨by omega, hr⟩

private theorem invL_B0_w10_rep : ∀ (n : ℕ) {l : List (Fin 2)},
    InvLCfg 1 0 (repWord [1, 0] n l) → InvLCfg 1 0 l
  | 0, _, hv => hv
  | n + 1, l, hv => by
      simp only [repWord, List.cons_append, List.nil_append] at hv
      have hv1 := invL_step_left (q := 1) (nq := 2) (h := 0) (w := 1) rfl hv
      simp only [pop] at hv1
      have hv2 := invL_step_left (q := 2) (nq := 1) (h := 1) (w := 0) rfl hv1
      simp only [pop] at hv2
      exact invL_B0_w10_rep n hv2

private theorem runR_rep_w01 : ∀ (n : ℕ) {r : List (Fin 2)},
    runR r = some 0 → runR (repWord [0, 1] n r) = some 0
  | 0, _, hr => hr
  | n + 1, r, hr => by
      have ih := runR_rep_w01 n hr
      simp [repWord, runR, ih, stepR]

private theorem sweepB0Go_valid (L : List Tok) :
    ∀ (acc : ℕ) (R : List Tok),
      InvLCfg 1 0 (expand L) →
      runR (expand R) = some 0 →
      InvLCfg 1 0 (expand (sweepB0Go L acc R).2.1) ∧
        runR (expand (sweepB0Go L acc R).2.2) = some 0 := by
  induction L with
  | nil =>
      intro _ _ hL hR
      exact ⟨hL, hR⟩
  | cons tc Lt ih =>
      intro acc R hL hR
      rcases tc with ⟨k, c⟩
      cases k with
      | z => exact ⟨hL, hR⟩
      | o => exact ⟨hL, hR⟩
      | w01 => exact ⟨hL, hR⟩
      | w10 =>
          simp only [sweepB0Go]
          have hL' : InvLCfg 1 0 (expand Lt) := invL_B0_w10_rep (c + 1) hL
          have hR' : runR (expand (pushMerge .w01 c R)) = some 0 := by
            rw [expand_pushMerge]
            exact runR_rep_w01 (c + 1) hR
          exact ih (acc + 2 * (c + 1)) (pushMerge .w01 c R) hL' hR'

-- Pack `mkCfg 1 0 l []` (with `InvLCfg 1 0 l`) into `.B0` and `mkCfg 2 0 l (1 :: r)` into `.C0`
private theorem pack_B0_nil {l : List (Fin 2)} (hv : InvLCfg 1 0 l) :
    ∃ s', ValidSeg s' ∧ mkCfg 1 0 l [] = evalCfg s' := by
  refine ⟨mkSegState .B0 (toToksL l) [], ?_, ?_⟩
  · simp only [ValidSeg, mkSegState, modeQ, expand_restoreL_splitBotOnes, expand_toToksL,
      ValidRMode, expand, runR]
    exact ⟨hv, trivial⟩
  · simp [evalCfg_mkSegState, modeQ, expand_toToksL, expand]

private theorem pack_C0 {l r : List (Fin 2)} (hv : InvLCfg 2 0 l) (hr : runR r = some 0) :
    ∃ s', ValidSeg s' ∧ mkCfg 2 0 l (1 :: r) = evalCfg s' := by
  let R' := pushMerge .o 0 (toToksR01 r)
  have hR'_exp : expand R' = 1 :: r := by
    simp [R', expand_pushMerge, tokWord, repWord, expand_toToksR01]
  refine ⟨mkSegState .C0 (toToksL l) R', ?_, ?_⟩
  · simp only [ValidSeg, mkSegState, modeQ, expand_restoreL_splitBotOnes, expand_toToksL,
      ValidRMode, hR'_exp]
    exact ⟨hv, r, rfl, hr⟩
  · simp [evalCfg_mkSegState, modeQ, expand_toToksL, hR'_exp]

-- Funnel any `mkCfg nq 0 l []` (`nq ≠ 4`, `InvLCfg nq 0 l`) in `0..3` steps to `.B0`!
private theorem funnel_empty_R (nq : Fin 6) (hnq4 : nq ≠ 4) (l : List (Fin 2))
    (hv : InvLCfg nq 0 l) :
    ∃ n cfg', ReachesIn target_tm n (mkCfg nq 0 l []) cfg' ∧
      ∃ s', ValidSeg s' ∧ cfg' = evalCfg s' := by
  have h0_to_1 : ∀ l0, InvLCfg 0 0 l0 →
      ∃ cfg', ReachesIn target_tm 1 (mkCfg 0 0 l0 []) cfg' ∧
        ∃ s', ValidSeg s' ∧ cfg' = evalCfg s' := by
    intro l0 hv0
    have hv1 := invL_step_right (q := 0) (nq := 1) (h := 0) (w := 1) rfl 0 hv0
    exact ⟨mkCfg 1 0 (1 :: l0) [],
      ReachesIn.step_left (step_mkCfg_right rfl l0 []) (ReachesIn.zero target_tm _),
      pack_B0_nil hv1⟩
  have h2_to_1 : ∀ l2, InvLCfg 2 0 l2 →
      ∃ cfg', ReachesIn target_tm 2 (mkCfg 2 0 l2 []) cfg' ∧
        ∃ s', ValidSeg s' ∧ cfg' = evalCfg s' := by
    intro l2 hv2
    have hv0 := invL_step_right (q := 2) (nq := 0) (h := 0) (w := 0) rfl 0 hv2
    obtain ⟨cfg', hr1, hex⟩ := h0_to_1 (0 :: l2) hv0
    have hs0 : ReachesIn target_tm 1 (mkCfg 2 0 l2 []) (mkCfg 0 0 (0 :: l2) []) :=
      ReachesIn.step_left (step_mkCfg_right rfl l2 []) (ReachesIn.zero target_tm _)
    exact ⟨cfg', reachesIn_trans_eq hs0 hr1 rfl, hex⟩
  have hnq_cases : nq = 0 ∨ nq = 1 ∨ nq = 2 ∨ nq = 3 ∨ nq = 4 ∨ nq = 5 := by omega
  rcases hnq_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨cfg', hr, hex⟩ := h0_to_1 l hv
    exact ⟨1, cfg', hr, hex⟩
  · exact ⟨0, mkCfg 1 0 l [], ReachesIn.zero target_tm _, pack_B0_nil hv⟩
  · obtain ⟨cfg', hr, hex⟩ := h2_to_1 l hv
    exact ⟨2, cfg', hr, hex⟩
  · have hv2 := invL_step_right (q := 3) (nq := 2) (h := 0) (w := 1) rfl 0 hv
    obtain ⟨cfg', hr2, hex⟩ := h2_to_1 (1 :: l) hv2
    have hs0 : ReachesIn target_tm 1 (mkCfg 3 0 l []) (mkCfg 2 0 (1 :: l) []) :=
      ReachesIn.step_left (step_mkCfg_right rfl l []) (ReachesIn.zero target_tm _)
    exact ⟨3, cfg', reachesIn_trans_eq hs0 hr2 rfl, hex⟩
  · exact absurd rfl hnq4
  · have hv2 := invL_step_right (q := 5) (nq := 2) (h := 0) (w := 0) rfl 0 hv
    obtain ⟨cfg', hr2, hex⟩ := h2_to_1 (0 :: l) hv2
    have hs0 : ReachesIn target_tm 1 (mkCfg 5 0 l []) (mkCfg 2 0 (0 :: l) []) :=
      ReachesIn.step_left (step_mkCfg_right rfl l []) (ReachesIn.zero target_tm _)
    exact ⟨3, cfg', reachesIn_trans_eq hs0 hr2 rfl, hex⟩

-- Universal `stepBoxN` -> `ReachesIn` era-return bridge!
private theorem head_append_default (l : List (Fin 2)) :
    (ListBlank.append l default).head = (pop l).1 := by
  cases l with
  | nil => exact ListBlank.head_default_fin
  | cons _ _ => simp [pop, ListBlank.head_cons]

private theorem tail_append_default (l : List (Fin 2)) :
    (ListBlank.append l default).tail = ListBlank.append (pop l).2 default := by
  cases l with
  | nil => exact ListBlank.tail_default
  | cons _ _ => simp [pop, ListBlank.tail_cons]

private theorem right_target_ne_4_aux : ∀ (q : Fin 6) (h : Fin 2),
    (match target_tm q h with
     | some (some nq, Stmt.write _ Dir.right) => nq.val != 4
     | _ => true) = true := by
  decide

private theorem right_target_ne_4 {q nq : Fin 6} {h w : Fin 2}
    (hM : target_tm q h = some (some nq, Stmt.write w Dir.right)) : nq ≠ 4 := by
  have hchk := right_target_ne_4_aux q h
  rw [hM] at hchk
  intro hc; subst hc; nomatch hchk

private theorem target_tm_no_some_none : ∀ (q : Fin 6) (h : Fin 2),
    (match target_tm q h with
     | some (none, _) => false
     | _ => true) = true := by
  decide

private theorem box_return : ∀ (K : ℕ) (q : Fin 6) (h : Fin 2) (l rs : List (Fin 2)),
    stepBoxN K q (ListBlank.append l default) (h :: rs) = none →
    InvLCfg q h l →
    ∃ n cfg', ReachesIn target_tm n (mkCfg q h l rs) cfg' ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
  | 0, _, _, _, _, hK, _ => nomatch hK
  | K + 1, q, h, l, rs, hK, hv => by
      simp only [stepBoxN, stepBox] at hK
      rcases hM : target_tm q h with _ | ⟨nq_opt, stmt⟩
      · exact ⟨0, mkCfg q h l rs, ReachesIn.zero target_tm _,
          Or.inr (by rw [step_mkCfg_none hM]; rfl)⟩
      · rcases nq_opt with _ | nq
        · have hnn := target_tm_no_some_none q h
          rw [hM] at hnn; nomatch hnn
        · rcases stmt with ⟨w, dir⟩
          cases dir with
          | left =>
              rw [hM] at hK
              simp only [head_append_default, tail_append_default] at hK
              have hs1 : ReachesIn target_tm 1 (mkCfg q h l rs)
                  (mkCfg nq (pop l).1 (pop l).2 (w :: rs)) :=
                ReachesIn.step_left (step_mkCfg_left hM l rs) (ReachesIn.zero target_tm _)
              have hv1 := invL_step_left hM hv
              obtain ⟨n2, cfg', hr2, hout⟩ :=
                box_return K nq (pop l).1 (pop l).2 (w :: rs) hK hv1
              exact ⟨1 + n2, cfg', reachesIn_trans_eq hs1 hr2 rfl, hout⟩
          | right =>
              rw [hM] at hK
              rcases rs with _ | ⟨h', rs'⟩
              · -- `rs = []`: right-exit!
                have hs1 : ReachesIn target_tm 1 (mkCfg q h l []) (mkCfg nq 0 (w :: l) []) :=
                  ReachesIn.step_left (step_mkCfg_right hM l []) (ReachesIn.zero target_tm _)
                have hv1 := invL_step_right hM 0 hv
                obtain ⟨n2, cfg', hr2, hex⟩ :=
                  funnel_empty_R nq (right_target_ne_4 hM) (w :: l) hv1
                exact ⟨1 + n2, cfg', reachesIn_trans_eq hs1 hr2 rfl, Or.inl hex⟩
              · -- `rs = h' :: rs'`: stays inside box!
                have hs1 : ReachesIn target_tm 1 (mkCfg q h l (h' :: rs'))
                    (mkCfg nq h' (w :: l) rs') :=
                  ReachesIn.step_left (step_mkCfg_right hM l (h' :: rs')) (ReachesIn.zero target_tm _)
                have hv1 := invL_step_right hM h' hv
                obtain ⟨n2, cfg', hr2, hout⟩ :=
                  box_return K nq h' (w :: l) rs' hK hv1
                exact ⟨1 + n2, cfg', reachesIn_trans_eq hs1 hr2 rfl, hout⟩

def s₀ : SegState := (.B0, 1, [], [])

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h0 : (init [] : Cfg (Fin 2) (Fin 6)) = mkCfg 0 0 [] [] := rfl
  have h1 : evalCfg s₀ = mkCfg 1 0 [1] [] := rfl
  rw [h0, h1]
  exact ReachesIn.to_plus (n := 1) (by omega)
    (ReachesIn.step_left (step_mkCfg_right rfl [] []) (ReachesIn.zero target_tm _))

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, b, initL, R0⟩
  rw [evalCfg_eq_mkCfg m b initL R0]
  rcases hs with ⟨hInvL0, hR0⟩
  cases m with
  | B0 =>
      dsimp only [modeQ, ValidRMode] at hInvL0 hR0 ⊢
      set L0 := restoreL b initL
      obtain ⟨_, hsw⟩ := reach_sweepB0Go L0 0 R0 (mkCfg 1 0 (expand L0) (expand R0))
        (ReachesIn.zero target_tm _)
      obtain ⟨hInvL, hR⟩ := sweepB0Go_valid L0 0 R0 hInvL0 hR0
      set cL := (sweepB0Go L0 0 R0).1
      set l := expand (sweepB0Go L0 0 R0).2.1
      set r := expand (sweepB0Go L0 0 R0).2.2
      -- Take 1 exit step `(1, 0 -> 1LC)` from `mkCfg 1 0 l r`:
      have hs1 : ReachesIn target_tm 1 (mkCfg 1 0 l r) (mkCfg 2 (pop l).1 (pop l).2 (1 :: r)) :=
        ReachesIn.step_left (step_mkCfg_left rfl l r) (ReachesIn.zero target_tm _)
      have hv1 := invL_step_left (q := 1) (nq := 2) (h := 0) (w := 1) rfl hInvL
      by_cases hp0 : (pop l).1 = 0
      · -- Enters `.C0`!
        rw [hp0] at hs1 hv1
        exact ⟨mkCfg 2 0 (pop l).2 (1 :: r),
          ReachesIn.to_plus (n := cL + 1) (by omega) (reachesIn_trans_eq hsw hs1 rfl),
          Or.inl (pack_C0 hv1 hR)⟩
      · -- `(pop l).1 = 1`: 1 more step `(2, 1 -> 0LB)` enters `q = 1` box!
        have hp1 : (pop l).1 = 1 := by omega
        rw [hp1] at hs1 hv1
        have hs2 : ReachesIn target_tm 1 (mkCfg 2 1 (pop l).2 (1 :: r))
            (mkCfg 1 (pop (pop l).2).1 (pop (pop l).2).2 (0 :: 1 :: r)) :=
          ReachesIn.step_left (step_mkCfg_left rfl (pop l).2 (1 :: r)) (ReachesIn.zero target_tm _)
        have hv2 := invL_step_left (q := 2) (nq := 1) (h := 1) (w := 0) rfl hv1
        set l2 := (pop (pop l).2).2
        set h2 := (pop (pop l).2).1
        obtain ⟨K, hK⟩ := peel_l_to_frontier l2.length l2 rfl 1 (Or.inl rfl)
          (h2 :: 0 :: 1 :: r) (by simp)
        obtain ⟨nb, cfg', hbox, hout⟩ := box_return K 1 h2 l2 (0 :: 1 :: r) hK hv2
        exact ⟨cfg', ReachesIn.to_plus (n := (cL + (1 + 1)) + nb) (by omega)
          (ReachesIn.trans (ReachesIn.trans hsw (ReachesIn.trans hs1 hs2)) hbox), hout⟩
  | C0 =>
      dsimp only [modeQ, ValidRMode] at hInvL0 hR0 ⊢
      set l := expand (restoreL b initL)
      obtain ⟨r', hr_eq, _⟩ := hR0
      rw [hr_eq]
      -- Step 1: `(2, 0 -> 0RA)` from `mkCfg 2 0 l (1 :: r')` -> `mkCfg 0 1 (0 :: l) r'`
      have hs1 : ReachesIn target_tm 1 (mkCfg 2 0 l (1 :: r')) (mkCfg 0 1 (0 :: l) r') :=
        ReachesIn.step_left (step_mkCfg_right rfl l (1 :: r')) (ReachesIn.zero target_tm _)
      have hv1 := invL_step_right (q := 2) (nq := 0) (h := 0) (w := 0) rfl 1 hInvL0
      rcases r' with _ | ⟨h2, rs2⟩
      · -- `r' = []`: `(0, 1 -> 0RD)` reaches `mkCfg 3 0 (0 :: 0 :: l) []`, funnels in 3 steps to `.B0`!
        have hs2 : ReachesIn target_tm 1 (mkCfg 0 1 (0 :: l) []) (mkCfg 3 0 (0 :: 0 :: l) []) :=
          ReachesIn.step_left (step_mkCfg_right rfl (0 :: l) []) (ReachesIn.zero target_tm _)
        have hv2 := invL_step_right (q := 0) (nq := 3) (h := 1) (w := 0) rfl 0 hv1
        obtain ⟨nf, cfg', hfun, hex⟩ := funnel_empty_R 3 (by decide) (0 :: 0 :: l) hv2
        exact ⟨cfg', ReachesIn.to_plus (n := 2 + nf) (by omega)
          (reachesIn_trans_eq (reachesIn_trans_eq hs1 hs2 rfl) hfun (by omega)), Or.inl hex⟩
      · -- `r' = h2 :: rs2`: `(0, 1 -> 0RD)` enters `q = 3` box `mkCfg 3 h2 (0 :: 0 :: l) rs2`!
        have hs2 : ReachesIn target_tm 1 (mkCfg 0 1 (0 :: l) (h2 :: rs2))
            (mkCfg 3 h2 (0 :: 0 :: l) rs2) :=
          ReachesIn.step_left (step_mkCfg_right rfl (0 :: l) (h2 :: rs2)) (ReachesIn.zero target_tm _)
        have hv2 := invL_step_right (q := 0) (nq := 3) (h := 1) (w := 0) rfl h2 hv1
        obtain ⟨K, hK⟩ := peel_l_to_frontier (0 :: 0 :: l).length (0 :: 0 :: l) rfl 3
          (Or.inr (Or.inl rfl)) (h2 :: rs2) (by simp)
        obtain ⟨nb, cfg', hbox, hout⟩ := box_return K 3 h2 (0 :: 0 :: l) rs2 hK hv2
        exact ⟨cfg', ReachesIn.to_plus (n := 2 + nb) (by omega)
          (reachesIn_trans_eq (reachesIn_trans_eq hs1 hs2 rfl) hbox (by omega)), hout⟩

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem is_segmented_cryptid_tm : IsSegmentedCryptid target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_modeSpec ValidSeg modeOf segsL segsR encSegL encSegR evalCfg
    [.B0, .C0]
    (by decide) (by decide) (fun m => by cases m <;> simp)
    modeSpec (fun m => by cases m <;> decide) (fun m => by cases m <;> decide)
    (fun s _ => evalSegmentedHalf_segsL s)
    (fun s _ => evalSegmentedHalf_segsR s)
    (fun _ _ => rfl)
    (fun _ _ => ⟨Nat.le_succ 2, Nat.le_add_left 1 2⟩)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    s₀
    ⟨⟨1, rfl, rfl⟩, rfl⟩
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH
