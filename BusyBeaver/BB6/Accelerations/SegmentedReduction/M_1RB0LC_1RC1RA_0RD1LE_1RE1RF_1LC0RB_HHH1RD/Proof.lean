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
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.WordRunStack`
and defines `target_tm` for `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open BusyBeaver.WordRunStack

inductive SegMode where
  | MidE
  | SweepA
  | FwdD
  deriving DecidableEq

inductive TokL where
  | U1
  | U01
  | U001
  deriving DecidableEq

inductive TokR where
  | W1
  | W01
  | W001
  deriving DecidableEq

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .U1 => [1]
    | .U01 => [0, 1]
    | .U001 => [0, 0, 1]
  stride
    | .U1 => 1
    | .U01 => 1
    | .U001 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W1 => [1]
    | .W01 => [0, 1]
    | .W001 => [0, 0, 1]
  stride
    | .W1 => 1
    | .W01 => 1
    | .W001 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev SegState := SegMode × List (TokL × ℕ) × List (TokR × ℕ)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def qMode : SegMode → Fin 6
  | .MidE => 4
  | .SweepA => 0
  | .FwdD => 3

def vL : SegMode → HalfTapeView (Fin 2)
  | _ => .id []

def vR : SegMode → HalfTapeView (Fin 2)
  | .MidE => .id [0]
  | .SweepA => .id []
  | .FwdD => .id []

abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

def evalSeg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  (applyView (vL s.1) (eL s.2.1)) {{qMode s.1}}> (applyView (vR s.1) (eR s.2.2))

def HeadNotW001 : List (TokR × ℕ) → Prop
  | (.W001, _) :: _ => False
  | _ => True

def NoW1BeforeW001 : List (TokR × ℕ) → Prop
  | [] => True
  | (.W1, _) :: rest => HeadNotW001 rest ∧ NoW1BeforeW001 rest
  | _ :: rest => NoW1BeforeW001 rest

def HeadIsU1 : List (TokL × ℕ) → Prop
  | (.U1, _) :: _ => True
  | _ => False

def HeadIsU1Succ : List (TokL × ℕ) → Prop
  | (.U1, _ + 1) :: _ => True
  | _ => False

def SweepAU01Ok : List (TokL × ℕ) → Prop
  | (.U01, 0) :: (.U1, _) :: _ => True
  | (.U01, _) :: _ => False
  | _ => True

def IsW1ZeroW01 : List (TokR × ℕ) → Prop
  | (.W1, 0) :: (.W01, _) :: _ => True
  | _ => False

def FwdDW01Guard (L : List (TokL × ℕ)) : List (TokR × ℕ) → Prop
  | (.W01, _) :: _ => HeadIsU1 L
  | _ => True

def MidETailGuard (L : List (TokL × ℕ)) (dR : ℕ) : List (TokR × ℕ) → Prop
  | (.W001, _) :: _ => dR = 0 ∧ HeadIsU1Succ L
  | _ => True

def ValidMode : SegMode → List (TokL × ℕ) → List (TokR × ℕ) → Prop
  | .SweepA, (.U1, dL) :: lr, R =>
      dL % 2 = 0 ∧ NoW1BeforeW001 R ∧ (dL = 0 → IsW1ZeroW01 R → SweepAU01Ok lr)
  | .SweepA, _, _ => False
  | .FwdD, L, R =>
      HeadNotW001 R ∧ NoW1BeforeW001 R ∧ FwdDW01Guard L R
  | .MidE, _, [] => True
  | .MidE, L, (.W1, dR) :: rr =>
      NoW1BeforeW001 rr ∧ MidETailGuard L dR rr
  | .MidE, _, _ => False

def ValidSeg (s : SegState) : Prop :=
  MergedRunFrames specL s.2.1 ∧ MergedRunFrames specR s.2.2 ∧ ValidMode s.1 s.2.1 s.2.2

private theorem encHalf_cons {Γ Tok : Type*} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ)
    (t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) :
    encHalf spec regs ((t, d) :: rest) =
      ((spec.word t) ^ (spec.stride t * d + spec.offset t)) +> encHalf spec regs rest := rfl

private theorem list_pow_split {Γ : Type*} (w : List Γ) (a b : ℕ) :
    w ^ (a + b) = w ^ a ++ w ^ b := by
  change
    (List.replicate (a + b) w).flatten =
      (List.replicate a w).flatten ++ (List.replicate b w).flatten
  rw [List.replicate_add, List.flatten_append]

private theorem list_pow_mul {Γ : Type*} (w : List Γ) (a : ℕ) :
    ∀ k : ℕ, (w ^ a) ^ k = w ^ (a * k)
  | 0 => by simp
  | k + 1 => by
      rw [Counter.pow_succ_list, list_pow_mul w a k,
        show a * (k + 1) = a + a * k by ring, list_pow_split]

def pushRun {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

private theorem encHalf_pushRun {Γ Tok : Type*} [Inhabited Γ] [DecidableEq Tok] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) {t : Tok}
    (hs : spec.stride t = 1) (ho : spec.offset t = 1)
    (regs : Fin numRegs → ℕ) (k : ℕ) (xs : List (Tok × ℕ)) :
    encHalf spec regs (pushRun t k xs) =
      ((spec.word t) ^ (k + 1)) +> encHalf spec regs xs := by
  cases xs with
  | nil => rw [pushRun, encHalf_cons, hs, ho, Nat.one_mul]
  | cons f rest =>
      rcases f with ⟨t', d⟩
      dsimp only [pushRun]
      split_ifs with h
      · subst h
        rw [encHalf_cons, encHalf_cons, hs, ho, Nat.one_mul, Nat.one_mul,
          show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_split, append_assoc_blank]
      · rw [encHalf_cons, hs, ho, Nat.one_mul]

private theorem mergedRunFrames_tail {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {f : Tok × ℕ} {rest : List (Tok × ℕ)}
    (h : MergedRunFrames spec (f :: rest)) : MergedRunFrames spec rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2.2

private theorem mergedRunFrames_cons_fixed {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {t : Tok} (hs : spec.stride t = 0)
    {xs : List (Tok × ℕ)} (h : MergedRunFrames spec xs) :
    MergedRunFrames spec ((t, 0) :: xs) := by
  cases xs with
  | nil => exact fun _ => rfl
  | cons _ _ => exact ⟨fun _ => rfl, fun h1 => by omega, h⟩

private theorem mergedRunFrames_cons_run {Γ Tok : Type*} {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {t : Tok} (hs : 1 ≤ spec.stride t) (d : ℕ)
    {xs : List (Tok × ℕ)} (hne : ∀ t' d' r', xs = (t', d') :: r' → t ≠ t')
    (h : MergedRunFrames spec xs) :
    MergedRunFrames spec ((t, d) :: xs) := by
  cases xs with
  | nil => exact fun h0 => by omega
  | cons f _ =>
      rcases f with ⟨t', d'⟩
      exact ⟨fun h0 => by omega, fun _ => hne t' d' _ rfl, h⟩

private theorem mergedRunFrames_pushRun {Γ Tok : Type*} [DecidableEq Tok] {numRegs : ℕ}
    {spec : WordStackSpec Γ Tok numRegs} {t : Tok} (hs : 1 ≤ spec.stride t) (k : ℕ)
    {xs : List (Tok × ℕ)} (h : MergedRunFrames spec xs) :
    MergedRunFrames spec (pushRun t k xs) := by
  cases xs with
  | nil => exact fun h0 => by omega
  | cons f rest =>
      rcases f with ⟨t', d⟩
      dsimp only [pushRun]
      split_ifs with heq
      · subst heq
        cases rest with
        | nil => exact fun h0 => by omega
        | cons _ _ => exact ⟨fun h0 => by omega, h.2.1, h.2.2⟩
      · exact ⟨fun h0 => by omega, fun _ heq' => heq heq'.symm, h⟩

private theorem walkWordRightRatio {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} (s a b : ℕ) (q : Λ) (pL u pR v : List Γ)
    (hbody : checkHeadRight false false M s q pL (pR ++ v ^ b) q (pL ++ u ^ a) pR = true) :
    ∀ (k : ℕ) (l r : ListBlank Γ),
      ((pL +> l) {{q}}> (pR +> ((v ^ (b * k)) +> r))) [M]⊢^{s * k}
        ((pL +> ((u ^ (a * k)) +> l)) {{q}}> (pR +> r)) := by
  intro k l r
  rw [← list_pow_mul v b k, ← list_pow_mul u a k]
  exact walkWordRight s q pL (u ^ a) pR (v ^ b) hbody k l r

private theorem walkWordLeftRatio {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ]
    {M : Machine Γ Λ} (s a b : ℕ) (q : Λ) (pL u pR v : List Γ)
    (hbody : checkHeadRight false false M s q (pL ++ u ^ a) pR q pL (pR ++ v ^ b) = true) :
    ∀ (k : ℕ) (l r : ListBlank Γ),
      ((pL +> ((u ^ (a * k)) +> l)) {{q}}> (pR +> r)) [M]⊢^{s * k}
        ((pL +> l) {{q}}> (pR +> ((v ^ (b * k)) +> r))) := by
  intro k l r
  rw [← list_pow_mul u a k, ← list_pow_mul v b k]
  exact walkWordLeft s q pL (u ^ a) pR (v ^ b) hbody k l r

abbrev pushU1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U1 n L
abbrev pushU01 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U01 n L
abbrev pushW1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W1 n R
abbrev pushW01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W01 n R

def peelU01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.U01, d) :: rest

def peelW1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W1, d) :: rest

def peelW01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W01, d) :: rest

def popSweepAL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.U01, d) :: rest => pushU1 0 (peelU01 d rest)
  | (.U001, _) :: rest => pushU01 0 rest
  | (.U1, _) :: rest => rest

def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .SweepA =>
      match s.2.1 with
      | (.U1, dL) :: lr =>
          match s.2.2 with
          | [] => some (.FwdD, (.U01, 0) :: (.U1, dL + 1) :: lr, [])
          | (.W01, dR) :: rr => some (.SweepA, (.U1, dL + 2 * dR + 2) :: lr, rr)
          | (.W001, _) :: rr => some (.SweepA, (.U1, 0) :: (.U01, 0) :: (.U1, dL) :: lr, rr)
          | (.W1, dR) :: rr =>
              match dL with
              | 0 =>
                  match dR with
                  | 0 =>
                      match rr with
                      | [] => some (.MidE, popSweepAL lr, [(.W1, 0)])
                      | (.W01, d₂) :: rr₂ =>
                          let rp := peelW01 d₂ rr₂
                          match lr with
                          | [] => some (.MidE, [(.U1, 0)], (.W1, 0) :: pushW01 0 rp)
                          | (.U001, _) :: lr₂ =>
                              some (.MidE, (.U1, 0) :: pushU01 0 lr₂, (.W1, 0) :: pushW01 0 rp)
                          | (.U01, 0) :: (.U1, d₃) :: lr₃ =>
                              some (.MidE, (.U1, d₃ + 1) :: lr₃, (.W1, 0) :: (.W001, 0) :: rp)
                          | _ => none
                      | _ => none
                  | dR' + 1 =>
                      some (.MidE, popSweepAL lr, (.W1, 0) :: pushW01 0 (peelW1 dR' rr))
              | 1 => none
              | 2 =>
                  let l_new := (.U1, 0) :: pushU01 0 lr
                  match dR with
                  | 0 =>
                      match rr with
                      | [] => some (.SweepA, l_new, [])
                      | (.W01, d₂) :: rr₂ => some (.SweepA, l_new, (.W001, 0) :: peelW01 d₂ rr₂)
                      | _ => none
                  | dR' + 1 => some (.SweepA, l_new, pushW01 0 (peelW1 dR' rr))
              | 3 => none
              | dL4 + 4 =>
                  let l_new := (.U1, 0) :: (.U01, 0) :: (.U1, dL4 + 1) :: lr
                  match dR with
                  | 0 =>
                      match rr with
                      | [] => some (.SweepA, l_new, [])
                      | (.W01, d₂) :: rr₂ => some (.SweepA, l_new, (.W001, 0) :: peelW01 d₂ rr₂)
                      | _ => none
                  | dR' + 1 => some (.SweepA, l_new, pushW01 0 (peelW1 dR' rr))
      | _ => none
  | .FwdD =>
      match s.2.2 with
      | [] => some (.MidE, pushU1 0 s.2.1, [])
      | (.W001, _) :: _ => none
      | (.W1, 0) :: _ => none
      | (.W1, dR' + 1) :: rr =>
          if (dR' + 1) % 2 = 1 then
            some (.FwdD, pushU1 (2 * ((dR' + 1) / 2) + 1) s.2.1, rr)
          else
            some (.FwdD, pushU1 (2 * (dR' / 2) + 1) s.2.1, (.W1, 0) :: rr)
      | (.W01, 0) :: [] => some (.FwdD, pushU01 1 s.2.1, [])
      | (.W01, 0) :: (.W001, _) :: (.W1, d₃) :: rr₃ =>
          some (.FwdD, pushU01 1 s.2.1, (.W1, d₃ + 1) :: rr₃)
      | (.W01, 0) :: (.W001, _) :: _ => none
      | (.W01, 0) :: (.W1, d₂) :: rr₂ =>
          some (.SweepA, (.U1, 0) :: pushU01 0 s.2.1, peelW1 d₂ rr₂)
      | (.W01, 0) :: (.W01, _) :: _ => none
      | (.W01, dR' + 1) :: rr =>
          some (.SweepA, (.U1, 0) :: (.U001, 0) :: s.2.1, peelW01 dR' rr)
  | .MidE =>
      match s.2.1 with
      | (.U1, 0) :: [] => some (.MidE, [], pushW1 1 s.2.2)
      | (.U1, 0) :: (.U001, _) :: lr₂ => some (.MidE, pushU01 0 lr₂, pushW1 1 s.2.2)
      | (.U1, 0) :: (.U01, d₂) :: lr₂ =>
          some (.MidE, pushU1 0 lr₂, pushW1 (2 * d₂ + 1) s.2.2)
      | (.U1, 0) :: (.U1, _) :: _ => none
      | (.U1, dL' + 1) :: lr =>
          match s.2.2 with
          | (.W1, dR) :: rr =>
              let r_tail := peelW1 dR rr
              match dL' with
              | 0 => some (.MidE, lr, (.W1, 0) :: pushW01 0 r_tail)
              | m + 1 =>
                  if (dL' + 1) % 2 = 1 then
                    some (.MidE, lr, (.W1, 0) :: pushW01 (dL' / 2) r_tail)
                  else
                    some (.MidE, (.U1, 0) :: lr, (.W1, 0) :: pushW01 (m / 2) r_tail)
          | [] =>
              match dL' with
              | 0 =>
                  match lr with
                  | [] => some (.SweepA, [(.U1, 0)], [(.W1, 0)])
                  | (.U01, d₂) :: lr₂ =>
                      some (.SweepA, (.U1, 0) :: (.U001, 0) :: peelU01 d₂ lr₂, [(.W1, 0)])
                  | (.U001, _) :: lr₂ =>
                      some (.FwdD, (.U001, 0) :: lr₂, [(.W1, 1)])
                  | (.U1, _) :: _ => none
              | 1 => some (.SweepA, (.U1, 0) :: pushU01 0 lr, [(.W1, 0)])
              | dL3 + 2 => some (.SweepA, (.U1, 0) :: (.U01, 0) :: (.U1, dL3) :: lr, [(.W1, 0)])
          | _ => none
      | L => some (.FwdD, L, pushW1 0 s.2.2)

private theorem chk_eq {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound n q ls rs q' ls' rs' l r hbl hbr hc

private theorem chk {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false false n q q' ls rs ls' rs' l r (fun h => nomatch h) (fun h => nomatch h) h₁ h₂ hc

private theorem chkL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r))
    (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true false n q q' ls rs ls' rs' default r (fun _ => rfl) (fun h => nomatch h) h₁ h₂ hc

private theorem chkR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default))
    (hc : checkHeadRight false true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false true n q q' ls rs ls' rs' l default (fun h => nomatch h) (fun _ => rfl) h₁ h₂ hc

private theorem chkLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default))
    (hc : checkHeadRight true true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true true n q q' ls rs ls' rs' default default (fun _ => rfl) (fun _ => rfl) h₁ h₂ hc

private theorem eL_U1 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U1, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  rw [eL, encHalf_cons, show specL.stride .U1 = 1 from rfl,
    show specL.word .U1 = [1] from rfl, show specL.offset .U1 = 1 from rfl, Nat.one_mul]

private theorem eL_U01 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U01, d) :: L) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  rw [eL, encHalf_cons, show specL.stride .U01 = 1 from rfl,
    show specL.word .U01 = [0, 1] from rfl, show specL.offset .U01 = 1 from rfl, Nat.one_mul]

private theorem eL_U001 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U001, d) :: L) = [0, 0, 1] +> eL L := by
  rw [eL, encHalf_cons, show specL.stride .U001 = 0 from rfl, Nat.zero_mul]; rfl

private theorem eR_W1 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W1, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .W1 = 1 from rfl,
    show specR.word .W1 = [1] from rfl, show specR.offset .W1 = 1 from rfl, Nat.one_mul]

private theorem eR_W01 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W01, d) :: R) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .W01 = 1 from rfl,
    show specR.word .W01 = [0, 1] from rfl, show specR.offset .W01 = 1 from rfl, Nat.one_mul]

private theorem eR_W001 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W001, d) :: R) = [0, 0, 1] +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .W001 = 0 from rfl, Nat.zero_mul]; rfl

private theorem eL_pushU1 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushU1 n L) = (([1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eL_pushU01 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushU01 n L) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eR_pushW1 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW1 n R) = (([1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eR_pushW01 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW01 n R) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eL_u01_peel : ∀ (d : ℕ) (L : List (TokL × ℕ)),
    eL ((.U01, d) :: L) = [0, 1] +> eL (peelU01 d L)
  | 0, L => by rw [eL_U01]; rfl
  | d + 1, L => by
      rw [eL_U01, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [0, 1] +> eL ((.U01, d) :: L); rw [eL_U01]; rfl

private theorem eR_w1_peel : ∀ (d : ℕ) (R : List (TokR × ℕ)),
    eR ((.W1, d) :: R) = [1] +> eR (peelW1 d R)
  | 0, R => by rw [eR_W1]; rfl
  | d + 1, R => by
      rw [eR_W1, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [1] +> eR ((.W1, d) :: R); rw [eR_W1]; rfl

private theorem eR_w01_peel : ∀ (d : ℕ) (R : List (TokR × ℕ)),
    eR ((.W01, d) :: R) = [0, 1] +> eR (peelW01 d R)
  | 0, R => by rw [eR_W01]; rfl
  | d + 1, R => by
      rw [eR_W01, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [0, 1] +> eR ((.W01, d) :: R); rw [eR_W01]; rfl

private theorem head_pushU01_ne_u1 (n : ℕ) :
    ∀ (L : List (TokL × ℕ)) (t : TokL) (d : ℕ) (ls : List (TokL × ℕ)),
      pushU01 n L = (t, d) :: ls → .U1 ≠ t
  | [], _, _, _, h => by injection h with h1 _; injection h1 with h2 _; subst h2; decide
  | (tf, df) :: r, _, _, _, h => by
      change (if tf = .U01 then (.U01, df + n + 1) :: r else (.U01, n) :: (tf, df) :: r) = _ at h
      split at h <;> (injection h with h1 _; injection h1 with h2 _; subst h2; decide)

private theorem head_pushW01_ne_w1 (n : ℕ) :
    ∀ (R : List (TokR × ℕ)) (t : TokR) (d : ℕ) (rs : List (TokR × ℕ)),
      pushW01 n R = (t, d) :: rs → .W1 ≠ t
  | [], _, _, _, h => by injection h with h1 _; injection h1 with h2 _; subst h2; decide
  | (tf, df) :: r, _, _, _, h => by
      change (if tf = .W01 then (.W01, df + n + 1) :: r else (.W01, n) :: (tf, df) :: r) = _ at h
      split at h <;> (injection h with h1 _; injection h1 with h2 _; subst h2; decide)

private theorem mrgL_u1_cons {L : List (TokL × ℕ)} (d : ℕ)
    (hhd : ∀ t d' ls, L = (t, d') :: ls → .U1 ≠ t)
    (h : MergedRunFrames specL L) :
    MergedRunFrames specL ((.U1, d) :: L) :=
  mergedRunFrames_cons_run (by decide) d hhd h

private theorem mrgL_u01_u1 (d : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L)
    (hhd : ∀ t d' ls, L = (t, d') :: ls → .U1 ≠ t) :
    MergedRunFrames specL ((.U01, 0) :: (.U1, d) :: L) :=
  mergedRunFrames_cons_run (by decide) 0 (fun _ _ _ hc => by cases hc; decide)
    (mrgL_u1_cons d hhd h)

private theorem mrgL_u1_u01_u1 (d : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L)
    (hhd : ∀ t d' ls, L = (t, d') :: ls → .U1 ≠ t) :
    MergedRunFrames specL ((.U1, 0) :: (.U01, 0) :: (.U1, d) :: L) :=
  mrgL_u1_cons 0 (fun _ _ _ hc => by cases hc; decide) (mrgL_u01_u1 d h hhd)

private theorem mrgL_u1_pushU01 (n : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL ((.U1, 0) :: pushU01 n L) :=
  mrgL_u1_cons 0 (head_pushU01_ne_u1 n L) (mergedRunFrames_pushRun (by decide) n h)

private theorem mrgR_w1_cons {R : List (TokR × ℕ)} (d : ℕ)
    (hhd : ∀ t d' rs, R = (t, d') :: rs → .W1 ≠ t)
    (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.W1, d) :: R) :=
  mergedRunFrames_cons_run (by decide) d hhd h

private theorem mrgR_w1_pushW01 (n : ℕ) {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.W1, 0) :: pushW01 n R) :=
  mrgR_w1_cons 0 (head_pushW01_ne_w1 n R) (mergedRunFrames_pushRun (by decide) n h)

private theorem mrgL_peelU01 {d₀ : ℕ} {rest : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.U01, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specL (peelU01 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelU01]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons f r => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgR_peelW1 {d₀ : ℕ} {rest : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.W1, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specR (peelW1 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelW1]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons f r => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgR_peelW01 {d₀ : ℕ} {rest : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.W01, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specR (peelW01 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelW01]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons f r => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgL_popSweepAL {dL : ℕ} {lr : List (TokL × ℕ)}
    (hmL : MergedRunFrames specL ((.U1, dL) :: lr)) :
    MergedRunFrames specL (popSweepAL lr) := by
  have hmlr := mergedRunFrames_tail hmL
  cases lr with
  | nil => trivial
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
      | U01 =>
          exact mergedRunFrames_pushRun (t := .U1) (by decide) 0 (mrgL_peelU01 hmlr d)
      | U001 =>
          exact mergedRunFrames_pushRun (t := .U01) (by decide) 0 (mergedRunFrames_tail hmlr)

private theorem eL_popSweepAL {dL : ℕ} {lr : List (TokL × ℕ)}
    (hmL : MergedRunFrames specL ((.U1, dL) :: lr)) :
    (lr = [] ∧ popSweepAL lr = []) ∨
    (∃ rest, eL lr = [0] +> eL rest ∧ popSweepAL lr = rest) := by
  cases lr with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons f r₂ =>
      rcases f with ⟨t, d⟩
      cases t with
      | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
      | U01 =>
          refine Or.inr ⟨pushU1 0 (peelU01 d r₂), ?_, rfl⟩
          rw [eL_u01_peel d r₂, eL_pushU1 0 (peelU01 d r₂)]
          rfl
      | U001 =>
          refine Or.inr ⟨pushU01 0 r₂, ?_, rfl⟩
          rw [eL_U001 d r₂, eL_pushU01 0 r₂]
          rfl

private theorem noW1_tail : ∀ {f : TokR × ℕ} {R : List (TokR × ℕ)},
    NoW1BeforeW001 (f :: R) → NoW1BeforeW001 R
  | (.W1, _), _, h => h.2
  | (.W01, _), _, h => h
  | (.W001, _), _, h => h

private theorem noW1_peelW1 : ∀ {d₀ : ℕ} {rest : List (TokR × ℕ)} (d : ℕ),
    NoW1BeforeW001 ((.W1, d₀) :: rest) → NoW1BeforeW001 (peelW1 d rest)
  | _, _, 0, h => h.2
  | _, _, _ + 1, h => h

private theorem noW1_peelW01 {d₀ : ℕ} {rest : List (TokR × ℕ)} (d : ℕ)
    (h : NoW1BeforeW001 ((.W01, d₀) :: rest)) : NoW1BeforeW001 (peelW01 d rest) := by
  cases d <;> exact h

private theorem noW1_pushW01 (n : ℕ) {R : List (TokR × ℕ)} (h : NoW1BeforeW001 R) :
    NoW1BeforeW001 (pushW01 n R) := by
  cases R with
  | nil => trivial
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> exact h

private theorem headNotW001_pushW01 (n : ℕ) (R : List (TokR × ℕ)) :
    HeadNotW001 (pushW01 n R) := by
  cases R with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem midETailGuard_pushW01 (L : List (TokL × ℕ)) (dR k : ℕ) (R : List (TokR × ℕ)) :
    MidETailGuard L dR (pushW01 k R) := by
  have h := headNotW001_pushW01 k R
  cases hp : pushW01 k R with
  | nil => trivial
  | cons fp _ =>
      rw [hp] at h
      rcases fp with ⟨tp, _⟩
      cases tp with
      | W001 => exact False.elim h
      | W1 | W01 => trivial

private theorem not_isW1ZeroW01_pushW01 (n : ℕ) (R : List (TokR × ℕ)) :
    ¬ IsW1ZeroW01 (pushW01 n R) := by
  cases R with
  | nil => intro h; nomatch h
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> (intro h; nomatch h)

private theorem headIsU1_pushU1 (n : ℕ) (L : List (TokL × ℕ)) :
    HeadIsU1 (pushU1 n L) := by
  cases L with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem midER_pushW1 (n : ℕ) {L L' : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hmid : ValidMode .MidE L R)
    (hnot : ¬ HeadIsU1Succ L) :
    ValidMode .MidE L' (pushW1 n R) := by
  cases R with
  | nil => exact ⟨trivial, trivial⟩
  | cons f rr =>
      rcases f with ⟨t, dR⟩
      cases t with
      | W01 | W001 => exact False.elim hmid
      | W1 =>
          rcases hmid with ⟨hn, htg⟩
          refine ⟨hn, ?_⟩
          cases rr with
          | nil => trivial
          | cons f₂ rr₂ =>
              rcases f₂ with ⟨t₂, _⟩
              cases t₂ with
              | W1 | W01 => trivial
              | W001 => exact False.elim (hnot htg.2)

private theorem fwdDR_pushW1_from_midE {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hnot : ¬ HeadIsU1Succ L)
    (hmid : ValidMode .MidE L R) :
    ValidMode .FwdD L (pushW1 0 R) := by
  cases R with
  | nil => exact ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  | cons f rr =>
      rcases f with ⟨t, dR⟩
      cases t with
      | W01 | W001 => exact False.elim hmid
      | W1 =>
          rcases hmid with ⟨hn, htg⟩
          have hhd : HeadNotW001 rr := by
            cases rr with
            | nil => trivial
            | cons f₂ _ =>
                rcases f₂ with ⟨t₂, _⟩
                cases t₂ with
                | W1 | W01 => trivial
                | W001 => exact False.elim (hnot htg.2)
          exact ⟨trivial, ⟨hhd, hn⟩, trivial⟩

private theorem mrgL_tail_ne_u1 {d₀ : ℕ} {lr : List (TokL × ℕ)}
    (hmL : MergedRunFrames specL ((.U1, d₀) :: lr)) :
    ∀ t d ls, lr = (t, d) :: ls → .U1 ≠ t := by
  intro t d ls hlr heq
  subst hlr; subst heq
  exact hmL.2.1 (by decide) rfl

-- Dynamic word-run sweep lemmas (`walkWordRightRatio` / `walkWordLeftRatio`)
theorem sweepSweepAW01 (dL dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) :
    (evalSeg (.SweepA, (.U1, dL) :: lr, (.W01, dR) :: rr))
      [target_tm]⊢^{2 * (dR + 1)}
    evalSeg (.SweepA, (.U1, dL + 2 * dR + 2) :: lr, rr) := by
  dsimp only [evalSeg, vL, vR, qMode, applyView]
  rw [eL_U1 dL lr, eR_W01 dR rr, eL_U1 (dL + 2 * dR + 2) lr,
    show dL + 2 * dR + 2 + 1 = 2 * (dR + 1) + (dL + 1) by omega,
    list_pow_split ([1] : List (Fin 2)) (2 * (dR + 1)) (dL + 1), append_assoc_blank]
  have hw := walkWordRightRatio (M := target_tm) 2 2 1 0 [] [1] [] [0, 1] (by decide) (dR + 1)
    ((([1] : List (Fin 2)) ^ (dL + 1)) +> eL lr) (eR rr)
  rwa [Nat.one_mul] at hw

theorem sweepFwdDW1Odd (k : ℕ) (L : List (TokL × ℕ)) (rr : List (TokR × ℕ)) :
    (evalSeg (.FwdD, L, (.W1, 2 * k + 1) :: rr))
      [target_tm]⊢^{2 * (k + 1)}
    evalSeg (.FwdD, pushU1 (2 * k + 1) L, rr) := by
  dsimp only [evalSeg, vL, vR, qMode, applyView]
  rw [eR_W1 (2 * k + 1) rr, eL_pushU1 (2 * k + 1) L,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  exact walkWordRightRatio (M := target_tm) 2 2 2 3 [] [1] [] [1] (by decide) (k + 1)
    (eL L) (eR rr)

theorem sweepFwdDW1Even (k : ℕ) (L : List (TokL × ℕ)) (rr : List (TokR × ℕ)) :
    (evalSeg (.FwdD, L, (.W1, 2 * k + 2) :: rr))
      [target_tm]⊢^{2 * (k + 1)}
    evalSeg (.FwdD, pushU1 (2 * k + 1) L, (.W1, 0) :: rr) := by
  dsimp only [evalSeg, vL, vR, qMode, applyView]
  rw [eR_W1 (2 * k + 2) rr, eR_W1 0 rr, eL_pushU1 (2 * k + 1) L,
    show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega,
    list_pow_split, append_assoc_blank,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  exact walkWordRightRatio (M := target_tm) 2 2 2 3 [] [1] [] [1] (by decide) (k + 1)
    (eL L) ((([1] : List (Fin 2)) ^ 1) +> eR rr)

theorem sweepMidEU01 (d₂ : ℕ) (lr₂ : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (evalSeg (.MidE, (.U1, 0) :: (.U01, d₂) :: lr₂, R))
      [target_tm]⊢^{2 * (d₂ + 1)}
    evalSeg (.MidE, pushU1 0 lr₂, pushW1 (2 * d₂ + 1) R) := by
  dsimp only [evalSeg, vL, vR, qMode, applyView]
  rw [eL_U1 0, eL_U01 d₂ lr₂, eL_pushU1 0 lr₂, eR_pushW1 (2 * d₂ + 1) R,
    show 2 * d₂ + 1 + 1 = 2 * (d₂ + 1) by omega]
  have hw := walkWordLeftRatio (M := target_tm) 2 1 2 4 [1] [0, 1] [0] [1] (by decide) (d₂ + 1)
    (eL lr₂) (eR R)
  rwa [Nat.one_mul] at hw

theorem sweepMidEU1Odd (k dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) :
    (evalSeg (.MidE, (.U1, 2 * k + 1) :: lr, (.W1, dR) :: rr))
      [target_tm]⊢^{6 * (k + 1)}
    evalSeg (.MidE, lr, (.W1, 0) :: pushW01 k (peelW1 dR rr)) := by
  dsimp only [evalSeg, vL, vR, qMode, applyView]
  rw [eL_U1 (2 * k + 1) lr, eR_w1_peel dR rr, eR_W1 0, eR_pushW01 k (peelW1 dR rr),
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  have hw := walkWordLeftRatio (M := target_tm) 6 2 1 4 [] [1] [0, 1] [0, 1] (by decide) (k + 1)
    (eL lr) (eR (peelW1 dR rr))
  rw [Nat.one_mul] at hw
  exact hw

theorem sweepMidEU1Even (k dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) :
    (evalSeg (.MidE, (.U1, 2 * k + 2) :: lr, (.W1, dR) :: rr))
      [target_tm]⊢^{6 * (k + 1)}
    evalSeg (.MidE, (.U1, 0) :: lr, (.W1, 0) :: pushW01 k (peelW1 dR rr)) := by
  dsimp only [evalSeg, vL, vR, qMode, applyView]
  rw [eL_U1 (2 * k + 2) lr, eL_U1 0 lr, eR_w1_peel dR rr, eR_W1 0, eR_pushW01 k (peelW1 dR rr),
    show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, list_pow_split, append_assoc_blank]
  have hw := walkWordLeftRatio (M := target_tm) 6 2 1 4 [] [1] [0, 1] [0, 1] (by decide) (k + 1)
    ((([1] : List (Fin 2)) ^ 1) +> eL lr) (eR (peelW1 dR rr))
  rw [Nat.one_mul] at hw
  exact hw

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (hsm : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalSeg s) [target_tm]⊢⁺ evalSeg s') := by
  rcases s with ⟨m, L, R⟩
  rcases hv with ⟨hmL, hmR, hvm⟩
  cases m with
  | SweepA =>
      cases L with
      | nil => exact False.elim hvm
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩
          cases tL with
          | U01 | U001 => exact False.elim hvm
          | U1 =>
              rcases hvm with ⟨heven, hnR, hok⟩
              have hmlr := mergedRunFrames_tail hmL
              have hnelr := mrgL_tail_ne_u1 hmL
              cases R with
              | nil =>
                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                  refine ⟨⟨mrgL_u01_u1 (dL + 1) hmlr hnelr, hmR, trivial, trivial, trivial⟩,
                    3, by decide, ?_⟩
                  dsimp only [evalSeg, vL, vR, qMode, applyView]
                  rw [eL_U1 dL lr, eL_U01 0, eL_U1 (dL + 1) lr,
                    show dL + 1 + 1 = 1 + (dL + 1) by omega,
                    list_pow_split ([1] : List (Fin 2)) 1 (dL + 1), append_assoc_blank]
                  exact chkR 3 0 3 [] [] [0, 1, 1] [] ((([1] : List (Fin 2)) ^ (dL + 1)) +> eL lr)
                    rfl rfl (by decide)
              | cons fR rr =>
                  rcases fR with ⟨tR, dR⟩
                  cases tR with
                  | W01 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      refine ⟨⟨mrgL_u1_cons (dL + 2 * dR + 2) hnelr hmlr,
                        mergedRunFrames_tail hmR, by omega, noW1_tail hnR,
                        fun h0 => by omega⟩,
                        2 * (dR + 1), by omega, sweepSweepAW01 dL dR lr rr⟩
                  | W001 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      refine ⟨⟨mrgL_u1_u01_u1 dL hmlr hnelr, mergedRunFrames_tail hmR,
                        rfl, noW1_tail hnR, fun _ _ => trivial⟩,
                        5, by decide, ?_⟩
                      dsimp only [evalSeg, vL, vR, qMode, applyView]
                      rw [eL_U1 dL lr, eR_W001 dR rr, eL_U1 0, eL_U01 0, eL_U1 dL lr]
                      exact chk 5 0 0 [] [0, 0, 1] [1, 0, 1] []
                        ((([1] : List (Fin 2)) ^ (dL + 1)) +> eL lr) (eR rr) rfl rfl (by decide)
                  | W1 =>
                      rcases dL with _ | _ | _ | _ | dL4
                      · -- dL = 0
                        cases dR with
                        | zero =>
                            cases rr with
                            | nil =>
                                dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                refine ⟨⟨mrgL_popSweepAL hmL, (fun hs => nomatch hs),
                                  trivial, trivial⟩, 2, by decide, ?_⟩
                                dsimp only [evalSeg, vL, vR, qMode, applyView]
                                rw [eL_U1 0 lr, eR_W1 0 []]
                                rcases eL_popSweepAL hmL with ⟨hlr0, hpop0⟩ | ⟨rest, hel, hpop⟩
                                · subst hlr0; rw [hpop0]
                                  exact chkLR 2 0 4 [1] [1] [] [0, 1] rfl rfl (by decide)
                                · rw [hel, hpop]
                                  exact chkR 2 0 4 [1, 0] [1] [] [0, 1] (eL rest) rfl rfl (by decide)
                            | cons f₂ rr₂ =>
                                rcases f₂ with ⟨t₂, d₂⟩
                                cases t₂ with
                                | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                | W001 => exact False.elim hnR.1
                                | W01 =>
                                    have hmR₂ := mrgR_peelW01 (mergedRunFrames_tail hmR) d₂
                                    have hnR₂ := noW1_peelW01 d₂ hnR.2
                                    cases lr with
                                    | nil =>
                                        dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                        refine ⟨⟨(fun hs => nomatch hs), mrgR_w1_pushW01 0 hmR₂,
                                          noW1_pushW01 0 hnR₂,
                                          midETailGuard_pushW01 _ 0 0 (peelW01 d₂ rr₂)⟩,
                                          13, by decide, ?_⟩
                                        dsimp only [evalSeg, vL, vR, qMode, applyView]
                                        rw [eL_U1 0 [], eR_W1 0, eR_w01_peel d₂ rr₂,
                                          eR_W1 0, eR_pushW01 0 (peelW01 d₂ rr₂)]
                                        exact chkL 13 0 4 [1] [1, 0, 1] [1] [0, 1, 0, 1]
                                          (eR (peelW01 d₂ rr₂)) rfl rfl (by decide)
                                    | cons fl₂ lr₂ =>
                                        rcases fl₂ with ⟨tl₂, dl₂⟩
                                        cases tl₂ with
                                        | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                                        | U001 =>
                                            dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                            have hmlr₂ := mergedRunFrames_tail hmlr
                                            refine ⟨⟨mrgL_u1_pushU01 0 hmlr₂,
                                              mrgR_w1_pushW01 0 hmR₂,
                                              noW1_pushW01 0 hnR₂,
                                              midETailGuard_pushW01 _ 0 0 (peelW01 d₂ rr₂)⟩,
                                              13, by decide, ?_⟩
                                            dsimp only [evalSeg, vL, vR, qMode, applyView]
                                            rw [eL_U1 0, eL_U001 dl₂ lr₂, eR_W1 0, eR_w01_peel d₂ rr₂,
                                              eL_U1 0, eL_pushU01 0 lr₂, eR_W1 0,
                                              eR_pushW01 0 (peelW01 d₂ rr₂)]
                                            exact chk 13 0 4 [1, 0, 0, 1] [1, 0, 1] [1, 0, 1] [0, 1, 0, 1]
                                              (eL lr₂) (eR (peelW01 d₂ rr₂)) rfl rfl (by decide)
                                        | U01 =>
                                            have hok' := hok rfl trivial
                                            cases dl₂ with
                                            | succ _ => exact False.elim hok'
                                            | zero =>
                                                cases lr₂ with
                                                | nil => exact False.elim hok'
                                                | cons fl₃ lr₃ =>
                                                    rcases fl₃ with ⟨tl₃, d₃⟩
                                                    cases tl₃ with
                                                    | U01 | U001 => exact False.elim hok'
                                                    | U1 =>
                                                        dsimp [stepMacro] at hsm
                                                        injection hsm with hs'; subst hs'
                                                        have hmlr₃ := mergedRunFrames_tail (mergedRunFrames_tail hmlr)
                                                        have hnelr₃ := mrgL_tail_ne_u1 (mergedRunFrames_tail hmlr)
                                                        have hmRp : MergedRunFrames specR
                                                            ((.W1, 0) :: (.W001, 0) :: peelW01 d₂ rr₂) :=
                                                          mrgR_w1_cons 0 (fun _ _ _ hc => by cases hc; decide)
                                                            (mergedRunFrames_cons_fixed rfl hmR₂)
                                                        refine ⟨⟨mrgL_u1_cons (d₃ + 1) hnelr₃ hmlr₃,
                                                          hmRp, hnR₂, rfl, trivial⟩, 2, by decide, ?_⟩
                                                        dsimp only [evalSeg, vL, vR, qMode, applyView]
                                                        rw [eL_U1 0, eL_U01 0, eL_U1 d₃ lr₃,
                                                          eR_W1 0, eR_w01_peel d₂ rr₂,
                                                          eL_U1 (d₃ + 1) lr₃, eR_W1 0, eR_W001 0,
                                                          show d₃ + 1 + 1 = 1 + (d₃ + 1) by omega,
                                                          list_pow_split ([1] : List (Fin 2)) 1 (d₃ + 1),
                                                          append_assoc_blank]
                                                        exact chk 2 0 4 [1, 0, 1] [1, 0, 1] [1] [0, 1, 0, 0, 1]
                                                          ((([1] : List (Fin 2)) ^ (d₃ + 1)) +> eL lr₃)
                                                          (eR (peelW01 d₂ rr₂)) rfl rfl (by decide)
                        | succ dR' =>
                            dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                            have hmRp := mrgR_peelW1 hmR dR'
                            have hnRp := noW1_peelW1 dR' hnR
                            refine ⟨⟨mrgL_popSweepAL hmL, mrgR_w1_pushW01 0 hmRp,
                              noW1_pushW01 0 hnRp,
                              midETailGuard_pushW01 _ 0 0 (peelW1 dR' rr)⟩, 2, by decide, ?_⟩
                            dsimp only [evalSeg, vL, vR, qMode, applyView]
                            rw [eL_U1 0 lr, eR_w1_peel (dR' + 1) rr,
                              show peelW1 (dR' + 1) rr = (.W1, dR') :: rr from rfl,
                              eR_w1_peel dR' rr, eR_W1 0, eR_pushW01 0 (peelW1 dR' rr)]
                            rcases eL_popSweepAL hmL with ⟨hlr0, hpop0⟩ | ⟨rest, hel, hpop⟩
                            · subst hlr0; rw [hpop0]
                              exact chkL 2 0 4 [1] [1, 1] [] [0, 1, 0, 1]
                                (eR (peelW1 dR' rr)) rfl rfl (by decide)
                            · rw [hel, hpop]
                              exact chk 2 0 4 [1, 0] [1, 1] [] [0, 1, 0, 1]
                                (eL rest) (eR (peelW1 dR' rr)) rfl rfl (by decide)
                      · omega
                      · -- dL = 2
                        have hmLn := mrgL_u1_pushU01 0 hmlr
                        cases dR with
                        | zero =>
                            cases rr with
                            | nil =>
                                dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                refine ⟨⟨hmLn, trivial, rfl, trivial,
                                  fun _ h => nomatch h⟩, 4, by decide, ?_⟩
                                dsimp only [evalSeg, vL, vR, qMode, applyView]
                                rw [eL_U1 2 lr, eR_W1 0 [], eL_U1 0, eL_pushU01 0 lr]
                                exact chkR 4 0 0 [1, 1, 1] [1] [1, 0, 1] [] (eL lr) rfl rfl (by decide)
                            | cons f₂ rr₂ =>
                                rcases f₂ with ⟨t₂, d₂⟩
                                cases t₂ with
                                | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                | W001 => exact False.elim hnR.1
                                | W01 =>
                                    dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                    have hmR₂ := mrgR_peelW01 (mergedRunFrames_tail hmR) d₂
                                    have hnR₂ := noW1_peelW01 d₂ hnR.2
                                    refine ⟨⟨hmLn, mergedRunFrames_cons_fixed rfl hmR₂,
                                      rfl, hnR₂, fun _ h => nomatch h⟩, 4, by decide, ?_⟩
                                    dsimp only [evalSeg, vL, vR, qMode, applyView]
                                    rw [eL_U1 2 lr, eR_W1 0, eR_w01_peel d₂ rr₂,
                                      eL_U1 0, eL_pushU01 0 lr, eR_W001 0]
                                    exact chk 4 0 0 [1, 1, 1] [1, 0, 1] [1, 0, 1] [0, 0, 1]
                                      (eL lr) (eR (peelW01 d₂ rr₂)) rfl rfl (by decide)
                        | succ dR' =>
                            dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                            have hmRp := mrgR_peelW1 hmR dR'
                            have hnRp := noW1_peelW1 dR' hnR
                            refine ⟨⟨hmLn, mergedRunFrames_pushRun (t := .W01) (by decide) 0 hmRp,
                              rfl, noW1_pushW01 0 hnRp,
                              fun _ hw => False.elim (not_isW1ZeroW01_pushW01 0 _ hw)⟩,
                              4, by decide, ?_⟩
                            dsimp only [evalSeg, vL, vR, qMode, applyView]
                            rw [eL_U1 2 lr, eR_w1_peel (dR' + 1) rr,
                              show peelW1 (dR' + 1) rr = (.W1, dR') :: rr from rfl,
                              eR_w1_peel dR' rr, eL_U1 0, eL_pushU01 0 lr,
                              eR_pushW01 0 (peelW1 dR' rr)]
                            exact chk 4 0 0 [1, 1, 1] [1, 1] [1, 0, 1] [0, 1]
                              (eL lr) (eR (peelW1 dR' rr)) rfl rfl (by decide)
                      · omega
                      · -- dL = dL4 + 4
                        have hmLn := mrgL_u1_u01_u1 (dL4 + 1) hmlr hnelr
                        cases dR with
                        | zero =>
                            cases rr with
                            | nil =>
                                dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                refine ⟨⟨hmLn, trivial, rfl, trivial,
                                  fun _ h => nomatch h⟩, 4, by decide, ?_⟩
                                dsimp only [evalSeg, vL, vR, qMode, applyView]
                                rw [eL_U1 (dL4 + 4) lr, eR_W1 0 [], eL_U1 0, eL_U01 0,
                                  eL_U1 (dL4 + 1) lr,
                                  show dL4 + 4 + 1 = 3 + (dL4 + 2) by omega,
                                  list_pow_split ([1] : List (Fin 2)) 3 (dL4 + 2),
                                  append_assoc_blank]
                                exact chkR 4 0 0 [1, 1, 1] [1] [1, 0, 1] []
                                  ((([1] : List (Fin 2)) ^ (dL4 + 2)) +> eL lr) rfl rfl (by decide)
                            | cons f₂ rr₂ =>
                                rcases f₂ with ⟨t₂, d₂⟩
                                cases t₂ with
                                | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                | W001 => exact False.elim hnR.1
                                | W01 =>
                                    dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                    have hmR₂ := mrgR_peelW01 (mergedRunFrames_tail hmR) d₂
                                    have hnR₂ := noW1_peelW01 d₂ hnR.2
                                    refine ⟨⟨hmLn, mergedRunFrames_cons_fixed rfl hmR₂,
                                      rfl, hnR₂, fun _ h => nomatch h⟩, 4, by decide, ?_⟩
                                    dsimp only [evalSeg, vL, vR, qMode, applyView]
                                    rw [eL_U1 (dL4 + 4) lr, eR_W1 0, eR_w01_peel d₂ rr₂,
                                      eL_U1 0, eL_U01 0, eL_U1 (dL4 + 1) lr, eR_W001 0,
                                      show dL4 + 4 + 1 = 3 + (dL4 + 2) by omega,
                                      list_pow_split ([1] : List (Fin 2)) 3 (dL4 + 2),
                                      append_assoc_blank]
                                    exact chk 4 0 0 [1, 1, 1] [1, 0, 1] [1, 0, 1] [0, 0, 1]
                                      ((([1] : List (Fin 2)) ^ (dL4 + 2)) +> eL lr)
                                      (eR (peelW01 d₂ rr₂)) rfl rfl (by decide)
                        | succ dR' =>
                            dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                            have hmRp := mrgR_peelW1 hmR dR'
                            have hnRp := noW1_peelW1 dR' hnR
                            refine ⟨⟨hmLn, mergedRunFrames_pushRun (t := .W01) (by decide) 0 hmRp,
                              rfl, noW1_pushW01 0 hnRp,
                              fun _ hw => False.elim (not_isW1ZeroW01_pushW01 0 _ hw)⟩,
                              4, by decide, ?_⟩
                            dsimp only [evalSeg, vL, vR, qMode, applyView]
                            rw [eL_U1 (dL4 + 4) lr, eR_w1_peel (dR' + 1) rr,
                              show peelW1 (dR' + 1) rr = (.W1, dR') :: rr from rfl,
                              eR_w1_peel dR' rr, eL_U1 0, eL_U01 0, eL_U1 (dL4 + 1) lr,
                              eR_pushW01 0 (peelW1 dR' rr),
                              show dL4 + 4 + 1 = 3 + (dL4 + 2) by omega,
                              list_pow_split ([1] : List (Fin 2)) 3 (dL4 + 2),
                              append_assoc_blank]
                            exact chk 4 0 0 [1, 1, 1] [1, 1] [1, 0, 1] [0, 1]
                              ((([1] : List (Fin 2)) ^ (dL4 + 2)) +> eL lr)
                              (eR (peelW1 dR' rr)) rfl rfl (by decide)
  | FwdD =>
      rcases hvm with ⟨hhdR, hnR, hgR⟩
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨mergedRunFrames_pushRun (t := .U1) (by decide) 0 hmL, hmR, trivial⟩,
            1, by decide, ?_⟩
          dsimp only [evalSeg, vL, vR, qMode, applyView]
          rw [eL_pushU1 0 L]
          exact chkR 1 3 4 [] [] [1] [0] (eL L) rfl rfl (by decide)
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩
          cases tR with
          | W001 => exact False.elim hhdR
          | W1 =>
              cases dR with
              | zero => nomatch hsm
              | succ dR' =>
                  dsimp only [stepMacro] at hsm
                  split at hsm
                  · next hodd =>
                      injection hsm with hs'; subst hs'
                      have hk : dR' + 1 = 2 * ((dR' + 1) / 2) + 1 := by omega
                      have hmL' := mergedRunFrames_pushRun (t := .U1) (by decide) (2 * ((dR' + 1) / 2) + 1) hmL
                      have hhd_rr : HeadNotW001 rr := hnR.1
                      have hguard : FwdDW01Guard (pushU1 (2 * ((dR' + 1) / 2) + 1) L) rr := by
                        cases rr with
                        | nil => trivial
                        | cons fr _ =>
                            rcases fr with ⟨tr, _⟩
                            cases tr <;> first | trivial | exact headIsU1_pushU1 _ L
                      refine ⟨⟨hmL', mergedRunFrames_tail hmR, hhd_rr, hnR.2, hguard⟩,
                        2 * ((dR' + 1) / 2 + 1), by omega, ?_⟩
                      have hw := sweepFwdDW1Odd ((dR' + 1) / 2) L rr
                      rw [← hk] at hw ⊢
                      exact hw
                  · next heven =>
                      injection hsm with hs'; subst hs'
                      have hk : dR' + 1 = 2 * (dR' / 2) + 2 := by omega
                      have hmL' := mergedRunFrames_pushRun (t := .U1) (by decide) (2 * (dR' / 2) + 1) hmL
                      have hmR' : MergedRunFrames specR ((.W1, 0) :: rr) := by
                        cases rr with
                        | nil => exact (fun hs => nomatch hs)
                        | cons f r => exact ⟨(fun hs => nomatch hs), hmR.2.1, hmR.2.2⟩
                      refine ⟨⟨hmL', hmR', trivial, hnR, trivial⟩,
                        2 * (dR' / 2 + 1), by omega, ?_⟩
                      have hw := sweepFwdDW1Even (dR' / 2) L rr
                      rwa [← hk] at hw
          | W01 =>
              cases L with
              | nil => exact False.elim hgR
              | cons fL lr₀ =>
                  rcases fL with ⟨tL₀, dL₀⟩
                  cases tL₀ with
                  | U01 | U001 => exact False.elim hgR
                  | U1 =>
                      cases dR with
                      | zero =>
                          cases rr with
                          | nil =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              refine ⟨⟨mergedRunFrames_pushRun (t := .U01) (by decide) 1 hmL,
                                trivial, trivial, trivial, trivial⟩,
                                4, by decide, ?_⟩
                              dsimp only [evalSeg, vL, vR, qMode, applyView]
                              rw [eR_W01 0 [], eL_pushU01 1 ((.U1, dL₀) :: lr₀)]
                              exact chkR 4 3 3 [] [0, 1] [0, 1, 0, 1] []
                                (eL ((.U1, dL₀) :: lr₀)) rfl rfl (by decide)
                          | cons f₂ rr₂ =>
                              rcases f₂ with ⟨t₂, d₂⟩
                              cases t₂ with
                              | W01 => exact False.elim (hmR.2.1 (by decide) rfl)
                              | W001 =>
                                  cases rr₂ with
                                  | nil => nomatch hsm
                                  | cons f₃ rr₃ =>
                                      rcases f₃ with ⟨t₃, d₃⟩
                                      cases t₃ with
                                      | W01 | W001 => nomatch hsm
                                      | W1 =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                          have hmR₃ := mergedRunFrames_tail (mergedRunFrames_tail hmR)
                                          have hmR' : MergedRunFrames specR ((.W1, d₃ + 1) :: rr₃) := by
                                            cases rr₃ with
                                            | nil => exact (fun hs => nomatch hs)
                                            | cons f₄ r₄ => exact ⟨(fun hs => nomatch hs), hmR₃.2.1, hmR₃.2.2⟩
                                          refine ⟨⟨mergedRunFrames_pushRun (t := .U01) (by decide) 1 hmL,
                                            hmR', trivial, hnR, trivial⟩,
                                            4, by decide, ?_⟩
                                          dsimp only [evalSeg, vL, vR, qMode, applyView]
                                          rw [eR_W01 0, eR_W001 d₂, eR_W1 d₃ rr₃,
                                            eL_pushU01 1 ((.U1, dL₀) :: lr₀), eR_W1 (d₃ + 1) rr₃,
                                            show d₃ + 1 + 1 = 1 + (d₃ + 1) by omega,
                                            list_pow_split ([1] : List (Fin 2)) 1 (d₃ + 1),
                                            append_assoc_blank]
                                          exact chk 4 3 3 [] [0, 1, 0, 0, 1] [0, 1, 0, 1] [1]
                                            (eL ((.U1, dL₀) :: lr₀))
                                            ((([1] : List (Fin 2)) ^ (d₃ + 1)) +> eR rr₃)
                                            rfl rfl (by decide)
                              | W1 =>
                                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                  have hmR₁ := mergedRunFrames_tail hmR
                                  refine ⟨⟨mrgL_u1_pushU01 0 hmL, mrgR_peelW1 hmR₁ d₂,
                                    rfl, noW1_peelW1 (d₀ := d₂) d₂ hnR, fun _ _ => trivial⟩,
                                    3, by decide, ?_⟩
                                  dsimp only [evalSeg, vL, vR, qMode, applyView]
                                  rw [eR_W01 0, eR_w1_peel d₂ rr₂, eL_U1 0,
                                    eL_pushU01 0 ((.U1, dL₀) :: lr₀)]
                                  exact chk 3 3 0 [] [0, 1, 1] [1, 0, 1] []
                                    (eL ((.U1, dL₀) :: lr₀)) (eR (peelW1 d₂ rr₂))
                                    rfl rfl (by decide)
                      | succ dR' =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          have hmLn : MergedRunFrames specL
                              ((.U1, 0) :: (.U001, 0) :: (.U1, dL₀) :: lr₀) :=
                            mrgL_u1_cons 0 (fun _ _ _ hc => by cases hc; decide)
                              (mergedRunFrames_cons_fixed rfl hmL)
                          refine ⟨⟨hmLn, mrgR_peelW01 hmR dR', rfl,
                            noW1_peelW01 dR' hnR, fun _ _ => trivial⟩,
                            6, by decide, ?_⟩
                          dsimp only [evalSeg, vL, vR, qMode, applyView]
                          rw [eR_w01_peel (dR' + 1) rr,
                            show peelW01 (dR' + 1) rr = (.W01, dR') :: rr from rfl,
                            eR_w01_peel dR' rr, eL_U1 0, eL_U001 0]
                          exact chk 6 3 0 [] [0, 1, 0, 1] [1, 0, 0, 1] []
                            (eL ((.U1, dL₀) :: lr₀)) (eR (peelW01 dR' rr)) rfl rfl (by decide)
  | MidE =>
      dsimp only at hmL hmR hvm
      have hmid_step_not_u1succ : ∀ L₀ : List (TokL × ℕ),
          MergedRunFrames specL L₀ → ValidMode .MidE L₀ R → ¬ HeadIsU1 L₀ →
          stepMacro (.MidE, L₀, R) = some s' →
          ValidSeg s' ∧ ((evalSeg (.MidE, L₀, R)) [target_tm]⊢⁺ evalSeg s') := by
        intro L₀ hmL₀ hvm₀ hnu1 hsm₀
        have hstep_eq : stepMacro (.MidE, L₀, R) = some (.FwdD, L₀, pushW1 0 R) := by
          cases L₀ with
          | nil => rfl
          | cons f r =>
              rcases f with ⟨t, _⟩
              cases t with
              | U1 => exact False.elim (hnu1 trivial)
              | U01 | U001 => rfl
        rw [hstep_eq] at hsm₀; injection hsm₀ with hs'; subst hs'
        have hnu1s : ¬ HeadIsU1Succ L₀ := by
          cases L₀ with
          | nil => intro h; exact h
          | cons f _ => rcases f with ⟨t, _⟩; cases t <;> (intro h; first | exact hnu1 trivial | exact h)
        have hmR0 : MergedRunFrames specR (pushW1 0 R) :=
          mergedRunFrames_pushRun (t := .W1) (by decide) 0 hmR
        refine ⟨⟨hmL₀, hmR0, fwdDR_pushW1_from_midE hnu1s hvm₀⟩, 2, by decide, ?_⟩
        dsimp only [evalSeg, vL, vR, qMode, applyView]
        rw [eR_pushW1 0 R]
        cases L₀ with
        | nil =>
            exact chkL 2 4 3 [] [0] [] [1] (eR R) rfl rfl (by decide)
        | cons f r =>
            rcases f with ⟨t, d⟩
            cases t with
            | U1 => exact False.elim (hnu1 trivial)
            | U01 =>
                rw [eL_u01_peel d r]
                exact chk 2 4 3 [0, 1] [0] [0, 1] [1]
                  (eL (peelU01 d r)) (eR R) rfl rfl (by decide)
            | U001 =>
                rw [eL_U001 d r]
                exact chk 2 4 3 [0, 0, 1] [0] [0, 0, 1] [1] (eL r) (eR R) rfl rfl (by decide)
      cases L with
      | nil => exact hmid_step_not_u1succ [] hmL hvm (fun h => h) hsm
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩
          cases tL with
          | U01 => exact hmid_step_not_u1succ ((.U01, dL) :: lr) hmL hvm (fun h => h) hsm
          | U001 => exact hmid_step_not_u1succ ((.U001, dL) :: lr) hmL hvm (fun h => h) hsm
          | U1 =>
              cases dL with
              | zero =>
                  have hmlr := mergedRunFrames_tail hmL
                  cases lr with
                  | nil =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      refine ⟨⟨trivial,
                        mergedRunFrames_pushRun (t := .W1) (by decide) 1 hmR,
                        midER_pushW1 1 hvm (fun h => h)⟩, 2, by decide, ?_⟩
                      dsimp only [evalSeg, vL, vR, qMode, applyView]
                      rw [eL_U1 0 [], eR_pushW1 1 R]
                      exact chkL 2 4 4 [1] [0] [] [0, 1, 1] (eR R) rfl rfl (by decide)
                  | cons f₂ lr₂ =>
                      rcases f₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                      | U001 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          refine ⟨⟨mergedRunFrames_pushRun (t := .U01) (by decide) 0 (mergedRunFrames_tail hmlr),
                            mergedRunFrames_pushRun (t := .W1) (by decide) 1 hmR,
                            midER_pushW1 1 hvm (fun h => h)⟩, 2, by decide, ?_⟩
                          dsimp only [evalSeg, vL, vR, qMode, applyView]
                          rw [eL_U1 0, eL_U001 d₂ lr₂, eL_pushU01 0 lr₂, eR_pushW1 1 R]
                          exact chk 2 4 4 [1, 0, 0, 1] [0] [0, 1] [0, 1, 1]
                            (eL lr₂) (eR R) rfl rfl (by decide)
                      | U01 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          refine ⟨⟨mergedRunFrames_pushRun (t := .U1) (by decide) 0 (mergedRunFrames_tail hmlr),
                            mergedRunFrames_pushRun (t := .W1) (by decide) (2 * d₂ + 1) hmR,
                            midER_pushW1 (2 * d₂ + 1) hvm (fun h => h)⟩,
                            2 * (d₂ + 1), by omega, sweepMidEU01 d₂ lr₂ R⟩
              | succ dL' =>
                  have hmlr := mergedRunFrames_tail hmL
                  have hnelr := mrgL_tail_ne_u1 hmL
                  cases R with
                  | nil =>
                      rcases dL' with _ | _ | dL3
                      · -- dL' = 0 (dL = 1)
                        cases lr with
                        | nil =>
                            dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                            refine ⟨⟨(fun hs => nomatch hs), (fun hs => nomatch hs),
                              rfl, ⟨trivial, trivial⟩, fun _ h => nomatch h⟩,
                              4, by decide, ?_⟩
                            dsimp only [evalSeg, vL, vR, qMode, applyView]
                            rw [eL_U1 1 [], eL_U1 0 [], eR_W1 0 []]
                            exact chkLR 4 4 0 [1, 1] [0] [1] [1] rfl rfl (by decide)
                        | cons f₂ lr₂ =>
                            rcases f₂ with ⟨t₂, d₂⟩
                            cases t₂ with
                            | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                            | U01 =>
                                dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                have hmLn : MergedRunFrames specL
                                    ((.U1, 0) :: (.U001, 0) :: peelU01 d₂ lr₂) :=
                                  mrgL_u1_cons 0 (fun _ _ _ hc => by cases hc; decide)
                                    (mergedRunFrames_cons_fixed rfl (mrgL_peelU01 hmlr d₂))
                                refine ⟨⟨hmLn, (fun hs => nomatch hs),
                                  rfl, ⟨trivial, trivial⟩, fun _ h => nomatch h⟩,
                                  4, by decide, ?_⟩
                                dsimp only [evalSeg, vL, vR, qMode, applyView]
                                rw [eL_U1 1, eL_u01_peel d₂ lr₂, eL_U1 0, eL_U001 0, eR_W1 0 []]
                                exact chkR 4 4 0 [1, 1, 0, 1] [0] [1, 0, 0, 1] [1]
                                  (eL (peelU01 d₂ lr₂)) rfl rfl (by decide)
                            | U001 =>
                                dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                refine ⟨⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail hmlr),
                                  (fun hs => nomatch hs), trivial, ⟨trivial, trivial⟩, trivial⟩,
                                  8, by decide, ?_⟩
                                dsimp only [evalSeg, vL, vR, qMode, applyView]
                                rw [eL_U1 1, eL_U001 d₂ lr₂, eL_U001 0 lr₂, eR_W1 1 []]
                                exact chkR 8 4 3 [1, 1, 0, 0, 1] [0] [0, 0, 1] [1, 1]
                                  (eL lr₂) rfl rfl (by decide)
                      · -- dL' = 1 (dL = 2)
                        dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                        refine ⟨⟨mrgL_u1_pushU01 0 hmlr, (fun hs => nomatch hs),
                          rfl, ⟨trivial, trivial⟩, fun _ h => nomatch h⟩,
                          4, by decide, ?_⟩
                        dsimp only [evalSeg, vL, vR, qMode, applyView]
                        rw [eL_U1 2 lr, eL_U1 0, eL_pushU01 0 lr, eR_W1 0 []]
                        exact chkR 4 4 0 [1, 1, 1] [0] [1, 0, 1] [1] (eL lr) rfl rfl (by decide)
                      · -- dL' = dL3 + 2 (dL = dL3 + 3)
                        dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                        refine ⟨⟨mrgL_u1_u01_u1 dL3 hmlr hnelr, (fun hs => nomatch hs),
                          rfl, ⟨trivial, trivial⟩, fun _ h => nomatch h⟩,
                          4, by decide, ?_⟩
                        dsimp only [evalSeg, vL, vR, qMode, applyView]
                        rw [eL_U1 (dL3 + 3) lr, eL_U1 0, eL_U01 0, eL_U1 dL3 lr, eR_W1 0 [],
                          show dL3 + 3 + 1 = 3 + (dL3 + 1) by omega,
                          list_pow_split, append_assoc_blank]
                        exact chkR 4 4 0 [1, 1, 1] [0] [1, 0, 1] [1]
                          ((([1] : List (Fin 2)) ^ (dL3 + 1)) +> eL lr) rfl rfl (by decide)
                  | cons fR rr =>
                      rcases fR with ⟨tR, dR⟩
                      cases tR with
                      | W01 | W001 => exact False.elim hvm
                      | W1 =>
                          rcases hvm with ⟨hnrr, htg⟩
                          have hmRt := mrgR_peelW1 hmR dR
                          have hnRt : NoW1BeforeW001 (peelW1 dR rr) := by
                            cases dR with
                            | zero => exact hnrr
                            | succ dR' =>
                                have hhd_rr : HeadNotW001 rr := by
                                  cases rr with
                                  | nil => trivial
                                  | cons f₂ _ =>
                                      rcases f₂ with ⟨t₂, _⟩
                                      cases t₂ with
                                      | W1 | W01 => trivial
                                      | W001 => exact absurd htg.1 (by omega)
                                exact ⟨hhd_rr, hnrr⟩
                          have hmid_push : ∀ k L_out,
                              ValidMode .MidE L_out ((.W1, 0) :: pushW01 k (peelW1 dR rr)) :=
                            fun k L_out => ⟨noW1_pushW01 k hnRt,
                              midETailGuard_pushW01 L_out 0 k (peelW1 dR rr)⟩
                          cases dL' with
                          | zero =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              exact ⟨⟨hmlr, mrgR_w1_pushW01 0 hmRt, hmid_push 0 lr⟩,
                                6, by decide, sweepMidEU1Odd 0 dR lr rr⟩
                          | succ m =>
                              dsimp only [stepMacro] at hsm
                              split at hsm
                              · next hodd =>
                                  injection hsm with hs'; subst hs'
                                  have hk : m + 1 + 1 = 2 * ((m + 1) / 2) + 1 := by omega
                                  refine ⟨⟨hmlr, mrgR_w1_pushW01 ((m + 1) / 2) hmRt,
                                    hmid_push ((m + 1) / 2) lr⟩,
                                    6 * ((m + 1) / 2 + 1), by omega, ?_⟩
                                  have hw := sweepMidEU1Odd ((m + 1) / 2) dR lr rr
                                  rwa [← hk] at hw
                              · next heven =>
                                  injection hsm with hs'; subst hs'
                                  have hk : m + 1 + 1 = 2 * (m / 2) + 2 := by omega
                                  refine ⟨⟨mrgL_u1_cons 0 hnelr hmlr,
                                    mrgR_w1_pushW01 (m / 2) hmRt,
                                    hmid_push (m / 2) ((.U1, 0) :: lr)⟩,
                                    6 * (m / 2 + 1), by omega, ?_⟩
                                  have hw := sweepMidEU1Even (m / 2) dR lr rr
                                  rwa [← hk] at hw

private theorem stepMacro_none_halts (s : SegState) (hv : ValidSeg s)
    (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ ((evalSeg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  rcases hv with ⟨hmL, hmR, hvm⟩
  cases m with
  | SweepA =>
      cases L with
      | nil => exact False.elim hvm
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩
          cases tL with
          | U01 | U001 => exact False.elim hvm
          | U1 =>
              rcases hvm with ⟨heven, hnR, hok⟩
              cases R with
              | nil => nomatch hsm
              | cons fR rr =>
                  rcases fR with ⟨tR, dR⟩
                  cases tR with
                  | W01 | W001 => nomatch hsm
                  | W1 =>
                      rcases dL with _ | _ | _ | _ | dL4
                      · cases dR with
                        | succ _ => nomatch hsm
                        | zero =>
                            cases rr with
                            | nil => nomatch hsm
                            | cons f₂ rr₂ =>
                                rcases f₂ with ⟨t₂, d₂⟩
                                cases t₂ with
                                | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                | W001 => exact False.elim hnR.1
                                | W01 =>
                                    cases lr with
                                    | nil => nomatch hsm
                                    | cons fl₂ lr₂ =>
                                        rcases fl₂ with ⟨tl₂, dl₂⟩
                                        cases tl₂ with
                                        | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                                        | U001 => nomatch hsm
                                        | U01 =>
                                            have hok' := hok rfl trivial
                                            cases dl₂ with
                                            | succ _ => exact False.elim hok'
                                            | zero =>
                                                cases lr₂ with
                                                | nil => exact False.elim hok'
                                                | cons fl₃ lr₃ =>
                                                    rcases fl₃ with ⟨tl₃, _⟩
                                                    cases tl₃ with
                                                    | U01 | U001 => exact False.elim hok'
                                                    | U1 => nomatch hsm
                      · omega
                      · cases dR with
                        | succ _ => nomatch hsm
                        | zero =>
                            cases rr with
                            | nil => nomatch hsm
                            | cons f₂ _ =>
                                rcases f₂ with ⟨t₂, _⟩
                                cases t₂ with
                                | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                | W001 => exact False.elim hnR.1
                                | W01 => nomatch hsm
                      · omega
                      · cases dR with
                        | succ _ => nomatch hsm
                        | zero =>
                            cases rr with
                            | nil => nomatch hsm
                            | cons f₂ _ =>
                                rcases f₂ with ⟨t₂, _⟩
                                cases t₂ with
                                | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                | W001 => exact False.elim hnR.1
                                | W01 => nomatch hsm
  | FwdD =>
      rcases hvm with ⟨hhdR, hnR, _⟩
      cases R with
      | nil => nomatch hsm
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩
          cases tR with
          | W001 => exact False.elim hhdR
          | W1 =>
              cases dR with
              | succ dR' =>
                  dsimp only [stepMacro] at hsm
                  split at hsm <;> nomatch hsm
              | zero =>
                  cases rr with
                  | nil =>
                      dsimp only [evalSeg, vL, vR, qMode, applyView]
                      rw [eR_W1 0 []]
                      exact ⟨1, ([1] +> eL L) {{5}}> ([] +> default), by decide,
                        chkR 1 3 5 [] [1] [1] [] (eL L) rfl rfl (by decide),
                        by simp [step, target_tm]⟩
                  | cons f₂ rr₂ =>
                      rcases f₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                      | W001 => exact False.elim hnR.1
                      | W01 =>
                          dsimp only [evalSeg, vL, vR, qMode, applyView]
                          rw [eR_W1 0, eR_w01_peel d₂ rr₂]
                          exact ⟨1, ([1] +> eL L) {{5}}> ([0, 1] +> eR (peelW01 d₂ rr₂)), by decide,
                            chk 1 3 5 [] [1, 0, 1] [1] [0, 1]
                              (eL L) (eR (peelW01 d₂ rr₂)) rfl rfl (by decide),
                            by simp [step, target_tm]⟩
          | W01 =>
              cases dR with
              | succ _ => nomatch hsm
              | zero =>
                  cases rr with
                  | nil => nomatch hsm
                  | cons f₂ rr₂ =>
                      rcases f₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | W01 => exact False.elim (hmR.2.1 (by decide) rfl)
                      | W1 => nomatch hsm
                      | W001 =>
                          cases rr₂ with
                          | nil =>
                              dsimp only [evalSeg, vL, vR, qMode, applyView]
                              rw [eR_W01 0, eR_W001 d₂ []]
                              exact ⟨5, ([1, 0, 1, 0, 1] +> eL L) {{5}}> ([] +> default), by decide,
                                chkR 5 3 5 [] [0, 1, 0, 0, 1] [1, 0, 1, 0, 1] [] (eL L) rfl rfl (by decide),
                                by simp [step, target_tm]⟩
                          | cons f₃ rr₃ =>
                              rcases f₃ with ⟨t₃, d₃⟩
                              cases t₃ with
                              | W1 => nomatch hsm
                              | W01 =>
                                  dsimp only [evalSeg, vL, vR, qMode, applyView]
                                  rw [eR_W01 0, eR_W001 d₂, eR_w01_peel d₃ rr₃]
                                  exact ⟨5, ([1, 0, 1, 0, 1] +> eL L) {{5}}>
                                      ([0, 1] +> eR (peelW01 d₃ rr₃)), by decide,
                                    chk 5 3 5 [] [0, 1, 0, 0, 1, 0, 1] [1, 0, 1, 0, 1] [0, 1]
                                      (eL L) (eR (peelW01 d₃ rr₃)) rfl rfl (by decide),
                                    by simp [step, target_tm]⟩
                              | W001 =>
                                  dsimp only [evalSeg, vL, vR, qMode, applyView]
                                  rw [eR_W01 0, eR_W001 d₂, eR_W001 d₃ rr₃]
                                  exact ⟨5, ([1, 0, 1, 0, 1] +> eL L) {{5}}>
                                      ([0, 0, 1] +> eR rr₃), by decide,
                                    chk 5 3 5 [] [0, 1, 0, 0, 1, 0, 0, 1] [1, 0, 1, 0, 1] [0, 0, 1]
                                      (eL L) (eR rr₃) rfl rfl (by decide),
                                    by simp [step, target_tm]⟩
  | MidE =>
      cases L with
      | nil => nomatch hsm
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩
          cases tL with
          | U01 | U001 => nomatch hsm
          | U1 =>
              cases dL with
              | zero =>
                  cases lr with
                  | nil => nomatch hsm
                  | cons f₂ _ =>
                      rcases f₂ with ⟨t₂, _⟩
                      cases t₂ with
                      | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                      | U01 | U001 => nomatch hsm
              | succ dL' =>
                  cases R with
                  | nil =>
                      rcases dL' with _ | _ | _
                      · cases lr with
                        | nil => nomatch hsm
                        | cons f₂ _ =>
                            rcases f₂ with ⟨t₂, _⟩
                            cases t₂ with
                            | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                            | U01 | U001 => nomatch hsm
                      · nomatch hsm
                      · nomatch hsm
                  | cons fR rr =>
                      rcases fR with ⟨tR, _⟩
                      cases tR with
                      | W01 | W001 => exact False.elim hvm
                      | W1 =>
                          cases dL' with
                          | zero => nomatch hsm
                          | succ _ =>
                              dsimp only [stepMacro] at hsm
                              split at hsm <;> nomatch hsm

def topGadgetL : List (TokL × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: _ => (specL.word t) ^ (specL.stride t * d + specL.offset t)

def tailWordRunL : List (TokL × ℕ) → List (List (Fin 2) × ℕ)
  | [] => []
  | _ :: rest => rest.map fun (t, d) => (specL.word t, specL.stride t * d + specL.offset t)

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topGadgetL s.2.1), .wordRun (tailWordRunL s.2.1)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (s.2.2.map fun (t, d) => (specR.word t, specR.stride t * d + specR.offset t))]

theorem evalSegRegion_wordRun_L : ∀ (xs : List (TokL × ℕ)),
    evalSegRegion (.wordRun (xs.map fun (t, d) =>
      (specL.word t, specL.stride t * d + specL.offset t))) +> (default : ListBlank (Fin 2)) =
    eL xs
  | [] => by simp [evalSegRegion, eL, encHalf, encRegs, encRegsAux, specL]
  | (t, d) :: rest => by
      simp only [List.map_cons, evalSegRegion, eL, encHalf_cons]
      rw [append_assoc_blank, evalSegRegion_wordRun_L rest]

theorem evalSegRegion_wordRun_R : ∀ (xs : List (TokR × ℕ)),
    evalSegRegion (.wordRun (xs.map fun (t, d) =>
      (specR.word t, specR.stride t * d + specR.offset t))) +> (default : ListBlank (Fin 2)) =
    eR xs
  | [] => by simp [evalSegRegion, eR, encHalf, encRegs, encRegsAux, specR]
  | (t, d) :: rest => by
      simp only [List.map_cons, evalSegRegion, eR, encHalf_cons]
      rw [append_assoc_blank, evalSegRegion_wordRun_R rest]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = eL s.2.1 := by
  dsimp [segsL, evalSegmentedHalf]
  cases s.2.1 with
  | nil => simp [topGadgetL, tailWordRunL, evalSegRegion, eL, encHalf, encRegs, encRegsAux, specL]
  | cons head tail =>
      rcases head with ⟨t, d⟩
      dsimp [topGadgetL, tailWordRunL]
      rw [evalSegRegion_wordRun_L tail]
      simp only [evalSegRegion, eL]; rfl

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = eR s.2.2 := by
  simpa only [segsR, evalSegmentedHalf] using evalSegRegion_wordRun_R s.2.2

private theorem noFactor_0001_rep01 : ∀ (n : ℕ) {t : ListBlank (Fin 2)},
    NoFactor [0, 0, 0, 1] t → NoFactor [0, 0, 0, 1] (([0, 1] ^ n) +> t)
  | 0, _, ht => ht
  | n + 1, _, ht => by
      rw [show ([0, 1] : List (Fin 2)) ^ (n + 1) = [0, 1] ++ ([0, 1] : List (Fin 2)) ^ n from rfl,
        append_assoc_blank]
      exact noFactor_0001_zero_oWord 0 (noFactor_0001_rep01 n ht)

private theorem noFactor_0001_rep1 : ∀ (n : ℕ) {t : ListBlank (Fin 2)},
    NoFactor [0, 0, 0, 1] t → NoFactor [0, 0, 0, 1] (([1] ^ n) +> t)
  | 0, _, ht => ht
  | n + 1, _, ht => by
      rw [show ([1] : List (Fin 2)) ^ (n + 1) = [1] ++ ([1] : List (Fin 2)) ^ n from rfl,
        append_assoc_blank]
      exact noFactor_0001_one_cons (noFactor_0001_rep1 n ht)

private theorem noFactor_0001_eL : ∀ xs : List (TokL × ℕ), NoFactor [0, 0, 0, 1] (eL xs)
  | [] => noFactor_0001_default
  | (.U1, d) :: rest => by
      rw [eL, encHalf_cons, show specL.stride .U1 = 1 by rfl, show specL.offset .U1 = 1 by rfl,
        Nat.one_mul]
      exact noFactor_0001_rep1 (d + 1) (noFactor_0001_eL rest)
  | (.U01, d) :: rest => by
      rw [eL, encHalf_cons, show specL.stride .U01 = 1 by rfl, show specL.offset .U01 = 1 by rfl,
        Nat.one_mul]
      exact noFactor_0001_rep01 (d + 1) (noFactor_0001_eL rest)
  | (.U001, _) :: rest => by
      rw [eL, encHalf_cons, show specL.stride .U001 = 0 by rfl, show specL.offset .U001 = 1 by rfl,
        Nat.zero_mul, Nat.zero_add]
      exact noFactor_0001_zero_zero_oWord 0 (noFactor_0001_eL rest)

private theorem noFactor_0001_eR : ∀ xs : List (TokR × ℕ), NoFactor [0, 0, 0, 1] (eR xs)
  | [] => noFactor_0001_default
  | (.W1, d) :: rest => by
      rw [eR, encHalf_cons, show specR.stride .W1 = 1 by rfl, show specR.offset .W1 = 1 by rfl,
        Nat.one_mul]
      exact noFactor_0001_rep1 (d + 1) (noFactor_0001_eR rest)
  | (.W01, d) :: rest => by
      rw [eR, encHalf_cons, show specR.stride .W01 = 1 by rfl, show specR.offset .W01 = 1 by rfl,
        Nat.one_mul]
      exact noFactor_0001_rep01 (d + 1) (noFactor_0001_eR rest)
  | (.W001, _) :: rest => by
      rw [eR, encHalf_cons, show specR.stride .W001 = 0 by rfl, show specR.offset .W001 = 1 by rfl,
        Nat.zero_mul, Nat.zero_add]
      exact noFactor_0001_zero_zero_oWord 0 (noFactor_0001_eR rest)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1] fun s _ => by
    rw [evalSegmentedHalf_segsL]
    exact noFactor_0001_eL s.2.1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 1] fun s _ => by
    rw [evalSegmentedHalf_segsR]
    exact noFactor_0001_eR s.2.2

def s₀ : SegState := (.FwdD, [(.U01, 0), (.U1, 0)], [])

theorem s₀_valid : ValidSeg s₀ :=
  ⟨⟨(fun hs => nomatch hs), (fun _ h => nomatch h), (fun hs => nomatch hs)⟩,
    trivial, trivial, trivial, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSeg s₀ :=
  ⟨3, by decide, chkLR 3 0 3 [] [] [0, 1, 1] [] rfl rfl (by decide)⟩

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalSeg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalSeg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
      rcases segmented_step_sound s s' hv hsm with ⟨hv', hplus⟩
      exact ⟨evalSeg s', hplus, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
      rcases stepMacro_none_halts s hv hsm with ⟨n_h, cfg_h, hn1, htr, hhalt⟩
      exact ⟨cfg_h, ⟨n_h, hn1, htr⟩, Or.inr hhalt⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalSeg
    ⟨[.MidE, .SweepA, .FwdD], by decide, by decide, fun m => by cases m <;> decide⟩
    (fun s _ => ⟨by simp [segsL], by simp [segsR]⟩)
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      fun s _ hm => by
        rcases s with ⟨m', L, R⟩
        dsimp [modeOf] at hm
        subst hm
        rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
        exact Or.inr (Or.inr rfl)⟩)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, s₀_valid, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD
