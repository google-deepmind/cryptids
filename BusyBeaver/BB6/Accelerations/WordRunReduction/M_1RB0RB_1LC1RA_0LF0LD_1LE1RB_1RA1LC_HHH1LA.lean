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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Busy Beaver Holdout `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | DL
  | AR
  | BR
  | SweepR
  deriving DecidableEq

private inductive TokL where
  | L1
  | L01
  | L6
  deriving DecidableEq

private inductive TokR where
  | R1
  | R01
  | R6
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L6 => [0, 1, 1, 1, 1, 1]
  stride
    | .L6 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R6 => [0, 1, 1, 1, 1, 1]
  stride
    | .R6 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .DL => 3
  | .AR => 0
  | .BR => 1
  | .SweepR => 1

private def vL : WordMode → HalfTapeView (Fin 2)
  | .DL => .id []
  | .AR => .id [1]
  | .BR => .id []
  | .SweepR => .id [0, 1, 0, 1]

private def vR : WordMode → HalfTapeView (Fin 2)
  | _ => .id []

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .DL => (applyView (vL .DL) (encHalf specL s.regsL s.L)) <{{qMode .DL}}
      (applyView (vR .DL) (encHalf specR s.regsR s.R))
  | m => (applyView (vL m) (encHalf specL s.regsL s.L)) {{qMode m}}>
      (applyView (vR m) (encHalf specR s.regsR s.R))

private def ValidL : Bool → List (TokL × ℕ) → Prop
  | _, [] => True
  | b, (.L1, _) :: rest => ValidL (!b) rest
  | false, (.L01, _) :: rest => ValidL false rest
  | false, (.L6, _) :: rest => ValidL false rest
  | true, _ :: _ => False

private def HeadNotR1 : List (TokR × ℕ) → Prop
  | (.R1, _) :: _ => False
  | _ => True

private def ValidMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .DL => (ValidL false L ∨ ValidL true L) ∧ HeadNotR1 R
  | .AR => ValidL false L
  | .SweepR => ValidL false L
  | .BR => ValidL false L ∨ (ValidL true L ∧ HeadNotR1 R)

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧ ValidMode s.mode s.L s.R

private abbrev pushL6 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .L6 n L
private abbrev pushR6 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .R6 n R

private def peelL6 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L6, d) :: rest

private def peelR6 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R6, d) :: rest

private def stepCL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Option Sys :=
  match L with
  | [] => none
  | (.L1, _) :: lr => some (mkSys .DL lr ((.R01, 0) :: R))
  | (.L01, _) :: lr =>
      let rr := (.R1, 0) :: (.R01, 0) :: R
      match lr with
      | [] => some (mkSys .BR [(.L1, 0)] rr)
      | (.L1, _) :: [] => some (mkSys .BR [] rr)
      | (.L1, _) :: (.L1, _) :: lr₃ => some (mkSys .BR ((.L01, 0) :: lr₃) rr)
      | (.L1, _) :: _ => none
      | (.L01, _) :: lr₂ => some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: lr₂) rr)
      | (.L6, d₂) :: lr₂ =>
          some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: (.L1, 0) :: (.L1, 0) ::
            (.L1, 0) :: (.L1, 0) :: peelL6 d₂ lr₂) rr)
  | (.L6, d) :: lr =>
      some (mkSys .AR ((.L1, 0) :: (.L1, 0) :: (.L01, 0) :: (.L1, 0) ::
        (.L1, 0) :: peelL6 d lr) R)

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .DL =>
      match s.L with
      | [] => some (mkSys .BR [(.L01, 0)] s.R)
      | (.L1, d) :: lr => some (mkSys .BR ((.L1, d) :: lr) s.R)
      | (.L01, _) :: lr => stepCL lr ((.R1, 0) :: s.R)
      | (.L6, d) :: lr => some (mkSys .DL lr (pushR6 d s.R))
  | .AR =>
      match s.R with
      | [] => some (mkSys .DL ((.L1, 0) :: s.L) [(.R01, 0)])
      | (.R1, _) :: rr => some (mkSys .BR ((.L01, 0) :: s.L) rr)
      | (.R01, _) :: rr => some (mkSys .AR ((.L1, 0) :: (.L1, 0) :: s.L) rr)
      | (.R6, d) :: rr =>
          some (mkSys .AR ((.L01, 0) :: (.L01, 0) :: (.L1, 0) :: (.L1, 0) :: s.L) (peelR6 d rr))
  | .BR =>
      match s.R with
      | [] => stepCL s.L []
      | (.R1, _) :: rr =>
          match s.L, rr with
          | (.L01, _) :: lr, (.R1, _) :: rr₂ => some (mkSys .SweepR lr rr₂)
          | _, _ => some (mkSys .AR s.L rr)
      | (.R01, _) :: rr => stepCL s.L ((.R1, 0) :: rr)
      | (.R6, d) :: rr =>
          stepCL s.L ((.R1, 0) :: (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: peelR6 d rr)
  | .SweepR =>
      match s.R with
      | [] => some (mkSys .AR ((.L1, 0) :: (.L1, 0) :: (.L1, 0) :: (.L1, 0) :: s.L) [])
      | (.R1, _) :: rr => some (mkSys .AR ((.L01, 0) :: (.L01, 0) :: s.L) rr)
      | (.R01, _) :: rr => some (mkSys .BR (pushL6 0 s.L) rr)
      | (.R6, d) :: rr => some (mkSys .SweepR (pushL6 d s.L) rr)

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R
private abbrev cfgCL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (eL L) <{{2}} ([1] +> eR R)

private theorem evalCfg_DL (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.DL, rL, rR, L, R⟩ = (eL L) <{{3}} (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_AR (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.AR, rL, rR, L, R⟩ = ([1] +> eL L) {{0}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_BR (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.BR, rL, rR, L, R⟩ = (eL L) {{1}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_SweepR (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.SweepR, rL, rR, L, R⟩ = ([0, 1, 0, 1] +> eL L) {{1}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem headLeft_nil_eq (q : Fin 6) (rs : List (Fin 2)) (r : ListBlank (Fin 2)) :
    ((default : ListBlank (Fin 2)) <{{q}} (rs +> r)) = (([] +> default) {{q}}>
      ((0 :: rs) +> r)) := by
  have hd : (default : ListBlank (Fin 2)).head = 0 := rfl
  have tl : (default : ListBlank (Fin 2)).tail = default := rfl
  simp [hd, tl, ListBlank.append]

private theorem step_to_headLeft (q q' : Fin 6) (x w : Fin 2) (rs : List (Fin 2))
    (l r : ListBlank (Fin 2))
    (hm : target_tm q x = some (some q', Stmt.write w Dir.left)) :
    ((l {{q}}> ((x :: rs) +> r)) [target_tm]⊢ (l <{{q'}} ((w :: rs) +> r))) := by
  simp [step, hm, Turing.Tape.write, Turing.Tape.move, ListBlank.append]

private theorem chk_eq {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound n q ls rs q' ls' rs' l r hbl hbr hc

private theorem chk {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false false n q q' ls rs ls' rs' l r (fun h => nomatch h) (fun h => nomatch h) h₁ h₂ hc

private theorem chkL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r))
    (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true false n q q' ls rs ls' rs' default r (fun _ => rfl) (fun h => nomatch h) h₁ h₂ hc

private theorem chkR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default))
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

private theorem chk_to_DL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) <{{3}} ((0 :: rs') +> r))
    (hc : checkHeadRight bl br target_tm m q ls rs 2 ls' (1 :: rs') = true) :
    c₁ [target_tm]⊢^{m + 1} c₂ :=
  h₂ ▸ Counter.multiStep_trans target_tm _ _ _ m 1
    (chk_eq bl br m q 2 ls rs ls' (1 :: rs') l r hbl hbr h₁ rfl hc)
    (step_to_headLeft 2 3 1 0 rs' (ls' +> l) r rfl)

private theorem eL_f {t : TokL} (d : ℕ) (L : List (TokL × ℕ)) (ht : specL.stride t = 0 := by
    decide) :
    eL ((t, d) :: L) = specL.word t +> eL L := by
  rw [eL, encHalf_cons, ht, Nat.zero_mul]; cases t <;> first | contradiction | rfl

private theorem eR_f {t : TokR} (d : ℕ) (R : List (TokR × ℕ)) (ht : specR.stride t = 0 := by
    decide) :
    eR ((t, d) :: R) = specR.word t +> eR R := by
  rw [eR, encHalf_cons, ht, Nat.zero_mul]; cases t <;> first | contradiction | rfl

private theorem eL_L6 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.L6, d) :: L) = (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  rw [eL, encHalf_cons, show specL.stride .L6 = 1 from rfl,
    show specL.word .L6 = [0, 1, 1, 1, 1, 1] from rfl, show specL.offset .L6 = 1 from rfl,
      Nat.one_mul]

private theorem eR_R6 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.R6, d) :: R) = (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .R6 = 1 from rfl,
    show specR.word .R6 = [0, 1, 1, 1, 1, 1] from rfl, show specR.offset .R6 = 1 from rfl,
      Nat.one_mul]

private theorem eL_pushL6 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushL6 n L) = (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eR_pushR6 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushR6 n R) = (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eL_l6_peel : ∀ (d : ℕ) (L : List (TokL × ℕ)),
    eL ((.L6, d) :: L) = [0, 1, 1, 1, 1, 1] +> eL (peelL6 d L)
  | 0, L => by rw [eL_L6]; rfl
  | d + 1, L => by
      rw [eL_L6, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [0, 1, 1, 1, 1, 1] +> eL ((.L6, d) :: L); rw [eL_L6]; rfl

private theorem eR_r6_peel : ∀ (d : ℕ) (R : List (TokR × ℕ)),
    eR ((.R6, d) :: R) = [0, 1, 1, 1, 1, 1] +> eR (peelR6 d R)
  | 0, R => by rw [eR_R6]; rfl
  | d + 1, R => by
      rw [eR_R6, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [0, 1, 1, 1, 1, 1] +> eR ((.R6, d) :: R); rw [eR_R6]; rfl

private theorem mrgL_peelL6 {d₀ : ℕ} {rest : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.L6, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specL (peelL6 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelL6]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons _ _ => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgR_peelR6 {d₀ : ℕ} {rest : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.R6, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specR (peelR6 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelR6]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons _ _ => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgL_l1 {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL ((.L1, 0) :: L) := mergedRunFrames_cons_fixed rfl h
private theorem mrgL_l01 {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL ((.L01, 0) :: L) := mergedRunFrames_cons_fixed rfl h
private theorem mrgR_r1 {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.R1, 0) :: R) := mergedRunFrames_cons_fixed rfl h
private theorem mrgR_r01 {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.R01, 0) :: R) := mergedRunFrames_cons_fixed rfl h

private theorem mrgR_d_zero {t : TokR} {d : ℕ} {rest : List (TokR × ℕ)}
    (ht : specR.stride t = 0) (hm : MergedRunFrames specR ((t, d) :: rest)) : d = 0 := by
  cases rest with
  | nil => exact hm ht
  | cons _ _ => exact hm.1 ht

private theorem validL_pushL6 (n : ℕ) {L : List (TokL × ℕ)} (h : ValidL false L) :
    ValidL false (pushL6 n L) := by
  cases L with
  | nil => trivial
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> exact h

private theorem validL_peelL6 {d₀ : ℕ} {rest : List (TokL × ℕ)}
    (h : ValidL false ((.L6, d₀) :: rest)) (d : ℕ) : ValidL false (peelL6 d rest) := by
  cases d <;> exact h

private theorem headNotR1_pushR6 (n : ℕ) (R : List (TokR × ℕ)) : HeadNotR1 (pushR6 n R) := by
  cases R with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem len_pushRun_ge {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    ∀ xs : List (Tok × ℕ), xs.length ≤ (pushRun t k xs).length
  | [] => Nat.zero_le _
  | (t', d) :: rest => by
      change ((t', d) :: rest).length ≤
        (if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest).length
      split <;> simp

private theorem len_peelL6_ge (d : ℕ) (r : List (TokL × ℕ)) : r.length ≤ (peelL6 d r).length := by
  cases d <;> simp [peelL6]

private theorem len_peelR6_ge (d : ℕ) (r : List (TokR × ℕ)) : r.length ≤ (peelR6 d r).length := by
  cases d <;> simp [peelR6]

private theorem not_popsTop_of_len_le {Tok : Type*} {xs xs' : List (Tok × ℕ)}
    (h : xs.length ≤ xs'.length) : ¬ PopsTop xs xs' := by
  rintro ⟨_, rfl⟩; simp at h

private theorem popsTop_peelR6 {f : TokR × ℕ} {d : ℕ} {r : List (TokR × ℕ)}
    (h : PopsTop (f :: r) (peelR6 d r)) : d = 0 := by
  cases d with
  | zero => rfl
  | succ k =>
      rcases h with ⟨_, heq⟩; dsimp [peelR6] at heq
      injection heq with _ ht; have := congrArg List.length ht; simp at this

private theorem progGe2 {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n)
    (hR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  ⟨by omega, fun _ _ => hn, fun _ _ => hn, hL, hR⟩

private theorem prog1_same {s s' : Sys} (hL : s'.L = s.L) (hR : s'.R = s.R) :
    StrictFrameProgress specL specR s s' 1 :=
  ⟨le_rfl,
   fun hd _ => absurd ⟨[], [], s.L, rfl, hL, le_rfl⟩ hd,
   fun hd _ => absurd ⟨[], [], s.R, rfl, hR, le_rfl⟩ hd,
   fun hp => False.elim (not_popsTop_of_len_le (hL ▸ le_rfl) hp),
   fun hp => False.elim (not_popsTop_of_len_le (hR ▸ le_rfl) hp)⟩

private theorem prog1_popR1 {s s' : Sys} {d : ℕ} {rr : List (TokR × ℕ)}
    (hd : d = 0) (hR : s.R = (.R1, d) :: rr)
    (hgrowL : stackBitLen specL s.L ≤ stackBitLen specL s'.L)
    (hlenL : s.L.length ≤ s'.L.length) :
    StrictFrameProgress specL specR s s' 1 := by
  refine ⟨le_rfl,
    fun hdL _ => absurd (preservesOrGrows_of_bitLen_le hgrowL) hdL,
    fun _ h2 => ?_,
    fun hp => False.elim (not_popsTop_of_len_le hlenL hp),
    fun _ => ?_⟩
  · rw [hR, hd] at h2; simp [topFrameBitLen, frameBitLen, specR] at h2
  · rw [hR, hd]; simp [topFrameBitLen, frameBitLen, specR]

private theorem step12_L6 (l r : ListBlank (Fin 2)) :
    (([0, 1, 1, 1, 1, 1] +> l) <{{3}} r) [target_tm]⊢^{12}
      (l <{{3}} ([0, 1, 1, 1, 1, 1] +> r)) :=
  chk_to_DL false false 11 3 [1, 1, 1, 1, 1] [0] [] [1, 1, 1, 1, 1] l r
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 3 0 [1, 1, 1, 1, 1] [] l r) rfl (by decide)

private theorem walkL6 : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
    (((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> l) <{{3}} r) [target_tm]⊢^{12 * k}
      (l <{{3}} ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> r))
  | 0, l, r => by simp
  | k + 1, l, r => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := step12_L6 ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> l) r
      have h2 := walkL6 k l ([0, 1, 1, 1, 1, 1] +> r)
      rw [← append_assoc_blank (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) [0, 1, 1, 1, 1, 1] r,
        ← Counter.pow_succ_right] at h2
      rw [show 12 * (k + 1) = 12 + 12 * k by ring]
      exact Counter.multiStep_trans target_tm _ _ _ 12 (12 * k) h1 h2

private theorem sweepDL_L6 (d : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (evalCfg (mkSys .DL ((.L6, d) :: lr) R)) [target_tm]⊢^{12 * (d + 1)}
      evalCfg (mkSys .DL lr (pushR6 d R)) := by
  dsimp only [mkSys]; rw [evalCfg_DL, evalCfg_DL, eL_L6, eR_pushR6]
  exact walkL6 (d + 1) (eL lr) (eR R)

private theorem sweepSweepR_R6 (L : List (TokL × ℕ)) (d : ℕ) (rr : List (TokR × ℕ)) :
    (evalCfg (mkSys .SweepR L ((.R6, d) :: rr))) [target_tm]⊢^{12 * (d + 1)}
      evalCfg (mkSys .SweepR (pushL6 d L) rr) := by
  dsimp only [mkSys]; rw [evalCfg_SweepR, evalCfg_SweepR, eR_R6, eL_pushL6]
  exact walkWordRight (M := target_tm) 12 1 [0, 1, 0, 1] [0, 1, 1, 1, 1, 1] [] [0, 1, 1, 1, 1, 1]
    (by decide) (d + 1) (eL L) (eR rr)

private theorem stepCL_sound (L : List (TokL × ℕ)) (R' : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R')
    (hvL : ValidL false L ∨ ValidL true L) (hsm : stepCL L R' = some s') :
    ValidState s' ∧ ∃ m, 1 ≤ m ∧ R'.length ≤ s'.R.length ∧
      (PopsTop L s'.L → topFrameBitLen specL L ≤ 1) ∧
      ((cfgCL L R') [target_tm]⊢^{m} evalCfg s') := by
  cases L with
  | nil => nomatch hsm
  | cons f lr =>
      rcases f with ⟨t, d⟩; cases t with
      | L1 =>
          dsimp [stepCL] at hsm; injection hsm with hs'; subst hs'
          have hd : d = 0 := by cases lr with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
          subst hd
          refine ⟨⟨mergedRunFrames_tail hmL, mrgR_r01 hmR, hvL.symm, trivial⟩,
            1, le_rfl, Nat.le_succ _,
            fun _ => by simp [topFrameBitLen, frameBitLen, specL], ?_⟩
          dsimp only [mkSys, cfgCL]; rw [evalCfg_DL, eL_f 0 lr, eR_f 0 R']
          dsimp only [specL, specR]
          rw [cfg_headLeft_eq_headRight 2 1 [] [1] (eL lr) (eR R')]
          exact step_to_headLeft 2 3 1 0 [1] (eL lr) (eR R') rfl
      | L01 =>
          have hvf : ValidL false lr := hvL.elim id False.elim
          have hmRR : MergedRunFrames specR ((.R1, 0) :: (.R01, 0) :: R') := mrgR_r1 (mrgR_r01 hmR)
          cases lr with
          | nil =>
              dsimp [stepCL] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨(fun _ => rfl), hmRR, Or.inl trivial⟩,
                3, by decide, by simp; omega,
                fun hp => False.elim (not_popsTop_of_len_le (by simp) hp), ?_⟩
              dsimp only [mkSys, cfgCL]; rw [evalCfg_BR, eL_f d [], eL_f 0 [], eR_f 0 _, eR_f 0 R']
              exact chkL 3 2 1 [1] [0, 1] [1] [1, 0, 1] (eR R')
                (cfg_headLeft_eq_headRight 2 0 [1] [1] default (eR R')) rfl (by decide)
          | cons f₂ lr₂ =>
              rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
              | L1 =>
                  cases lr₂ with
                  | nil =>
                      dsimp [stepCL] at hsm; injection hsm with hs'; subst hs'
                      refine ⟨⟨trivial, hmRR, Or.inl trivial⟩,
                        3, by decide, by simp; omega,
                        (fun hp => by rcases hp with ⟨_, h⟩; nomatch h), ?_⟩
                      dsimp only [mkSys, cfgCL];
                      rw [evalCfg_BR, eL_f d _, eL_f d₂ [], eR_f 0 _, eR_f 0 R']
                      exact chkL 3 2 1 [1, 1] [0, 1] [] [1, 0, 1] (eR R')
                        (cfg_headLeft_eq_headRight 2 0 [1, 1] [1] default (eR R')) rfl (by decide)
                  | cons f₃ lr₃ =>
                      rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                      | L01 | L6 => nomatch hsm
                      | L1 =>
                          dsimp [stepCL] at hsm; injection hsm with hs'; subst hs'
                          have hm₃ := mergedRunFrames_tail (mergedRunFrames_tail
                            (mergedRunFrames_tail hmL))
                          refine ⟨⟨mrgL_l01 hm₃, hmRR, Or.inl hvf⟩,
                            3, by decide, by simp; omega,
                            fun ⟨_, h⟩ => by
                              injection h with _ h2; have := congrArg List.length h2;
                              simp at this, ?_⟩
                          dsimp only [mkSys, cfgCL]
                          rw [evalCfg_BR, eL_f d _, eL_f d₂ _, eL_f d₃ lr₃, eL_f 0 lr₃, eR_f 0 _,
                            eR_f 0 R']
                          exact chk 3 2 1 [1, 1, 1] [0, 1] [0, 1] [1, 0, 1] (eL lr₃) (eR R')
                            (cfg_headLeft_eq_headRight 2 0 [1, 1, 1] [1] (eL lr₃) (eR R')) rfl (by
                              decide)
              | L01 =>
                  dsimp [stepCL] at hsm; injection hsm with hs'; subst hs'
                  have hm₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                  refine ⟨⟨mrgL_l1 (mrgL_l1 hm₂), hmRR, Or.inl hvf⟩,
                    3, by decide, by simp; omega,
                    fun hp => False.elim (not_popsTop_of_len_le (by simp) hp), ?_⟩
                  dsimp only [mkSys, cfgCL]
                  rw [evalCfg_BR, eL_f d _, eL_f d₂ lr₂, eL_f 0 _, eL_f 0 lr₂, eR_f 0 _, eR_f 0 R']
                  exact chk 3 2 1 [1, 0, 1] [0, 1] [1, 1] [1, 0, 1] (eL lr₂) (eR R')
                    (cfg_headLeft_eq_headRight 2 0 [1, 0, 1] [1] (eL lr₂) (eR R')) rfl (by decide)
              | L6 =>
                  dsimp [stepCL] at hsm; injection hsm with hs'; subst hs'
                  have hm₁ := mergedRunFrames_tail hmL
                  refine ⟨⟨mrgL_l1 (mrgL_l1 (mrgL_l1 (mrgL_l1 (mrgL_l1
                    (mrgL_l1 (mrgL_peelL6 hm₁ d₂)))))),
                    hmRR, Or.inl (validL_peelL6 hvf d₂)⟩,
                    3, by decide, by simp; omega,
                    fun hp => False.elim (not_popsTop_of_len_le
                      (by have := len_peelL6_ge d₂ lr₂; simp; omega) hp), ?_⟩
                  dsimp only [mkSys, cfgCL]
                  rw [evalCfg_BR, eL_f d _, eL_l6_peel d₂ lr₂,
                    eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _, eR_f 0 _, eR_f 0 R']
                  exact chk 3 2 1 [1, 0, 1, 1, 1, 1, 1] [0, 1] [1, 1, 1, 1, 1, 1] [1, 0, 1]
                    (eL (peelL6 d₂ lr₂)) (eR R')
                    (cfg_headLeft_eq_headRight 2 0 [1, 0, 1, 1, 1, 1,
                      1] [1] (eL (peelL6 d₂ lr₂)) (eR R'))
                    rfl (by decide)
      | L6 =>
          dsimp [stepCL] at hsm; injection hsm with hs'; subst hs'
          have hvf : ValidL false ((.L6, d) :: lr) := hvL.elim id False.elim
          refine ⟨⟨mrgL_l1 (mrgL_l1 (mrgL_l01 (mrgL_l1 (mrgL_l1 (mrgL_peelL6 hmL d))))),
            hmR, validL_peelL6 hvf d⟩,
            6, by decide, le_rfl,
            fun hp => False.elim (not_popsTop_of_len_le
              (by have := len_peelL6_ge d lr; simp; omega) hp), ?_⟩
          dsimp only [mkSys, cfgCL]
          rw [evalCfg_AR, eL_l6_peel d lr, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _]
          exact chk 6 2 0 [1, 1, 1, 1, 1] [0, 1] [1, 1, 1, 0, 1, 1, 1] []
            (eL (peelL6 d lr)) (eR R')
            (cfg_headLeft_eq_headRight 2 0 [1, 1, 1, 1, 1] [1] (eL (peelL6 d lr)) (eR R'))
            rfl (by decide)

private theorem br_to_ar (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (d : ℕ) (rr : List (TokR × ℕ))
    (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR ((.R1, d) :: rr))
    (hvf : ValidL false L) :
    ValidState (mkSys .AR L rr) ∧
      ∃ n, StrictFrameProgress specL specR ⟨.BR, rL, rR, L, (.R1, d) :: rr⟩ (mkSys .AR L rr) n ∧
        ((evalCfg ⟨.BR, rL, rR, L, (.R1, d) :: rr⟩) [target_tm]⊢^{n} evalCfg (mkSys .AR L rr)) := by
  have hd := mrgR_d_zero rfl hmR
  refine ⟨⟨hmL, mergedRunFrames_tail hmR, hvf⟩, 1,
    prog1_popR1 hd rfl le_rfl le_rfl, ?_⟩
  dsimp only [mkSys]; rw [evalCfg_BR, evalCfg_AR, eR_f d rr]
  exact chk 1 1 0 [] [1] [1] [] (eL L) (eR rr) rfl rfl (by decide)

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s)
    (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨m, rL, rR, L, R⟩; rcases hv with ⟨hmL, hmR, hvh⟩
  cases m with
  | DL =>
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨(fun _ => rfl), hmR, Or.inl trivial⟩, 3,
            progGe2 (by decide) (fun ⟨_, h⟩ => nomatch h)
              (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
          dsimp only [mkSys]; rw [evalCfg_DL, evalCfg_BR, eL_f 0 []]
          exact chkL 3 3 1 [] [0] [0, 1] [] (eR R)
            (headLeft_nil_eq 3 [] (eR R)) rfl (by decide)
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | L1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hvb : ValidMode .BR ((.L1, dL) :: lr) R := by
                rcases hvh.1 with h1 | h2
                · exact Or.inl h1
                · exact Or.inr ⟨h2, hvh.2⟩
              refine ⟨⟨hmL, hmR, hvb⟩, 1, prog1_same rfl rfl, ?_⟩
              dsimp only [mkSys]; rw [evalCfg_DL, evalCfg_BR, eL_f dL lr]
              exact chk 1 3 1 [] [1] [1] [] (eL lr) (eR R)
                (cfg_headLeft_eq_headRight 3 1 [] [] (eL lr) (eR R)) rfl (by decide)
          | L01 =>
              dsimp [stepMacro] at hsm
              have hdL : dL = 0 := by cases lr with
                | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
              subst hdL
              have hvf : ValidL false lr := hvh.1.elim id False.elim
              have hpre : (evalCfg ⟨.DL, rL, rR, (.L01, 0) :: lr, R⟩) [target_tm]⊢^{2}
                  cfgCL lr ((.R1, 0) :: R) := by
                rw [evalCfg_DL, eL_f 0 lr]; dsimp only [cfgCL]; rw [eR_f 0 R]
                exact Counter.multiStep_trans target_tm _ _ _ 1 1
                  (chk 1 3 4 [1] [0] [] [1, 1] (eL lr) (eR R)
                    (cfg_headLeft_eq_headRight 3 0 [1] [] (eL lr) (eR R)) rfl (by decide))
                  (step_to_headLeft 4 2 1 1 [1] (eL lr) (eR R) rfl)
              rcases stepCL_sound lr ((.R1, 0) :: R) s' (mergedRunFrames_tail hmL)
                (mrgR_r1 hmR) (Or.inl hvf) hsm with ⟨hvs, m, hm1, hlenR, _, hcl⟩
              exact ⟨hvs, 2 + m,
                progGe2 (by omega)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le
                    (Nat.le_trans (Nat.le_succ _) hlenR) hp)),
                Counter.multiStep_trans target_tm _ _ _ 2 m hpre hcl⟩
          | L6 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hvf : ValidL false lr := hvh.1.elim id False.elim
              refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_pushRun (by decide) dL hmR,
                Or.inl hvf, headNotR1_pushR6 dL R⟩, 12 * (dL + 1),
                progGe2 (by omega)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .R6 dL R) hp)), ?_⟩
              simpa only [evalCfg_DL, mkSys] using sweepDL_L6 dL lr R
  | AR =>
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨mrgL_l1 hmL, (fun _ => rfl), Or.inr hvh, trivial⟩, 3,
            progGe2 (by decide)
              (fun hp => False.elim (not_popsTop_of_len_le (Nat.le_succ _) hp))
              (fun ⟨_, h⟩ => nomatch h), ?_⟩
          dsimp only [mkSys]; rw [evalCfg_AR, evalCfg_DL, eL_f 0 L, eR_f 0 []]
          exact chk_to_DL false true 2 0 [1] [] [1] [1] (eL L) default
            (fun h => nomatch h) (fun _ => rfl) rfl rfl (by decide)
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | R1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hd := mrgR_d_zero rfl hmR
              refine ⟨⟨mrgL_l01 hmL, mergedRunFrames_tail hmR, Or.inl hvh⟩, 1,
                prog1_popR1 hd rfl
                  (by simp [stackBitLen, frameBitLen, specL]) (Nat.le_succ _), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_AR, evalCfg_BR, eL_f 0 L, eR_f dR rr]
              exact chk 1 0 1 [1] [1] [0, 1] [] (eL L) (eR rr) rfl rfl (by decide)
          | R01 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hd := mrgR_d_zero rfl hmR; subst hd
              refine ⟨⟨mrgL_l1 (mrgL_l1 hmL), mergedRunFrames_tail hmR, hvh⟩, 2,
                progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp; omega) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_AR, evalCfg_AR, eL_f 0 _, eL_f 0 L, eR_f 0 rr]
              exact chk 2 0 0 [1] [0, 1] [1, 1, 1] [] (eL L) (eR rr) rfl rfl (by decide)
          | R6 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mrgL_l01 (mrgL_l01 (mrgL_l1 (mrgL_l1 hmL))), mrgR_peelR6 hmR dR, hvh⟩, 6,
                progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp; omega) hp))
                  (fun hp => by
                    have hd := popsTop_peelR6 hp; subst hd
                    simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              dsimp only [mkSys]
              rw [evalCfg_AR, evalCfg_AR, eR_r6_peel dR rr, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 L]
              exact chk 6 0 0 [1] [0, 1, 1, 1, 1, 1] [1, 0, 1, 0, 1, 1, 1] []
                (eL L) (eR (peelR6 dR rr)) rfl rfl (by decide)
  | BR =>
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm
          have hpre : (evalCfg ⟨.BR, rL, rR, L, []⟩) [target_tm]⊢^{1} cfgCL L [] := by
            rw [evalCfg_BR]; dsimp only [cfgCL]
            change ((eL L) {{1}}> default) [target_tm]⊢^{1} ((eL L) <{{2}} ([1] +> default))
            conv_lhs => rw [← Counter.zero_cons_default]
            exact step_to_headLeft 1 2 0 1 [] (eL L) default rfl
          rcases stepCL_sound L [] s' hmL trivial
            (hvh.elim Or.inl (fun h => Or.inr h.1)) hsm with ⟨hvs, m, hm1, _, hpL, hcl⟩
          exact ⟨hvs, 1 + m,
            progGe2 (by omega)
              (fun hp => Nat.le_trans (hpL hp) (by omega))
              (fun ⟨_, h⟩ => nomatch h),
            Counter.multiStep_trans target_tm _ _ _ 1 m hpre hcl⟩
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | R1 =>
              have hvf : ValidL false L := hvh.elim id (fun h => False.elim h.2)
              cases L with
              | nil =>
                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                  exact br_to_ar rL rR [] dR rr hmL hmR hvf
              | cons fL lr =>
                  rcases fL with ⟨tL, dL⟩; cases tL with
                  | L1 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      exact br_to_ar rL rR ((.L1, dL) :: lr) dR rr hmL hmR hvf
                  | L6 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      exact br_to_ar rL rR ((.L6, dL) :: lr) dR rr hmL hmR hvf
                  | L01 =>
                      cases rr with
                      | nil =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          exact br_to_ar rL rR ((.L01, dL) :: lr) dR [] hmL hmR hvf
                      | cons fR₂ rr₂ =>
                          rcases fR₂ with ⟨tR₂, dR₂⟩; cases tR₂ with
                          | R01 =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              exact br_to_ar rL rR ((.L01, dL) :: lr) dR
                                ((.R01, dR₂) :: rr₂) hmL hmR hvf
                          | R6 =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              exact br_to_ar rL rR ((.L01, dL) :: lr) dR
                                ((.R6, dR₂) :: rr₂) hmL hmR hvf
                          | R1 =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              have hdL : dL = 0 := by
                                cases lr with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
                              subst hdL
                              refine ⟨⟨mergedRunFrames_tail hmL,
                                mergedRunFrames_tail (mergedRunFrames_tail hmR), hvf⟩, 2,
                                progGe2 (by decide)
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                  (fun ⟨_, h⟩ => by
                                    injection h with _ h2; have := congrArg List.length h2;
                                    simp at this), ?_⟩
                              dsimp only [mkSys]
                              rw [evalCfg_BR, evalCfg_SweepR, eL_f 0 lr, eR_f dR _, eR_f dR₂ rr₂]
                              exact chk 2 1 1 [0, 1] [1, 1] [0, 1, 0,
                                1] [] (eL lr) (eR rr₂) rfl rfl (by decide)
          | R01 =>
              dsimp [stepMacro] at hsm
              have hpre : (evalCfg ⟨.BR, rL, rR, L, (.R01, dR) :: rr⟩) [target_tm]⊢^{1}
                  cfgCL L ((.R1, 0) :: rr) := by
                rw [evalCfg_BR, eR_f dR rr]; dsimp only [cfgCL]; rw [eR_f 0 rr]
                exact step_to_headLeft 1 2 0 1 [1] (eL L) (eR rr) rfl
              rcases stepCL_sound L ((.R1, 0) :: rr) s' hmL
                (mrgR_r1 (mergedRunFrames_tail hmR))
                (hvh.elim Or.inl (fun h => Or.inr h.1)) hsm with ⟨hvs, m, hm1, hlenR, hpL, hcl⟩
              exact ⟨hvs, 1 + m,
                progGe2 (by omega)
                  (fun hp => Nat.le_trans (hpL hp) (by omega))
                  (fun hp => False.elim (not_popsTop_of_len_le (by simpa using hlenR) hp)),
                Counter.multiStep_trans target_tm _ _ _ 1 m hpre hcl⟩
          | R6 =>
              dsimp [stepMacro] at hsm
              let r₅ := (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: peelR6 dR rr
              have hpre : (evalCfg ⟨.BR, rL, rR, L, (.R6, dR) :: rr⟩) [target_tm]⊢^{1}
                  cfgCL L r₅ := by
                rw [evalCfg_BR, eR_r6_peel dR rr]; dsimp only [cfgCL, r₅]
                rw [eR_f 0 _, eR_f 0 _, eR_f 0 _, eR_f 0 _, eR_f 0 _]
                exact step_to_headLeft 1 2 0 1 [1, 1, 1, 1, 1] (eL L) (eR (peelR6 dR rr)) rfl
              have hmR₅ : MergedRunFrames specR r₅ :=
                mrgR_r1 (mrgR_r1 (mrgR_r1 (mrgR_r1 (mrgR_r1 (mrgR_peelR6 hmR dR)))))
              rcases stepCL_sound L r₅ s' hmL hmR₅
                (hvh.elim Or.inl (fun h => Or.inr h.1)) hsm with ⟨hvs, m, hm1, hlenR, hpL, hcl⟩
              have hlen_ge : ((.R6, dR) :: rr).length ≤ s'.R.length := by
                have := len_peelR6_ge dR rr; dsimp [r₅] at hlenR; simp at hlenR ⊢; omega
              exact ⟨hvs, 1 + m,
                progGe2 (by omega)
                  (fun hp => Nat.le_trans (hpL hp) (by omega))
                  (fun hp => False.elim (not_popsTop_of_len_le hlen_ge hp)),
                Counter.multiStep_trans target_tm _ _ _ 1 m hpre hcl⟩
  | SweepR =>
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨mrgL_l1 (mrgL_l1 (mrgL_l1 (mrgL_l1 hmL))), trivial, hvh⟩, 7,
            progGe2 (by decide)
              (fun hp => False.elim (not_popsTop_of_len_le (by simp; omega) hp))
              (fun ⟨_, h⟩ => nomatch h), ?_⟩
          dsimp only [mkSys];
          rw [evalCfg_SweepR, evalCfg_AR, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 L]
          exact chkR 7 1 0 [0, 1, 0, 1] [] [1, 1, 1, 1, 1] [] (eL L) rfl rfl (by decide)
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | R1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hd := mrgR_d_zero rfl hmR
              refine ⟨⟨mrgL_l01 (mrgL_l01 hmL), mergedRunFrames_tail hmR, hvh⟩, 1,
                prog1_popR1 hd rfl
                  (by simp [stackBitLen, frameBitLen, specL]; omega) (by simp; omega), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_SweepR, evalCfg_AR, eL_f 0 _, eL_f 0 L, eR_f dR rr]
              exact chk 1 1 0 [0, 1, 0, 1] [1] [1, 0, 1, 0, 1] [] (eL L) (eR rr) rfl rfl (by decide)
          | R01 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hd := mrgR_d_zero rfl hmR; subst hd
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 0 hmL, mergedRunFrames_tail hmR,
                Or.inl (validL_pushL6 0 hvh)⟩, 8,
                progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .L6 0 L) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_SweepR, evalCfg_BR, eL_pushL6 0 L, eR_f 0 rr]
              exact chk 8 1 1 [0, 1, 0, 1] [0, 1] [0, 1, 1, 1, 1, 1] [] (eL L) (eR rr) rfl rfl (by
                decide)
          | R6 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) dR hmL, mergedRunFrames_tail hmR,
                validL_pushL6 dR hvh⟩, 12 * (dR + 1),
                progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .L6 dR L) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              simpa only [evalCfg_SweepR, mkSys] using sweepSweepR_R6 L dR rr

private theorem stepCL_none_halts (L : List (TokL × ℕ)) (R' : List (TokR × ℕ))
    (hvL : ValidL false L ∨ ValidL true L) (hnone : stepCL L R' = none) :
    ∃ cfg_h, ((cfgCL L R') [target_tm]⊢^{1} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  cases L with
  | nil =>
      refine ⟨(default : ListBlank (Fin 2)) <{{5}} ([0, 1] +> eR R'), ?_, ?_⟩
      · dsimp only [cfgCL]; rw [show eL [] = default from rfl, headLeft_nil_eq 2 [1] (eR R')]
        exact step_to_headLeft 2 5 0 0 [1] default (eR R') rfl
      · have hd : (default : ListBlank (Fin 2)).head = 0 := rfl
        simp [step, hd, target_tm]
  | cons f lr =>
      rcases f with ⟨t, _⟩; cases t with
      | L1 | L6 => nomatch hnone
      | L01 =>
          have hvf : ValidL false lr := hvL.elim id False.elim
          cases lr with
          | nil => nomatch hnone
          | cons f₂ lr₂ =>
              rcases f₂ with ⟨t₂, _⟩; cases t₂ with
              | L01 | L6 => nomatch hnone
              | L1 =>
                  cases lr₂ with
                  | nil => nomatch hnone
                  | cons f₃ _ =>
                      rcases f₃ with ⟨t₃, _⟩; cases t₃ with
                      | L1 => nomatch hnone
                      | L01 | L6 => exact False.elim hvf

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, rL, rR, L, R⟩; rcases hv with ⟨_, _, hvh⟩
  cases m with
  | AR =>
      cases R with | nil => nomatch hsm | cons f _ => rcases f with ⟨t, _⟩; cases t <;> nomatch hsm
  | SweepR =>
      cases R with | nil => nomatch hsm | cons f _ => rcases f with ⟨t, _⟩; cases t <;> nomatch hsm
  | DL =>
      cases L with
      | nil => nomatch hsm
      | cons f lr =>
          rcases f with ⟨t, dL⟩; cases t with
          | L1 | L6 => nomatch hsm
          | L01 =>
              dsimp [stepMacro] at hsm
              have hvf : ValidL false lr := hvh.1.elim id False.elim
              have hpre : (evalCfg ⟨.DL, rL, rR, (.L01, dL) :: lr, R⟩) [target_tm]⊢^{2}
                  cfgCL lr ((.R1, 0) :: R) := by
                rw [evalCfg_DL, eL_f dL lr]; dsimp only [cfgCL]; rw [eR_f 0 R]
                exact Counter.multiStep_trans target_tm _ _ _ 1 1
                  (chk 1 3 4 [1] [0] [] [1, 1] (eL lr) (eR R)
                    (cfg_headLeft_eq_headRight 3 0 [1] [] (eL lr) (eR R)) rfl (by decide))
                  (step_to_headLeft 4 2 1 1 [1] (eL lr) (eR R) rfl)
              rcases stepCL_none_halts lr ((.R1, 0) :: R) (Or.inl hvf) hsm with ⟨cfg_h, h1, hnone⟩
              exact ⟨3, cfg_h, by decide, by decide,
                Counter.multiStep_trans target_tm _ _ _ 2 1 hpre h1, hnone⟩
  | BR =>
      have hvL : ValidL false L ∨ ValidL true L := hvh.elim Or.inl (fun h => Or.inr h.1)
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm
          have hpre : (evalCfg ⟨.BR, rL, rR, L, []⟩) [target_tm]⊢^{1} cfgCL L [] := by
            rw [evalCfg_BR]; dsimp only [cfgCL]
            change ((eL L) {{1}}> default) [target_tm]⊢^{1} ((eL L) <{{2}} ([1] +> default))
            conv_lhs => rw [← Counter.zero_cons_default]
            exact step_to_headLeft 1 2 0 1 [] (eL L) default rfl
          rcases stepCL_none_halts L [] hvL hsm with ⟨cfg_h, h1, hnone⟩
          exact ⟨2, cfg_h, by decide, by decide,
            Counter.multiStep_trans target_tm _ _ _ 1 1 hpre h1, hnone⟩
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | R1 =>
              cases L with
              | nil => nomatch hsm
              | cons fL _ =>
                  rcases fL with ⟨tL, _⟩; cases tL with
                  | L1 | L6 => nomatch hsm
                  | L01 =>
                      cases rr with
                      | nil => nomatch hsm
                      | cons fR₂ _ => rcases fR₂ with ⟨tR₂, _⟩; cases tR₂ <;> nomatch hsm
          | R01 =>
              dsimp [stepMacro] at hsm
              have hpre : (evalCfg ⟨.BR, rL, rR, L, (.R01, dR) :: rr⟩) [target_tm]⊢^{1}
                  cfgCL L ((.R1, 0) :: rr) := by
                rw [evalCfg_BR, eR_f dR rr]; dsimp only [cfgCL]; rw [eR_f 0 rr]
                exact step_to_headLeft 1 2 0 1 [1] (eL L) (eR rr) rfl
              rcases stepCL_none_halts L ((.R1, 0) :: rr) hvL hsm with ⟨cfg_h, h1, hnone⟩
              exact ⟨2, cfg_h, by decide, by decide,
                Counter.multiStep_trans target_tm _ _ _ 1 1 hpre h1, hnone⟩
          | R6 =>
              dsimp [stepMacro] at hsm
              let r₅ := (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: peelR6 dR rr
              have hpre : (evalCfg ⟨.BR, rL, rR, L, (.R6, dR) :: rr⟩) [target_tm]⊢^{1}
                  cfgCL L r₅ := by
                rw [evalCfg_BR, eR_r6_peel dR rr]; dsimp only [cfgCL, r₅]
                rw [eR_f 0 _, eR_f 0 _, eR_f 0 _, eR_f 0 _, eR_f 0 _]
                exact step_to_headLeft 1 2 0 1 [1, 1, 1, 1, 1] (eL L) (eR (peelR6 dR rr)) rfl
              rcases stepCL_none_halts L r₅ hvL hsm with ⟨cfg_h, h1, hnone⟩
              exact ⟨2, cfg_h, by decide, by decide,
                Counter.multiStep_trans target_tm _ _ _ 1 1 hpre h1, hnone⟩

private theorem mrgL_depth : ∀ D : ℕ, MergedRunFrames specL (List.replicate D (.L01, 0))
  | 0 => trivial
  | 1 => fun _ => rfl
  | D + 2 => mergedRunFrames_cons_fixed rfl (mrgL_depth (D + 1))

private theorem validL_depth : ∀ D : ℕ, ValidL false (List.replicate D (.L01, 0))
  | 0 => trivial
  | D + 1 => validL_depth D

private theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L :=
  anchoredFrames_of_all_nonzero specL (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) L

private theorem anchoredR_all (R : List (TokR × ℕ)) : AnchoredFrames specR R :=
  anchoredFrames_of_all_nonzero specR (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) R

private def s₀ : Sys := mkSys .BR [(.L1, 0)] []
private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s75 : Sys := mkSys .AR [(.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L1, 0)] [(.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0)]
private def s126 : Sys := mkSys .BR [(.L6, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
    (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0),
      (.L1, 0)] [(.R1, 0)]
private def s131 : Sys := mkSys .DL [(.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0),
      (.L1, 0)] [(.R6, 0), (.R01, 0), (.R1, 0)]
private def s176 : Sys := mkSys .DL [(.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0),
    (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0)] [(.R01, 0)]
private def s255 : Sys := mkSys .SweepR [(.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
      (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
        (.L1, 0)] [(.R01, 0), (.R1, 0)]
private def s335 : Sys := mkSys .AR [(.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0)] [(.R1, 0), (.R6, 1), (.R01, 0),
        (.R1, 0)]
private def s415 : Sys := mkSys .AR [(.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0)] [(.R01, 0), (.R1, 0), (.R01, 0),
      (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0),
        (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R6, 1), (.R01, 0), (.R1, 0)]
private def s495 : Sys := mkSys .SweepR [(.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0),
      (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0),
        (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
          (.L1, 0)] [(.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0)]
private def s572 : Sys := mkSys .SweepR [(.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0),
    (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0),
      (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
        (.L1, 0)] [(.R6, 2), (.R01, 0), (.R1, 0)]
private def s650 : Sys := mkSys .DL [(.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0),
    (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0)] [(.R01, 0), (.R1, 0), (.R1, 0),
        (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0),
          (.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0),
            (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0)]
private def s680 : Sys := mkSys .DL [(.L6, 4), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0),
      (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
        (.L1, 0)] [(.R01, 0), (.R1, 0)]
private def s755 : Sys := mkSys .BR [(.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0),
    (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L6, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0),
        (.L1, 0)] [(.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R6, 2),
          (.R01, 0), (.R1, 0)]
private def s830 : Sys := mkSys .AR [(.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L6, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0),
      (.L1, 0)] [(.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0),
        (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0),
          (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0),
            (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R1, 0)]
private def s862 : Sys := mkSys .DL [(.L6, 5), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L6, 0),
      (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0)] [(.R01, 0), (.R1, 0)]

private theorem r75 : iterWordMacro stepMacro 75 s₀ = some s75 := rfl
private theorem r126 : iterWordMacro stepMacro 126 s₀ = some s126 := iterChunk (n := 51) r75 rfl
private theorem r131 : iterWordMacro stepMacro 131 s₀ = some s131 := iterChunk (n := 5) r126 rfl
private theorem r176 : iterWordMacro stepMacro 176 s₀ = some s176 := iterChunk (n := 45) r131 rfl
private theorem r255 : iterWordMacro stepMacro 255 s₀ = some s255 := iterChunk (n := 79) r176 rfl
private theorem r335 : iterWordMacro stepMacro 335 s₀ = some s335 := iterChunk (n := 80) r255 rfl
private theorem r415 : iterWordMacro stepMacro 415 s₀ = some s415 := iterChunk (n := 80) r335 rfl
private theorem r495 : iterWordMacro stepMacro 495 s₀ = some s495 := iterChunk (n := 80) r415 rfl
private theorem r572 : iterWordMacro stepMacro 572 s₀ = some s572 := iterChunk (n := 77) r495 rfl
private theorem r650 : iterWordMacro stepMacro 650 s₀ = some s650 := iterChunk (n := 78) r572 rfl
private theorem r680 : iterWordMacro stepMacro 680 s₀ = some s680 := iterChunk (n := 30) r650 rfl
private theorem r755 : iterWordMacro stepMacro 755 s₀ = some s755 := iterChunk (n := 75) r680 rfl
private theorem r830 : iterWordMacro stepMacro 830 s₀ = some s830 := iterChunk (n := 75) r755 rfl
private theorem r862 : iterWordMacro stepMacro 862 s₀ = some s862 := iterChunk (n := 32) r830 rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.DL, .AR, .BR, .SweepR], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.L1, .L01, .L6], [.R1, .R01, .R6],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .L1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .L01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .L6 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩),
      (fun t => match t with
        | .R1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .R01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .R6 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      match m with
      | .DL => Or.inr (Or.inl fun _ _ _ _ => rfl)
      | .AR => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .BR => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .SweepR => Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_all s.L, anchoredR_all s.R⟩),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.L1, .L01, .L6] 6
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.R1, .R01, .R6] 6
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .AR (List.replicate D (.L01, 0)) [],
      fun D => ⟨⟨mrgL_depth D, trivial, validL_depth D⟩, by simp⟩⟩,
    ⟨s₀, ⟨(fun _ => rfl), trivial, Or.inl trivial⟩,
    by decide,
    ⟨1, by decide, chkLR 1 0 1 [] [] [1] [] rfl rfl (by decide)⟩,
    ⟨176, 862, s176, s862, by decide, by decide, by decide, r176, r862,
      by decide, by decide, by decide, by decide⟩,
    ⟨680, 862, 30, 36, s680, iterVal 1 s680, s862, iterVal 1 s862,
      by decide, by decide, by decide, by decide, by decide, r680, rfl, r862, rfl,
      Or.inl ⟨fin0_eq _, ⟨(.L6, 4), rfl⟩, by decide⟩,
      Or.inl ⟨fin0_eq _, ⟨(.L6, 5), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨680, s680, iterVal 1 s680, by decide, by decide, r680, rfl,
      fin0_eq _, ⟨(.L6, 4), rfl⟩, by decide⟩),
    (fun _ => ⟨572, s572, iterVal 1 s572, by decide, by decide, r572, rfl,
      fin0_eq _, ⟨(.R6, 2), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .BR => ⟨0, s₀, by decide, rfl, rfl⟩
      | .DL => ⟨1, iterVal 1 s₀, by decide, rfl, rfl⟩
      | .AR => ⟨4, iterVal 4 s₀, by decide, rfl, rfl⟩
      | .SweepR => ⟨26, iterVal 26 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .L1 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .L01 => ⟨2, iterVal 2 s₀, 0, by decide, rfl, by decide⟩
      | .L6 => ⟨126, s126, 0, by decide, r126, by decide⟩),
    (fun t => match t with
      | .R01 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩
      | .R1 => ⟨3, iterVal 3 s₀, 0, by decide, rfl, by decide⟩
      | .R6 => ⟨131, s131, 0, by decide, r131, by decide⟩),
    Or.inl ⟨.L6, fun d => mkSys .DL [(.L6, d)] [], by decide,
      ⟨680, s680, 4, by decide, r680, by decide, by decide⟩,
      fun d => ⟨⟨(fun hs => nomatch hs), trivial, Or.inl trivial, trivial⟩,
        ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .DL [] [(.R6, d)], rfl, ⟨(.L6, d), rfl⟩, by
          simp [topFrameBitLen, totalSystemBitLen, stackBitLen,
            frameBitLen, regsBitLenAux, specL, specR]⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA
