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
# Busy Beaver Holdout `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | AR
  | BR
  | CL
  | SweepL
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
    | .R6 => [1, 0, 1, 0, 1, 1]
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
  | .AR => 0
  | .BR => 1
  | .CL => 2
  | .SweepL => 2

private def vL : WordMode → HalfTapeView (Fin 2)
  | .AR => .id [1]
  | _ => .id []

private def vR : WordMode → HalfTapeView (Fin 2)
  | .SweepL => .id [1, 1]
  | _ => .id []

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .AR => (applyView (vL .AR) (encHalf specL s.regsL s.L)) {{qMode .AR}}>
      (applyView (vR .AR) (encHalf specR s.regsR s.R))
  | .BR => (applyView (vL .BR) (encHalf specL s.regsL s.L)) {{qMode .BR}}>
      (applyView (vR .BR) (encHalf specR s.regsR s.R))
  | m => (applyView (vL m) (encHalf specL s.regsL s.L)) <{{qMode m}}
      (applyView (vR m) (encHalf specR s.regsR s.R))

private def ValidL : Bool → List (TokL × ℕ) → Prop
  | _, [] => True
  | b, (.L1, _) :: rest => ValidL (!b) rest
  | false, (.L01, _) :: rest => ValidL false rest
  | false, (.L6, _) :: rest => ValidL false rest
  | true, _ :: _ => False

private def NonEmptyNotR01 : List (TokR × ℕ) → Prop
  | [] => False
  | (.R01, _) :: _ => False
  | _ :: _ => True

private def ValidMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .AR => ValidL false L
  | .BR => ValidL false L
  | .CL => ValidL true L ∨ (ValidL false L ∧ NonEmptyNotR01 R)
  | .SweepL => ValidL false L ∨ ValidL true L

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

private def prependZeroR : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | (.R1, _) :: rr => some ((.R01, 0) :: rr)
  | (.R6, d) :: rr =>
      some ((.R01, 0) :: (.R01, 0) :: (.R01, 0) :: (.R1, 0) :: peelR6 d rr)
  | _ => none

private def stepEL (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ)) : Option Sys :=
  match L with
  | [] => none
  | (.L1, _) :: lr => some (mkSys .CL lr ((.R01, 0) :: R₀))
  | (.L01, _) :: lr =>
      let rr := (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀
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
      some (mkSys .BR ((.L01, 0) :: (.L1, 0) :: (.L1, 0) :: peelL6 d lr)
        ((.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀))

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .AR =>
      match s.R with
      | [] => some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: s.L) [])
      | (.R1, _) :: rr => some (mkSys .BR ((.L01, 0) :: s.L) rr)
      | (.R01, _) :: rr => some (mkSys .AR ((.L1, 0) :: (.L1, 0) :: s.L) rr)
      | (.R6, d) :: rr =>
          some (mkSys .CL ((.L1, 0) :: (.L01, 0) :: s.L)
            ((.R1, 0) :: (.R01, 0) :: (.R1, 0) :: peelR6 d rr))
  | .BR =>
      match s.R with
      | [] => stepEL s.L []
      | (.R1, _) :: rr => some (mkSys .AR s.L rr)
      | (.R01, _) :: rr => some (mkSys .CL ((.L1, 0) :: s.L) ((.R1, 0) :: rr))
      | (.R6, d) :: rr => some (mkSys .BR (pushL6 d s.L) rr)
  | .CL =>
      match s.L with
      | [] => some (mkSys .BR [(.L1, 0)] s.R)
      | (.L1, _) :: lr =>
          match s.R with
          | (.R1, _) :: rr => some (mkSys .SweepL lr rr)
          | _ => some (mkSys .CL lr ((.R1, 0) :: s.R))
      | (.L01, _) :: lr =>
          match prependZeroR s.R with
          | some p => stepEL lr p
          | none => none
      | (.L6, d) :: lr =>
          match prependZeroR s.R with
          | some p =>
              some (mkSys .CL ((.L1, 0) :: (.L1, 0) :: (.L1, 0) :: peelL6 d lr) ((.R01, 0) :: p))
          | none => none
  | .SweepL =>
      match s.L with
      | [] => some (mkSys .BR [(.L1, 0)] ((.R1, 0) :: (.R1, 0) :: s.R))
      | (.L1, _) :: lr => some (mkSys .SweepL lr ((.R1, 0) :: s.R))
      | (.L01, _) :: lr =>
          match lr with
          | (.L1, _) :: (.L1, _) :: lr₂ => some (mkSys .CL lr₂ (pushR6 0 s.R))
          | _ => stepEL lr ((.R01, 0) :: (.R1, 0) :: s.R)
      | (.L6, d) :: lr => some (mkSys .SweepL lr (pushR6 d s.R))

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R
private abbrev cfgEL (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (eL L) <{{4}} ([1] +> eR R₀)

private theorem evalCfg_AR (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.AR, rL, rR, L, R⟩ = ([1] +> eL L) {{0}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_BR (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.BR, rL, rR, L, R⟩ = (eL L) {{1}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_CL (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.CL, rL, rR, L, R⟩ = (eL L) <{{2}} (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_SweepL (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.SweepL, rL, rR, L, R⟩ = (eL L) <{{2}} ([1, 1] +> eR R) := by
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

private theorem chk_to_CL1 {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) <{{2}} ((1 :: rs') +> r))
    (hc : checkHeadRight bl br target_tm m q ls rs 2 ls' (1 :: rs') = true) :
    c₁ [target_tm]⊢^{m + 1} c₂ :=
  h₂ ▸ Counter.multiStep_trans target_tm _ _ _ m 1
    (chk_eq bl br m q 2 ls rs ls' (1 :: rs') l r hbl hbr h₁ rfl hc)
    (step_to_headLeft 2 2 1 1 rs' (ls' +> l) r rfl)

private theorem chk_to_CL0 {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) <{{2}} ((0 :: rs') +> r))
    (hc : checkHeadRight bl br target_tm m q ls rs 4 ls' (1 :: rs') = true) :
    c₁ [target_tm]⊢^{m + 1} c₂ :=
  h₂ ▸ Counter.multiStep_trans target_tm _ _ _ m 1
    (chk_eq bl br m q 4 ls rs ls' (1 :: rs') l r hbl hbr h₁ rfl hc)
    (step_to_headLeft 4 2 1 0 rs' (ls' +> l) r rfl)

private theorem chk_to_EL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) <{{4}} ((1 :: rs') +> r))
    (hc : checkHeadRight bl br target_tm m q ls rs 3 ls' (1 :: rs') = true) :
    c₁ [target_tm]⊢^{m + 1} c₂ :=
  h₂ ▸ Counter.multiStep_trans target_tm _ _ _ m 1
    (chk_eq bl br m q 3 ls rs ls' (1 :: rs') l r hbl hbr h₁ rfl hc)
    (step_to_headLeft 3 4 1 1 rs' (ls' +> l) r rfl)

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
    eR ((.R6, d) :: R) = (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .R6 = 1 from rfl,
    show specR.word .R6 = [1, 0, 1, 0, 1, 1] from rfl, show specR.offset .R6 = 1 from rfl,
      Nat.one_mul]

private theorem eL_pushL6 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushL6 n L) = (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eR_pushR6 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushR6 n R) = (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eL_l6_peel : ∀ (d : ℕ) (L : List (TokL × ℕ)),
    eL ((.L6, d) :: L) = [0, 1, 1, 1, 1, 1] +> eL (peelL6 d L)
  | 0, L => by rw [eL_L6]; rfl
  | d + 1, L => by
      rw [eL_L6, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [0, 1, 1, 1, 1, 1] +> eL ((.L6, d) :: L); rw [eL_L6]; rfl

private theorem eR_r6_peel : ∀ (d : ℕ) (R : List (TokR × ℕ)),
    eR ((.R6, d) :: R) = [1, 0, 1, 0, 1, 1] +> eR (peelR6 d R)
  | 0, R => by rw [eR_R6]; rfl
  | d + 1, R => by
      rw [eR_R6, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [1, 0, 1, 0, 1, 1] +> eR ((.R6, d) :: R); rw [eR_R6]; rfl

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

private theorem mrgL_d_zero {t : TokL} {d : ℕ} {rest : List (TokL × ℕ)}
    (ht : specL.stride t = 0) (hm : MergedRunFrames specL ((t, d) :: rest)) : d = 0 := by
  cases rest with
  | nil => exact hm ht
  | cons _ _ => exact hm.1 ht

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

private theorem nonEmptyNotR01_pushR6 (n : ℕ) (R : List (TokR × ℕ)) :
    NonEmptyNotR01 (pushR6 n R) := by
  cases R with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem len_peelL6_ge (d : ℕ) (r : List (TokL × ℕ)) : r.length ≤ (peelL6 d r).length := by
  cases d <;> simp [peelL6]

private theorem len_peelR6_ge (d : ℕ) (r : List (TokR × ℕ)) : r.length ≤ (peelR6 d r).length := by
  cases d <;> simp [peelR6]

private theorem prependZeroR_spec {R p : List (TokR × ℕ)}
    (hmR : MergedRunFrames specR R) (hp : prependZeroR R = some p) :
    MergedRunFrames specR p ∧ R.length ≤ p.length ∧ eR p = [0] +> eR R := by
  cases R with
  | nil => nomatch hp
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R01 => nomatch hp
      | R1 =>
          dsimp [prependZeroR] at hp; injection hp with hp'; subst hp'
          refine ⟨mrgR_r01 (mergedRunFrames_tail hmR), le_rfl, ?_⟩
          rw [eR_f 0 rr, eR_f d rr]; rfl
      | R6 =>
          dsimp [prependZeroR] at hp; injection hp with hp'; subst hp'
          refine ⟨mrgR_r01 (mrgR_r01 (mrgR_r01 (mrgR_r1 (mrgR_peelR6 hmR d)))),
            by have := len_peelR6_ge d rr; simp; omega, ?_⟩
          rw [eR_r6_peel d rr, eR_f 0 _, eR_f 0 _, eR_f 0 _, eR_f 0 _]; rfl

private theorem len_pushRun_ge {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    ∀ xs : List (Tok × ℕ), xs.length ≤ (pushRun t k xs).length
  | [] => Nat.zero_le _
  | (t', d) :: rest => by
      change ((t', d) :: rest).length ≤
        (if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest).length
      split <;> simp

private theorem not_popsTop_of_len_le {Tok : Type*} {xs xs' : List (Tok × ℕ)}
    (h : xs.length ≤ xs'.length) : ¬ PopsTop xs xs' := by
  rintro ⟨_, rfl⟩; simp at h

private theorem progGe2 {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n)
    (hR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  ⟨by omega, fun _ _ => hn, fun _ _ => hn, hL, hR⟩

private theorem prog1_growL_sameR {s s' : Sys}
    (hgrowL : stackBitLen specL s.L ≤ stackBitLen specL s'.L)
    (hlenL : s.L.length ≤ s'.L.length) (hR : s'.R = s.R) :
    StrictFrameProgress specL specR s s' 1 :=
  ⟨le_rfl,
   fun hdL _ => absurd (preservesOrGrows_of_bitLen_le hgrowL) hdL,
   fun hdR _ => absurd ⟨[], [], s.R, rfl, hR, le_rfl⟩ hdR,
   fun hp => False.elim (not_popsTop_of_len_le hlenL hp),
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

private theorem prog1_popL1 {s s' : Sys} {d : ℕ} {lr : List (TokL × ℕ)}
    (hd : d = 0) (hL : s.L = (.L1, d) :: lr)
    (hgrowR : stackBitLen specR s.R ≤ stackBitLen specR s'.R)
    (hlenR : s.R.length ≤ s'.R.length) :
    StrictFrameProgress specL specR s s' 1 := by
  refine ⟨le_rfl,
    fun _ h2 => ?_,
    fun hdR _ => absurd (preservesOrGrows_of_bitLen_le hgrowR) hdR,
    fun _ => ?_,
    fun hp => False.elim (not_popsTop_of_len_le hlenR hp)⟩
  · rw [hL, hd] at h2; simp [topFrameBitLen, frameBitLen, specL] at h2
  · rw [hL, hd]; simp [topFrameBitLen, frameBitLen, specL]

private theorem prog1_popL1_popR1 {s s' : Sys} {dL dR : ℕ}
    {lr : List (TokL × ℕ)} {rr : List (TokR × ℕ)}
    (hdL : dL = 0) (hdR : dR = 0)
    (hL : s.L = (.L1, dL) :: lr) (hR : s.R = (.R1, dR) :: rr) :
    StrictFrameProgress specL specR s s' 1 := by
  refine ⟨le_rfl, fun _ h2 => ?_, fun _ h2 => ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [hL, hdL] at h2; simp [topFrameBitLen, frameBitLen, specL] at h2
  · rw [hR, hdR] at h2; simp [topFrameBitLen, frameBitLen, specR] at h2
  · rw [hL, hdL]; simp [topFrameBitLen, frameBitLen, specL]
  · rw [hR, hdR]; simp [topFrameBitLen, frameBitLen, specR]

private theorem step6_L6 (l r : ListBlank (Fin 2)) :
    (([0, 1, 1, 1, 1, 1] +> l) <{{2}} ([1, 1] +> r)) [target_tm]⊢^{6}
      (l <{{2}} ([1, 1] +> ([1, 0, 1, 0, 1, 1] +> r))) := by
  have h1 := chk_to_CL1 false false 5 2 [1, 1, 1, 1, 1] [0, 1, 1] [] [1, 1, 0, 1, 0, 1, 1] l r
    (fun h => nomatch h) (fun h => nomatch h)
    (cfg_headLeft_eq_headRight 2 0 [1, 1, 1, 1, 1] [1, 1] l r) rfl (by decide)
  simpa [append_assoc_blank] using h1

private theorem walkL6 : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
    (((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> l) <{{2}} ([1, 1] +> r)) [target_tm]⊢^{6 * k}
      (l <{{2}} ([1, 1] +> ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> r)))
  | 0, l, r => by simp
  | k + 1, l, r => by
      rw [Counter.pow_succ_list, append_assoc_blank]
      have h1 := step6_L6 ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> l) r
      have h2 := walkL6 k l ([1, 0, 1, 0, 1, 1] +> r)
      rw [← append_assoc_blank (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) [1, 0, 1, 0, 1, 1] r,
        ← Counter.pow_succ_right] at h2
      rw [show 6 * (k + 1) = 6 + 6 * k by ring]
      exact Counter.multiStep_trans target_tm _ _ _ 6 (6 * k) h1 h2

private theorem sweepSweepL_L6 (d : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (evalCfg (mkSys .SweepL ((.L6, d) :: lr) R)) [target_tm]⊢^{6 * (d + 1)}
      evalCfg (mkSys .SweepL lr (pushR6 d R)) := by
  dsimp only [mkSys]; rw [evalCfg_SweepL, evalCfg_SweepL, eL_L6, eR_pushR6]
  exact walkL6 (d + 1) (eL lr) (eR R)

private theorem sweepBR_R6 (L : List (TokL × ℕ)) (d : ℕ) (rr : List (TokR × ℕ)) :
    (evalCfg (mkSys .BR L ((.R6, d) :: rr))) [target_tm]⊢^{6 * (d + 1)}
      evalCfg (mkSys .BR (pushL6 d L) rr) := by
  dsimp only [mkSys]; rw [evalCfg_BR, evalCfg_BR, eR_R6, eL_pushL6]
  exact walkWordRight (M := target_tm) 6 1 [] [0, 1, 1, 1, 1, 1] [] [1, 0, 1, 0, 1, 1]
    (by decide) (d + 1) (eL L) (eR rr)

private theorem stepEL_sound (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R₀)
    (hvL : ValidL false L) (hsm : stepEL L R₀ = some s') :
    ValidState s' ∧ ∃ m, 1 ≤ m ∧ R₀.length + 1 ≤ s'.R.length ∧
      (PopsTop L s'.L → topFrameBitLen specL L ≤ 1) ∧
      ((cfgEL L R₀) [target_tm]⊢^{m} evalCfg s') := by
  cases L with
  | nil => nomatch hsm
  | cons f lr =>
      rcases f with ⟨t, d⟩; cases t with
      | L1 =>
          dsimp [stepEL] at hsm; injection hsm with hs'; subst hs'
          have hd := mrgL_d_zero rfl hmL; subst hd
          refine ⟨⟨mergedRunFrames_tail hmL, mrgR_r01 hmR, Or.inl hvL⟩,
            1, le_rfl, le_rfl,
            fun _ => by simp [topFrameBitLen, frameBitLen, specL], ?_⟩
          dsimp only [mkSys, cfgEL]; rw [evalCfg_CL, eL_f 0 lr, eR_f 0 R₀]
          dsimp only [specL, specR]
          rw [cfg_headLeft_eq_headRight 4 1 [] [1] (eL lr) (eR R₀)]
          exact step_to_headLeft 4 2 1 0 [1] (eL lr) (eR R₀) rfl
      | L01 =>
          have hvf : ValidL false lr := hvL
          have hmRR : MergedRunFrames specR ((.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀) :=
            mrgR_r1 (mrgR_r1 (mrgR_r1 hmR))
          cases lr with
          | nil =>
              dsimp [stepEL] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨(fun _ => rfl), hmRR, trivial⟩,
                3, by decide, by simp,
                fun hp => False.elim (not_popsTop_of_len_le (by simp) hp), ?_⟩
              dsimp only [mkSys, cfgEL]
              rw [evalCfg_BR, eL_f d [], eL_f 0 [], eR_f 0 _, eR_f 0 _, eR_f 0 R₀]
              exact chkL 3 4 1 [1] [0, 1] [1] [1, 1, 1] (eR R₀)
                (cfg_headLeft_eq_headRight 4 0 [1] [1] default (eR R₀)) rfl (by decide)
          | cons f₂ lr₂ =>
              rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
              | L1 =>
                  cases lr₂ with
                  | nil =>
                      dsimp [stepEL] at hsm; injection hsm with hs'; subst hs'
                      refine ⟨⟨trivial, hmRR, trivial⟩,
                        3, by decide, by simp,
                        (fun hp => by rcases hp with ⟨_, h⟩; nomatch h), ?_⟩
                      dsimp only [mkSys, cfgEL]
                      rw [evalCfg_BR, eL_f d _, eL_f d₂ [], eR_f 0 _, eR_f 0 _, eR_f 0 R₀]
                      exact chkL 3 4 1 [1, 1] [0, 1] [] [1, 1, 1] (eR R₀)
                        (cfg_headLeft_eq_headRight 4 0 [1, 1] [1] default (eR R₀)) rfl (by decide)
                  | cons f₃ lr₃ =>
                      rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                      | L01 | L6 => nomatch hsm
                      | L1 =>
                          dsimp [stepEL] at hsm; injection hsm with hs'; subst hs'
                          have hm₃ := mergedRunFrames_tail (mergedRunFrames_tail
                            (mergedRunFrames_tail hmL))
                          refine ⟨⟨mrgL_l01 hm₃, hmRR, hvf⟩,
                            3, by decide, by simp,
                            fun ⟨_, h⟩ => by
                              injection h with _ h2; have := congrArg List.length h2;
                              simp at this, ?_⟩
                          dsimp only [mkSys, cfgEL]
                          rw [evalCfg_BR, eL_f d _, eL_f d₂ _, eL_f d₃ lr₃, eL_f 0 lr₃,
                            eR_f 0 _, eR_f 0 _, eR_f 0 R₀]
                          exact chk 3 4 1 [1, 1, 1] [0, 1] [0, 1] [1, 1, 1] (eL lr₃) (eR R₀)
                            (cfg_headLeft_eq_headRight 4 0 [1, 1, 1] [1] (eL lr₃) (eR R₀)) rfl (by
                              decide)
              | L01 =>
                  dsimp [stepEL] at hsm; injection hsm with hs'; subst hs'
                  have hm₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                  refine ⟨⟨mrgL_l1 (mrgL_l1 hm₂), hmRR, hvf⟩,
                    3, by decide, by simp,
                    fun hp => False.elim (not_popsTop_of_len_le (by simp) hp), ?_⟩
                  dsimp only [mkSys, cfgEL]
                  rw [evalCfg_BR, eL_f d _, eL_f d₂ lr₂, eL_f 0 _, eL_f 0 lr₂,
                    eR_f 0 _, eR_f 0 _, eR_f 0 R₀]
                  exact chk 3 4 1 [1, 0, 1] [0, 1] [1, 1] [1, 1, 1] (eL lr₂) (eR R₀)
                    (cfg_headLeft_eq_headRight 4 0 [1, 0, 1] [1] (eL lr₂) (eR R₀)) rfl (by decide)
              | L6 =>
                  dsimp [stepEL] at hsm; injection hsm with hs'; subst hs'
                  have hm₁ := mergedRunFrames_tail hmL
                  refine ⟨⟨mrgL_l1 (mrgL_l1 (mrgL_l1 (mrgL_l1 (mrgL_l1
                    (mrgL_l1 (mrgL_peelL6 hm₁ d₂)))))),
                    hmRR, validL_peelL6 hvf d₂⟩,
                    3, by decide, by simp,
                    fun hp => False.elim (not_popsTop_of_len_le
                      (by have := len_peelL6_ge d₂ lr₂; simp; omega) hp), ?_⟩
                  dsimp only [mkSys, cfgEL]
                  rw [evalCfg_BR, eL_f d _, eL_l6_peel d₂ lr₂,
                    eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _, eL_f 0 _,
                    eR_f 0 _, eR_f 0 _, eR_f 0 R₀]
                  exact chk 3 4 1 [1, 0, 1, 1, 1, 1, 1] [0, 1] [1, 1, 1, 1, 1, 1] [1, 1, 1]
                    (eL (peelL6 d₂ lr₂)) (eR R₀)
                    (cfg_headLeft_eq_headRight 4 0 [1, 0, 1, 1, 1, 1,
                      1] [1] (eL (peelL6 d₂ lr₂)) (eR R₀))
                    rfl (by decide)
      | L6 =>
          dsimp [stepEL] at hsm; injection hsm with hs'; subst hs'
          have hmRR : MergedRunFrames specR ((.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀) :=
            mrgR_r1 (mrgR_r1 (mrgR_r1 hmR))
          refine ⟨⟨mrgL_l01 (mrgL_l1 (mrgL_l1 (mrgL_peelL6 hmL d))),
            hmRR, validL_peelL6 hvL d⟩,
            3, by decide, by simp,
            fun hp => False.elim (not_popsTop_of_len_le
              (by have := len_peelL6_ge d lr; simp; omega) hp), ?_⟩
          dsimp only [mkSys, cfgEL]
          rw [evalCfg_BR, eL_l6_peel d lr, eL_f 0 _, eL_f 0 _, eL_f 0 _,
            eR_f 0 _, eR_f 0 _, eR_f 0 R₀]
          exact chk 3 4 1 [1, 1, 1, 1, 1] [0, 1] [0, 1, 1, 1] [1, 1, 1]
            (eL (peelL6 d lr)) (eR R₀)
            (cfg_headLeft_eq_headRight 4 0 [1, 1, 1, 1, 1] [1] (eL (peelL6 d lr)) (eR R₀))
            rfl (by decide)

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s)
    (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨m, rL, rR, L, R⟩; rcases hv with ⟨hmL, hmR, hvh⟩
  cases m with
  | AR =>
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨mrgL_l1 (mrgL_l1 hmL), trivial, hvh⟩, 1,
            prog1_growL_sameR (by simp [stackBitLen, frameBitLen, specL]; omega)
              (by simp; omega) rfl, ?_⟩
          dsimp only [mkSys]; rw [evalCfg_AR, evalCfg_BR, eL_f 0 _, eL_f 0 L]
          exact chkR 1 0 1 [1] [] [1, 1] [] (eL L) rfl rfl (by decide)
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | R1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hd := mrgR_d_zero rfl hmR
              refine ⟨⟨mrgL_l01 hmL, mergedRunFrames_tail hmR, hvh⟩, 1,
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
              refine ⟨⟨mrgL_l1 (mrgL_l01 hmL),
                mrgR_r1 (mrgR_r01 (mrgR_r1 (mrgR_peelR6 hmR dR))), Or.inl hvh⟩, 3,
                progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp; omega) hp))
                  (fun hp => False.elim (not_popsTop_of_len_le
                    (by have := len_peelR6_ge dR rr; simp; omega) hp)), ?_⟩
              dsimp only [mkSys]
              rw [evalCfg_AR, evalCfg_CL, eR_r6_peel dR rr, eL_f 0 _, eL_f 0 L,
                eR_f 0 _, eR_f 0 _, eR_f 0 _]
              exact chk_to_CL1 false false 2 0 [1] [1, 0, 1, 0, 1, 1] [1, 0, 1] [0, 1, 1]
                (eL L) (eR (peelR6 dR rr)) (fun h => nomatch h) (fun h => nomatch h)
                rfl rfl (by decide)
  | BR =>
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm
          have hpre : (evalCfg ⟨.BR, rL, rR, L, []⟩) [target_tm]⊢^{3} cfgEL L [] := by
            rw [evalCfg_BR]; dsimp only [cfgEL]
            exact chk_to_EL false true 2 1 [] [] [] [] (eL L) default
              (fun h => nomatch h) (fun _ => rfl) rfl rfl (by decide)
          rcases stepEL_sound L [] s' hmL trivial hvh hsm with ⟨hvs, m, hm1, _, hpL, hel⟩
          exact ⟨hvs, 3 + m,
            progGe2 (by omega)
              (fun hp => Nat.le_trans (hpL hp) (by omega))
              (fun ⟨_, h⟩ => nomatch h),
            Counter.multiStep_trans target_tm _ _ _ 3 m hpre hel⟩
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | R1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hd := mrgR_d_zero rfl hmR
              refine ⟨⟨hmL, mergedRunFrames_tail hmR, hvh⟩, 1,
                prog1_popR1 hd rfl le_rfl le_rfl, ?_⟩
              dsimp only [mkSys]; rw [evalCfg_BR, evalCfg_AR, eR_f dR rr]
              exact chk 1 1 0 [] [1] [1] [] (eL L) (eR rr) rfl rfl (by decide)
          | R01 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hd := mrgR_d_zero rfl hmR; subst hd
              refine ⟨⟨mrgL_l1 hmL, mrgR_r1 (mergedRunFrames_tail hmR), Or.inl hvh⟩, 2,
                progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (Nat.le_succ _) hp))
                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp)), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_BR, evalCfg_CL, eL_f 0 L, eR_f 0 rr, eR_f 0 rr]
              exact chk_to_CL1 false false 1 1 [] [0, 1] [1] [] (eL L) (eR rr)
                (fun h => nomatch h) (fun h => nomatch h) rfl rfl (by decide)
          | R6 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) dR hmL, mergedRunFrames_tail hmR,
                validL_pushL6 dR hvh⟩, 6 * (dR + 1),
                progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .L6 dR L) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              simpa only [evalCfg_BR, mkSys] using sweepBR_R6 L dR rr
  | CL =>
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨(fun _ => rfl), hmR, trivial⟩, 3,
            progGe2 (by decide) (fun ⟨_, h⟩ => nomatch h)
              (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
          dsimp only [mkSys]; rw [evalCfg_CL, evalCfg_BR, eL_f 0 []]
          exact chkL 3 2 1 [] [0] [1] [] (eR R)
            (headLeft_nil_eq 2 [] (eR R)) rfl (by decide)
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | L1 =>
              have hdL := mrgL_d_zero rfl hmL; subst hdL
              have hv_lr : ValidL false lr ∨ ValidL true lr :=
                hvh.elim Or.inl (fun h => Or.inr h.1)
              have hcl_step (r_rest : List (TokR × ℕ)) (hmRr : MergedRunFrames specR r_rest) :
                  ValidState (mkSys .CL lr ((.R1, 0) :: r_rest)) ∧
                  ∃ n, StrictFrameProgress specL specR ⟨.CL, rL, rR, (.L1, 0) :: lr, r_rest⟩
                    (mkSys .CL lr ((.R1, 0) :: r_rest)) n ∧
                  ((evalCfg ⟨.CL, rL, rR, (.L1, 0) :: lr, r_rest⟩) [target_tm]⊢^{n}
                    evalCfg (mkSys .CL lr ((.R1, 0) :: r_rest))) := by
                have hv_cl : ValidMode .CL lr ((.R1, 0) :: r_rest) :=
                  hv_lr.elim (fun hf => Or.inr ⟨hf, trivial⟩) Or.inl
                refine ⟨⟨mergedRunFrames_tail hmL, mrgR_r1 hmRr, hv_cl⟩, 1,
                  prog1_popL1 rfl rfl
                    (by simp [stackBitLen, frameBitLen, specR]) (Nat.le_succ _), ?_⟩
                dsimp only [mkSys]; rw [evalCfg_CL, evalCfg_CL, eL_f 0 lr, eR_f 0 r_rest]
                dsimp only [specL, specR]
                change (([1] +> eL lr) <{{2}} ([] +> eR r_rest)) [target_tm]⊢^{1} _
                rw [cfg_headLeft_eq_headRight 2 1 [] [] (eL lr) (eR r_rest)]
                exact step_to_headLeft 2 2 1 1 [] (eL lr) (eR r_rest) rfl
              cases R with
              | nil =>
                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                  exact hcl_step [] hmR
              | cons fR rr =>
                  rcases fR with ⟨tR, dR⟩; cases tR with
                  | R01 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      exact hcl_step ((.R01, dR) :: rr) hmR
                  | R6 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      exact hcl_step ((.R6, dR) :: rr) hmR
                  | R1 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      have hdR := mrgR_d_zero rfl hmR; subst hdR
                      refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_tail hmR, hv_lr⟩, 1,
                        prog1_popL1_popR1 rfl rfl rfl rfl, ?_⟩
                      dsimp only [mkSys]; rw [evalCfg_CL, evalCfg_SweepL, eL_f 0 lr, eR_f 0 rr]
                      dsimp only [specL, specR]
                      rw [cfg_headLeft_eq_headRight 2 1 [] [1] (eL lr) (eR rr)]
                      exact step_to_headLeft 2 2 1 1 [1] (eL lr) (eR rr) rfl
          | L01 =>
              dsimp [stepMacro] at hsm
              have hdL := mrgL_d_zero rfl hmL; subst hdL
              have hvf : ValidL false lr := hvh.elim False.elim (fun h => h.1)
              cases hp : prependZeroR R with
              | none => simp [hp] at hsm
              | some p =>
                  rw [hp] at hsm
                  rcases prependZeroR_spec hmR hp with ⟨hmP, hlenP, heP⟩
                  have hpre : (evalCfg ⟨.CL, rL, rR, (.L01, 0) :: lr, R⟩) [target_tm]⊢^{2}
                      cfgEL lr p := by
                    rw [evalCfg_CL, eL_f 0 lr]; dsimp only [cfgEL, specL]; rw [heP]
                    exact chk_to_EL false false 1 2 [1] [0] [] [0] (eL lr) (eR R)
                      (fun h => nomatch h) (fun h => nomatch h)
                      (cfg_headLeft_eq_headRight 2 0 [1] [] (eL lr) (eR R))
                      (by simp) (by decide)
                  rcases stepEL_sound lr p s' (mergedRunFrames_tail hmL) hmP hvf hsm with
                    ⟨hvs, m, hm1, hlenR, _, hel⟩
                  exact ⟨hvs, 2 + m,
                    progGe2 (by omega)
                      (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                      (fun hpR => False.elim (not_popsTop_of_len_le (by dsimp at *; omega) hpR)),
                    Counter.multiStep_trans target_tm _ _ _ 2 m hpre hel⟩
          | L6 =>
              dsimp [stepMacro] at hsm
              have hvf : ValidL false ((.L6, dL) :: lr) := hvh.elim False.elim (fun h => h.1)
              cases hp : prependZeroR R with
              | none => simp [hp] at hsm
              | some p =>
                  rw [hp] at hsm; injection hsm with hs'; subst hs'
                  rcases prependZeroR_spec hmR hp with ⟨hmP, hlenP, heP⟩
                  refine ⟨⟨mrgL_l1 (mrgL_l1 (mrgL_l1 (mrgL_peelL6 hmL dL))),
                    mrgR_r01 hmP, Or.inl (validL_peelL6 hvf dL)⟩, 3,
                    progGe2 (by decide)
                      (fun hpL => False.elim (not_popsTop_of_len_le
                        (by have := len_peelL6_ge dL lr; simp; omega) hpL))
                      (fun hpR => False.elim (not_popsTop_of_len_le (by dsimp at *; omega) hpR)),
                        ?_⟩
                  dsimp only [mkSys]
                  rw [evalCfg_CL, evalCfg_CL, eL_l6_peel dL lr,
                    eL_f 0 _, eL_f 0 _, eL_f 0 _, eR_f 0 p, heP]
                  dsimp only [specL, specR]
                  exact chk_to_CL0 false false 2 2 [1, 1, 1, 1, 1] [0] [1, 1, 1] [1, 0]
                    (eL (peelL6 dL lr)) (eR R) (fun h => nomatch h) (fun h => nomatch h)
                    (cfg_headLeft_eq_headRight 2 0 [1, 1, 1, 1, 1] [] (eL (peelL6 dL lr)) (eR R))
                    (by simp) (by decide)
  | SweepL =>
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨(fun _ => rfl), mrgR_r1 (mrgR_r1 hmR), trivial⟩, 3,
            progGe2 (by decide) (fun ⟨_, h⟩ => nomatch h)
              (fun hp => False.elim (not_popsTop_of_len_le (by simp; omega) hp)), ?_⟩
          dsimp only [mkSys]; rw [evalCfg_SweepL, evalCfg_BR, eL_f 0 [], eR_f 0 _, eR_f 0 R]
          exact chkL 3 2 1 [] [0, 1, 1] [1] [1, 1] (eR R)
            (headLeft_nil_eq 2 [1, 1] (eR R)) rfl (by decide)
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | L1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hdL := mrgL_d_zero rfl hmL; subst hdL
              refine ⟨⟨mergedRunFrames_tail hmL, mrgR_r1 hmR, hvh.symm⟩, 1,
                prog1_popL1 rfl rfl
                  (by simp [stackBitLen, frameBitLen, specR]) (Nat.le_succ _), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_SweepL, evalCfg_SweepL, eL_f 0 lr, eR_f 0 R]
              dsimp only [specL, specR]
              rw [cfg_headLeft_eq_headRight 2 1 [] [1, 1] (eL lr) (eR R)]
              exact step_to_headLeft 2 2 1 1 [1, 1] (eL lr) (eR R) rfl
          | L01 =>
              have hdL := mrgL_d_zero rfl hmL; subst hdL
              have hvf : ValidL false lr := hvh.elim id False.elim
              have hdef (hsm' : stepEL lr ((.R01, 0) :: (.R1, 0) :: R) = some s') :
                  ValidState s' ∧ ∃ n,
                    StrictFrameProgress specL specR ⟨.SweepL, rL, rR, (.L01, 0) :: lr, R⟩ s' n ∧
                    ((evalCfg ⟨.SweepL, rL, rR, (.L01, 0) :: lr, R⟩)
                      [target_tm]⊢^{n} evalCfg s') := by
                have hpre : (evalCfg ⟨.SweepL, rL, rR, (.L01, 0) :: lr, R⟩) [target_tm]⊢^{2}
                    cfgEL lr ((.R01, 0) :: (.R1, 0) :: R) := by
                  rw [evalCfg_SweepL, eL_f 0 lr]; dsimp only [cfgEL]; rw [eR_f 0 _, eR_f 0 R]
                  exact chk_to_EL false false 1 2 [1] [0, 1, 1] [] [0, 1, 1] (eL lr) (eR R)
                    (fun h => nomatch h) (fun h => nomatch h)
                    (cfg_headLeft_eq_headRight 2 0 [1] [1, 1] (eL lr) (eR R))
                    (by dsimp only [specR]; simp) (by decide)
                rcases stepEL_sound lr ((.R01, 0) :: (.R1, 0) :: R) s'
                  (mergedRunFrames_tail hmL) (mrgR_r01 (mrgR_r1 hmR)) hvf hsm' with
                  ⟨hvs, m, hm1, hlenR, _, hel⟩
                exact ⟨hvs, 2 + m,
                  progGe2 (by omega)
                    (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                    (fun hpR => False.elim (not_popsTop_of_len_le
                      (by dsimp at *; simp at hlenR; omega) hpR)),
                  Counter.multiStep_trans target_tm _ _ _ 2 m hpre hel⟩
              cases lr with
              | nil => dsimp [stepMacro] at hsm; exact hdef hsm
              | cons f₂ lr₁ =>
                  rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                  | L01 => dsimp [stepMacro] at hsm; exact hdef hsm
                  | L6 => dsimp [stepMacro] at hsm; exact hdef hsm
                  | L1 =>
                      cases lr₁ with
                      | nil => dsimp [stepMacro] at hsm; exact hdef hsm
                      | cons f₃ lr₂ =>
                          rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                          | L01 => dsimp [stepMacro] at hsm; exact hdef hsm
                          | L6 => dsimp [stepMacro] at hsm; exact hdef hsm
                          | L1 =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              have hm₂ := mergedRunFrames_tail (mergedRunFrames_tail
                                (mergedRunFrames_tail hmL))
                              refine ⟨⟨hm₂, mergedRunFrames_pushRun (by decide) 0 hmR,
                                Or.inr ⟨hvf, nonEmptyNotR01_pushR6 0 R⟩⟩, 4,
                                progGe2 (by decide)
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                  (fun hpR => False.elim (not_popsTop_of_len_le
                                    (len_pushRun_ge .R6 0 R) hpR)), ?_⟩
                              dsimp only [mkSys]
                              rw [evalCfg_SweepL, evalCfg_CL, eL_f 0 _, eL_f d₂ _, eL_f d₃ lr₂,
                                eR_pushR6 0 R]
                              exact chk_to_CL1 false false 3 2 [1, 1, 1] [0, 1, 1] [] [0, 1, 0, 1,
                                1]
                                (eL lr₂) (eR R) (fun h => nomatch h) (fun h => nomatch h)
                                (cfg_headLeft_eq_headRight 2 0 [1, 1, 1] [1, 1] (eL lr₂) (eR R))
                                rfl (by decide)
          | L6 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hvf : ValidL false lr := hvh.elim id False.elim
              refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_pushRun (by decide) dL hmR,
                Or.inl hvf⟩, 6 * (dL + 1),
                progGe2 (by omega)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hpR => False.elim (not_popsTop_of_len_le (len_pushRun_ge .R6 dL R) hpR)), ?_⟩
              simpa only [evalCfg_SweepL, mkSys] using sweepSweepL_L6 dL lr R

private theorem stepEL_none_halts (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ))
    (hvL : ValidL false L) (hnone : stepEL L R₀ = none) :
    ∃ cfg_h, ((cfgEL L R₀) [target_tm]⊢^{1} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  cases L with
  | nil =>
      refine ⟨(default : ListBlank (Fin 2)) <{{5}} ([1, 1] +> eR R₀), ?_, ?_⟩
      · dsimp only [cfgEL]; rw [show eL [] = default from rfl, headLeft_nil_eq 4 [1] (eR R₀)]
        exact step_to_headLeft 4 5 0 1 [1] default (eR R₀) rfl
      · have hd : (default : ListBlank (Fin 2)).head = 0 := rfl
        simp [step, hd, target_tm]
  | cons f lr =>
      rcases f with ⟨t, _⟩; cases t with
      | L1 | L6 => nomatch hnone
      | L01 =>
          have hvf : ValidL false lr := hvL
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

private theorem prependZeroR_some_of_nonEmptyNotR01 {R : List (TokR × ℕ)}
    (h : NonEmptyNotR01 R) : ∃ p, prependZeroR R = some p := by
  cases R with
  | nil => exact False.elim h
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R01 => exact False.elim h
      | R1 => exact ⟨_, rfl⟩
      | R6 => exact ⟨_, rfl⟩

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, rL, rR, L, R⟩; rcases hv with ⟨hmL, hmR, hvh⟩
  cases m with
  | AR =>
      cases R with | nil => nomatch hsm | cons f _ => rcases f with ⟨t, _⟩; cases t <;> nomatch hsm
  | BR =>
      cases R with
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> nomatch hsm
      | nil =>
          dsimp [stepMacro] at hsm
          have hpre : (evalCfg ⟨.BR, rL, rR, L, []⟩) [target_tm]⊢^{3} cfgEL L [] := by
            rw [evalCfg_BR]; dsimp only [cfgEL]
            exact chk_to_EL false true 2 1 [] [] [] [] (eL L) default
              (fun h => nomatch h) (fun _ => rfl) rfl rfl (by decide)
          rcases stepEL_none_halts L [] hvh hsm with ⟨cfg_h, h1, hnone⟩
          exact ⟨4, cfg_h, by decide, by decide,
            Counter.multiStep_trans target_tm _ _ _ 3 1 hpre h1, hnone⟩
  | CL =>
      cases L with
      | nil => nomatch hsm
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | L1 =>
              cases R with
              | nil => nomatch hsm
              | cons fR _ => rcases fR with ⟨tR, _⟩; cases tR <;> nomatch hsm
          | L6 =>
              have hnr : NonEmptyNotR01 R := hvh.elim False.elim (fun h => h.2)
              rcases prependZeroR_some_of_nonEmptyNotR01 hnr with ⟨p, hp⟩
              dsimp [stepMacro] at hsm; rw [hp] at hsm; nomatch hsm
          | L01 =>
              have hvf : ValidL false lr := hvh.elim False.elim (fun h => h.1)
              have hnr : NonEmptyNotR01 R := hvh.elim False.elim (fun h => h.2)
              rcases prependZeroR_some_of_nonEmptyNotR01 hnr with ⟨p, hp⟩
              dsimp [stepMacro] at hsm; rw [hp] at hsm
              rcases prependZeroR_spec hmR hp with ⟨_, _, heP⟩
              have hpre : (evalCfg ⟨.CL, rL, rR, (.L01, dL) :: lr, R⟩) [target_tm]⊢^{2}
                  cfgEL lr p := by
                rw [evalCfg_CL, eL_f dL lr]; dsimp only [cfgEL, specL]; rw [heP]
                exact chk_to_EL false false 1 2 [1] [0] [] [0] (eL lr) (eR R)
                  (fun h => nomatch h) (fun h => nomatch h)
                  (cfg_headLeft_eq_headRight 2 0 [1] [] (eL lr) (eR R))
                  (by simp) (by decide)
              rcases stepEL_none_halts lr p hvf hsm with ⟨cfg_h, h1, hnone⟩
              exact ⟨3, cfg_h, by decide, by decide,
                Counter.multiStep_trans target_tm _ _ _ 2 1 hpre h1, hnone⟩
  | SweepL =>
      cases L with
      | nil => nomatch hsm
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | L1 | L6 => nomatch hsm
          | L01 =>
              have hvf : ValidL false lr := hvh.elim id False.elim
              have hdef (hsm' : stepEL lr ((.R01, 0) :: (.R1, 0) :: R) = none) :
                  ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
                    1 ≤ n_h ∧ n_h ≤ 32 ∧
                    ((evalCfg ⟨.SweepL, rL, rR, (.L01, dL) :: lr, R⟩) [target_tm]⊢^{n_h} cfg_h) ∧
                    (step target_tm cfg_h).isNone := by
                have hpre : (evalCfg ⟨.SweepL, rL, rR, (.L01, dL) :: lr, R⟩) [target_tm]⊢^{2}
                    cfgEL lr ((.R01, 0) :: (.R1, 0) :: R) := by
                  rw [evalCfg_SweepL, eL_f dL lr]; dsimp only [cfgEL]; rw [eR_f 0 _, eR_f 0 R]
                  exact chk_to_EL false false 1 2 [1] [0, 1, 1] [] [0, 1, 1] (eL lr) (eR R)
                    (fun h => nomatch h) (fun h => nomatch h)
                    (cfg_headLeft_eq_headRight 2 0 [1] [1, 1] (eL lr) (eR R))
                    (by dsimp only [specR]; simp) (by decide)
                rcases stepEL_none_halts lr ((.R01, 0) :: (.R1, 0) :: R) hvf hsm' with ⟨cfg_h, h1,
                  hnone⟩
                exact ⟨3, cfg_h, by decide, by decide,
                  Counter.multiStep_trans target_tm _ _ _ 2 1 hpre h1, hnone⟩
              cases lr with
              | nil => dsimp [stepMacro] at hsm; exact hdef hsm
              | cons f₂ lr₁ =>
                  rcases f₂ with ⟨t₂, _⟩; cases t₂ with
                  | L01 => dsimp [stepMacro] at hsm; exact hdef hsm
                  | L6 => dsimp [stepMacro] at hsm; exact hdef hsm
                  | L1 =>
                      cases lr₁ with
                      | nil => dsimp [stepMacro] at hsm; exact hdef hsm
                      | cons f₃ _ =>
                          rcases f₃ with ⟨t₃, _⟩; cases t₃ with
                          | L01 => dsimp [stepMacro] at hsm; exact hdef hsm
                          | L6 => dsimp [stepMacro] at hsm; exact hdef hsm
                          | L1 => nomatch hsm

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

private def s64 : Sys := mkSys .CL [(.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0)] [(.R6, 0), (.R1, 0),
    (.R01, 0)]
private def s140 : Sys := mkSys .CL [] [(.R01, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0),
    (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 0), (.R1, 0),
      (.R1, 0), (.R01, 0)]
private def s217 : Sys := mkSys .CL [(.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0),
      (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R01, 0)]
private def s263 : Sys := mkSys .BR [(.L6, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0),
    (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0)] [(.R1, 0), (.R01, 0)]
private def s330 : Sys := mkSys .CL [(.L1, 0), (.L1, 0), (.L6, 1), (.L01, 0), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
      (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R1, 0), (.R01, 0)]
private def s379 : Sys := mkSys .BR [(.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0)] [(.R6, 2), (.R1, 0), (.R01, 0)]
private def s445 : Sys := mkSys .BR [(.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R6, 3), (.R1, 0), (.R01, 0)]
private def s508 : Sys := mkSys .SweepL [(.L6, 4), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
    (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0)] [(.R1, 0), (.R01, 0)]
private def s520 : Sys := mkSys .CL [(.L1, 0), (.L1, 0), (.L1, 0), (.L6, 4), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R01, 0)]
private def s591 : Sys := mkSys .SweepL [(.L6, 5), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
        (.L01, 0), (.L1, 0)] [(.R1, 0), (.R01, 0)]

private theorem r64 : iterWordMacro stepMacro 64 s₀ = some s64 := rfl
private theorem r140 : iterWordMacro stepMacro 140 s₀ = some s140 := iterChunk (n := 76) r64 rfl
private theorem r217 : iterWordMacro stepMacro 217 s₀ = some s217 := iterChunk (n := 77) r140 rfl
private theorem r263 : iterWordMacro stepMacro 263 s₀ = some s263 := iterChunk (n := 46) r217 rfl
private theorem r330 : iterWordMacro stepMacro 330 s₀ = some s330 := iterChunk (n := 67) r263 rfl
private theorem r379 : iterWordMacro stepMacro 379 s₀ = some s379 := iterChunk (n := 49) r330 rfl
private theorem r445 : iterWordMacro stepMacro 445 s₀ = some s445 := iterChunk (n := 66) r379 rfl
private theorem r508 : iterWordMacro stepMacro 508 s₀ = some s508 := iterChunk (n := 63) r445 rfl
private theorem r520 : iterWordMacro stepMacro 520 s₀ = some s520 := iterChunk (n := 12) r508 rfl
private theorem r591 : iterWordMacro stepMacro 591 s₀ = some s591 := iterChunk (n := 71) r520 rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.AR, .BR, .CL, .SweepL], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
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
      | .AR => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .BR => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .CL => Or.inr (Or.inl fun _ _ _ _ => rfl)
      | .SweepL => Or.inr (Or.inl fun _ _ _ _ => rfl)⟩),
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
    ⟨s₀, ⟨(fun _ => rfl), trivial, trivial⟩,
    by decide,
    ⟨1, by decide, chkLR 1 0 1 [] [] [1] [] rfl rfl (by decide)⟩,
    ⟨217, 520, s217, s520, by decide, by decide, by decide, r217, r520,
      by decide, by decide, by decide, by decide⟩,
    ⟨508, 591, 30, 36, s508, iterVal 1 s508, s591, iterVal 1 s591,
      by decide, by decide, by decide, by decide, by decide, r508, rfl, r591, rfl,
      Or.inl ⟨fin0_eq _, ⟨(.L6, 4), rfl⟩, by decide⟩,
      Or.inl ⟨fin0_eq _, ⟨(.L6, 5), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨508, s508, iterVal 1 s508, by decide, by decide, r508, rfl,
      fin0_eq _, ⟨(.L6, 4), rfl⟩, by decide⟩),
    (fun _ => ⟨379, s379, iterVal 1 s379, by decide, by decide, r379, rfl,
      fin0_eq _, ⟨(.R6, 2), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .BR => ⟨0, s₀, by decide, rfl, rfl⟩
      | .CL => ⟨1, iterVal 1 s₀, by decide, rfl, rfl⟩
      | .SweepL => ⟨4, iterVal 4 s₀, by decide, rfl, rfl⟩
      | .AR => ⟨7, iterVal 7 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .L1 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .L01 => ⟨8, iterVal 8 s₀, 0, by decide, rfl, by decide⟩
      | .L6 => ⟨263, s263, 0, by decide, r263, by decide⟩),
    (fun t => match t with
      | .R01 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩
      | .R1 => ⟨3, iterVal 3 s₀, 0, by decide, rfl, by decide⟩
      | .R6 => ⟨64, s64, 0, by decide, r64, by decide⟩),
    Or.inr ⟨.R6, fun d => mkSys .BR [] [(.R6, d)], by decide,
      ⟨379, s379, 2, by decide, r379, by decide, by decide⟩,
      fun d => ⟨⟨trivial, (fun hs => nomatch hs), trivial⟩,
        ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .BR [(.L6, d)] [], rfl, ⟨(.R6, d), rfl⟩, by
          simp [topFrameBitLen, totalSystemBitLen, stackBitLen,
            frameBitLen, regsBitLenAux, specL, specR]⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA
