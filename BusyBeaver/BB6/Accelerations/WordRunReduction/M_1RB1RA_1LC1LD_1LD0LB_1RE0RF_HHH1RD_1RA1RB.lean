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
# Busy Beaver Holdout `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | FwdA
  | SweepC
  | DrainF
  | FwdE
  deriving DecidableEq

private inductive TokL where
  | U1
  | U01
  deriving DecidableEq

private inductive TokR where
  | W1
  | W01
  | W011
  | W0111
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .U1 => [1]
    | .U01 => [0, 1]
  stride
    | .U1 => 1
    | .U01 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W1 => [1]
    | .W01 => [0, 1]
    | .W011 => [0, 1, 1]
    | .W0111 => [0, 1, 1, 1]
  stride
    | .W1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .FwdA => 0
  | .SweepC => 2
  | .DrainF => 5
  | .FwdE => 4

private def vL : WordMode → HalfTapeView (Fin 2)
  | .DrainF => .id [0]
  | _ => .id []

private def vR : WordMode → HalfTapeView (Fin 2)
  | .FwdA => .id []
  | .SweepC => .id [1, 1]
  | .DrainF => .id [1, 1, 0]
  | .FwdE => .id [1]

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  (applyView (vL s.mode) (encHalf specL s.regsL s.L)) {{qMode s.mode}}>
    (applyView (vR s.mode) (encHalf specR s.regsR s.R))

private def HeadIsU1 : List (TokL × ℕ) → Prop
  | (.U1, _) :: _ => True
  | _ => False

private def StartsWithU1Pos : List (TokL × ℕ) → Prop
  | (.U1, _ + 1) :: _ => True
  | _ => False

private def U01Ok : List (TokL × ℕ) → Prop
  | [] => True
  | (.U1, _) :: rest => U01Ok rest
  | (.U01, _) :: rest => HeadIsU1 rest ∧ U01Ok rest

private def HeadIsW1 : List (TokR × ℕ) → Prop
  | (.W1, _) :: _ => True
  | _ => False

private def HeadNotW1 : List (TokR × ℕ) → Prop
  | (.W1, _) :: _ => False
  | _ => True

private def HeadNotW01 : List (TokR × ℕ) → Prop
  | (.W01, _) :: _ => False
  | _ => True

private def HeadNotW0111 : List (TokR × ℕ) → Prop
  | (.W0111, _) :: _ => False
  | _ => True

private def HeadNotW01OrW0111 : List (TokR × ℕ) → Prop
  | (.W01, _) :: _ => False
  | (.W0111, _) :: _ => False
  | _ => True

private def HeadW1Le1 : List (TokR × ℕ) → Prop
  | (.W1, _ + 2) :: _ => False
  | _ => True

private def StartsWithW11 : List (TokR × ℕ) → Prop
  | (.W1, 1) :: _ => True
  | _ => False

private def StartsWithW10W01 : List (TokR × ℕ) → Prop
  | (.W1, 0) :: (.W01, _) :: _ => True
  | _ => False

private def HeadW011OrNil : List (TokR × ℕ) → Prop
  | [] => True
  | (.W011, _) :: _ => True
  | _ => False

private def NoW1All : List (TokR × ℕ) → Prop
  | [] => True
  | (.W1, _) :: _ => False
  | _ :: rest => NoW1All rest

private def W01FollowedByW011 : List (TokR × ℕ) → Prop
  | [] => True
  | (.W01, _) :: rest => HeadW011OrNil rest ∧ W01FollowedByW011 rest
  | _ :: rest => W01FollowedByW011 rest

private def TailNoW1 : List (TokR × ℕ) → Prop
  | [] => True
  | _ :: rest => NoW1All rest

private def GoodR (R : List (TokR × ℕ)) : Prop :=
  TailNoW1 R ∧ W01FollowedByW011 R

private def ValidFwdER : List (TokR × ℕ) → Prop
  | [] => True
  | (.W01, 0) :: rr => HeadNotW1 rr ∧ ValidFwdER rr
  | (.W011, 0) :: rr => NoW1All rr ∧ W01FollowedByW011 rr
  | (.W1, 0) :: rr => NoW1All rr ∧ W01FollowedByW011 rr
  | _ => False

private def ValidModeR (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .FwdE => HeadIsU1 L ∧ ValidFwdER R
  | .DrainF => GoodR R ∧ (R = [] ∨ HeadIsW1 R)
  | .FwdA =>
      GoodR R ∧
      match L with
      | (.U1, 0) :: _ => (R = [] ∨ HeadIsW1 R) ∧ ¬ StartsWithW10W01 R
      | (.U1, 1) :: _ => HeadNotW01 R
      | (.U1, _ + 2) :: _ => True
      | _ => False
  | .SweepC =>
      GoodR R ∧
      match L with
      | [] => HeadNotW01 R
      | (.U01, _) :: l_rest =>
          HeadNotW01OrW0111 R ∧ HeadW1Le1 R ∧ (StartsWithW11 R → StartsWithU1Pos l_rest)
      | (.U1, 0) :: _ => HeadNotW1 R ∧ HeadNotW0111 R
      | (.U1, _ + 1) :: _ => HeadNotW1 R

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  U01Ok s.L ∧ ValidModeR s.mode s.L s.R

private abbrev pushU1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U1 n L
private abbrev pushW1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W1 n R

private def prepend01R : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some [(.W01, 0)]
  | (.W1, 0) :: rr => some ((.W011, 0) :: rr)
  | (.W1, 1) :: rr => some ((.W0111, 0) :: rr)
  | (.W1, _ + 2) :: _ => none
  | f :: rr => some ((.W01, 0) :: f :: rr)

private def consume0R : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some []
  | (.W01, _) :: rr => some (pushW1 0 rr)
  | (.W011, _) :: rr => some (pushW1 1 rr)
  | (.W0111, _) :: rr => some (pushW1 2 rr)
  | (.W1, _) :: _ => none

private def stepSweepCU1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | 0, [], R => (prepend01R R).map (mkSys .FwdE [(.U1, 0)])
  | 0, (.U01, _) :: l₂, R => (prepend01R R).map (mkSys .FwdE (pushU1 1 l₂))
  | 0, (.U1, _) :: _, _ => none
  | 1, [], R => some (mkSys .SweepC [] (pushW1 0 R))
  | 1, (.U01, _) :: l₂, R => some (mkSys .DrainF l₂ (pushW1 1 R))
  | 1, (.U1, _) :: _, _ => none
  | 2, l_rest, R => some (mkSys .SweepC l_rest ((.W011, 0) :: R))
  | d + 3, l_rest, R => stepSweepCU1 d l_rest ((.W011, 0) :: R)

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .FwdA =>
      match s.L with
      | (.U1, dL) :: l_rest =>
          match s.R with
          | [] => some (mkSys .SweepC ((.U1, dL) :: l_rest) [])
          | (.W1, dR) :: r_rest =>
              some (mkSys .FwdA ((.U1, dL + dR + 1) :: l_rest) r_rest)
          | (.W01, _) :: r_rest =>
              match dL with
              | 0 => none
              | d + 1 => (consume0R r_rest).map (mkSys .SweepC ((.U01, 0) :: (.U1, d) :: l_rest))
          | (.W011, _) :: r_rest =>
              match dL with
              | 0 => none
              | d + 1 => (consume0R r_rest).map (mkSys .DrainF ((.U1, d + 1) :: l_rest))
          | (.W0111, _) :: r_rest =>
              match dL with
              | 0 => none
              | d + 1 => (consume0R r_rest).map (mkSys .DrainF ((.U01, 0) :: (.U1, d) :: l_rest))
      | _ => none
  | .DrainF =>
      match s.L with
      | [] => some (mkSys .SweepC [] s.R)
      | (.U1, dL) :: l_rest => some (mkSys .DrainF l_rest (pushW1 dL s.R))
      | (.U01, _) :: l_rest =>
          some (mkSys .FwdA ((.U1, 0) :: (.U01, 0) :: pushU1 1 l_rest) (pushW1 0 s.R))
  | .FwdE =>
      match s.R with
      | [] => none
      | (.W01, _) :: r_rest => some (mkSys .FwdE (pushU1 1 s.L) r_rest)
      | (.W011, _) :: r_rest => some (mkSys .FwdE (pushU1 1 s.L) ((.W1, 0) :: r_rest))
      | (.W1, 0) :: r_rest =>
          match s.L with
          | (.U1, dL) :: l_rest =>
              (consume0R r_rest).map (mkSys .FwdA ((.U1, 0) :: (.U01, 0) :: (.U1, dL) :: l_rest))
          | _ => none
      | (.W1, _ + 1) :: _ => none
      | (.W0111, _) :: _ => none
  | .SweepC =>
      match s.L with
      | [] => some (mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 0)] (pushW1 0 s.R))
      | (.U01, _) :: l_rest => (prepend01R s.R).map (mkSys .SweepC l_rest)
      | (.U1, dL) :: l_rest => stepSweepCU1 dL l_rest s.R

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

private theorem evalCfg_mk (m : WordMode) (rL rR : Fin 0 → ℕ)
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨m, rL, rR, L, R⟩ =
      (applyView (vL m) (eL L)) {{qMode m}}> (applyView (vR m) (eR R)) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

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

private theorem zero_cons_default : ([0] : List (Fin 2)) +> (default : ListBlank (Fin 2))
    = default := by
  ext n; cases n <;> rfl

private theorem eL_f {t : TokL} (d : ℕ) (L : List (TokL × ℕ)) (ht : specL.stride t = 0 := by
    decide) :
    eL ((t, d) :: L) = specL.word t +> eL L := by
  rw [eL, encHalf_cons, ht, Nat.zero_mul]; cases t <;> first | contradiction | rfl

private theorem eR_f {t : TokR} (d : ℕ) (R : List (TokR × ℕ)) (ht : specR.stride t = 0 := by
    decide) :
    eR ((t, d) :: R) = specR.word t +> eR R := by
  rw [eR, encHalf_cons, ht, Nat.zero_mul]; cases t <;> first | contradiction | rfl

private theorem eL_U1 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U1, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  rw [eL, encHalf_cons, show specL.stride .U1 = 1 from rfl,
    show specL.word .U1 = [1] from rfl, show specL.offset .U1 = 1 from rfl, Nat.one_mul]

private theorem eR_W1 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W1, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .W1 = 1 from rfl,
    show specR.word .W1 = [1] from rfl, show specR.offset .W1 = 1 from rfl, Nat.one_mul]

private theorem eL_pushU1 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushU1 n L) = (([1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eR_pushW1 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW1 n R) = (([1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eL_u1_succ (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U1, d + 1) :: L) = [1] +> eL ((.U1, d) :: L) := by
  rw [eL_U1 (d + 1), eL_U1 d, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split,
    append_assoc_blank]
  rfl

private theorem eL_u1_add3 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U1, d + 3) :: L) = [1, 1, 1] +> eL ((.U1, d) :: L) := by
  rw [show d + 3 = (d + 2) + 1 by omega, eL_u1_succ,
    show d + 2 = (d + 1) + 1 by omega, eL_u1_succ, eL_u1_succ]
  rfl

private theorem eR_prepend01R :
    ∀ {R pR : List (TokR × ℕ)}, prepend01R R = some pR → eR pR = [0, 1] +> eR R
  | [], _, h => by injection h with hp; subst hp; rw [eR_f]; rfl
  | (.W1, 0) :: rr, _, h => by injection h with hp; subst hp; rw [eR_f, eR_W1]; rfl
  | (.W1, 1) :: rr, _, h => by injection h with hp; subst hp; rw [eR_f, eR_W1]; rfl
  | (.W1, _ + 2) :: _, _, h => nomatch h
  | (.W01, d) :: rr, _, h => by injection h with hp; subst hp; rw [eR_f]; rfl
  | (.W011, d) :: rr, _, h => by injection h with hp; subst hp; rw [eR_f]; rfl
  | (.W0111, d) :: rr, _, h => by injection h with hp; subst hp; rw [eR_f]; rfl

private theorem eR_consume0R :
    ∀ {rr cR : List (TokR × ℕ)}, consume0R rr = some cR → eR rr = [0] +> eR cR
  | [], _, h => by injection h with hc; subst hc; exact zero_cons_default.symm
  | (.W01, d) :: rr, _, h => by injection h with hc; subst hc; rw [eR_f, eR_pushW1]; rfl
  | (.W011, d) :: rr, _, h => by injection h with hc; subst hc; rw [eR_f, eR_pushW1]; rfl
  | (.W0111, d) :: rr, _, h => by injection h with hc; subst hc; rw [eR_f, eR_pushW1]; rfl
  | (.W1, _) :: _, _, h => nomatch h

private theorem mrgL_u1_u01 {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL ((.U1, 0) :: (.U01, 0) :: L) :=
  mergedRunFrames_cons_run (by decide) 0 (fun _ _ _ hc => by cases hc; decide)
    (mergedRunFrames_cons_fixed rfl h)

private theorem mrgL_u01_u1 (d : ℕ) {L : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.U1, d) :: L)) :
    MergedRunFrames specL ((.U01, 0) :: (.U1, d) :: L) :=
  mergedRunFrames_cons_fixed rfl h

private theorem mrgL_redeg_u1 {d₀ : ℕ} (d₁ : ℕ) {L : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.U1, d₀) :: L)) :
    MergedRunFrames specL ((.U1, d₁) :: L) := by
  cases L with
  | nil => exact (fun hs => nomatch hs)
  | cons f r => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgR_w1_of_noW1 {R : List (TokR × ℕ)} (hnw : NoW1All R)
    (hm : MergedRunFrames specR R) : MergedRunFrames specR ((.W1, 0) :: R) :=
  mergedRunFrames_cons_run (by decide) 0
    (fun t _ _ hc => by subst hc; intro heq; subst heq; exact hnw) hm

private theorem mrgR_prepend01R :
    ∀ {R pR : List (TokR × ℕ)},
      MergedRunFrames specR R → prepend01R R = some pR → MergedRunFrames specR pR
  | [], _, _, h => by injection h with hp; subst hp; exact fun _ => rfl
  | (.W1, 0) :: rr, _, hm, h => by
      injection h with hp; subst hp
      exact mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail hm)
  | (.W1, 1) :: rr, _, hm, h => by
      injection h with hp; subst hp
      exact mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail hm)
  | (.W1, _ + 2) :: _, _, _, h => nomatch h
  | (.W01, _) :: _, _, hm, h => by
      injection h with hp; subst hp; exact mergedRunFrames_cons_fixed rfl hm
  | (.W011, _) :: _, _, hm, h => by
      injection h with hp; subst hp; exact mergedRunFrames_cons_fixed rfl hm
  | (.W0111, _) :: _, _, hm, h => by
      injection h with hp; subst hp; exact mergedRunFrames_cons_fixed rfl hm

private theorem mrgR_consume0R :
    ∀ {rr cR : List (TokR × ℕ)},
      MergedRunFrames specR rr → consume0R rr = some cR → MergedRunFrames specR cR
  | [], _, _, h => by injection h with hc; subst hc; trivial
  | (.W01, _) :: r₂, _, hm, h => by
      injection h with hc; subst hc
      exact mergedRunFrames_pushRun (by decide) 0 (mergedRunFrames_tail hm)
  | (.W011, _) :: r₂, _, hm, h => by
      injection h with hc; subst hc
      exact mergedRunFrames_pushRun (by decide) 1 (mergedRunFrames_tail hm)
  | (.W0111, _) :: r₂, _, hm, h => by
      injection h with hc; subst hc
      exact mergedRunFrames_pushRun (by decide) 2 (mergedRunFrames_tail hm)
  | (.W1, _) :: _, _, _, h => nomatch h

private theorem headIsU1_pushU1 (n : ℕ) (L : List (TokL × ℕ)) : HeadIsU1 (pushU1 n L) := by
  cases L with
  | nil => trivial
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem u01Ok_pushU1 (n : ℕ) {L : List (TokL × ℕ)} (h : U01Ok L) : U01Ok (pushU1 n L) := by
  cases L with
  | nil => trivial
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> exact h

private theorem headIsW1_pushW1 (n : ℕ) (R : List (TokR × ℕ)) : HeadIsW1 (pushW1 n R) := by
  cases R with
  | nil => trivial
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem headNotW01_pushW1 (n : ℕ) (R : List (TokR × ℕ)) : HeadNotW01 (pushW1 n R) := by
  cases R with
  | nil => trivial
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem not_startsWithW10W01_pushW1_of_notW01 {R : List (TokR × ℕ)}
    (hn01 : HeadNotW01 R) : ¬ StartsWithW10W01 (pushW1 0 R) := by
  cases R with
  | nil => intro h; exact h
  | cons f r =>
      rcases f with ⟨t, d⟩; cases t with
      | W01 => exact False.elim hn01
      | W1 | W011 | W0111 => intro h; exact h

private theorem noW1All_of_headNotW1 :
    ∀ {R : List (TokR × ℕ)}, HeadNotW1 R → TailNoW1 R → NoW1All R
  | [], _, _ => trivial
  | (.W1, _) :: _, hnw, _ => False.elim hnw
  | (.W01, _) :: _, _, htl => htl
  | (.W011, _) :: _, _, htl => htl
  | (.W0111, _) :: _, _, htl => htl

private theorem noW1All_tail : ∀ {f : TokR × ℕ} {R : List (TokR × ℕ)},
    NoW1All (f :: R) → NoW1All R
  | (.W1, _), _, h => False.elim h
  | (.W01, _), _, h => h
  | (.W011, _), _, h => h
  | (.W0111, _), _, h => h

private theorem tailNoW1_of_noW1All : ∀ {R : List (TokR × ℕ)}, NoW1All R → TailNoW1 R
  | [], _ => trivial
  | _ :: _, h => noW1All_tail h

private theorem goodR_tail : ∀ {f : TokR × ℕ} {R : List (TokR × ℕ)}, GoodR (f :: R) → GoodR R
  | (_, _), [], _ => ⟨trivial, trivial⟩
  | (t, _), (_, _) :: _, ⟨htl, hw⟩ =>
      ⟨noW1All_tail htl, by cases t with | W01 => exact hw.2 | W1 | W011 | W0111 => exact hw⟩

private theorem goodR_pushW1 (n : ℕ) {R : List (TokR × ℕ)} (hg : GoodR R) : GoodR (pushW1 n R) := by
  cases R with
  | nil => exact ⟨trivial, trivial⟩
  | cons f r =>
      rcases f with ⟨t, d⟩; cases t with
      | W1 => exact hg
      | W01 => exact ⟨hg.1, hg.2⟩
      | W011 => exact ⟨hg.1, hg.2⟩
      | W0111 => exact ⟨hg.1, hg.2⟩

private theorem goodR_cons_w011 {R : List (TokR × ℕ)} (hnw : HeadNotW1 R) (hg : GoodR R) :
    GoodR ((.W011, 0) :: R) :=
  ⟨noW1All_of_headNotW1 hnw hg.1, hg.2⟩

private theorem consume0R_none_absurd :
    ∀ {rr : List (TokR × ℕ)}, NoW1All rr → consume0R rr = none → False
  | [], _, h => nomatch h
  | (.W1, _) :: _, hnw, _ => hnw
  | (.W01, _) :: _, _, h => nomatch h
  | (.W011, _) :: _, _, h => nomatch h
  | (.W0111, _) :: _, _, h => nomatch h

private theorem consume0R_props :
    ∀ {rr cR : List (TokR × ℕ)},
      NoW1All rr → W01FollowedByW011 rr → consume0R rr = some cR →
      GoodR cR ∧ (cR = [] ∨ HeadIsW1 cR) ∧ ¬ StartsWithW10W01 cR
  | [], _, _, _, h => by
      injection h with hc; subst hc
      exact ⟨⟨trivial, trivial⟩, Or.inl rfl, fun hs => hs⟩
  | (.W1, _) :: _, _, hnw, _, _ => False.elim hnw
  | (.W01, _) :: r₂, _, hnw, hw, h => by
      injection h with hc; subst hc
      refine ⟨goodR_pushW1 0 ⟨tailNoW1_of_noW1All hnw, hw.2⟩, Or.inr (headIsW1_pushW1 0 r₂), ?_⟩
      cases r₂ with
      | nil => intro hs; exact hs
      | cons f₃ r₃ =>
          rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
          | W1 => exact False.elim hnw
          | W01 | W0111 => exact False.elim hw.1
          | W011 => intro hs; exact hs
  | (.W011, _) :: r₂, _, hnw, hw, h => by
      injection h with hc; subst hc
      refine ⟨goodR_pushW1 1 ⟨tailNoW1_of_noW1All hnw, hw⟩, Or.inr (headIsW1_pushW1 1 r₂), ?_⟩
      cases r₂ with
      | nil => intro hs; exact hs
      | cons f₃ r₃ =>
          rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
          | W1 => exact False.elim hnw
          | W01 | W011 | W0111 => intro hs; exact hs
  | (.W0111, _) :: r₂, _, hnw, hw, h => by
      injection h with hc; subst hc
      refine ⟨goodR_pushW1 2 ⟨tailNoW1_of_noW1All hnw, hw⟩, Or.inr (headIsW1_pushW1 2 r₂), ?_⟩
      cases r₂ with
      | nil => intro hs; exact hs
      | cons f₃ r₃ =>
          rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
          | W1 => exact False.elim hnw
          | W01 | W011 | W0111 => intro hs; exact hs

private theorem consume0R_after_w01 :
    ∀ {rr cR : List (TokR × ℕ)},
      NoW1All rr → HeadW011OrNil rr → W01FollowedByW011 rr → consume0R rr = some cR →
      GoodR cR ∧ HeadNotW01OrW0111 cR ∧ HeadW1Le1 cR
  | [], _, _, _, _, h => by
      injection h with hc; subst hc; exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  | (.W1, _) :: _, _, hnw, _, _, _ => False.elim hnw
  | (.W01, _) :: _, _, _, hhd, _, _ => False.elim hhd
  | (.W0111, _) :: _, _, _, hhd, _, _ => False.elim hhd
  | (.W011, _) :: r₂, _, hnw, _, hw, h => by
      injection h with hc; subst hc
      refine ⟨goodR_pushW1 1 ⟨tailNoW1_of_noW1All hnw, hw⟩, ?_, ?_⟩
      · cases r₂ with
        | nil => trivial
        | cons f₃ _ => rcases f₃ with ⟨t₃, _⟩; cases t₃ <;> trivial
      · cases r₂ with
        | nil => trivial
        | cons f₃ _ =>
            rcases f₃ with ⟨t₃, _⟩; cases t₃ with
            | W1 => exact False.elim hnw
            | W01 | W011 | W0111 => trivial

private theorem prepend01R_none_absurd :
    ∀ {R : List (TokR × ℕ)}, HeadW1Le1 R → prepend01R R = none → False
  | [], _, h => nomatch h
  | (.W1, 0) :: _, _, h => nomatch h
  | (.W1, 1) :: _, _, h => nomatch h
  | (.W1, _ + 2) :: _, hle, _ => hle
  | (.W01, _) :: _, _, h => nomatch h
  | (.W011, _) :: _, _, h => nomatch h
  | (.W0111, _) :: _, _, h => nomatch h

private theorem prepend01R_sweepC_props :
    ∀ {R pR : List (TokR × ℕ)} {l_rest : List (TokL × ℕ)},
      GoodR R → HeadNotW01OrW0111 R → HeadW1Le1 R →
      (StartsWithW11 R → StartsWithU1Pos l_rest) →
      HeadIsU1 l_rest →
      prepend01R R = some pR →
      ValidModeR .SweepC l_rest pR
  | [], _, l_rest, _, _, _, _, hu1, h => by
      injection h with hp; subst hp
      cases l_rest with
      | nil => exact False.elim hu1
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 => exact False.elim hu1
          | U1 => cases dL <;> exact ⟨⟨trivial, trivial, trivial⟩, by trivial⟩
  | (.W1, 0) :: rr, _, l_rest, hg, _, _, _, hu1, h => by
      injection h with hp; subst hp
      cases l_rest with
      | nil => exact False.elim hu1
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 => exact False.elim hu1
          | U1 => cases dL <;> exact ⟨⟨hg.1, hg.2⟩, by trivial⟩
  | (.W1, 1) :: rr, _, l_rest, hg, _, _, hsw, _, h => by
      injection h with hp; subst hp
      have hpos := hsw trivial
      cases l_rest with
      | nil => exact False.elim hpos
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 => exact False.elim hpos
          | U1 =>
              cases dL with
              | zero => exact False.elim hpos
              | succ _ => exact ⟨⟨hg.1, hg.2⟩, trivial⟩
  | (.W1, _ + 2) :: _, _, _, _, _, hle, _, _, _ => False.elim hle
  | (.W01, _) :: _, _, _, _, hn, _, _, _, _ => False.elim hn
  | (.W0111, _) :: _, _, _, _, hn, _, _, _, _ => False.elim hn
  | (.W011, _) :: rr, _, l_rest, hg, _, _, _, hu1, h => by
      injection h with hp; subst hp
      cases l_rest with
      | nil => exact False.elim hu1
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 => exact False.elim hu1
          | U1 => cases dL <;> exact ⟨⟨hg.1, trivial, hg.2⟩, by trivial⟩

private theorem mrgR_fixed_deg0 {t : TokR} {d : ℕ} {rr : List (TokR × ℕ)}
    (ht : specR.stride t = 0) (hm : MergedRunFrames specR ((t, d) :: rr)) : d = 0 := by
  cases rr with
  | nil => exact hm ht
  | cons _ _ => exact hm.1 ht

private theorem prepend01R_fwdE_props :
    ∀ {R pR : List (TokR × ℕ)},
      MergedRunFrames specR R → GoodR R → HeadNotW1 R → HeadNotW0111 R →
      prepend01R R = some pR → ValidFwdER pR
  | [], _, _, _, _, _, h => by injection h with hp; subst hp; exact ⟨trivial, trivial⟩
  | (.W1, _) :: _, _, _, _, hnw, _, _ => False.elim hnw
  | (.W0111, _) :: _, _, _, _, _, hn111, _ => False.elim hn111
  | (.W011, d) :: rr, _, hm, hg, _, _, h => by
      injection h with hp; subst hp
      have hd : d = 0 := mrgR_fixed_deg0 rfl hm
      subst hd; exact ⟨trivial, hg.1, hg.2⟩
  | (.W01, d) :: rr, _, hm, hg, _, _, h => by
      injection h with hp; subst hp
      have hd : d = 0 := mrgR_fixed_deg0 rfl hm
      subst hd
      refine ⟨trivial, ?_⟩
      cases rr with
      | nil => exact ⟨trivial, trivial⟩
      | cons f₂ r₂ =>
          rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
          | W1 | W01 | W0111 => exact False.elim hg.2.1
          | W011 =>
              have hd₂ : d₂ = 0 := mrgR_fixed_deg0 rfl (mergedRunFrames_tail hm)
              subst hd₂
              exact ⟨trivial, noW1All_tail hg.1, hg.2.2⟩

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

private theorem len_prepend01R_ge :
    ∀ {R pR : List (TokR × ℕ)}, prepend01R R = some pR → R.length ≤ pR.length
  | [], _, h => by injection h with hp; subst hp; decide
  | (.W1, 0) :: _, _, h => by injection h with hp; subst hp; simp
  | (.W1, 1) :: _, _, h => by injection h with hp; subst hp; simp
  | (.W1, _ + 2) :: _, _, h => nomatch h
  | (.W01, _) :: _, _, h => by injection h with hp; subst hp; simp
  | (.W011, _) :: _, _, h => by injection h with hp; subst hp; simp
  | (.W0111, _) :: _, _, h => by injection h with hp; subst hp; simp

private theorem progGe2 {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n)
    (hR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  ⟨by omega, fun _ _ => hn, fun _ _ => hn, hL, hR⟩

private theorem progFwdAW1 (dL dR : ℕ) (l_rest : List (TokL × ℕ)) (r_rest : List (TokR × ℕ)) :
    StrictFrameProgress specL specR
      (mkSys .FwdA ((.U1, dL) :: l_rest) ((.W1, dR) :: r_rest))
      (mkSys .FwdA ((.U1, dL + dR + 1) :: l_rest) r_rest)
      (dR + 1) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro hdL _
    exact False.elim (hdL ⟨[(.U1, dL)], [(.U1, dL + dR + 1)], l_rest, rfl, rfl, by
      simp [stackBitLen, frameBitLen, specL]; omega⟩)
  · intro _ htop
    simpa [mkSys, topFrameBitLen, frameBitLen, specR] using htop
  · rintro ⟨_, h⟩
    have hl := congrArg List.length h; simp at hl
  · intro _
    simp [topFrameBitLen, frameBitLen, specR]

-- Dynamic word-run sweep lemmas
private theorem sweepFwdAW1 (dL dR : ℕ) (l_rest : List (TokL × ℕ)) (r_rest : List (TokR × ℕ)) :
    (evalCfg (mkSys .FwdA ((.U1, dL) :: l_rest) ((.W1, dR) :: r_rest)))
      [target_tm]⊢^{dR + 1}
    evalCfg (mkSys .FwdA ((.U1, dL + dR + 1) :: l_rest) r_rest) := by
  dsimp only [mkSys]; simp only [evalCfg_mk]
  rw [eR_W1, eL_U1 dL, eL_U1 (dL + dR + 1)]
  dsimp only [vL, vR, qMode, applyView]
  rw [show dL + dR + 1 + 1 = (dR + 1) + (dL + 1) by omega,
    list_pow_split [1] (dR + 1) (dL + 1), append_assoc_blank]
  have hw := walkWordRight (M := target_tm) 1 0 [] [1] [] [1] (by decide) (dR + 1)
    ((([1] : List (Fin 2)) ^ (dL + 1)) +> eL l_rest) (eR r_rest)
  rwa [Nat.one_mul] at hw

private theorem sweepDrainFU1 (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (evalCfg (mkSys .DrainF ((.U1, dL) :: l_rest) R))
      [target_tm]⊢^{9 * (dL + 1)}
    evalCfg (mkSys .DrainF l_rest (pushW1 dL R)) := by
  dsimp only [mkSys]; simp only [evalCfg_mk]
  rw [eL_U1, eR_pushW1 dL R]
  dsimp only [vL, vR, qMode, applyView]
  exact walkWordLeft (M := target_tm) 9 5 [0] [1] [1, 1, 0] [1] (by decide) (dL + 1)
    (eL l_rest) (eR R)

private theorem stepSweepCU1_sound :
    ∀ (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys),
      MergedRunFrames specL ((.U1, dL) :: l_rest) →
      MergedRunFrames specR R →
      U01Ok l_rest →
      GoodR R →
      HeadNotW1 R →
      (dL = 0 → HeadNotW0111 R) →
      stepSweepCU1 dL l_rest R = some s' →
      ValidState s' ∧ ∃ n, 2 ≤ n ∧ dL + 1 ≤ n ∧ R.length ≤ s'.R.length ∧
        ((evalCfg (mkSys .SweepC ((.U1, dL) :: l_rest) R)) [target_tm]⊢^{n} evalCfg s')
  | 0, [], R, s', _, hmR, _, hgR, hnwR, hn111, hsm => by
      dsimp [stepSweepCU1] at hsm
      cases hp : prepend01R R with
      | none => rw [hp] at hsm; nomatch hsm
      | some pR =>
          rw [hp] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨(fun hs => nomatch hs), mrgR_prepend01R hmR hp, trivial,
            trivial, prepend01R_fwdE_props hmR hgR hnwR (hn111 rfl) hp⟩,
            3, by decide, by decide, len_prepend01R_ge hp, ?_⟩
          dsimp only [mkSys]; simp only [evalCfg_mk]
          rw [eL_U1, eR_prepend01R hp]
          exact chkL 3 2 4 [1] [1, 1] [1] [1, 0, 1] (eR R) rfl rfl (by decide)
  | 0, (.U01, d₂) :: l₂, R, s', hmL, hmR, huL, hgR, hnwR, hn111, hsm => by
      dsimp [stepSweepCU1] at hsm
      cases hp : prepend01R R with
      | none => rw [hp] at hsm; nomatch hsm
      | some pR =>
          rw [hp] at hsm; injection hsm with hs'; subst hs'
          have hm₂ : MergedRunFrames specL l₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
          refine ⟨⟨mergedRunFrames_pushRun (by decide) 1 hm₂, mrgR_prepend01R hmR hp,
            u01Ok_pushU1 1 huL.2, headIsU1_pushU1 1 l₂,
            prepend01R_fwdE_props hmR hgR hnwR (hn111 rfl) hp⟩,
            3, by decide, by decide, len_prepend01R_ge hp, ?_⟩
          dsimp only [mkSys]; simp only [evalCfg_mk]
          rw [eL_U1, eL_f d₂ l₂, eL_pushU1 1 l₂, eR_prepend01R hp]
          exact chk 3 2 4 [1, 0, 1] [1, 1] [1, 1] [1, 0, 1] (eL l₂) (eR R) rfl rfl (by decide)
  | 0, (.U1, _) :: _, _, _, _, _, _, _, _, _, hsm => nomatch hsm
  | 1, [], R, s', _, hmR, _, hgR, _, _, hsm => by
      dsimp [stepSweepCU1] at hsm; injection hsm with hs'; subst hs'
      refine ⟨⟨trivial, mergedRunFrames_pushRun (by decide) 0 hmR, trivial,
        goodR_pushW1 0 hgR, headNotW01_pushW1 0 R⟩,
        5, by decide, by decide, len_pushRun_ge .W1 0 R, ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]
      rw [eL_U1, eR_pushW1 0 R]
      exact chkL 5 2 2 [1, 1] [1, 1] [] [1, 1, 1] (eR R) rfl rfl (by decide)
  | 1, (.U01, d₂) :: l₂, R, s', hmL, hmR, huL, hgR, _, _, hsm => by
      dsimp [stepSweepCU1] at hsm; injection hsm with hs'; subst hs'
      have hm₂ : MergedRunFrames specL l₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
      refine ⟨⟨hm₂, mergedRunFrames_pushRun (by decide) 1 hmR, huL.2,
        goodR_pushW1 1 hgR, Or.inr (headIsW1_pushW1 1 R)⟩,
        9, by decide, by decide, len_pushRun_ge .W1 1 R, ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]
      rw [eL_U1, eL_f d₂ l₂, eR_pushW1 1 R]
      exact chk 9 2 5 [1, 1, 0, 1] [1, 1] [0] [1, 1, 0, 1, 1] (eL l₂) (eR R) rfl rfl (by decide)
  | 1, (.U1, _) :: _, _, _, _, _, _, _, _, _, hsm => nomatch hsm
  | 2, l_rest, R, s', hmL, hmR, huL, hgR, hnwR, _, hsm => by
      dsimp [stepSweepCU1] at hsm; injection hsm with hs'; subst hs'
      have hvm : ValidModeR .SweepC l_rest ((.W011, 0) :: R) := by
        refine ⟨goodR_cons_w011 hnwR hgR, ?_⟩
        cases l_rest with
        | nil => trivial
        | cons f₂ l₂ =>
            rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
            | U01 => exact ⟨trivial, trivial, fun hs => nomatch hs⟩
            | U1 => cases d₂ <;> exact by trivial
      refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_cons_fixed rfl hmR, huL, hvm⟩,
        7, by decide, by decide, by simp, ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]
      rw [eL_U1, eR_f 0 R]
      exact chk 7 2 2 [1, 1, 1] [1, 1] [] [1, 1, 0, 1, 1] (eL l_rest) (eR R) rfl rfl (by decide)
  | d + 3, l_rest, R, s', hmL, hmR, huL, hgR, hnwR, _, hsm => by
      dsimp [stepSweepCU1] at hsm
      rcases stepSweepCU1_sound d l_rest ((.W011, 0) :: R) s'
        (mrgL_redeg_u1 d hmL) (mergedRunFrames_cons_fixed rfl hmR) huL
        (goodR_cons_w011 hnwR hgR) trivial (fun _ => trivial) hsm with
        ⟨hvs', n₀, _, hn₀d, hlen₀, hstep₀⟩
      refine ⟨hvs', 7 + n₀, by omega, by omega, Nat.le_trans (Nat.le_succ _) hlen₀, ?_⟩
      have hfirst :
          (evalCfg (mkSys .SweepC ((.U1, d + 3) :: l_rest) R))
            [target_tm]⊢^{7}
          evalCfg (mkSys .SweepC ((.U1, d) :: l_rest) ((.W011, 0) :: R)) := by
        dsimp only [mkSys]; simp only [evalCfg_mk]
        rw [eL_u1_add3 d l_rest, eR_f 0 R]
        exact chk 7 2 2 [1, 1, 1] [1, 1] [] [1, 1, 0, 1, 1]
          (eL ((.U1, d) :: l_rest)) (eR R) rfl rfl (by decide)
      exact ReachesIn.trans hfirst hstep₀

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hsm ⊢
  rcases hv with ⟨hmL, hmR, huL, hvm⟩
  cases m with
  | FwdA =>
      rcases hvm with ⟨hgR, hvA⟩
      cases L with
      | nil => nomatch hsm
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 => nomatch hsm
          | U1 =>
              cases R with
              | nil =>
                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                  refine ⟨⟨hmL, hmR, huL, ⟨⟨trivial, trivial⟩, by cases dL <;> exact by trivial⟩⟩,
                    2, progGe2 (by decide)
                      (fun hp => False.elim (not_popsTop_of_len_le (le_rfl) hp))
                      (fun hp => nomatch hp), ?_⟩
                  simp only [evalCfg_mk]
                  exact chkR 2 0 2 [] [] [] [1, 1] (eL ((.U1, dL) :: l_rest)) rfl rfl (by decide)
              | cons fR r_rest =>
                  rcases fR with ⟨tR, dR⟩; cases tR with
                  | W1 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      have hvm' : ValidModeR .FwdA ((.U1, dL + dR + 1) :: l_rest) r_rest := by
                        refine ⟨goodR_tail hgR, ?_⟩
                        cases hd : dL + dR with
                        | zero =>
                            have hdL0 : dL = 0 := by omega
                            have hdR0 : dR = 0 := by omega
                            subst hdL0; subst hdR0
                            dsimp at hvA ⊢
                            cases r_rest with
                            | nil => trivial
                            | cons f₂ _ =>
                                rcases f₂ with ⟨t₂, _⟩; cases t₂ with
                                | W01 => exact False.elim (hvA.2 trivial)
                                | W1 | W011 | W0111 => trivial
                        | succ k => trivial
                      exact ⟨⟨mrgL_redeg_u1 (dL + dR + 1) hmL, mergedRunFrames_tail hmR, huL, hvm'⟩,
                        dR + 1, progFwdAW1 dL dR l_rest r_rest, sweepFwdAW1 dL dR l_rest r_rest⟩
                  | W01 =>
                      cases dL with
                      | zero => nomatch hsm
                      | succ d =>
                          cases d with
                          | zero => exact False.elim hvA
                          | succ d' =>
                              dsimp [stepMacro] at hsm
                              cases hc : consume0R r_rest with
                              | none => rw [hc] at hsm; nomatch hsm
                              | some cR =>
                                  rw [hc] at hsm; injection hsm with hs'; subst hs'
                                  rcases consume0R_after_w01 hgR.1 hgR.2.1 hgR.2.2 hc with
                                    ⟨hgc, hn01, hle1⟩
                                  refine ⟨⟨mrgL_u01_u1 (d' + 1) (mrgL_redeg_u1 (d' + 1) hmL),
                                    mrgR_consume0R (mergedRunFrames_tail hmR) hc,
                                    ⟨trivial, huL⟩,
                                    ⟨hgc, hn01, hle1, fun _ => trivial⟩⟩,
                                    5, progGe2 (by decide)
                                      (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                                      (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                  simp only [evalCfg_mk]
                                  rw [eL_u1_succ (d' + 1) l_rest, eR_f dR r_rest, eR_consume0R hc,
                                    eL_f 0 ((.U1, d' + 1) :: l_rest)]
                                  exact chk 5 0 2 [1] [0, 1, 0] [0, 1] [1, 1]
                                    (eL ((.U1, d' + 1) :: l_rest)) (eR cR) rfl rfl (by decide)
                  | W011 =>
                      cases dL with
                      | zero => nomatch hsm
                      | succ d =>
                          dsimp [stepMacro] at hsm
                          cases hc : consume0R r_rest with
                          | none => rw [hc] at hsm; nomatch hsm
                          | some cR =>
                              rw [hc] at hsm; injection hsm with hs'; subst hs'
                              rcases consume0R_props hgR.1 hgR.2 hc with ⟨hgc, hhdc, _⟩
                              refine ⟨⟨hmL, mrgR_consume0R (mergedRunFrames_tail hmR) hc, huL,
                                hgc, hhdc⟩,
                                3, progGe2 (by decide)
                                  (fun hp => False.elim (not_popsTop_of_len_le (le_rfl) hp))
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                              simp only [evalCfg_mk]
                              rw [eR_f dR r_rest, eR_consume0R hc]
                              exact chk 3 0 5 [] [0, 1, 1, 0] [0] [1, 1, 0]
                                (eL ((.U1, d + 1) :: l_rest)) (eR cR) rfl rfl (by decide)
                  | W0111 =>
                      cases dL with
                      | zero => nomatch hsm
                      | succ d =>
                          dsimp [stepMacro] at hsm
                          cases hc : consume0R r_rest with
                          | none => rw [hc] at hsm; nomatch hsm
                          | some cR =>
                              rw [hc] at hsm; injection hsm with hs'; subst hs'
                              rcases consume0R_props hgR.1 hgR.2 hc with ⟨hgc, hhdc, _⟩
                              refine ⟨⟨mrgL_u01_u1 d (mrgL_redeg_u1 d hmL),
                                mrgR_consume0R (mergedRunFrames_tail hmR) hc,
                                ⟨trivial, huL⟩, hgc, hhdc⟩,
                                6, progGe2 (by decide)
                                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                              simp only [evalCfg_mk]
                              rw [eL_u1_succ d l_rest, eR_f dR r_rest, eR_consume0R hc,
                                eL_f 0 ((.U1, d) :: l_rest)]
                              exact chk 6 0 5 [1] [0, 1, 1, 1, 0] [0, 0, 1] [1, 1, 0]
                                (eL ((.U1, d) :: l_rest)) (eR cR) rfl rfl (by decide)
  | DrainF =>
      rcases hvm with ⟨hgR, hhdR⟩
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          have hn01 : HeadNotW01 R := by
            rcases hhdR with rfl | hhw
            · trivial
            · cases R with
              | nil => trivial
              | cons f _ =>
                  rcases f with ⟨t, _⟩; cases t with | W1 => trivial | _ => exact False.elim hhw
          refine ⟨⟨trivial, hmR, trivial, hgR, hn01⟩,
            5, progGe2 (by decide) (fun hp => nomatch hp)
              (fun hp => False.elim (not_popsTop_of_len_le (le_rfl) hp)), ?_⟩
          simp only [evalCfg_mk]
          have h00 : ([] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = [0, 0] +> default := by
            ext n; cases n with | zero => rfl | succ m => cases m <;> rfl
          exact chkL 5 5 2 [0] [1, 1, 0] [0, 0] [1, 1] (eR R) rfl
            (congrArg (· {{2}}> ([1, 1] +> eR R)) h00) (by decide)
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_pushRun (by decide) dL hmR,
                huL, goodR_pushW1 dL hgR, Or.inr (headIsW1_pushW1 dL R)⟩,
                9 * (dL + 1), progGe2 (by omega)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL]; omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .W1 dL R) hp)),
                sweepDrainFU1 dL l_rest R⟩
          | U01 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hm_rest := mergedRunFrames_tail hmL
              have hn01 : HeadNotW01 R := by
                rcases hhdR with rfl | hhw
                · trivial
                · cases R with
                  | nil => trivial
                  | cons f _ =>
                      rcases f with ⟨t, _⟩; cases t with | W1 => trivial | _ => exact False.elim hhw
              refine ⟨⟨mrgL_u1_u01 (mergedRunFrames_pushRun (by decide) 1 hm_rest),
                mergedRunFrames_pushRun (by decide) 0 hmR,
                ⟨headIsU1_pushU1 1 l_rest, u01Ok_pushU1 1 huL.2⟩,
                goodR_pushW1 0 hgR, Or.inr (headIsW1_pushW1 0 R),
                not_startsWithW10W01_pushW1_of_notW01 hn01⟩,
                12, progGe2 (by decide)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .W1 0 R) hp)), ?_⟩
              simp only [evalCfg_mk]
              rw [eL_f dL l_rest, eL_U1 0 ((.U01, 0) :: pushU1 1 l_rest),
                eL_f 0 (pushU1 1 l_rest), eL_pushU1 1 l_rest, eR_pushW1 0 R]
              exact chk 12 5 0 [0, 0, 1] [1, 1, 0] [1, 0, 1, 1, 1] [1]
                (eL l_rest) (eR R) rfl rfl (by decide)
  | FwdE =>
      rcases hvm with ⟨hu1L, hvE⟩
      cases R with
      | nil => nomatch hsm
      | cons fR r_rest =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | W0111 => nomatch hsm
          | W01 =>
              have hdR : dR = 0 := mrgR_fixed_deg0 rfl hmR
              subst hdR
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 1 hmL, mergedRunFrames_tail hmR,
                u01Ok_pushU1 1 huL, headIsU1_pushU1 1 L, hvE.2⟩,
                2, progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .U1 1 L) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              simp only [evalCfg_mk]
              rw [eL_pushU1 1 L, eR_f 0 r_rest]
              exact chk 2 4 4 [] [1, 0, 1] [1, 1] [1] (eL L) (eR r_rest) rfl rfl (by decide)
          | W011 =>
              have hdR : dR = 0 := mrgR_fixed_deg0 rfl hmR
              subst hdR
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 1 hmL,
                mrgR_w1_of_noW1 hvE.1 (mergedRunFrames_tail hmR),
                u01Ok_pushU1 1 huL, headIsU1_pushU1 1 L, hvE.1, hvE.2⟩,
                2, progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .U1 1 L) hp))
                  (fun hp => by
                    rcases hp with ⟨_, heq⟩; injection heq with _ htl
                    have hl := congrArg List.length htl; simp at hl), ?_⟩
              simp only [evalCfg_mk]
              rw [eL_pushU1 1 L, eR_f 0 r_rest, eR_W1 0 r_rest]
              exact chk 2 4 4 [] [1, 0, 1, 1] [1, 1] [1, 1] (eL L) (eR r_rest) rfl rfl (by decide)
          | W1 =>
              cases dR with
              | succ _ => nomatch hsm
              | zero =>
                  cases L with
                  | nil => nomatch hsm
                  | cons fL l_rest =>
                      rcases fL with ⟨tL, dL⟩; cases tL with
                      | U01 => nomatch hsm
                      | U1 =>
                          dsimp [stepMacro] at hsm
                          cases hc : consume0R r_rest with
                          | none => rw [hc] at hsm; nomatch hsm
                          | some cR =>
                              rw [hc] at hsm; injection hsm with hs'; subst hs'
                              rcases consume0R_props hvE.1 hvE.2 hc with ⟨hgc, hhdc, hnsw⟩
                              refine ⟨⟨mrgL_u1_u01 hmL,
                                mrgR_consume0R (mergedRunFrames_tail hmR) hc,
                                ⟨trivial, huL⟩, hgc, hhdc, hnsw⟩,
                                3, progGe2 (by decide)
                                  (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                              simp only [evalCfg_mk]
                              rw [eL_U1 0 ((.U01, 0) :: (.U1, dL) :: l_rest),
                                eL_f 0 ((.U1, dL) :: l_rest), eR_W1 0 r_rest, eR_consume0R hc]
                              exact chk 3 4 0 [] [1, 1, 0] [1, 0, 1] []
                                (eL ((.U1, dL) :: l_rest)) (eR cR) rfl rfl (by decide)
  | SweepC =>
      rcases hvm with ⟨hgR, hvC⟩
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          have hmL3 : MergedRunFrames specL [(.U1, 0), (.U01, 0), (.U1, 0)] :=
            mrgL_u1_u01 (fun hs => nomatch hs)
          refine ⟨⟨hmL3, mergedRunFrames_pushRun (by decide) 0 hmR,
            ⟨trivial, trivial⟩, goodR_pushW1 0 hgR,
            Or.inr (headIsW1_pushW1 0 R), not_startsWithW10W01_pushW1_of_notW01 hvC⟩,
            7, progGe2 (by decide) (fun hp => nomatch hp)
              (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .W1 0 R) hp)), ?_⟩
          simp only [evalCfg_mk]
          rw [eL_U1 0 [(.U01, 0), (.U1, 0)], eL_f 0 [(.U1, 0)], eL_U1 0 [], eR_pushW1 0 R]
          exact chkL 7 2 0 [] [1, 1] [1, 0, 1, 1] [1] (eR R) rfl rfl (by decide)
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 =>
              dsimp [stepMacro] at hsm
              cases hp : prepend01R R with
              | none => rw [hp] at hsm; nomatch hsm
              | some pR =>
                  rw [hp] at hsm; injection hsm with hs'; subst hs'
                  refine ⟨⟨mergedRunFrames_tail hmL, mrgR_prepend01R hmR hp, huL.2,
                    prepend01R_sweepC_props hgR hvC.1 hvC.2.1 hvC.2.2 huL.1 hp⟩,
                    2, progGe2 (by decide)
                      (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                      (fun hpR => False.elim (not_popsTop_of_len_le (len_prepend01R_ge hp) hpR)),
                    ?_⟩
                  simp only [evalCfg_mk]
                  rw [eL_f dL l_rest, eR_prepend01R hp]
                  exact chk 2 2 2 [0, 1] [1, 1] [] [1, 1, 0, 1] (eL l_rest) (eR R) rfl rfl (by
                    decide)
          | U1 =>
              have hnwR : HeadNotW1 R := by cases dL with
                | zero => exact hvC.1 | succ _ => exact hvC
              have hn111 : dL = 0 → HeadNotW0111 R := by
                intro hd0; subst hd0; exact hvC.2
              rcases stepSweepCU1_sound dL l_rest R s' hmL hmR huL hgR hnwR hn111 hsm with
                ⟨hvs', n, hn2, hnd, hlenR, hstep⟩
              exact ⟨hvs', n, progGe2 hn2
                (fun _ => by simpa [topFrameBitLen, frameBitLen, specL] using hnd)
                (fun hpR => False.elim (not_popsTop_of_len_le hlenR hpR)), hstep⟩

private theorem stepSweepCU1_none_absurd :
    ∀ (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)),
      MergedRunFrames specL ((.U1, dL) :: l_rest) →
      HeadNotW1 R →
      stepSweepCU1 dL l_rest R = none →
      False
  | 0, [], R, _, hnwR, hsm => by
      dsimp [stepSweepCU1] at hsm
      cases hp : prepend01R R with
      | some _ => rw [hp] at hsm; nomatch hsm
      | none =>
          have hle : HeadW1Le1 R := by
            cases R with
            | nil => trivial
            | cons f _ =>
                rcases f with ⟨t, _⟩; cases t with | W1 => exact False.elim hnwR | _ => trivial
          exact prepend01R_none_absurd hle hp
  | 0, (.U01, _) :: l₂, R, _, hnwR, hsm => by
      dsimp [stepSweepCU1] at hsm
      cases hp : prepend01R R with
      | some _ => rw [hp] at hsm; nomatch hsm
      | none =>
          have hle : HeadW1Le1 R := by
            cases R with
            | nil => trivial
            | cons f _ =>
                rcases f with ⟨t, _⟩; cases t with | W1 => exact False.elim hnwR | _ => trivial
          exact prepend01R_none_absurd hle hp
  | 0, (.U1, _) :: _, _, hmL, _, _ => hmL.2.1 (by decide) rfl
  | 1, [], _, _, _, hsm => nomatch hsm
  | 1, (.U01, _) :: _, _, _, _, hsm => nomatch hsm
  | 1, (.U1, _) :: _, _, hmL, _, _ => hmL.2.1 (by decide) rfl
  | 2, _, _, _, _, hsm => nomatch hsm
  | d + 3, l_rest, R, hmL, _, hsm =>
      stepSweepCU1_none_absurd d l_rest ((.W011, 0) :: R) (mrgL_redeg_u1 d hmL) trivial hsm

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hsm ⊢
  rcases hv with ⟨hmL, hmR, _, hvm⟩
  cases m with
  | FwdE =>
      rcases hvm with ⟨hu1L, hvE⟩
      cases R with
      | nil =>
          refine ⟨2, ([1, 1] +> eL L) {{4}}> ([] +> default), by decide, by decide, ?_, rfl⟩
          simp only [evalCfg_mk]
          exact chkR 2 4 4 [] [1] [1, 1] [] (eL L) rfl rfl (by decide)
      | cons fR r_rest =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | W01 | W011 => nomatch hsm
          | W0111 => exact False.elim hvE
          | W1 =>
              cases dR with
              | succ _ => exact False.elim hvE
              | zero =>
                  cases L with
                  | nil => exact False.elim hu1L
                  | cons fL l_rest =>
                      rcases fL with ⟨tL, dL⟩; cases tL with
                      | U01 => exact False.elim hu1L
                      | U1 =>
                          dsimp [stepMacro] at hsm
                          cases hc : consume0R r_rest with
                          | some _ => rw [hc] at hsm; nomatch hsm
                          | none => exact False.elim (consume0R_none_absurd hvE.1 hc)
  | DrainF =>
      cases L with
      | nil => nomatch hsm
      | cons fL _ => rcases fL with ⟨tL, _⟩; cases tL <;> nomatch hsm
  | FwdA =>
      rcases hvm with ⟨hgR, hvA⟩
      cases L with
      | nil => exact False.elim hvA
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 => exact False.elim hvA
          | U1 =>
              cases R with
              | nil => nomatch hsm
              | cons fR r_rest =>
                  rcases fR with ⟨tR, dR⟩; cases tR with
                  | W1 => nomatch hsm
                  | W01 =>
                      cases dL with
                      | zero =>
                          rcases hvA.1 with hnil | hhw
                          · nomatch hnil
                          · exact False.elim hhw
                      | succ d =>
                          dsimp [stepMacro] at hsm
                          cases hc : consume0R r_rest with
                          | some _ => rw [hc] at hsm; nomatch hsm
                          | none => exact False.elim (consume0R_none_absurd hgR.1 hc)
                  | W011 =>
                      cases dL with
                      | zero =>
                          rcases hvA.1 with hnil | hhw
                          · nomatch hnil
                          · exact False.elim hhw
                      | succ d =>
                          dsimp [stepMacro] at hsm
                          cases hc : consume0R r_rest with
                          | some _ => rw [hc] at hsm; nomatch hsm
                          | none => exact False.elim (consume0R_none_absurd hgR.1 hc)
                  | W0111 =>
                      cases dL with
                      | zero =>
                          rcases hvA.1 with hnil | hhw
                          · nomatch hnil
                          · exact False.elim hhw
                      | succ d =>
                          dsimp [stepMacro] at hsm
                          cases hc : consume0R r_rest with
                          | some _ => rw [hc] at hsm; nomatch hsm
                          | none => exact False.elim (consume0R_none_absurd hgR.1 hc)
  | SweepC =>
      rcases hvm with ⟨_, hvC⟩
      cases L with
      | nil => nomatch hsm
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 =>
              dsimp [stepMacro] at hsm
              cases hp : prepend01R R with
              | some _ => rw [hp] at hsm; nomatch hsm
              | none => exact False.elim (prepend01R_none_absurd hvC.2.1 hp)
          | U1 =>
              have hnwR : HeadNotW1 R := by cases dL with
                | zero => exact hvC.1 | succ _ => exact hvC
              exact False.elim (stepSweepCU1_none_absurd dL l_rest R hmL hnwR hsm)

private theorem mrgR_rep_w011 : ∀ D : ℕ, MergedRunFrames specR (List.replicate D (.W011, 0))
  | 0 => trivial
  | 1 => fun _ => rfl
  | D + 2 => mergedRunFrames_cons_fixed rfl (mrgR_rep_w011 (D + 1))

private theorem noW1_rep_w011 : ∀ D : ℕ, NoW1All (List.replicate D (.W011, 0))
  | 0 => trivial
  | D + 1 => noW1_rep_w011 D

private theorem w01ok_rep_w011 : ∀ D : ℕ, W01FollowedByW011 (List.replicate D (.W011, 0))
  | 0 => trivial
  | D + 1 => w01ok_rep_w011 D

private theorem goodR_rep_w011 : ∀ D : ℕ, GoodR (List.replicate D (.W011, 0))
  | 0 => ⟨trivial, trivial⟩
  | D + 1 => ⟨noW1_rep_w011 D, w01ok_rep_w011 (D + 1)⟩

private theorem hn01_rep_w011 : ∀ D : ℕ, HeadNotW01 (List.replicate D (.W011, 0))
  | 0 => trivial
  | _ + 1 => trivial

private theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L :=
  anchoredFrames_of_all_nonzero specL (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) L

private theorem anchoredR_all (R : List (TokR × ℕ)) : AnchoredFrames specR R :=
  anchoredFrames_of_all_nonzero specR (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) R

private def s₀ : Sys := mkSys .SweepC [] []
private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s73 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 6)] [(.W1, 17)]
private def s93 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 0)] [(.W1, 19), (.W011, 0),
    (.W011, 0), (.W011, 0)]
private def s95 : Sys := mkSys .DrainF [(.U1, 20), (.U01, 0), (.U1, 0)] [(.W1, 1), (.W011, 0)]
private def s101 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 4)] [(.W1, 25)]
private def s103 : Sys := mkSys .SweepC [(.U1, 26), (.U01, 0), (.U1, 4)] []
private def s146 : Sys := mkSys .SweepC [(.U1, 5), (.U01, 0), (.U1, 6)] [(.W0111, 0), (.W011, 0),
    (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0)]
private def s210 : Sys := iterVal 64 s146
private def s274 : Sys := iterVal 64 s210
private def s329 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 0)] [(.W1, 7), (.W0111, 0),
    (.W011, 0), (.W0111, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0),
      (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0),
        (.W011, 0)]

private theorem r73 : iterWordMacro stepMacro 73 s₀ = some s73 := rfl
private theorem r93 : iterWordMacro stepMacro 93 s₀ = some s93 := iterChunk (n := 20) r73 rfl
private theorem r95 : iterWordMacro stepMacro 95 s₀ = some s95 := iterChunk (n := 2) r93 rfl
private theorem r101 : iterWordMacro stepMacro 101 s₀ = some s101 := iterChunk (n := 6) r95 rfl
private theorem r103 : iterWordMacro stepMacro 103 s₀ = some s103 := iterChunk (n := 2) r101 rfl
private theorem r146 : iterWordMacro stepMacro 146 s₀ = some s146 := iterChunk (n := 43) r103 rfl
private theorem r210 : iterWordMacro stepMacro 210 s₀ = some s210 := iterChunk (n := 64) r146 rfl
private theorem r274 : iterWordMacro stepMacro 274 s₀ = some s274 := iterChunk (n := 64) r210 rfl
private theorem r329 : iterWordMacro stepMacro 329 s₀ = some s329 := iterChunk (n := 55) r274 rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.FwdA, .SweepC, .DrainF, .FwdE], by decide, by decide, by decide, fun m => by
      cases m <;> decide⟩,
    ⟨[.U1, .U01], [.W1, .W01, .W011, .W0111],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .U1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .U01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩),
      (fun t => match t with
        | .W1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .W01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .W011 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .W0111 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_all s.L, anchoredR_all s.R⟩),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.U1, .U01] 2
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.W1, .W01, .W011, .W0111] 4
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .SweepC [] (List.replicate D (.W011, 0)),
      fun D => ⟨⟨trivial, mrgR_rep_w011 D, trivial, goodR_rep_w011 D, hn01_rep_w011 D⟩, by simp⟩⟩,
    ⟨s₀, ⟨trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩,
    by decide,
    ⟨2, by decide, chkLR 2 0 2 [] [] [] [1, 1] rfl rfl (by decide)⟩,
    ⟨93, 329, s93, s329, by decide, by decide, by decide, r93, r329,
      by decide, by decide, by decide, by decide⟩,
    ⟨101, 103, 26, 27, s101, iterVal 1 s101, s103, iterVal 1 s103,
      by decide, by decide, by decide, by decide, by decide, r101, rfl, r103, rfl,
      Or.inr ⟨fin0_eq _, ⟨(.W1, 25), rfl⟩, by decide⟩,
      Or.inl ⟨fin0_eq _, ⟨(.U1, 26), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨95, s95, iterVal 1 s95, by decide, by decide, r95, rfl,
      fin0_eq _, ⟨(.U1, 20), rfl⟩, by decide⟩),
    (fun _ => ⟨73, s73, iterVal 1 s73, by decide, by decide, r73, rfl,
      fin0_eq _, ⟨(.W1, 17), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .SweepC => ⟨0, s₀, by decide, rfl, rfl⟩
      | .FwdA => ⟨1, iterVal 1 s₀, by decide, rfl, rfl⟩
      | .DrainF => ⟨4, iterVal 4 s₀, by decide, rfl, rfl⟩
      | .FwdE => ⟨20, iterVal 20 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .U1 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩
      | .U01 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .W1 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩
      | .W011 => ⟨10, iterVal 10 s₀, 0, by decide, rfl, by decide⟩
      | .W01 => ⟨20, iterVal 20 s₀, 0, by decide, rfl, by decide⟩
      | .W0111 => ⟨146, s146, 0, by decide, r146, by decide⟩),
    Or.inl ⟨.U1, fun d => mkSys .DrainF [(.U1, d)] [], by decide,
      ⟨2, iterVal 2 s₀, 1, by decide, rfl, by decide, by decide⟩,
      fun d => ⟨⟨(fun hs => nomatch hs), trivial, trivial, ⟨trivial, trivial⟩, Or.inl rfl⟩,
        ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .DrainF [] [(.W1, d)], rfl, ⟨(.U1, d), rfl⟩, by
          simp [topFrameBitLen, totalSystemBitLen, stackBitLen,
            frameBitLen, regsBitLenAux, specL, specR]⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB
