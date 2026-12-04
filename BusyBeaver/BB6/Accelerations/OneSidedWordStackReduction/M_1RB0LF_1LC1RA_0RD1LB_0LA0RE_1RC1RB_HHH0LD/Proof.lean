/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD.PriorGuarded

/-!
# Busy Beaver Machine `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

-- Section 1: Pure Finite-Data One-Sided Word-Stack System (`P18` / this machine)
inductive StackMode
  | mAR
  | mBL
  | mDL
  | mER
  deriving DecidableEq, Repr

inductive TokL
  | L001
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R001
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word | .L001 => [0, 0, 1] | .L0 => [0] | .L1 => [1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word | .R001 => [0, 0, 1] | .R0 => [0] | .R1 => [1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAR => true
  | .mBL => false
  | .mDL => false
  | .mER => true

def modePfxL : StackMode → List (Fin 2)
  | .mAR => [1]
  | _ => []

def modePfxR : StackMode → List (Fin 2) := fun _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => ((1 : Fin 2) >> encGuardedHalf specL s.L) {{0}}> encGuardedHalf specR s.R
  | .mBL => encGuardedHalf specL s.L <{{1}} encGuardedHalf specR s.R
  | .mDL => encGuardedHalf specL s.L <{{3}} encGuardedHalf specR s.R
  | .mER => encGuardedHalf specL s.L {{4}}> encGuardedHalf specR s.R

def toPGMode : StackMode → PriorGuarded.ListCounterMode
  | .mAR => .mAR | .mBL => .mBL | .mDL => .mDL | .mER => .mER
def ofPGMode : PriorGuarded.ListCounterMode → StackMode
  | .mAR => .mAR | .mBL => .mBL | .mDL => .mDL | .mER => .mER

def toPGTokL : TokL → PriorGuarded.TokL
  | .L001 => .L001 | .L0 => .L0 | .L1 => .L1
def ofPGTokL : PriorGuarded.TokL → TokL
  | .L001 => .L001 | .L0 => .L0 | .L1 => .L1
def toPGTokR : TokR → PriorGuarded.TokR
  | .R001 => .R001 | .R0 => .R0 | .R1 => .R1
def ofPGTokR : PriorGuarded.TokR → TokR
  | .R001 => .R001 | .R0 => .R0 | .R1 => .R1

def toPGPairsL (L : List (TokL × ℕ)) : List (PriorGuarded.TokL × ℕ) :=
  L.map fun p => (toPGTokL p.1, p.2)
def ofPGPairsL (L : List (PriorGuarded.TokL × ℕ)) : List (TokL × ℕ) :=
  L.map fun p => (ofPGTokL p.1, p.2)
def toPGPairsR (R : List (TokR × ℕ)) : List (PriorGuarded.TokR × ℕ) :=
  R.map fun p => (toPGTokR p.1, p.2)
def ofPGPairsR (R : List (PriorGuarded.TokR × ℕ)) : List (TokR × ℕ) :=
  R.map fun p => (ofPGTokR p.1, p.2)

def toGLC (s : GuardedStackState StackMode TokL TokR) :
    GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR :=
  ⟨toPGMode s.mode, toPGPairsL s.L, toPGPairsR s.R⟩
def ofGLC (g : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    GuardedStackState StackMode TokL TokR :=
  ⟨ofPGMode g.mode, ofPGPairsL g.L, ofPGPairsR g.R⟩

def modeIdx : StackMode → ℕ
  | .mAR => 0 | .mBL => 1 | .mDL => 2 | .mER => 3

def rKeyTag (td : List (TokR × WordStackCountTag)) (hasMore : Bool) : Fin 4 :=
  match td with
  | [] => 0
  | [(.R1, (⟨0, _⟩, _))] => if hasMore then 2 else 1
  | (.R1, _) :: _ => 2
  | (.R001, _) :: _ => 3
  | (.R0, _) :: _ => 3

def dfaSeed18 (m : StackMode) (td : List (TokR × WordStackCountTag)) (hasMore : Bool) : Fin 16 :=
  ⟨4 * modeIdx m + (rKeyTag td hasMore).val, by
    have hr := (rKeyTag td hasMore).isLt
    cases m <;> simp [modeIdx] <;> omega⟩

def lift13 (x : Fin 13) : Fin 16 := ⟨x.val, by omega⟩

def dfaStep18 (q : Fin 16) (f : TokL × WordStackCountTag) : Fin 16 :=
  let s : Fin 13 := if h : q.val < 13 then ⟨q.val, h⟩ else 0
  let dv := f.2.1.val
  match f.1 with
  | .L001 => lift13 (PriorGuarded.dfaPush001 s)
  | .L0 =>
      if dv == 0 then lift13 (PriorGuarded.dfaTrans s 0)
      else lift13 (PriorGuarded.dfaTrans (PriorGuarded.dfaTrans s 0) 0)
  | .L1 =>
      if dv == 0 then lift13 (PriorGuarded.dfaTrans s 1)
      else if dv == 1 then lift13 (PriorGuarded.dfaTrans (PriorGuarded.dfaTrans s 1) 1)
      else
        let s3 := PriorGuarded.dfaTrans (PriorGuarded.dfaTrans (PriorGuarded.dfaTrans s 1) 1) 1
        lift13 (if f.2.2 then s3 else PriorGuarded.dfaTrans s3 1)

def dfaAcc18 (qSeed qTop : Fin 16) : Bool :=
  if h : qTop.val < 13 then
    let l : Fin 13 := ⟨qTop.val, h⟩
    let r : Fin 4 := ⟨qSeed.val % 4, Nat.mod_lt _ (by decide)⟩
    let m : PriorGuarded.ListCounterMode :=
      match qSeed.val / 4 with
      | 0 => .mAR | 1 => .mBL | 2 => .mDL | _ => .mER
    PriorGuarded.dfaAccMode m r l
  else false

def dfaSpec18 : OneSidedWordStackDfa StackMode TokL TokR 15 where
  topDown := false
  seed := dfaSeed18
  step := dfaStep18
  acc := dfaAcc18

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 15 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL
    | (.L001, _), (.L001, _), _ => false
    | (.L1, _), (.L1, _), _ => false
    | (.L0, _), (.L0, _), _ => false
    | (.L0, (d, _)), (.L1, _), _ => d.val == 0
    | _, _, _ => true
  winOkR
    | (.R001, _), (.R001, _), _ => false
    | (.R1, _), (.R1, _), _ => false
    | (.R0, _), (.R0, _), _ => false
    | (.R0, (d, _)), (.R1, _), _ => d.val == 0
    | _, _, _ => true
  tailOkL | (.L0, _) => false | _ => true
  tailOkR | (.R0, _) => false | _ => true
  dfa := .leftSide dfaSpec18

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  (PriorGuarded.stepMacro (toGLC s)).map ofGLC

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mBL, [], [(.R1, 1)]⟩

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- Section 2: Round-Trip Helpers & `PriorGuarded` Equivalence
private theorem target_tm_eq_grd : target_tm = PriorGuarded.target_tm := by
  funext q b; match q, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem of_toPGPairsL (L : List (TokL × ℕ)) : ofPGPairsL (toPGPairsL L) = L := by
  induction L with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; cases t <;> exact congrArg (_ :: ·) ih
private theorem to_ofPGPairsL (L : List (PriorGuarded.TokL × ℕ)) : toPGPairsL (ofPGPairsL L) = L := by
  induction L with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; cases t <;> exact congrArg (_ :: ·) ih
private theorem of_toPGPairsR (R : List (TokR × ℕ)) : ofPGPairsR (toPGPairsR R) = R := by
  induction R with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; cases t <;> exact congrArg (_ :: ·) ih
private theorem to_ofPGPairsR (R : List (PriorGuarded.TokR × ℕ)) : toPGPairsR (ofPGPairsR R) = R := by
  induction R with | nil => rfl | cons f ps ih => rcases f with ⟨t, d⟩; cases t <;> exact congrArg (_ :: ·) ih

private theorem to_ofGLC (g : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    toGLC (ofGLC g) = g := by
  rcases g with ⟨m, L, R⟩
  have hm : toPGMode (ofPGMode m) = m := by cases m <;> rfl
  simp only [toGLC, ofGLC, hm, to_ofPGPairsL, to_ofPGPairsR]

private theorem toGLC_inj {s₁ s₂ : GuardedStackState StackMode TokL TokR}
    (h : toGLC s₁ = toGLC s₂) : s₁ = s₂ := by
  have := congrArg ofGLC h
  have h1 : ofGLC (toGLC s₁) = s₁ := by
    rcases s₁ with ⟨m, L, R⟩; cases m <;> simp [ofGLC, toGLC, ofPGMode, toPGMode, of_toPGPairsL, of_toPGPairsR]
  have h2 : ofGLC (toGLC s₂) = s₂ := by
    rcases s₂ with ⟨m, L, R⟩; cases m <;> simp [ofGLC, toGLC, ofPGMode, toPGMode, of_toPGPairsL, of_toPGPairsR]
  rwa [h1, h2] at this

private theorem append_assoc_lb {α : Type*} [Inhabited α] (a b : List α) (t : ListBlank α) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact congrArg (x >> ·) ih

private theorem list_pow_add' {α : Type*} (w : List α) (a b : ℕ) :
    w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
      rw [Nat.succ_add]
      change w ++ w ^ (a + b) = (w ++ w ^ a) ++ w ^ b
      rw [ih, List.append_assoc]

private theorem list_pow_len {α : Type*} (w : List α) : ∀ k : ℕ, (w ^ k).length = w.length * k
  | 0 => rfl
  | k + 1 => by
      change (w ++ w ^ k).length = w.length * (k + 1)
      rw [List.length_append, list_pow_len w k, Nat.mul_succ, Nat.add_comm]

private theorem ms_add {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : Machine Γ Λ}
    {c1 c2 c3 : Cfg Γ Λ} {n1 n2 : ℕ}
    (h1 : multiStep M c1 n1 = some c2) (h2 : multiStep M c2 n2 = some c3) :
    multiStep M c1 (n1 + n2) = some c3 := by
  change (fun x => x.bind (step M))^[n1 + n2] (some c1) = some c3
  rw [Nat.add_comm, Function.iterate_add_apply]
  change (fun x => x.bind (step M))^[n2] (multiStep M c1 n1) = some c3
  rw [h1]; exact h2

private def evalNonTw {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) :
    List (Tok × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word tw then
        (spec.word t ^ (spec.stride t * d + spec.offset t)) ++ evalNonTw spec tw rest
      else []

private theorem takeNonTw_prefix_eval {Tok : Type*}
    (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) :
    ∀ (xs : List (Tok × ℕ)) (cap : ℕ),
      takeNonTwPrefix spec tw xs cap <+: evalNonTw spec tw xs
  | [], cap => by cases cap <;> exact ⟨[], rfl⟩
  | (t, d) :: rest, 0 => ⟨evalNonTw spec tw ((t, d) :: rest), rfl⟩
  | (t, d) :: rest, cap + 1 => by
      simp only [takeNonTwPrefix, evalNonTw]
      by_cases hne : spec.word t ≠ spec.word tw
      · rw [if_pos hne, if_pos hne]
        set w := spec.word t ^ (spec.stride t * d + spec.offset t)
        by_cases hlen : w.length ≤ cap + 1
        · have htake : w.take (cap + 1) = w := List.take_of_length_le hlen
          rw [htake]
          obtain ⟨s, hs⟩ := takeNonTw_prefix_eval spec tw rest (cap + 1 - w.length)
          exact ⟨s, by rw [List.append_assoc, hs]⟩
        · have hrem : cap + 1 - (w.take (cap + 1)).length = 0 := by
            rw [List.length_take]; omega
          rw [hrem]
          have ht0 : takeNonTwPrefix spec tw rest 0 = [] := by cases rest <;> rfl
          rw [ht0, List.append_nil]
          exact ⟨w.drop (cap + 1) ++ evalNonTw spec tw rest, by
            rw [← List.append_assoc, List.take_append_drop]⟩
      · rw [if_neg hne, if_neg hne]

private theorem not_infix_of_prefix {α : Type*} {a b c : List α}
    (hpre : a <+: b) (hni : ¬ (c <:+: b)) : ¬ (c <:+: a) := by
  intro ⟨p, s, heq⟩
  obtain ⟨t, ht⟩ := hpre
  exact hni ⟨p, s ++ t, by rw [← ht, ← heq]; simp [List.append_assoc]⟩

private theorem not_infix_double_of {α : Type*} {w v : List α}
    (h : ¬ (w <:+: v)) : ¬ ((w ++ w) <:+: v) := by
  intro ⟨p, s, heq⟩
  exact h ⟨p, w ++ s, by simpa [List.append_assoc] using heq⟩

private theorem checkOrbitAt_exists {S : Type*} (stepS : S → Option S) (s0 : S)
    (n : ℕ) (pred : S → Bool)
    (h : (match iterGuardedStack stepS n s0 with | some s => pred s | none => false) = true) :
    ∃ s, iterGuardedStack stepS n s0 = some s ∧ pred s = true := by
  cases hiter : iterGuardedStack stepS n s0 with
  | none => rw [hiter] at h; cases h
  | some s => rw [hiter] at h; exact ⟨s, rfl, h⟩

private theorem encGuardedHalf_L_eq (L : List (TokL × ℕ)) :
    encGuardedHalf specL L = encCounterHalf PriorGuarded.specL (toPGPairsL L) := by
  induction L with
  | nil => rfl
  | cons f ps ih =>
      rcases f with ⟨t, d⟩
      change (specL.word t ^ (specL.stride t * d + specL.offset t)) +> encGuardedHalf specL ps =
        (([] ++ PriorGuarded.specL.body (toPGTokL t) ^ (PriorGuarded.specL.stride (toPGTokL t) * d + PriorGuarded.specL.offset (toPGTokL t))) ++ []) +>
          encCounterHalf PriorGuarded.specL (toPGPairsL ps)
      rw [ih]; cases t <;> simp [specL, PriorGuarded.specL, toPGTokL]

private theorem encGuardedHalf_R_eq (R : List (TokR × ℕ)) :
    encGuardedHalf specR R = encCounterHalf PriorGuarded.specR (toPGPairsR R) := by
  induction R with
  | nil => rfl
  | cons f ps ih =>
      rcases f with ⟨t, d⟩
      change (specR.word t ^ (specR.stride t * d + specR.offset t)) +> encGuardedHalf specR ps =
        (([] ++ PriorGuarded.specR.body (toPGTokR t) ^ (PriorGuarded.specR.stride (toPGTokR t) * d + PriorGuarded.specR.offset (toPGTokR t))) ++ []) +>
          encCounterHalf PriorGuarded.specR (toPGPairsR ps)
      rw [ih]; cases t <;> simp [specR, PriorGuarded.specR, toPGTokR]

private theorem evalStackCfg_eq_prior (s : GuardedStackState StackMode TokL TokR) :
    evalStackCfg s = PriorGuarded.evalListCounterCfg (toGLC s) := by
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalStackCfg, PriorGuarded.evalListCounterCfg, toGLC, toPGMode,
    encGuardedHalf_L_eq, encGuardedHalf_R_eq]

private theorem checkWinTailL_eq : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L) =
      PriorGuarded.validL (toPGPairsL L)
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailL_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;> first
            | rfl
            | (cases d₁ with
               | zero => rfl
               | succ k =>
                   have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
                   simp [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount,
                     toPGPairsL, toPGTokL, PriorGuarded.validL, h0])
      | cons _ _ =>
          cases t₁ with
          | L001 => cases t₂ with | L001 => rfl | L0 | L1 => exact ih
          | L1 => cases t₂ with | L1 => rfl | L0 | L001 => exact ih
          | L0 =>
              cases t₂ with
              | L0 => rfl
              | L001 => exact ih
              | L1 =>
                  cases d₁ with
                  | zero => exact ih
                  | succ k =>
                      have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
                      simp [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount,
                        toPGPairsL, toPGTokL, PriorGuarded.validL, h0]

private theorem checkWinTailR_eq : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows guardSpec.winOkR R && checkWordStackTail guardSpec.tailOkR R) =
      PriorGuarded.validR (toPGPairsR R)
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;> first
            | rfl
            | (cases d₁ with
               | zero => rfl
               | succ k =>
                   have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
                   simp [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount,
                     toPGPairsR, toPGTokR, PriorGuarded.validR, h0])
      | cons _ _ =>
          cases t₁ with
          | R001 => cases t₂ with | R001 => rfl | R0 | R1 => exact ih
          | R1 => cases t₂ with | R1 => rfl | R0 | R001 => exact ih
          | R0 =>
              cases t₂ with
              | R0 => rfl
              | R001 => exact ih
              | R1 =>
                  cases d₁ with
                  | zero => exact ih
                  | succ k =>
                      have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
                      simp [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount,
                        toPGPairsR, toPGTokR, PriorGuarded.validR, h0]

private theorem rKeyR_ne_zero : ∀ R : List (PriorGuarded.TokR × ℕ),
    PriorGuarded.validR R = true → R ≠ [] → PriorGuarded.rKeyR R ≠ 0
  | [], _, hne => absurd rfl hne
  | [(.R0, _)], hv, _ => by cases hv
  | [(.R1, 0)], _, _ => by decide
  | [(.R1, _ + 1)], _, _ => by simp [PriorGuarded.rKeyR]
  | [(.R001, _)], _, _ => by simp [PriorGuarded.rKeyR]
  | (.R001, _) :: _ :: _, _, _ => by simp [PriorGuarded.rKeyR]
  | (.R1, _ + 1) :: _ :: _, _, _ => by simp [PriorGuarded.rKeyR]
  | (.R1, 0) :: b :: bs, hv, _ => by
      have hvb : PriorGuarded.validR (b :: bs) = true := by
        rcases b with ⟨tb, _⟩; cases tb <;> first | cases hv | exact hv
      have hnz := rKeyR_ne_zero (b :: bs) hvb (List.cons_ne_nil _ _)
      change PriorGuarded.rKeyTrans (PriorGuarded.rKeyR (b :: bs)) 1 ≠ 0
      match hx : PriorGuarded.rKeyR (b :: bs) with
      | 0 => exact absurd hx hnz
      | 1 | 2 | 3 => decide
  | (.R0, _) :: b :: bs, hv, _ => by
      have hvb : PriorGuarded.validR (b :: bs) = true := by
        rcases b with ⟨tb, db⟩
        cases tb with | R0 => cases hv | R001 => exact hv | R1 => exact (Bool.and_eq_true _ _).mp hv |>.2
      have hnz := rKeyR_ne_zero (b :: bs) hvb (List.cons_ne_nil _ _)
      change PriorGuarded.rKeyTrans (PriorGuarded.rKeyR (b :: bs)) 0 ≠ 0
      match hx : PriorGuarded.rKeyR (b :: bs) with
      | 0 => exact absurd hx hnz
      | 1 | 2 | 3 => decide

private theorem rKeyTag_eq (R : List (TokR × ℕ)) (hv : PriorGuarded.validR (toPGPairsR R) = true) :
    rKeyTag ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(R.drop 4).isEmpty) =
      PriorGuarded.rKeyR (toPGPairsR R) := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 => cases rest <;> rfl
      | R1 =>
          cases d with
          | zero =>
              cases rest with
              | nil => rfl
              | cons b bs =>
                  have hvb : PriorGuarded.validR (toPGPairsR (b :: bs)) = true := by
                    rcases b with ⟨tb, _⟩; cases tb <;> first | cases hv | exact hv
                  have hnz := rKeyR_ne_zero (toPGPairsR (b :: bs)) hvb (List.cons_ne_nil _ _)
                  change (2 : Fin 4) = PriorGuarded.rKeyTrans (PriorGuarded.rKeyR (toPGPairsR (b :: bs))) 1
                  match hx : PriorGuarded.rKeyR (toPGPairsR (b :: bs)) with
                  | 0 => exact absurd hx hnz
                  | 1 | 2 | 3 => rfl
          | succ k =>
              cases rest with
              | nil =>
                  have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
                  simp [rKeyTag, tagWordStackCount, toPGPairsR, toPGTokR, PriorGuarded.rKeyR]
              | cons _ _ =>
                  have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
                  simp [rKeyTag, tagWordStackCount, toPGPairsR, toPGTokR, PriorGuarded.rKeyR]
      | R0 =>
          cases rest with
          | nil => cases hv
          | cons b bs =>
              have hvb : PriorGuarded.validR (toPGPairsR (b :: bs)) = true := by
                rcases b with ⟨tb, _⟩
                cases tb with
                | R0 => cases hv
                | R001 => exact hv
                | R1 => exact (Bool.and_eq_true _ _).mp hv |>.2
              have hnz := rKeyR_ne_zero (toPGPairsR (b :: bs)) hvb (List.cons_ne_nil _ _)
              change (3 : Fin 4) = PriorGuarded.rKeyTrans (PriorGuarded.rKeyR (toPGPairsR (b :: bs))) 0
              match hx : PriorGuarded.rKeyR (toPGPairsR (b :: bs)) with
              | 0 => exact absurd hx hnz
              | 1 | 2 | 3 => rfl

private theorem dfaStep18_eq (s : Fin 13) (t : TokL) (d : ℕ) :
    dfaStep18 (lift13 s) (t, tagWordStackCount d) =
      lift13 (match t with
        | .L001 => PriorGuarded.dfaPush001 s
        | .L0 => match d with | 0 => PriorGuarded.dfaTrans s 0 | _ + 1 => PriorGuarded.dfaTrans (PriorGuarded.dfaTrans s 0) 0
        | .L1 => match d with
          | 0 => PriorGuarded.dfaTrans s 1
          | 1 => PriorGuarded.dfaTrans (PriorGuarded.dfaTrans s 1) 1
          | d' + 2 =>
              let s3 := PriorGuarded.dfaTrans (PriorGuarded.dfaTrans (PriorGuarded.dfaTrans s 1) 1) 1
              if d' % 2 == 0 then s3 else PriorGuarded.dfaTrans s3 1) := by
  have hs : (lift13 s).val < 13 := s.isLt
  cases t with
  | L001 => simp [dfaStep18, lift13]
  | L0 =>
      cases d with
      | zero => simp [dfaStep18, lift13, tagWordStackCount]
      | succ k =>
          have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
          simp [dfaStep18, lift13, tagWordStackCount, h0]
  | L1 =>
      rcases d with _ | _ | d'
      · simp [dfaStep18, lift13, tagWordStackCount]
      · simp [dfaStep18, lift13, tagWordStackCount]
      · have h0 : (min (d' + 2) 4 == 0) = false := beq_false_of_ne (by omega)
        have h1 : (min (d' + 2) 4 == 1) = false := beq_false_of_ne (by omega)
        have hpar : decide ((d' + 2) % 2 = 0) = (d' % 2 == 0) := by
          cases h : d' % 2 == 0 <;> simp at h ⊢ <;> omega
        simp [dfaStep18, lift13, tagWordStackCount, h0, h1, hpar]

private theorem dfaFold18_eq (L : List (TokL × ℕ)) :
    L.foldr (fun f q => dfaStep18 q (f.1, tagWordStackCount f.2)) 0 =
      lift13 (PriorGuarded.dfaFoldL (toPGPairsL L)) := by
  induction L with
  | nil => rfl
  | cons f ps ih =>
      rcases f with ⟨t, d⟩
      simp only [List.foldr_cons, ih]
      rw [dfaStep18_eq]
      cases t with
      | L001 => rfl
      | L0 => cases d <;> rfl
      | L1 => rcases d with _ | _ | _ <;> rfl

private theorem dfaAcc18_eq (m : StackMode) (r : Fin 4) (l : Fin 13)
    (qSeed : Fin 16) (hq : qSeed.val = 4 * modeIdx m + r.val) :
    dfaAcc18 qSeed (lift13 l) = PriorGuarded.dfaAccMode (toPGMode m) r l := by
  have hl : (lift13 l).val < 13 := l.isLt
  have hdiv : qSeed.val / 4 = modeIdx m := by have := r.isLt; omega
  have hmod : qSeed.val % 4 = r.val := by have := r.isLt; omega
  have hr_eq : (⟨qSeed.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r := Fin.ext hmod
  simp only [dfaAcc18, hl, ↓reduceDIte, hdiv, hr_eq]
  cases m <;> rfl

private theorem evalOneSidedValid_eq_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = PriorGuarded.validState (toGLC s) := by
  rcases s with ⟨m, L, R⟩
  have hL := checkWinTailL_eq L
  have hR := checkWinTailR_eq R
  change (true && true && checkWordStackWindows guardSpec.winOkL L &&
    checkWordStackWindows guardSpec.winOkR R &&
    checkWordStackTail guardSpec.tailOkL L &&
    checkWordStackTail guardSpec.tailOkR R &&
    evalOneSidedDfa dfaSpec18 m L R) =
    (PriorGuarded.validL (toPGPairsL L) && PriorGuarded.validR (toPGPairsR R) &&
     PriorGuarded.dfaAccMode (toPGMode m) (PriorGuarded.rKeyR (toPGPairsR R)) (PriorGuarded.dfaFoldL (toPGPairsL L)))
  rw [← hL, ← hR]
  cases hwL : checkWordStackWindows guardSpec.winOkL L <;>
    cases htL : checkWordStackTail guardSpec.tailOkL L <;>
    cases hwR : checkWordStackWindows guardSpec.winOkR R <;>
    cases htR : checkWordStackTail guardSpec.tailOkR R <;>
    first
    | rfl
    | (have hvR : PriorGuarded.validR (toPGPairsR R) = true := by rw [← hR, hwR, htR]; rfl
       have hdfa : evalOneSidedDfa dfaSpec18 m L R =
           PriorGuarded.dfaAccMode (toPGMode m) (PriorGuarded.rKeyR (toPGPairsR R)) (PriorGuarded.dfaFoldL (toPGPairsL L)) := by
         change dfaAcc18 _ (L.foldr (fun f q => dfaStep18 q (f.1, tagWordStackCount f.2)) 0) = _
         rw [dfaFold18_eq]
         exact dfaAcc18_eq m (PriorGuarded.rKeyR (toPGPairsR R)) (PriorGuarded.dfaFoldL (toPGPairsL L))
           (dfaSeed18 m ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(R.drop 4).isEmpty))
           (by
             have ht := rKeyTag_eq R hvR
             change (4 * modeIdx m + (rKeyTag _ _).val) = _
             rw [ht])
       simp [hdfa])

private theorem evalOneSidedValid_iff_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ PriorGuarded.validState (toGLC s) = true := by
  rw [evalOneSidedValid_eq_prior]

-- Section 3: Public Nowhere-Dense Bridge, Frame Hygiene & KMP Coalescing (`001`)
private theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specL s.L)
    | .rightSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specR s.R) := by
  intro s hs n
  have hs_pg : PriorGuarded.sys.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hs
  obtain ⟨w, hne, hforb⟩ := PriorGuarded.left_truly_nowhere_dense (toGLC s) hs_pg n
  refine ⟨w, hne, fun s' hs' ⟨hp, hm⟩ => ?_⟩
  apply hforb (toGLC s') ((evalOneSidedValid_iff_prior s').mp hs')
  constructor
  · intro i hi; have := hp i hi; simpa [toGLC, PriorGuarded.sys, encGuardedHalf_L_eq] using this
  · intro j hj; have := hm j hj; simpa [toGLC, PriorGuarded.sys, encGuardedHalf_L_eq] using this

private theorem pow_zero_l {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl
private theorem pow_one_l {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
private theorem pow_succ_l {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ (l ^ n) := rfl

private theorem pow_add_l {α : Type*} (l : List α) (m n : ℕ) : l ^ (m + n) = (l ^ m) ++ (l ^ n) := by
  induction m with
  | zero => simp [pow_zero_l]
  | succ m ih => rw [Nat.succ_add, pow_succ_l, pow_succ_l, ih, List.append_assoc]

private theorem pow_succ_right_l {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = (l ^ n) ++ l := by
  simpa [pow_one_l] using pow_add_l l n 1

private theorem pow_len {α : Type*} (l : List α) (n : ℕ) : (l ^ n).length = l.length * n := by
  induction n with
  | zero => simp [pow_zero_l]
  | succ n ih => rw [pow_succ_l, List.length_append, ih, Nat.mul_succ]; omega

private theorem pow_replicate {α : Type*} (a : α) : ∀ n : ℕ, ([a] : List α) ^ n = List.replicate n a
  | 0 => rfl
  | n + 1 => by rw [pow_succ_l, pow_replicate a n, List.replicate_succ]; rfl

private theorem pow_reverse_l {α : Type*} (l : List α) : ∀ n : ℕ, (l ^ n).reverse = (l.reverse) ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ_l, List.reverse_append, pow_reverse_l l n, pow_succ_right_l]

private theorem proper_power_witness {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ 2 * p ≤ w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  unfold gsIsProperPower at h
  by_cases hlt : w.length < 2
  · simp [hlt] at h
  · rw [if_neg hlt, List.any_eq_true] at h
    rcases h with ⟨i, hi, hp⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    rcases Nat.dvd_of_mod_eq_zero hp.1 with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · have hq0 : w.length = 0 := by simpa using hq
        omega
      · have hq1 : w.length = i + 1 := by simpa using hq
        omega
      · omega
    refine ⟨i + 1, by omega, ?_, hp.1, hp.2⟩
    rw [hq, Nat.mul_comm 2 (i + 1)]
    exact Nat.mul_le_mul_left (i + 1) hq2

private theorem proper_power_of_pow {u : List (Fin 2)} {m : ℕ}
    (hu : 1 ≤ u.length) (hm : 2 ≤ m) :
    gsIsProperPower (u ^ m) = true := by
  unfold gsIsProperPower
  have hlen : (u ^ m).length = u.length * m := pow_len u m
  have hmul : u.length * 2 ≤ u.length * m := Nat.mul_le_mul_left u.length hm
  have hge2 : ¬ (u ^ m).length < 2 := by rw [hlen]; omega
  rw [if_neg hge2, List.any_eq_true]
  refine ⟨u.length - 1, List.mem_range.mpr (by rw [hlen]; omega), ?_⟩
  have hp : u.length - 1 + 1 = u.length := by omega
  rw [hp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [hlen, Nat.mul_comm]; exact Nat.mul_mod_left m u.length
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have heq1 : (u ^ (m' + 2)).take u.length = u := by
      rw [pow_succ_l, List.take_append_of_le_length (le_refl _)]
      exact List.take_length
    have heq2 : (u ^ (m' + 2)).drop u.length = u ^ (m' + 1) := by
      rw [pow_succ_l, List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
    rw [heq1, heq2]; exact (pow_succ_right_l u (m' + 1)).symm

private theorem count_pow_eq {α : Type*} [DecidableEq α] (x : α) (u : List α) (m : ℕ) :
    (u ^ m).count x = m * u.count x := by
  induction m with
  | zero => simp [pow_zero_l]
  | succ m ih => rw [pow_succ_l, List.count_append, ih, Nat.succ_mul]; omega

private theorem list_eq_pow_of_rot {α : Type*} {p m : ℕ} (_hp : 1 ≤ p) :
    ∀ (w : List α), w.length = m * p → w.drop p ++ w.take p = w → w = (w.take p) ^ m := by
  induction m with
  | zero =>
      intro w hlen _
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hw; rfl
  | succ m ih =>
      intro w hlen hrot
      have hp_le : p ≤ w.length := by rw [hlen, Nat.succ_mul]; omega
      let u := w.take p
      let v := w.drop p
      have hw_split : w = u ++ v := (List.take_append_drop p w).symm
      have hv_len : v.length = m * p := by simp [v, List.length_drop, hlen, Nat.succ_mul]
      have huv_eq : v ++ u = u ++ v := by rw [← hw_split]; exact hrot
      cases m with
      | zero =>
          have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv_len)
          rw [pow_one_l]; exact hw_split.trans (by rw [hv0, List.append_nil])
      | succ m' =>
          have hp_v : p ≤ v.length := by rw [hv_len, Nat.succ_mul]; omega
          have hu_len : u.length = p := List.length_take_of_le hp_le
          have hup : u.take p = u := List.take_of_length_le hu_len.le
          have hdu : u.drop p = [] := List.drop_eq_nil_of_le hu_len.le
          have hu_eq_vt : v.take p = u := by
            have ht := congrArg (List.take p) huv_eq
            rw [List.take_append_of_le_length hp_v,
              List.take_append_of_le_length hu_len.ge, hup] at ht
            exact ht
          have hv_rot : v.drop p ++ v.take p = v := by
            have hd := congrArg (List.drop p) huv_eq
            rw [List.drop_append_of_le_length hp_v,
              List.drop_append_of_le_length hu_len.ge, hdu, List.nil_append] at hd
            rw [hu_eq_vt]; exact hd
          have hv_pow := ih v hv_len hv_rot
          rw [hu_eq_vt] at hv_pow
          rw [pow_succ_l]; conv_lhs => rw [hw_split]
          exact congrArg (u ++ ·) hv_pow

private theorem proper_power_reverse {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    gsIsProperPower w.reverse = true := by
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness h
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m'
    · rw [Nat.mul_zero] at hm; omega
    · rw [Nat.mul_one] at hm; omega
    · omega
  have hpow := list_eq_pow_of_rot hp1 w (by rw [hm, Nat.mul_comm]) hrot
  have hrev : w.reverse = ((w.take p).reverse) ^ m := by
    conv_lhs => rw [hpow, pow_reverse_l]
  rw [hrev]
  apply proper_power_of_pow _ hm2
  simp [List.length_reverse, List.length_take]; omega

private theorem not_pp_reverse {w : List (Fin 2)} (h : gsIsProperPower w.reverse = false) :
    gsIsProperPower w = false := by
  by_contra hb
  have ht : gsIsProperPower w = true := by cases hpp : gsIsProperPower w <;> [exact absurd hpp hb; rfl]
  have hr := proper_power_reverse ht
  rw [hr] at h; cases h

private theorem proper_power_count_dvd {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ c : Fin 2, m ∣ w.count c := by
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness h
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hmlt : 2 ≤ m := by
    rcases m with _ | _ | m'
    · rw [Nat.mul_zero] at hm; omega
    · rw [Nat.mul_one] at hm; omega
    · omega
  have hpow := list_eq_pow_of_rot hp1 w (by rw [hm, Nat.mul_comm]) hrot
  refine ⟨m, hmlt, fun c => ⟨(w.take p).count c, ?_⟩⟩
  conv_lhs => rw [hpow, count_pow_eq]

private theorem list_pow_getElem_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; simp; exact hi) = x := by
  simp [pow_replicate]

private theorem list_pow_getElem?_bit (x : Fin 2) (m i : ℕ) (hi : i < m) :
    (([x] : List (Fin 2)) ^ m)[i]? = some x := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; simp; exact hi), list_pow_getElem_bit x m i hi]

private theorem get?_left {α : Type*} {a b : List α} {i : ℕ} (hi : i < a.length) :
    (a ++ b)[i]? = a[i]? := List.getElem?_append_left hi

private theorem get?_right {α : Type*} {a b : List α} {i : ℕ} (hi : a.length ≤ i) :
    (a ++ b)[i]? = b[i - a.length]? := List.getElem?_append_right hi

private theorem rot_eq_period_lt' {α : Type*} {w : List α} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : i + p < w.length) :
    w[i]? = w[i + p]? := by
  have h1 : (w.drop p ++ w.take p)[i]? = w[i]? := by rw [hrot]
  have hlt : i < (w.drop p).length := by simp [List.length_drop]; omega
  rw [List.getElem?_append_left hlt, List.getElem?_drop] at h1
  simpa [Nat.add_comm] using h1.symm

private theorem rot_eq_period_tail' {α : Type*} {w : List α} {p i : ℕ}
    (_hp : p ≤ w.length) (hi : i < p) (hrot : w.drop p ++ w.take p = w) :
    w[w.length - p + i]? = w[i]? := by
  have h1 : (w.drop p ++ w.take p)[w.length - p + i]? = w[w.length - p + i]? := by rw [hrot]
  have hge : (w.drop p).length ≤ w.length - p + i := by simp [List.length_drop]
  rw [List.getElem?_append_right hge, List.length_drop, Nat.add_sub_cancel_left,
    List.getElem?_take_of_lt hi] at h1
  exact h1.symm

private theorem not_pp_bit_bit {x y : Fin 2} (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have hL : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[a - p]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (a - p) (by omega)]
    have hR : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[a]? = some y := by
      rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_bit y b 0 (by omega)]
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), hL, hR] at heq; exact hne (Option.some.inj heq)
  · have hL : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[0]? = some x := by
      rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a 0 (by omega)]
    have hR : (([x] ^ a ++ [y] ^ b) : List (Fin 2))[p]? = some y := by
      rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b (p - a) (by rw [hlen] at hp2; omega)]
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, hL, hR] at heq; exact hne (Option.some.inj heq)

private theorem list_pow_getElem_xxy (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([x, x, y] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 3 = 2 then y else x := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · have hi' : i < 3 * m := by omega
        change (([x, x, y] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 3) % 3 = 2 then y else x
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_xxy (x y : Fin 2) (m i : ℕ) (hi : i < 3 * m) :
    (([x, x, y] : List (Fin 2)) ^ m)[i]? = some (if i % 3 = 2 then y else x) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_xxy x y m i hi]

private theorem not_pp_xxy_x (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, x, y] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([x] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x, x, y] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)).length = 3 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpb : p ≤ b
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - 1) + p < _)
    rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (3 * a - 1) (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit x b _ (by omega),
      if_pos (by omega : (3 * a - 1) % 3 = 2)] at heq
    exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a - 1 - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_xxy x y a (3 * a - 1 - p) (by omega),
      list_pow_getElem?_xxy x y a (3 * a - 1) (by omega),
      if_pos (by omega : (3 * a - 1) % 3 = 2)] at heq1
    have hp3 : p % 3 = 0 := by
      by_contra hmod; rw [if_neg (by omega : (3 * a - 1 - p) % 3 ≠ 2)] at heq1; exact hne (Option.some.inj heq1)
    have heq2 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit x b _ (by omega),
      get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (p - 1) (by omega),
      if_pos (by omega : (p - 1) % 3 = 2)] at heq2
    exact hne (Option.some.inj heq2)

private theorem not_pp_y_xxy (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([y] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([x, x, y] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([y] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)).length = a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit y a (a - p) (by omega),
      get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_xxy x y b 0 (by omega),
      if_neg (by omega : 0 % 3 ≠ 2)] at heq
    exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
    rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit y a 0 (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - a) (by rw [hlen] at hp2; omega)] at heq1
    have hpa2 : (p - a) % 3 = 2 := by
      by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1).symm
    have heq2 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - 1 - a) (by omega),
      if_pos (by omega : (a + 3 * b - p + (p - 1) - a) % 3 = 2),
      if_neg (by omega : (p - 1 - a) % 3 ≠ 2)] at heq2
    exact hne (Option.some.inj heq2).symm

private theorem not_pp_x_xxy (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([x, x, y] : List (Fin 2)) ^ b).length = 3 * b := pow_len _ _
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([x, x, y] : List (Fin 2)) ^ b)).length = a + 3 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a + 2
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b _ (by omega),
      if_pos (by omega : (a + 3 * b - p + (p - 1) - a) % 3 = 2)] at heq
    by_cases hplt : p - 1 < a
    · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit x a (p - 1) hplt] at heq; exact hne (Option.some.inj heq).symm
    · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - 1 - a) (by omega),
        if_neg (by omega : (p - 1 - a) % 3 ≠ 2)] at heq
      exact hne (Option.some.inj heq).symm
  · have heq1 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b _ (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (p - 1 - a) (by omega),
      if_pos (by omega : (a + 3 * b - p + (p - 1) - a) % 3 = 2)] at heq1
    have hpa3 : (p - 1 - a) % 3 = 2 := by
      by_contra hm; rw [if_neg hm] at heq1; exact hne (Option.some.inj heq1).symm
    have heq2_r : (([x] ^ a ++ [x, x, y] ^ b) : List (Fin 2))[2 + p]? = some y := by
      rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (2 + p - a) (by rw [hlen] at hp2; omega),
        if_pos (by omega : (2 + p - a) % 3 = 2)]
    have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : 2 + p < _)
    rw [heq2_r] at heq2
    by_cases h2a : 2 < a
    · rw [get?_left (by rw [hlenA]; exact h2a), list_pow_getElem?_bit x a 2 h2a] at heq2; exact hne (Option.some.inj heq2)
    · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_xxy x y b (2 - a) (by omega),
        if_neg (by omega : (2 - a) % 3 ≠ 2)] at heq2
      exact hne (Option.some.inj heq2)

private theorem not_pp_xxy_y (x y : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness htrue
  have hlenA : (([x, x, y] : List (Fin 2)) ^ a).length = 3 * a := pow_len _ _
  have hlenB : (([y] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([x, x, y] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = 3 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hp1le : p ≤ 1
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (2 - p) + p < _)
    rw [Nat.sub_add_cancel (by omega), get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_xxy x y a (2 - p) (by omega), list_pow_getElem?_xxy x y a 2 (by omega),
      if_neg (by omega : (2 - p) % 3 ≠ 2), if_pos rfl] at heq
    exact hne (Option.some.inj heq)
  · by_cases hpa : 3 * a ≤ p
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a 0 (by omega),
        get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b _ (by rw [hlen] at hp2; omega),
        if_neg (by omega : 0 % 3 ≠ 2)] at heq
      exact hne (Option.some.inj heq)
    · have heq1 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit y b _ (by omega),
        get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (p - 1) (by omega)] at heq1
      have hp3 : p % 3 = 0 := by
        by_contra hnm; rw [if_neg (by omega : (p - 1) % 3 ≠ 2)] at heq1; exact hne (Option.some.inj heq1).symm
      have hb3 : b % 3 = 0 := by
        have hdvd : p ∣ 3 * a + b := Nat.dvd_of_mod_eq_zero (by rw [hlen] at hmod; exact hmod)
        have h3div : 3 ∣ 3 * a + b := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp3) hdvd
        omega
      have hbge3 : 3 ≤ b := by omega
      have hL : (([x, x, y] ^ a ++ [y] ^ b) : List (Fin 2))[3 * a + 1 - p]? = some x := by
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_xxy x y a (3 * a + 1 - p) (by omega),
          if_neg (by omega : (3 * a + 1 - p) % 3 ≠ 2)]
      have hR : (([x, x, y] ^ a ++ [y] ^ b) : List (Fin 2))[3 * a + 1]? = some y := by
        rw [get?_right (by rw [hlenA]; omega), hlenA, show 3 * a + 1 - 3 * a = 1 by omega,
          list_pow_getElem?_bit y b 1 (by omega)]
      have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (3 * a + 1 - p) + p < _)
      rw [Nat.sub_add_cancel (by omega), hL, hR] at heq2; exact hne (Option.some.inj heq2)

private theorem not_pp_yxx_x (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y, x, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y, x, x] : List (Fin 2)) ^ a) ++ (([x] : List (Fin 2)) ^ b)).reverse) =
      (([x] : List (Fin 2)) ^ b) ++ (([x, x, y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_x_xxy x y hne b a hb ha

private theorem not_pp_yxx_y (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y, x, x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y, x, x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).reverse) =
      (([y] : List (Fin 2)) ^ b) ++ (([x, x, y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_y_xxy x y hne b a hb ha

private theorem not_pp_x_yxx (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([x] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)).reverse) =
      (([x, x, y] : List (Fin 2)) ^ b) ++ (([x] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_xxy_x x y hne b a hb ha

private theorem not_pp_y_yxx (y x : Fin 2) (hne : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([y] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)) = false := by
  apply not_pp_reverse
  have hrev : (((([y] : List (Fin 2)) ^ a) ++ (([y, x, x] : List (Fin 2)) ^ b)).reverse) =
      (([x, x, y] : List (Fin 2)) ^ b) ++ (([y] : List (Fin 2)) ^ a) := by
    rw [List.reverse_append, pow_reverse_l, pow_reverse_l]; rfl
  rw [hrev]; exact not_pp_xxy_y x y hne b a hb ha


private theorem not_pp_pairL (t₁ t₂ : TokL) (hne : t₁ ≠ t₂) (d₁ d₂ : ℕ) :
    gsIsProperPower ((specL.word t₁ ^ (specL.stride t₁ * d₁ + specL.offset t₁)) ++
      (specL.word t₂ ^ (specL.stride t₂ * d₂ + specL.offset t₂))) = false := by
  cases t₁ <;> cases t₂
  · exact absurd rfl hne
  · exact not_pp_xxy_x 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_xxy_y 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_x_xxy 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne
  · exact not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_y_xxy 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne

private theorem not_pp_pairR (t₁ t₂ : TokR) (hne : t₁ ≠ t₂) (d₁ d₂ : ℕ) :
    gsIsProperPower ((specR.word t₁ ^ (specR.stride t₁ * d₁ + specR.offset t₁)) ++
      (specR.word t₂ ^ (specR.stride t₂ * d₂ + specR.offset t₂))) = false := by
  cases t₁ <;> cases t₂
  · exact absurd rfl hne
  · exact not_pp_xxy_x 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_xxy_y 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_x_xxy 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne
  · exact not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_y_xxy 0 1 (by decide) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne

private theorem valid_framesL : ∀ L : List (TokL × ℕ),
    checkWordStackWindows guardSpec.winOkL L = true →
    checkWordStackTail guardSpec.tailOkL L = true →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
      NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | L0 => cases htail
      | L001 => exact ⟨(fun h => by cases h), trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp [specL], by decide⟩⟩
      | L1 => exact ⟨(fun h => by cases h), trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp [specL], by decide⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hne : t₁ ≠ t₂ := by intro h; subst h; cases rest <;> cases t₁ <;> cases hwin
      have hpair : specL.word t₁ ++ specL.word t₂ ≠ specL.word t₂ ++ specL.word t₁ := by
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | decide
      have hwin_t : checkWordStackWindows guardSpec.winOkL ((t₂, d₂) :: rest) = true := by
        cases rest with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _).mp hwin |>.2
      obtain ⟨hm, hs0, htc, hnp, h3d, ha⟩ := valid_framesL ((t₂, d₂) :: rest) hwin_t htail
      have h3 : NoTripleCommute specL ((t₁, d₁) :: (t₂, d₂) :: rest) := by
        cases rest with | nil => trivial | cons _ _ => exact ⟨fun h => hpair h.1, htc⟩
      have h3n : No3DistinctNonPrimGe2 specL ((t₁, d₁) :: (t₂, d₂) :: rest) := by
        cases rest with | nil => trivial | cons f₃ _ =>
          refine ⟨fun h => ?_, h3d⟩
          rcases h with ⟨hl1, hl2, _, h12, _, _⟩
          cases t₁ <;> cases t₂ <;> first | exact absurd rfl h12 | (simp [specL] at hl1 hl2)
      have hpp : ¬ (specL.word t₁ ++ specL.word t₂ ≠ specL.word t₂ ++ specL.word t₁ ∧
          gsIsProperPower ((specL.word t₁ ^ (specL.stride t₁ * d₁ + specL.offset t₁)) ++
            (specL.word t₂ ^ (specL.stride t₂ * d₂ + specL.offset t₂))) = true) := by
        rintro ⟨_, hp⟩
        rw [not_pp_pairL t₁ t₂ hne d₁ d₂] at hp; cases hp
      have hst1 : specL.stride t₁ = 1 := by cases t₁ <;> rfl
      exact ⟨⟨(fun h => by rw [hst1] at h; cases h), fun _ => hne, hm⟩,
        ⟨(fun h => by rw [hst1] at h; cases h), hs0⟩, h3, ⟨hpp, hnp⟩, h3n, ha⟩

private theorem valid_framesR : ∀ R : List (TokR × ℕ),
    checkWordStackWindows guardSpec.winOkR R = true →
    checkWordStackTail guardSpec.tailOkR R = true →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
      NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, _)], _, htail => by
      cases t with
      | R0 => cases htail
      | R001 => exact ⟨(fun h => by cases h), trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp [specR], by decide⟩⟩
      | R1 => exact ⟨(fun h => by cases h), trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp [specR], by decide⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, hwin, htail => by
      have hne : t₁ ≠ t₂ := by intro h; subst h; cases rest <;> cases t₁ <;> cases hwin
      have hpair : specR.word t₁ ++ specR.word t₂ ≠ specR.word t₂ ++ specR.word t₁ := by
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | decide
      have hwin_t : checkWordStackWindows guardSpec.winOkR ((t₂, d₂) :: rest) = true := by
        cases rest with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _).mp hwin |>.2
      obtain ⟨hm, hs0, htc, hnp, h3d, ha⟩ := valid_framesR ((t₂, d₂) :: rest) hwin_t htail
      have h3 : NoTripleCommute specR ((t₁, d₁) :: (t₂, d₂) :: rest) := by
        cases rest with | nil => trivial | cons _ _ => exact ⟨fun h => hpair h.1, htc⟩
      have h3n : No3DistinctNonPrimGe2 specR ((t₁, d₁) :: (t₂, d₂) :: rest) := by
        cases rest with | nil => trivial | cons f₃ _ =>
          refine ⟨fun h => ?_, h3d⟩
          rcases h with ⟨hl1, hl2, _, h12, _, _⟩
          cases t₁ <;> cases t₂ <;> first | exact absurd rfl h12 | (simp [specR] at hl1 hl2)
      have hpp : ¬ (specR.word t₁ ++ specR.word t₂ ≠ specR.word t₂ ++ specR.word t₁ ∧
          gsIsProperPower ((specR.word t₁ ^ (specR.stride t₁ * d₁ + specR.offset t₁)) ++
            (specR.word t₂ ^ (specR.stride t₂ * d₂ + specR.offset t₂))) = true) := by
        rintro ⟨_, hp⟩
        rw [not_pp_pairR t₁ t₂ hne d₁ d₂] at hp; cases hp
      have hst1 : specR.stride t₁ = 1 := by cases t₁ <;> rfl
      exact ⟨⟨(fun h => by rw [hst1] at h; cases h), fun _ => hne, hm⟩,
        ⟨(fun h => by rw [hst1] at h; cases h), hs0⟩, h3, ⟨hpp, hnp⟩, h3n, ha⟩

private def kmp001 (q : Fin 4) (b : Fin 2) : Fin 4 :=
  match q, b with
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 2 | 1, 1 => 0
  | 2, 0 => 2 | 2, 1 => 3
  | 3, _ => 3

private def kmp001Run (q : Fin 4) (bs : List (Fin 2)) : Fin 4 := bs.foldl kmp001 q
private theorem kmp001Run_append (q : Fin 4) (a b : List (Fin 2)) :
    kmp001Run q (a ++ b) = kmp001Run (kmp001Run q a) b := List.foldl_append
private theorem kmp001Run_sink (bs : List (Fin 2)) : kmp001Run 3 bs = 3 := by
  induction bs with | nil => rfl | cons b bs ih =>
    have hb : kmp001 3 b = 3 := by match b with | 0 | 1 => rfl
    simp only [kmp001Run, List.foldl_cons, hb]; exact ih
private theorem kmp001Run_not_infix {w : List (Fin 2)} (h : kmp001Run 0 w ≠ 3) :
    ¬ ([0, 0, 1] : List (Fin 2)) <:+: w := by
  intro ⟨p, s, heq⟩
  rw [← heq, kmp001Run_append, kmp001Run_append] at h
  have hhit : kmp001Run (kmp001Run 0 p) [0, 0, 1] = 3 := by
    match kmp001Run 0 p with | 0 | 1 | 2 | 3 => rfl
  rw [hhit, kmp001Run_sink] at h; exact h rfl
private theorem kmp001Run_zeros_ne3 (q : Fin 4) (k : ℕ) (hq : q ≠ 3) :
    kmp001Run q (([0] : List (Fin 2)) ^ (k + 1)) ≠ 3 := by
  induction k generalizing q with
  | zero => match q with | 0 | 1 | 2 => decide | 3 => exact absurd rfl hq
  | succ m ih =>
      rw [show ([0] : List (Fin 2)) ^ (m + 2) = [0] ++ ([0] : List (Fin 2)) ^ (m + 1) from rfl, kmp001Run_append]
      match q with | 0 => exact ih 1 (by decide) | 1 => exact ih 2 (by decide) | 2 => exact ih 2 (by decide) | 3 => exact absurd rfl hq
private theorem kmp001Run_ones (q : Fin 4) (k : ℕ) (hq : q = 0 ∨ q = 1) :
    kmp001Run q (([1] : List (Fin 2)) ^ (k + 1)) = 0 := by
  induction k generalizing q with
  | zero => rcases hq with rfl | rfl <;> rfl
  | succ m ih =>
      rw [show ([1] : List (Fin 2)) ^ (m + 2) = [1] ++ ([1] : List (Fin 2)) ^ (m + 1) from rfl, kmp001Run_append]
      rcases hq with rfl | rfl <;> exact ih 0 (Or.inl rfl)

private theorem kmp001_nonTwL : ∀ L : List (TokL × ℕ),
    PriorGuarded.validL (toPGPairsL L) = true → kmp001Run 0 (evalNonTw specL .L001 L) ≠ 3
  | [] => fun _ => by decide
  | (.L001, _) :: _ => fun _ => by change kmp001Run 0 [] ≠ 3; decide
  | (.L1, d) :: rest => fun hv => by
      have hv_rest : PriorGuarded.validL (toPGPairsL rest) = true := by
        cases rest with | nil => rfl | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | cases hv | exact hv
      change kmp001Run 0 (([1] : List (Fin 2)) ^ (1 * d + 1) ++ evalNonTw specL .L001 rest) ≠ 3
      rw [Nat.one_mul, kmp001Run_append, kmp001Run_ones 0 d (Or.inl rfl)]
      exact kmp001_nonTwL rest hv_rest
  | (.L0, d) :: rest => fun hv => by
      cases rest with
      | nil => cases hv
      | cons b bs =>
          rcases b with ⟨tb, db⟩
          cases tb with
          | L0 => cases hv
          | L001 =>
              change kmp001Run 0 (([0] : List (Fin 2)) ^ (1 * d + 1) ++ []) ≠ 3
              rw [Nat.one_mul, List.append_nil]; exact kmp001Run_zeros_ne3 0 d (by decide)
          | L1 =>
              have hpair := (Bool.and_eq_true _ _).mp hv
              have hd : d = 0 := of_decide_eq_true hpair.1
              subst hd
              change kmp001Run 0 ([0] ++ (([1] : List (Fin 2)) ^ (1 * db + 1) ++ evalNonTw specL .L001 bs)) ≠ 3
              rw [kmp001Run_append, show kmp001Run 0 [0] = 1 from rfl, kmp001Run_append,
                Nat.one_mul, kmp001Run_ones 1 db (Or.inr rfl)]
              have hvbs : PriorGuarded.validL (toPGPairsL bs) = true := by
                have hvb := hpair.2
                cases bs with | nil => rfl | cons c _ => rcases c with ⟨tc, _⟩; cases tc <;> first | cases hvb | exact hvb
              exact kmp001_nonTwL bs hvbs

private theorem kmp001_nonTwR : ∀ R : List (TokR × ℕ),
    PriorGuarded.validR (toPGPairsR R) = true → kmp001Run 0 (evalNonTw specR .R001 R) ≠ 3
  | [] => fun _ => by decide
  | (.R001, _) :: _ => fun _ => by change kmp001Run 0 [] ≠ 3; decide
  | (.R1, d) :: rest => fun hv => by
      have hv_rest : PriorGuarded.validR (toPGPairsR rest) = true := by
        cases rest with | nil => rfl | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | cases hv | exact hv
      change kmp001Run 0 (([1] : List (Fin 2)) ^ (1 * d + 1) ++ evalNonTw specR .R001 rest) ≠ 3
      rw [Nat.one_mul, kmp001Run_append, kmp001Run_ones 0 d (Or.inl rfl)]
      exact kmp001_nonTwR rest hv_rest
  | (.R0, d) :: rest => fun hv => by
      cases rest with
      | nil => cases hv
      | cons b bs =>
          rcases b with ⟨tb, db⟩
          cases tb with
          | R0 => cases hv
          | R001 =>
              change kmp001Run 0 (([0] : List (Fin 2)) ^ (1 * d + 1) ++ []) ≠ 3
              rw [Nat.one_mul, List.append_nil]; exact kmp001Run_zeros_ne3 0 d (by decide)
          | R1 =>
              have hpair := (Bool.and_eq_true _ _).mp hv
              have hd : d = 0 := of_decide_eq_true hpair.1
              subst hd
              change kmp001Run 0 ([0] ++ (([1] : List (Fin 2)) ^ (1 * db + 1) ++ evalNonTw specR .R001 bs)) ≠ 3
              rw [kmp001Run_append, show kmp001Run 0 [0] = 1 from rfl, kmp001Run_append,
                Nat.one_mul, kmp001Run_ones 1 db (Or.inr rfl)]
              have hvbs : PriorGuarded.validR (toPGPairsR bs) = true := by
                have hvb := hpair.2
                cases bs with | nil => rfl | cons c _ => rcases c with ⟨tc, _⟩; cases tc <;> first | cases hvb | exact hvb
              exact kmp001_nonTwR bs hvbs

private theorem coalesced_L : ∀ L : List (TokL × ℕ),
    PriorGuarded.validL (toPGPairsL L) = true → GuardedCoalescedWord specL .L001 L
  | [], _ => trivial
  | f :: rest, hv => by
      have hv_rest : PriorGuarded.validL (toPGPairsL rest) = true := by
        cases rest with | nil => rfl | cons b _ =>
          rcases f with ⟨tf, _⟩; rcases b with ⟨tb, _⟩
          cases tf <;> cases tb <;> first | cases hv | exact hv | exact (Bool.and_eq_true _ _).mp hv |>.2
      exact ⟨not_infix_of_prefix (takeNonTw_prefix_eval specL .L001 (f :: rest) _)
        (not_infix_double_of (kmp001Run_not_infix (kmp001_nonTwL (f :: rest) hv))),
        coalesced_L rest hv_rest⟩

private theorem coalesced_R : ∀ R : List (TokR × ℕ),
    PriorGuarded.validR (toPGPairsR R) = true → GuardedCoalescedWord specR .R001 R
  | [], _ => trivial
  | f :: rest, hv => by
      have hv_rest : PriorGuarded.validR (toPGPairsR rest) = true := by
        cases rest with | nil => rfl | cons b _ =>
          rcases f with ⟨tf, _⟩; rcases b with ⟨tb, _⟩
          cases tf <;> cases tb <;> first | cases hv | exact hv | exact (Bool.and_eq_true _ _).mp hv |>.2
      exact ⟨not_infix_of_prefix (takeNonTw_prefix_eval specR .R001 (f :: rest) _)
        (not_infix_double_of (kmp001Run_not_infix (kmp001_nonTwR (f :: rest) hv))),
        coalesced_R rest hv_rest⟩

-- Section 4: `HalfUpdate` Bridge & Direct Inductive Sweep (Check 8m)
private theorem guardedFrameBitLen_L_eq (f : TokL × ℕ) :
    guardedFrameBitLen specL f = recordBitLen PriorGuarded.specL (toPGTokL f.1, f.2) := by
  rcases f with ⟨t, d⟩
  cases t <;> simp [guardedFrameBitLen, recordBitLen, evalCounterRecord, specL, PriorGuarded.specL, toPGTokL, list_pow_len]
private theorem guardedFrameBitLen_R_eq (f : TokR × ℕ) :
    guardedFrameBitLen specR f = recordBitLen PriorGuarded.specR (toPGTokR f.1, f.2) := by
  rcases f with ⟨t, d⟩
  cases t <;> simp [guardedFrameBitLen, recordBitLen, evalCounterRecord, specR, PriorGuarded.specR, toPGTokR, list_pow_len]
private theorem guardedStackBitLen_L_eq (L : List (TokL × ℕ)) :
    guardedStackBitLen specL L = stackRecordBitLen PriorGuarded.specL (toPGPairsL L) := by
  induction L with | nil => rfl | cons f ps ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsL, guardedFrameBitLen_L_eq, ih]
private theorem guardedStackBitLen_R_eq (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R = stackRecordBitLen PriorGuarded.specR (toPGPairsR R) := by
  induction R with | nil => rfl | cons f ps ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, stackRecordBitLen, toPGPairsR, guardedFrameBitLen_R_eq, ih]

private theorem halfUpdate_L_of_prior {L L' : List (TokL × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specL (toPGPairsL L) (toPGPairsL L') rd wr peel) :
    HalfUpdate specL L L' rd wr peel := by
  rcases h with ⟨u, v, rest, hu, hv, hlu, hlv, hp⟩ | ⟨u, v, t, d₁, d₂, rest, hu, hv, hst, hlu, hlv, hp⟩
  · refine Or.inl ⟨ofPGPairsL u, ofPGPairsL v, ofPGPairsL rest, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsL hu; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · have h1 := congrArg ofPGPairsL hv; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; exact hlu
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; exact hlv
  · refine Or.inr ⟨ofPGPairsL u, ofPGPairsL v, ofPGTokL t, d₁, d₂, ofPGPairsL rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsL hu; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · have h1 := congrArg ofPGPairsL hv; rw [of_toPGPairsL] at h1; simpa [ofPGPairsL, List.map_append] using h1
    · cases t <;> rfl
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; cases t <;> simpa [ofPGTokL, specL, PriorGuarded.specL] using hlu
    · rw [guardedStackBitLen_L_eq, to_ofPGPairsL]; cases t <;> simpa [ofPGTokL, specL, PriorGuarded.specL] using hlv

private theorem halfUpdate_R_of_prior {R R' : List (TokR × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : CounterHalfUpdate PriorGuarded.specR (toPGPairsR R) (toPGPairsR R') rd wr peel) :
    HalfUpdate specR R R' rd wr peel := by
  rcases h with ⟨u, v, rest, hu, hv, hlu, hlv, hp⟩ | ⟨u, v, t, d₁, d₂, rest, hu, hv, hst, hlu, hlv, hp⟩
  · refine Or.inl ⟨ofPGPairsR u, ofPGPairsR v, ofPGPairsR rest, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsR hu; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · have h1 := congrArg ofPGPairsR hv; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; exact hlu
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; exact hlv
  · refine Or.inr ⟨ofPGPairsR u, ofPGPairsR v, ofPGTokR t, d₁, d₂, ofPGPairsR rest, ?_, ?_, ?_, ?_, ?_, hp⟩
    · have h1 := congrArg ofPGPairsR hu; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · have h1 := congrArg ofPGPairsR hv; rw [of_toPGPairsR] at h1; simpa [ofPGPairsR, List.map_append] using h1
    · cases t <;> rfl
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; cases t <;> simpa [ofPGTokR, specR, PriorGuarded.specR] using hlu
    · rw [guardedStackBitLen_R_eq, to_ofPGPairsR]; cases t <;> simpa [ofPGTokR, specR, PriorGuarded.specR] using hlv

private theorem local_step_mER_R001 (d : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{4}}> (([0, 0, 1] : List (Fin 2)) ^ (d + 1) +> R)) (3 * (d + 1)) =
      some ((([0, 0, 1] : List (Fin 2)) ^ (d + 1) +> L) {{4}}> R) := by
  have h1 : ∀ l r : ListBlank (Fin 2),
      multiStep target_tm (l {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) 3 =
        some (((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) {{4}}> r) := by
    intro l r
    simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have hloop : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      multiStep target_tm (l {{4}}> (([0, 0, 1] : List (Fin 2)) ^ k +> r)) (3 * k) =
        some ((([0, 0, 1] : List (Fin 2)) ^ k +> l) {{4}}> r) := by
    intro k
    induction k with
    | zero => intro l r; rfl
    | succ k ih =>
        intro l r
        have hstep := h1 l (([0, 0, 1] : List (Fin 2)) ^ k +> r)
        have htail := ih ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) r
        have hcomb := ms_add hstep htail
        have hl : ([0, 0, 1] : List (Fin 2)) ^ k +> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> l))) =
            ([0, 0, 1] : List (Fin 2)) ^ (k + 1) +> l := by
          have : ([0, 0, 1] : List (Fin 2)) ^ k ++ [0, 0, 1] = ([0, 0, 1] : List (Fin 2)) ^ (k + 1) := by
            rw [show ([0, 0, 1] : List (Fin 2)) ^ k ++ [0, 0, 1] = ([0, 0, 1] : List (Fin 2)) ^ k ++ ([0, 0, 1] : List (Fin 2)) ^ 1 from rfl,
              ← list_pow_add']
          simpa [append_assoc_lb] using congrArg (· +> l) this
        rw [show 3 + 3 * k = 3 * (k + 1) by omega, hl] at hcomb
        exact hcomb
  exact hloop (d + 1) L R

private theorem cushionL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L =
      glcEffCushionLen (PriorGuarded.modePfxL (toPGMode m)) (toPGPairsL L) := by
  cases m <;> cases L <;> rfl

private theorem cushionR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R =
      glcEffCushionLen (PriorGuarded.modePfxR (toPGMode m)) (toPGPairsR R) := by
  cases m <;> cases R <;> rfl

private theorem step_sound_bridge
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  have hv_pg : PriorGuarded.sys.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  have hs_pg : PriorGuarded.sys.stepMacro (toGLC s) = some (toGLC s') := by
    unfold stepStack at hs
    cases h : PriorGuarded.stepMacro (toGLC s) with
    | none => rw [h] at hs; simp at hs
    | some g => rw [h] at hs; simp only [Option.map_some, Option.some.injEq] at hs; rw [← hs, to_ofGLC]; exact h
  obtain ⟨hv'_pg, n, hscp, hms⟩ := PriorGuarded.guarded_list_counter_step_sound (toGLC s) (toGLC s') hv_pg hs_pg
  have hm_eq : ∀ m, PriorGuarded.modeIsRight (toPGMode m) = modeIsRight m := fun m => by cases m <;> rfl
  refine ⟨(evalOneSidedValid_iff_prior s').mpr hv'_pg, n, ?_, ?_, ?_, ?_⟩
  · rcases hscp.1 with ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR, huL, huR, hrd, hwr, hnot, hsame, hpL, hpR⟩
    rw [cushionL_eq, cushionR_eq, cushionL_eq, cushionR_eq]
    simp only [PriorGuarded.sys, toGLC, hm_eq] at huL huR hnot hsame hpL hpR
    refine ⟨hn1, rdL, wrL, rdR, wrR, peelL, peelR, halfUpdate_L_of_prior huL, halfUpdate_R_of_prior huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hnot
    · intro heqm; have hs0 := hsame heqm
      cases hr : modeIsRight s.mode
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hs0 ⊢
        simpa [toPGPairsR, List.map_eq_nil_iff, guardedStackBitLen_R_eq] using hs0
      · simp only [hr, ↓reduceIte] at hs0 ⊢
        simpa [toPGPairsL, List.map_eq_nil_iff, guardedStackBitLen_L_eq] using hs0
    · intro hp; simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hpL hp
    · intro hp; simpa [guardedStackBitLen_L_eq, guardedStackBitLen_R_eq] using hpR hp
  · intro h1 h2
    obtain ⟨cp, hcp, hmv⟩ := hscp.2.1 (by simpa [toGLC, hm_eq] using h1) (by simpa [toGLC, hm_eq] using h2)
    refine ⟨cp, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hcp, ?_⟩
    rcases cp with ⟨q, T⟩; cases q with | none => cases hmv | some q' =>
      simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢; cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · intro h1 h2
    obtain ⟨cp, hcp, hmv⟩ := hscp.2.2 (by simpa [toGLC, hm_eq] using h1) (by simpa [toGLC, hm_eq] using h2)
    refine ⟨cp, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hcp, ?_⟩
    rcases cp with ⟨q, T⟩; cases q with | none => cases hmv | some q' =>
      simp only [glcStepMoveDir, target_tm_eq_grd] at hmv ⊢; cases hres : PriorGuarded.target_tm q' T.1 <;> simp_all [gsStepMoveDir]
  · simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms

private theorem one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  have hv_pg : PriorGuarded.sys.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hv
  have hh_pg : PriorGuarded.sys.stepMacro (toGLC s) = none := by
    unfold stepStack at hh; cases h : PriorGuarded.stepMacro (toGLC s) with | none => exact h | some _ => simp [h] at hh
  obtain ⟨k_h, cfg_h, hk, hms, hnone⟩ := PriorGuarded.guarded_list_counter_halt_sound (toGLC s) hv_pg hh_pg
  exact ⟨k_h, cfg_h, hk, by simpa [target_tm_eq_grd, evalStackCfg_eq_prior] using hms, by simpa [target_tm_eq_grd] using hnone⟩

theorem one_sided_word_stack_step_sound
    (s s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  have ⟨hv', n, hj, hdL, hdR, hms⟩ := step_sound_bridge s s' hv hs
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR | mBL | mDL => exact ⟨hv', n, hj, hdL, hdR, hms⟩
  | mER =>
      cases R with
      | nil => exact ⟨hv', n, hj, hdL, hdR, hms⟩
      | cons f Rs =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 | R1 => exact ⟨hv', n, hj, hdL, hdR, hms⟩
          | R001 =>
              have hs' : s' = ⟨.mER, ofPGPairsL (PriorGuarded.push001L d (toPGPairsL L)), Rs⟩ := by
                change some ⟨.mER, ofPGPairsL (PriorGuarded.push001L d (toPGPairsL L)), ofPGPairsR (toPGPairsR Rs)⟩ = some s' at hs
                rw [of_toPGPairsR] at hs; injection hs with h; exact h.symm
              subst hs'
              set L' := ofPGPairsL (PriorGuarded.push001L d (toPGPairsL L))
              have hpushL : encGuardedHalf specL L' = ([0, 0, 1] : List (Fin 2)) ^ (d + 1) +> encGuardedHalf specL L := by
                cases L with
                | nil => change encGuardedHalf specL [(.L001, d)] = ([0, 0, 1] : List (Fin 2)) ^ (d + 1) +> default; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
                | cons g Ls =>
                    rcases g with ⟨tg, dg⟩; cases tg with
                    | L001 =>
                        have hsub : L' = (.L001, dg + d + 1) :: Ls := by
                          change (.L001, dg + d + 1) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                        rw [hsub]; simp only [encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul]
                        rw [show dg + d + 1 + 1 = (d + 1) + (dg + 1) by omega, list_pow_add', append_assoc_lb]
                    | L0 =>
                        have hsub : L' = (.L001, d) :: (.L0, dg) :: Ls := by
                          change (.L001, d) :: (.L0, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                        rw [hsub]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
                    | L1 =>
                        have hsub : L' = (.L001, d) :: (.L1, dg) :: Ls := by
                          change (.L001, d) :: (.L1, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                        rw [hsub]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
              have hloc : (evalStackCfg ⟨.mER, L, (.R001, d) :: Rs⟩) [target_tm]⊢^{3 * (d + 1)} evalStackCfg ⟨.mER, L', Rs⟩ := by
                simpa [evalStackCfg, hpushL, encGuardedHalf_nil, encGuardedHalf_cons, specR] using
                  local_step_mER_R001 d (encGuardedHalf specL L) (encGuardedHalf specR Rs)
              have huL : HalfUpdate specL L L' 0 (3 * (d + 1)) false ∧
                  guardedStackBitLen specL L' = guardedStackBitLen specL L + 3 * (d + 1) := by
                cases L with
                | nil =>
                    have hsub : L' = [(.L001, d)] := rfl
                    refine ⟨Or.inl ⟨[], [(.L001, d)], [], rfl, hsub, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                      by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]⟩
                | cons g Ls => rcases g with ⟨tg, dg⟩; cases tg with
                  | L001 =>
                      have hsub : L' = (.L001, dg + d + 1) :: Ls := by
                        change (.L001, dg + d + 1) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                      refine ⟨Or.inr ⟨[], [], .L001, dg, dg + d + 1, Ls, rfl, hsub, by decide,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
                        by simp [show ¬(dg + d + 1 < dg) by omega]⟩, ?_⟩
                      rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  | L0 =>
                      have hsub : L' = (.L001, d) :: (.L0, dg) :: Ls := by
                        change (.L001, d) :: (.L0, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                      refine ⟨Or.inl ⟨[], [(.L001, d)], (.L0, dg) :: Ls, rfl, hsub, rfl,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                        by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                  | L1 =>
                      have hsub : L' = (.L001, d) :: (.L1, dg) :: Ls := by
                        change (.L001, d) :: (.L1, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                      refine ⟨Or.inl ⟨[], [(.L001, d)], (.L1, dg) :: Ls, rfl, hsub, rfl,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                        by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
              have huR : HalfUpdate specR ((.R001, d) :: Rs) Rs (3 * (d + 1)) 0 false :=
                Or.inl ⟨[(.R001, d)], [], Rs, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩
              have hj' : UnifiedJBLU specL specR true true 0 0 0 0 L L' ((.R001, d) :: Rs) Rs (3 * (d + 1)) :=
                ⟨by omega, 0, 3 * (d + 1), 3 * (d + 1), 0, false, false, huL.1, huR,
                  by omega, by omega, by simp, fun _ => ⟨Or.inr (by omega), rfl⟩, by simp, by simp⟩
              exact ⟨hv', 3 * (d + 1),
                by simpa [modeIsRight, modePfxL, modePfxR, specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons] using hj',
                (fun _ h => by cases h), (fun h => by cases h), hloc⟩

-- Section 5: Depth, Sweep & Blank-Orbit Witnesses
private def altPairR : ℕ → List (TokR × ℕ)
  | 0 => []
  | n + 1 => (.R001, 0) :: (.R1, 0) :: altPairR n

private theorem validR_altPairR : ∀ n : ℕ, PriorGuarded.validR (toPGPairsR (altPairR n)) = true
  | 0 => rfl
  | n + 1 => by have ih := validR_altPairR n; cases n with | zero => rfl | succ _ => exact ih

private theorem len_altPairR : ∀ n : ℕ, (altPairR n).length = 2 * n
  | 0 => rfl | n + 1 => by simp [altPairR, len_altPairR n]; omega

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mER, [], altPairR D⟩
private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mER, [], [(.R001, D)]⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨?_, by simp [s_depth, len_altPairR]; omega⟩
  rw [evalOneSidedValid_eq_prior]
  cases D with
  | zero => decide
  | succ D' =>
      have hv : PriorGuarded.validR (toPGPairsR (altPairR (D' + 1))) = true := validR_altPairR (D' + 1)
      have hr : PriorGuarded.rKeyR (toPGPairsR (altPairR (D' + 1))) = 3 := rfl
      simp only [PriorGuarded.validState, toGLC, s_depth, toPGMode, toPGPairsL, List.map_nil,
        PriorGuarded.validL, hv, hr, PriorGuarded.dfaFoldL]
      decide

private theorem s_sweep_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_sweep D) = true ∧
    ∃ s' n, stepStack (s_sweep D) = some s' ∧ D + 1 ≤ n ∧
      UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
        (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
      (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.left) ∧
      (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.right) ∧
      ((evalStackCfg (s_sweep D)) [target_tm]⊢^{n} evalStackCfg s') ∧
      ((∃ u pfx rest, (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧ D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
       (∃ u pfx rest, (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧ D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨by rw [evalOneSidedValid_eq_prior]; simp [PriorGuarded.validState, toGLC, s_sweep, toPGMode, toPGPairsL, toPGPairsR, toPGTokR, PriorGuarded.validL, PriorGuarded.validR, PriorGuarded.rKeyR, PriorGuarded.dfaFoldL]; rfl,
    ⟨.mER, [(.L001, D)], []⟩, 3 * (D + 1), rfl, by omega, ?_, (fun _ h => by cases h), (fun h => by cases h), ?_, ?_⟩
  · have hj : UnifiedJBLU specL specR true true 0 0 0 0 [] [(.L001, D)] [(.R001, D)] [] (3 * (D + 1)) :=
      ⟨by omega, 0, 3 * (D + 1), 3 * (D + 1), 0, false, false,
        Or.inl ⟨[], [(.L001, D)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
        Or.inl ⟨[(.R001, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩,
        by omega, by omega, by simp, fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]), rfl⟩,
        by simp, by simp⟩
    simpa [s_sweep, modeIsRight, modePfxL, modePfxR, specL, specR, gsEffCushionLen, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons] using hj
  · simpa [s_sweep, evalStackCfg, encGuardedHalf_nil, encGuardedHalf_cons, specL, specR] using local_step_mER_R001 D default default
  · exact Or.inr ⟨[(.R001, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩

theorem init_reaches_one_sided_word_stack_system : (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  have h := PriorGuarded.init_reaches_guarded_list_counter_system
  have hs₀ : PriorGuarded.evalListCounterCfg PriorGuarded.sys.start = evalStackCfg s₀ := by
    rw [evalStackCfg_eq_prior]; rfl
  rwa [← target_tm_eq_grd, hs₀] at h

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have ⟨s1, hs1, hp1⟩ := checkOrbitAt_exists stepStack s₀ 29
    (fun s => decide (guardedTotalBitLen specL specR s == 12) && decide (2 ≤ s.L.length + s.R.length)) (by decide +kernel)
  have ⟨s2, hs2, hp2⟩ := checkOrbitAt_exists stepStack s₀ 100
    (fun s => decide (24 ≤ guardedTotalBitLen specL specR s)) (by decide +kernel)
  have h1 := (Bool.and_eq_true _ _).mp hp1
  have hb1 : guardedTotalBitLen specL specR s1 = 12 := by simpa [beq_iff_eq] using of_decide_eq_true h1.1
  have hb2 : 24 ≤ guardedTotalBitLen specL specR s2 := of_decide_eq_true hp2
  exact ⟨29, 100, s1, s2, by omega, by omega, by omega, hs1, hs2, by omega, by omega, of_decide_eq_true h1.2⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec.dfa.side with
       | .leftSide => 2 ≤ s_nd1.L.length ∧ 12 ≤ guardedStackBitLen specL s_nd1.L ∧
           guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide => 2 ≤ s_nd1.R.length ∧ 12 ≤ guardedStackBitLen specR s_nd1.R ∧
           guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  have ⟨s1, hs1, hp1⟩ := checkOrbitAt_exists stepStack s₀ 50
    (fun s => decide (2 ≤ s.L.length) && decide (guardedStackBitLen specL s.L == 13)) (by decide +kernel)
  have ⟨s2, hs2, hp2⟩ := checkOrbitAt_exists stepStack s₀ 179
    (fun s => decide (25 ≤ guardedStackBitLen specL s.L)) (by decide +kernel)
  have h1 := (Bool.and_eq_true _ _).mp hp1
  have he1 : guardedStackBitLen specL s1.L = 13 := by simpa [beq_iff_eq] using of_decide_eq_true h1.2
  have he2 : 25 ≤ guardedStackBitLen specL s2.L := of_decide_eq_true hp2
  exact ⟨50, 179, s1, s2, by omega, by omega, by omega, hs1, hs2, of_decide_eq_true h1.1, by omega, by omega⟩

private theorem orbit_word_sweep_L :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧ iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L001, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 63
    (fun s => match s.L, stepStack s with
      | (.L001, d) :: rest, some s' => decide (3 ≤ d) && decide (s'.L == rest)
      | _, _ => false) (by decide +kernel)
  cases hL : s.L with
  | nil => rw [hL] at hp; cases hp
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | L0 | L1 => rw [hL] at hp; cases hp
      | L001 =>
          cases hst : stepStack s with
          | none => rw [hL, hst] at hp; cases hp
          | some s' =>
              rw [hL, hst] at hp
              have h1 := (Bool.and_eq_true _ _).mp hp
              have hpop : s'.L = rest := by simpa [beq_iff_eq] using of_decide_eq_true h1.2
              exact ⟨63, s, s', by omega, hs, hst, d, rest, hL, of_decide_eq_true h1.1, by simp [PopsTop, hL, hpop]⟩

private theorem orbit_word_sweep_R :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧ iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R001, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 59
    (fun s => match s.R, stepStack s with
      | (.R001, d) :: rest, some s' => decide (3 ≤ d) && decide (s'.R == rest)
      | _, _ => false) (by decide +kernel)
  cases hR : s.R with
  | nil => rw [hR] at hp; cases hp
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | R0 | R1 => rw [hR] at hp; cases hp
      | R001 =>
          cases hst : stepStack s with
          | none => rw [hR, hst] at hp; cases hp
          | some s' =>
              rw [hR, hst] at hp
              have h1 := (Bool.and_eq_true _ _).mp hp
              have hpop : s'.R = rest := by simpa [beq_iff_eq] using of_decide_eq_true h1.2
              exact ⟨59, s, s', by omega, hs, hst, d, rest, hR, of_decide_eq_true h1.1, by simp [PopsTop, hR, hpop]⟩

private theorem modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m
  | .mBL => ⟨0, s₀, by omega, rfl, rfl⟩
  | .mER => by
      have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 1 (fun s => s.mode == .mER) (by decide +kernel)
      exact ⟨1, s, by omega, hs, beq_iff_eq.mp hp⟩
  | .mAR => by
      have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 2 (fun s => s.mode == .mAR) (by decide +kernel)
      exact ⟨2, s, by omega, hs, beq_iff_eq.mp hp⟩
  | .mDL => by
      have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 5 (fun s => s.mode == .mDL) (by decide +kernel)
      exact ⟨5, s, by omega, hs, beq_iff_eq.mp hp⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)
theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 15, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L001, .R001,
    by decide,
    by decide, by decide,
    (fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> first | rfl | cases h),
    (fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> first | rfl | cases h),
    ⟨[.mAR, .mBL, .mDL, .mER], by decide, by decide, by decide, fun m => by cases m <;> simp⟩,
    ⟨[.L001, .L0, .L1], [.R001, .R0, .R1], by decide, by decide,
      by decide, by decide, by decide, by decide, by decide,
      (fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ => by decide, fun h => by first | exact ⟨0, by decide, 1, by decide, by decide⟩ | (simp [specL] at h)⟩),
      (fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ => by decide, fun h => by first | exact ⟨0, by decide, 1, by decide, by decide⟩ | (simp [specR] at h)⟩)⟩,
    fun m => by
      cases m with
      | mAR => exact ⟨0, [1], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L R => rfl⟩)⟩
      | mBL => exact ⟨1, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun L R => rfl⟩⟩
      | mDL => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun L R => rfl⟩⟩
      | mER => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L R => rfl⟩)⟩,
    fun s₁ s₂ h₁ h₂ heq => by
      apply toGLC_inj
      exact PriorGuarded.evalListCounterCfg_inj (toGLC s₁) (toGLC s₂)
        ((evalOneSidedValid_iff_prior s₁).mp h₁)
        ((evalOneSidedValid_iff_prior s₂).mp h₂)
        (by simpa [evalStackCfg_eq_prior] using heq),
    fun _ => Iff.rfl,
    fun s hv => by
      have hp := (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec s).mp hv
      have fL := valid_framesL s.L hp.2.2.1 hp.2.2.2.2.1
      have fR := valid_framesR s.R hp.2.2.2.1 hp.2.2.2.2.2.1
      exact ⟨fL.1, fR.1, fL.2.1, fR.2.1, fL.2.2.1, fR.2.2.1, fL.2.2.2.1, fR.2.2.2.1, fL.2.2.2.2.1, fR.2.2.2.2.1, fL.2.2.2.2.2, fR.2.2.2.2.2⟩,
    audit_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, fun s hv => by
      have hp := (evalOneSidedValid_iff_prior s).mp hv
      simp only [PriorGuarded.validState, toGLC, Bool.and_eq_true] at hp
      exact coalesced_L s.L hp.1.1⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩, fun s hv => by
      have hp := (evalOneSidedValid_iff_prior s).mp hv
      simp only [PriorGuarded.validState, toGLC, Bool.and_eq_true] at hp
      exact coalesced_R s.R hp.1.2⟩,
    ⟨2, fun s _ => by rcases s with ⟨m, _, _⟩; cases m <;> simp [evalStackCfg]⟩,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    ⟨s_depth, s_depth_sound⟩,
    ⟨s_sweep, s_sweep_sound⟩,
    ⟨s₀, by decide, by decide, init_reaches_one_sided_word_stack_system,
      orbit_growth_witness, orbit_nd_growth_witness,
      orbit_word_sweep_L, orbit_word_sweep_R, modes_visited⟩⟩

end BusyBeaver.M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD
