/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD.PriorGuarded

/-!
# Busy Beaver Machine `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

inductive StackMode
  | mAR
  | mCL
  deriving DecidableEq, Repr

inductive TokL
  | LV
  | L01
  | L1
  | L0
  deriving DecidableEq, Repr

inductive TokR
  | RW
  | R1
  | R0
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .LV => [0, 1, 0, 1, 1, 1, 1]
    | .L01 => [0, 1]
    | .L1 => [1]
    | .L0 => [0]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .RW => [0, 0, 1, 1, 1, 1, 1]
    | .R1 => [1]
    | .R0 => [0]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAR => true
  | .mCL => false

def modePfxL : StackMode → List (Fin 2)
  | .mAR => [1, 1]
  | .mCL => []

def modePfxR : StackMode → List (Fin 2) := fun _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => (([1, 1] : List (Fin 2)) +> encGuardedHalf specL s.L) {{0}}> encGuardedHalf specR s.R
  | .mCL => encGuardedHalf specL s.L <{{2}} encGuardedHalf specR s.R

def toPGMode : StackMode → PriorGuarded.ListCounterMode | .mAR => .mAR | .mCL => .mCL
def ofPGMode : PriorGuarded.ListCounterMode → StackMode | .mAR => .mAR | .mCL => .mCL
def toPGTokL : TokL → PriorGuarded.TokL | .LV => .LV | .L01 => .L01 | .L1 => .L1 | .L0 => .L0
def ofPGTokL : PriorGuarded.TokL → TokL | .LV => .LV | .L01 => .L01 | .L1 => .L1 | .L0 => .L0
def toPGTokR : TokR → PriorGuarded.TokR | .RW => .RW | .R1 => .R1 | .R0 => .R0
def ofPGTokR : PriorGuarded.TokR → TokR | .RW => .RW | .R1 => .R1 | .R0 => .R0

def toPGPairsL (L : List (TokL × ℕ)) : List (PriorGuarded.TokL × ℕ) := L.map fun p => (toPGTokL p.1, p.2)
def ofPGPairsL (L : List (PriorGuarded.TokL × ℕ)) : List (TokL × ℕ) := L.map fun p => (ofPGTokL p.1, p.2)
def toPGPairsR (R : List (TokR × ℕ)) : List (PriorGuarded.TokR × ℕ) := R.map fun p => (toPGTokR p.1, p.2)
def ofPGPairsR (R : List (PriorGuarded.TokR × ℕ)) : List (TokR × ℕ) := R.map fun p => (ofPGTokR p.1, p.2)

def toGLC (s : GuardedStackState StackMode TokL TokR) :
    GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR :=
  ⟨toPGMode s.mode, toPGPairsL s.L, toPGPairsR s.R⟩
def ofGLC (g : GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR) :
    GuardedStackState StackMode TokL TokR :=
  ⟨ofPGMode g.mode, ofPGPairsL g.L, ofPGPairsR g.R⟩

def lKeyStepTag (f : TokL × WordStackCountTag) (x : ℕ) : ℕ :=
  match f.1 with
  | .LV => 18
  | .L01 => PriorGuarded.keyPush01n f.2.1.val x
  | .L1 => PriorGuarded.keyPush1n f.2.1.val x
  | .L0 => PriorGuarded.keyPush0n f.2.1.val x

def lKeyTag (td : List (TokL × WordStackCountTag)) (hasMore : Bool) : ℕ :=
  td.foldr lKeyStepTag (if hasMore then 1 else 0)

def toFin41 (n : ℕ) : Fin 41 := ⟨n % 41, Nat.mod_lt n (by decide)⟩

def dfaSeed16 (m : StackMode) (td : List (TokL × WordStackCountTag)) (hasMore : Bool) : Fin 41 :=
  let k := lKeyTag td hasMore
  match m with
  | .mAR => toFin41 (PriorGuarded.rootADir k)
  | .mCL => toFin41 (PriorGuarded.rootCDir k)

def dfaStep16 (q : Fin 41) (f : TokR × WordStackCountTag) : Fin 41 :=
  let dv := f.2.1.val
  let q' := match f.1 with
    | .RW => if dv == 0 then PriorGuarded.dfaStepW q.val else PriorGuarded.dfaStepW (PriorGuarded.dfaStepW q.val)
    | .R0 => PriorGuarded.dfaStep0n dv q.val
    | .R1 =>
        if dv == 0 then PriorGuarded.dfaNxt1 q.val
        else if dv == 1 then PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 q.val)
        else if dv == 2 then PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 q.val))
        else if dv == 3 then PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 q.val)))
        else
          let q5 := PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 (PriorGuarded.dfaNxt1 q.val))))
          if f.2.2 then q5 else PriorGuarded.dfaNxt1 q5
  toFin41 q'

def dfaSpec16 : OneSidedWordStackDfa StackMode TokR TokL 40 where
  topDown := true
  seed := dfaSeed16
  step := dfaStep16
  acc := fun _ qEnd => PriorGuarded.dfaAcc qEnd.val

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 40 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL
    | (.LV, _), (.LV, _), _ => false
    | (.L01, _), (.L01, _), _ => false
    | (.L01, (d, _)), (.L1, (m, _)), _ => decide (d.val = 0 ∨ m.val < 2)
    | (.L1, _), (.L1, _), _ => false
    | (.L0, _), (.L0, _), _ => false
    | (.L0, _), (.L1, _), _ => false
    | _, _, _ => true
  winOkR
    | (.RW, _), (.RW, _), _ => false
    | (.R1, _), (.R1, _), _ => false
    | (.R0, _), (.R0, _), _ => false
    | (.R0, (d, _)), (.R1, (m, _)), _ => decide (d.val = 0 ∨ m.val < 4)
    | _, _, _ => true
  tailOkL | (.L0, _) => false | _ => true
  tailOkR | (.R0, _) => false | _ => true
  dfa := .rightSide dfaSpec16

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  (PriorGuarded.stepMacro (toGLC s)).map ofGLC

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.L1, 1)], []⟩

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- Section 2: `PriorGuarded` Equivalence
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

-- KMP 8-state DFA for `wRW = [0, 0, 1, 1, 1, 1, 1]` (accept state `7`)
private def kmpRW (q : Fin 8) (b : Fin 2) : Fin 8 :=
  match q, b with
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 2 | 1, 1 => 0
  | 2, 0 => 2 | 2, 1 => 3
  | 3, 0 => 1 | 3, 1 => 4
  | 4, 0 => 1 | 4, 1 => 5
  | 5, 0 => 1 | 5, 1 => 6
  | 6, 0 => 1 | 6, 1 => 7
  | 7, _ => 7

private def kmpRWRun (q : Fin 8) (bs : List (Fin 2)) : Fin 8 := bs.foldl kmpRW q
private theorem kmpRWRun_append (q : Fin 8) (a b : List (Fin 2)) :
    kmpRWRun q (a ++ b) = kmpRWRun (kmpRWRun q a) b := List.foldl_append
private theorem kmpRWRun_sink (bs : List (Fin 2)) : kmpRWRun 7 bs = 7 := by
  induction bs with | nil => rfl | cons b bs ih =>
    have hb : kmpRW 7 b = 7 := by match b with | 0 | 1 => rfl
    simp only [kmpRWRun, List.foldl_cons, hb]; exact ih
private theorem kmpRWRun_not_infix {w : List (Fin 2)} (h : kmpRWRun 0 w ≠ 7) :
    ¬ ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) <:+: w := by
  intro ⟨p, s, heq⟩
  rw [← heq, kmpRWRun_append, kmpRWRun_append] at h
  have hhit : kmpRWRun (kmpRWRun 0 p) [0, 0, 1, 1, 1, 1, 1] = 7 := by
    exact (by decide : ∀ x : Fin 8, kmpRWRun x [0, 0, 1, 1, 1, 1, 1] = 7) (kmpRWRun 0 p)
  rw [hhit, kmpRWRun_sink] at h; exact h rfl
private theorem kmpRWRun_zeros (q : Fin 8) (k : ℕ) (hq : q = 0 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) :
    kmpRWRun q (([0] : List (Fin 2)) ^ (k + 1)) = if k = 0 then 1 else 2 := by
  have h2 : ∀ n : ℕ, kmpRWRun 1 (([0] : List (Fin 2)) ^ (n + 1)) = 2 := by
    intro n; induction n with | zero => rfl | succ m ih =>
      rw [show ([0] : List (Fin 2)) ^ (m + 2) = [0] ++ ([0] : List (Fin 2)) ^ (m + 1) from rfl, kmpRWRun_append]
      have h2' : ∀ j : ℕ, kmpRWRun 2 (([0] : List (Fin 2)) ^ j) = 2 := by
        intro j; induction j with | zero => rfl | succ r ir =>
          rw [show ([0] : List (Fin 2)) ^ (r + 1) = [0] ++ ([0] : List (Fin 2)) ^ r from rfl, kmpRWRun_append]; exact ir
      exact h2' (m + 1)
  cases k with
  | zero => rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
  | succ m =>
      rw [show ([0] : List (Fin 2)) ^ (m + 2) = [0] ++ ([0] : List (Fin 2)) ^ (m + 1) from rfl, kmpRWRun_append]
      have hs : kmpRWRun q [0] = 1 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hs, h2 m]; rfl
private theorem kmpRWRun_ones01 (q : Fin 8) (k : ℕ) (hq : q = 0 ∨ q = 1) :
    kmpRWRun q (([1] : List (Fin 2)) ^ (k + 1)) = 0 := by
  induction k generalizing q with
  | zero => rcases hq with rfl | rfl <;> rfl
  | succ m ih =>
      rw [show ([1] : List (Fin 2)) ^ (m + 2) = [1] ++ ([1] : List (Fin 2)) ^ (m + 1) from rfl, kmpRWRun_append]
      rcases hq with rfl | rfl <;> exact ih 0 (Or.inl rfl)

-- KMP 8-state DFA for `wLV = [0, 1, 0, 1, 1, 1, 1]` (accept state `7`)
private def kmpLV (q : Fin 8) (b : Fin 2) : Fin 8 :=
  match q, b with
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 1 | 1, 1 => 2
  | 2, 0 => 3 | 2, 1 => 0
  | 3, 0 => 1 | 3, 1 => 4
  | 4, 0 => 3 | 4, 1 => 5
  | 5, 0 => 1 | 5, 1 => 6
  | 6, 0 => 1 | 6, 1 => 7
  | 7, _ => 7

private def kmpLVRun (q : Fin 8) (bs : List (Fin 2)) : Fin 8 := bs.foldl kmpLV q
private theorem kmpLVRun_append (q : Fin 8) (a b : List (Fin 2)) :
    kmpLVRun q (a ++ b) = kmpLVRun (kmpLVRun q a) b := List.foldl_append
private theorem kmpLVRun_sink (bs : List (Fin 2)) : kmpLVRun 7 bs = 7 := by
  induction bs with | nil => rfl | cons b bs ih =>
    have hb : kmpLV 7 b = 7 := by match b with | 0 | 1 => rfl
    simp only [kmpLVRun, List.foldl_cons, hb]; exact ih
private theorem kmpLVRun_not_infix {w : List (Fin 2)} (h : kmpLVRun 0 w ≠ 7) :
    ¬ ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) <:+: w := by
  intro ⟨p, s, heq⟩
  rw [← heq, kmpLVRun_append, kmpLVRun_append] at h
  have hhit : kmpLVRun (kmpLVRun 0 p) [0, 1, 0, 1, 1, 1, 1] = 7 := by
    exact (by decide : ∀ x : Fin 8, kmpLVRun x [0, 1, 0, 1, 1, 1, 1] = 7) (kmpLVRun 0 p)
  rw [hhit, kmpLVRun_sink] at h; exact h rfl
private theorem kmpLVRun_0 (q : Fin 8) (k : ℕ) (hq : q ≠ 7) :
    kmpLVRun q (([0] : List (Fin 2)) ^ (k + 1)) = 1 ∨
    kmpLVRun q (([0] : List (Fin 2)) ^ (k + 1)) = 3 := by
  cases k with
  | zero => match q with | 0 | 1 | 3 | 5 | 6 => exact Or.inl rfl | 2 | 4 => exact Or.inr rfl | 7 => exact absurd rfl hq
  | succ m =>
      have h1 : ∀ n (x : Fin 8), x = 1 ∨ x = 3 → kmpLVRun x (([0] : List (Fin 2)) ^ (n + 1)) = 1 := by
        intro n; induction n with
        | zero => intro x hx; rcases hx with rfl | rfl <;> rfl
        | succ r ir => intro x hx; rw [show ([0] : List (Fin 2)) ^ (r + 2) = [0] ++ ([0] : List (Fin 2)) ^ (r + 1) from rfl, kmpLVRun_append]
                       rcases hx with rfl | rfl <;> exact ir 1 (Or.inl rfl)
      rw [show ([0] : List (Fin 2)) ^ (m + 2) = [0] ++ ([0] : List (Fin 2)) ^ (m + 1) from rfl, kmpLVRun_append]
      exact Or.inl (h1 m _ (match q with | 0 | 1 | 3 | 5 | 6 => Or.inl rfl | 2 | 4 => Or.inr rfl | 7 => absurd rfl hq))
private theorem kmpLVRun_01 (q : Fin 8) (k : ℕ) (hq : q ≠ 7) :
    (k = 0 ∧ (q = 0 ∨ q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 6) → kmpLVRun q (([0, 1] : List (Fin 2)) ^ (k + 1)) = 2) ∧
    (kmpLVRun q (([0, 1] : List (Fin 2)) ^ (k + 1)) = 2 ∨ kmpLVRun q (([0, 1] : List (Fin 2)) ^ (k + 1)) = 4) := by
  induction k generalizing q with
  | zero =>
      constructor
      · intro ⟨_, h⟩; rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
      · match q with | 0 | 1 | 3 | 5 | 6 => exact Or.inl rfl | 2 | 4 => exact Or.inr rfl | 7 => exact absurd rfl hq
  | succ m ih =>
      constructor
      · intro h; cases h.1
      · rw [show ([0, 1] : List (Fin 2)) ^ (m + 2) = [0, 1] ++ ([0, 1] : List (Fin 2)) ^ (m + 1) from rfl, kmpLVRun_append]
        have hx : kmpLVRun q [0, 1] ≠ 7 := by match q with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide | 7 => exact absurd rfl hq
        exact (ih (kmpLVRun q [0, 1]) hx).2
private theorem kmpLVRun_1_02 (q : Fin 8) (k : ℕ) (hq : q = 0 ∨ q = 2) :
    kmpLVRun q (([1] : List (Fin 2)) ^ (k + 1)) = 0 := by
  induction k generalizing q with
  | zero => rcases hq with rfl | rfl <;> rfl
  | succ m ih =>
      rw [show ([1] : List (Fin 2)) ^ (m + 2) = [1] ++ ([1] : List (Fin 2)) ^ (m + 1) from rfl, kmpLVRun_append]
      rcases hq with rfl | rfl <;> exact ih 0 (Or.inl rfl)

private def keyPushBits : List Bool → ℕ → ℕ
  | [], x => x
  | b :: bs, x => if b then PriorGuarded.keyPush1 (keyPushBits bs x) else PriorGuarded.keyPush0 (keyPushBits bs x)

private theorem keyPush0_pos (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 31) :
    1 ≤ PriorGuarded.keyPush0 x ∧ PriorGuarded.keyPush0 x ≤ 31 := by
  have hf : ∀ y : Fin 31, 1 ≤ PriorGuarded.keyPush0 (y.val + 1) ∧ PriorGuarded.keyPush0 (y.val + 1) ≤ 31 := by decide
  simpa [show x - 1 + 1 = x by omega] using hf ⟨x - 1, by omega⟩

private theorem keyPush1_pos (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 31) :
    1 ≤ PriorGuarded.keyPush1 x ∧ PriorGuarded.keyPush1 x ≤ 31 := by
  have hf : ∀ y : Fin 31, 1 ≤ PriorGuarded.keyPush1 (y.val + 1) ∧ PriorGuarded.keyPush1 (y.val + 1) ≤ 31 := by decide
  simpa [show x - 1 + 1 = x by omega] using hf ⟨x - 1, by omega⟩

private theorem keyPushBits_pos (bs : List Bool) (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 31) :
    1 ≤ keyPushBits bs x ∧ keyPushBits bs x ≤ 31 := by
  induction bs with
  | nil => exact ⟨h1, h2⟩
  | cons b bs ih =>
      cases b with
      | false => exact keyPush0_pos _ ih.1 ih.2
      | true => exact keyPush1_pos _ ih.1 ih.2

private theorem keyPushBits_4_indep (b1 b2 b3 b4 : Bool) (x y : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 31) (hy1 : 1 ≤ y) (hy2 : y ≤ 31) :
    keyPushBits [b1, b2, b3, b4] x = keyPushBits [b1, b2, b3, b4] y := by
  have hf : ∀ a1 a2 a3 a4 : Bool, ∀ z : Fin 31,
      keyPushBits [a1, a2, a3, a4] (z.val + 1) = keyPushBits [a1, a2, a3, a4] 1 := by decide
  have c1 := hf b1 b2 b3 b4 ⟨x - 1, by omega⟩
  have c2 := hf b1 b2 b3 b4 ⟨y - 1, by omega⟩
  simp only [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] at c1 c2
  exact c1.trans c2.symm

private theorem keyPushBits_append (a b : List Bool) (x : ℕ) :
    keyPushBits (a ++ b) x = keyPushBits a (keyPushBits b x) := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.cons_append, keyPushBits, ih]

private theorem keyPushBits_ge4_indep (bs : List Bool) (hlen : 4 ≤ bs.length) (x y : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 31) (hy1 : 1 ≤ y) (hy2 : y ≤ 31) :
    keyPushBits bs x = keyPushBits bs y := by
  rcases bs with _ | ⟨b1, bs1⟩; · simp at hlen
  rcases bs1 with _ | ⟨b2, bs2⟩; · simp at hlen
  rcases bs2 with _ | ⟨b3, bs3⟩; · simp at hlen
  rcases bs3 with _ | ⟨b4, bs4⟩; · simp at hlen
  have h1 : keyPushBits (b1 :: b2 :: b3 :: b4 :: bs4) x =
      keyPushBits [b1, b2, b3, b4] (keyPushBits bs4 x) := keyPushBits_append [b1, b2, b3, b4] bs4 x
  have h2 : keyPushBits (b1 :: b2 :: b3 :: b4 :: bs4) y =
      keyPushBits [b1, b2, b3, b4] (keyPushBits bs4 y) := keyPushBits_append [b1, b2, b3, b4] bs4 y
  have px := keyPushBits_pos bs4 x hx1 hx2
  have py := keyPushBits_pos bs4 y hy1 hy2
  rw [h1, h2]
  exact keyPushBits_4_indep b1 b2 b3 b4 _ _ px.1 px.2 py.1 py.2

private theorem keyPush0_4_eq (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 31) :
    PriorGuarded.keyPush0 (PriorGuarded.keyPush0 (PriorGuarded.keyPush0 (PriorGuarded.keyPush0 x))) = 31 := by
  have hf : ∀ y : Fin 31, PriorGuarded.keyPush0 (PriorGuarded.keyPush0 (PriorGuarded.keyPush0 (PriorGuarded.keyPush0 (y.val + 1)))) = 31 := by decide
  simpa [show x - 1 + 1 = x by omega] using hf ⟨x - 1, by omega⟩

private theorem keyPush1_5_eq (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 31) :
    PriorGuarded.keyPush1 (PriorGuarded.keyPush1 (PriorGuarded.keyPush1 (PriorGuarded.keyPush1 (PriorGuarded.keyPush1 x)))) = 13 := by
  have hf : ∀ y : Fin 31, PriorGuarded.keyPush1 (PriorGuarded.keyPush1 (PriorGuarded.keyPush1 (PriorGuarded.keyPush1 (PriorGuarded.keyPush1 (y.val + 1))))) = 13 := by decide
  simpa [show x - 1 + 1 = x by omega] using hf ⟨x - 1, by omega⟩

private theorem keyPush01_3_eq (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 31) :
    keyPushBits [false, true, false, true, false, true] x = 18 := by
  have hf : ∀ y : Fin 31, keyPushBits [false, true, false, true, false, true] (y.val + 1) = 18 := by decide
  simpa [show x - 1 + 1 = x by omega] using hf ⟨x - 1, by omega⟩

private theorem dfaNxt0_lt (q : ℕ) : PriorGuarded.dfaNxt0 q < 41 := by
  by_cases h : q < 41
  · exact (by decide : ∀ i : Fin 41, PriorGuarded.dfaNxt0 i.val < 41) ⟨q, h⟩
  · have hq : ∃ m, q = m + 41 := ⟨q - 41, by omega⟩; rcases hq with ⟨m, rfl⟩
    cases m <;> simp [PriorGuarded.dfaNxt0]

private theorem dfaNxt1_lt (q : ℕ) : PriorGuarded.dfaNxt1 q < 41 := by
  by_cases h : q < 41
  · exact (by decide : ∀ i : Fin 41, PriorGuarded.dfaNxt1 i.val < 41) ⟨q, h⟩
  · have hq : ∃ m, q = m + 41 := ⟨q - 41, by omega⟩; rcases hq with ⟨m, rfl⟩
    cases m <;> simp [PriorGuarded.dfaNxt1]

private theorem dfaStepW_lt (q : ℕ) : PriorGuarded.dfaStepW q < 41 := by
  by_cases h : q < 41
  · exact (by decide : ∀ i : Fin 41, PriorGuarded.dfaStepW i.val < 41) ⟨q, h⟩
  · have hq : ∃ m, q = m + 41 := ⟨q - 41, by omega⟩; rcases hq with ⟨m, rfl⟩
    cases m <;> simp [PriorGuarded.dfaStepW]

private theorem rootADir_lt (k : ℕ) : PriorGuarded.rootADir k < 41 := by
  by_cases h : k < 32
  · exact (by decide : ∀ i : Fin 32, PriorGuarded.rootADir i.val < 41) ⟨k, h⟩
  · have hk : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩; rcases hk with ⟨m, rfl⟩
    cases m <;> simp [PriorGuarded.rootADir]

private theorem rootCDir_lt (k : ℕ) : PriorGuarded.rootCDir k < 41 := by
  by_cases h : k < 32
  · exact (by decide : ∀ i : Fin 32, PriorGuarded.rootCDir i.val < 41) ⟨k, h⟩
  · have hk : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩; rcases hk with ⟨m, rfl⟩
    cases m <;> simp [PriorGuarded.rootCDir]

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

private theorem min_eq0_or_lt2 (d m : ℕ) :
    decide (min d 4 = 0 ∨ min m 4 < 2) = decide (d = 0 ∨ m < 2) := by
  apply decide_eq_decide.mpr; omega

private theorem min_eq0_or_lt4 (d m : ℕ) :
    decide (min d 4 = 0 ∨ min m 4 < 4) = decide (d = 0 ∨ m < 4) := by
  apply decide_eq_decide.mpr; omega

private theorem checkWinTailL_eq : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows guardSpec.winOkL L && checkWordStackTail guardSpec.tailOkL L) =
      PriorGuarded.validL (toPGPairsL L)
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailL_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;> first | rfl | (simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount, toPGPairsL, toPGTokL, List.map_cons, List.map_nil, PriorGuarded.validL, min_eq0_or_lt2]; try rfl)
      | cons _ _ =>
          cases t₁ with
          | LV => cases t₂ with | LV => rfl | L01 | L1 | L0 => exact ih
          | L1 => cases t₂ with | L1 => rfl | LV | L01 | L0 => exact ih
          | L0 => cases t₂ with | L0 | L1 => rfl | LV | L01 => exact ih
          | L01 =>
              cases t₂ with
              | L01 => rfl
              | LV | L0 => exact ih
              | L1 =>
                  dsimp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount, toPGPairsL, toPGTokL, List.map_cons, PriorGuarded.validL]
                  rw [Bool.and_assoc, min_eq0_or_lt2]; exact congrArg (decide (d₁ = 0 ∨ d₂ < 2) && ·) ih

private theorem checkWinTailR_eq : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows guardSpec.winOkR R && checkWordStackTail guardSpec.tailOkR R) =
      PriorGuarded.validR (toPGPairsR R)
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: rest)
      cases rest with
      | nil =>
          cases t₁ <;> cases t₂ <;> first | rfl | (simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount, toPGPairsR, toPGTokR, List.map_cons, List.map_nil, PriorGuarded.validR, min_eq0_or_lt4]; try rfl)
      | cons _ _ =>
          cases t₁ with
          | RW => cases t₂ with | RW => rfl | R1 | R0 => exact ih
          | R1 => cases t₂ with | R1 => rfl | RW | R0 => exact ih
          | R0 =>
              cases t₂ with
              | R0 => rfl
              | RW => exact ih
              | R1 =>
                  dsimp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec, tagWordStackCount, toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.validR]
                  rw [Bool.and_assoc, min_eq0_or_lt4]; exact congrArg (decide (d₁ = 0 ∨ d₂ < 4) && ·) ih

private theorem validL_tail {a : PriorGuarded.TokL × ℕ} {bs : List (PriorGuarded.TokL × ℕ)}
    (h : PriorGuarded.validL (a :: bs) = true) : PriorGuarded.validL bs = true := by
  rcases a with ⟨ta, da⟩
  cases ta <;> simp [PriorGuarded.validL] at h <;> exact h.2

private theorem lKey_range : ∀ L : List (PriorGuarded.TokL × ℕ),
    PriorGuarded.validL L = true → L ≠ [] → 1 ≤ PriorGuarded.lKey L ∧ PriorGuarded.lKey L ≤ 31
  | [], _, h => absurd rfl h
  | (.LV, _) :: _, _, _ => by simp [PriorGuarded.lKey]
  | [(.L0, _)], hv, _ => by simp [PriorGuarded.validL] at hv
  | [(.L01, d)], _, _ => by
      rcases d with _ | _ | _ <;> first | decide | (change 1 ≤ 18 ∧ 18 ≤ 31; decide)
  | [(.L1, d)], _, _ => by
      rcases d with _ | _ | _ | _ | _ <;> first | decide | (change 1 ≤ 13 ∧ 13 ≤ 31; decide)
  | (.L0, d) :: b :: bs, hv, _ => by
      have ⟨h1, h2⟩ := lKey_range (b :: bs) (validL_tail hv) (List.cons_ne_nil _ _)
      change 1 ≤ PriorGuarded.keyPush0n d (PriorGuarded.lKey (b :: bs)) ∧
        PriorGuarded.keyPush0n d (PriorGuarded.lKey (b :: bs)) ≤ 31
      rcases d with _ | _ | _ | k
      · exact keyPush0_pos _ h1 h2
      · have a := keyPush0_pos _ h1 h2; exact keyPush0_pos _ a.1 a.2
      · have a := keyPush0_pos _ h1 h2; have b := keyPush0_pos _ a.1 a.2; exact keyPush0_pos _ b.1 b.2
      · simp [PriorGuarded.keyPush0n, show (PriorGuarded.lKey (b :: bs) == 0) = false from beq_false_of_ne (by omega)]
  | (.L1, d) :: b :: bs, hv, _ => by
      have ⟨h1, h2⟩ := lKey_range (b :: bs) (validL_tail hv) (List.cons_ne_nil _ _)
      change 1 ≤ PriorGuarded.keyPush1n d (PriorGuarded.lKey (b :: bs)) ∧
        PriorGuarded.keyPush1n d (PriorGuarded.lKey (b :: bs)) ≤ 31
      rcases d with _ | _ | _ | _ | k
      · exact keyPush1_pos _ h1 h2
      · have a := keyPush1_pos _ h1 h2; exact keyPush1_pos _ a.1 a.2
      · have a := keyPush1_pos _ h1 h2; have b := keyPush1_pos _ a.1 a.2; exact keyPush1_pos _ b.1 b.2
      · have a := keyPush1_pos _ h1 h2; have b := keyPush1_pos _ a.1 a.2; have c := keyPush1_pos _ b.1 b.2; exact keyPush1_pos _ c.1 c.2
      · simp [PriorGuarded.keyPush1n]
  | (.L01, d) :: b :: bs, hv, _ => by
      have ⟨h1, h2⟩ := lKey_range (b :: bs) (validL_tail hv) (List.cons_ne_nil _ _)
      change 1 ≤ PriorGuarded.keyPush01n d (PriorGuarded.lKey (b :: bs)) ∧
        PriorGuarded.keyPush01n d (PriorGuarded.lKey (b :: bs)) ≤ 31
      rcases d with _ | _ | k
      · have a := keyPush1_pos _ h1 h2; exact keyPush0_pos _ a.1 a.2
      · have a := keyPush1_pos _ h1 h2; have b := keyPush0_pos _ a.1 a.2
        have c := keyPush1_pos _ b.1 b.2; exact keyPush0_pos _ c.1 c.2
      · simp [PriorGuarded.keyPush01n]

private def frameKeyBits : TokL × ℕ → List Bool
  | (.LV, _) => [false, true, false, true, false, true]
  | (.L0, 0) => [false]
  | (.L0, 1) => [false, false]
  | (.L0, 2) => [false, false, false]
  | (.L0, _ + 3) => [false, false, false, false]
  | (.L1, 0) => [true]
  | (.L1, 1) => [true, true]
  | (.L1, 2) => [true, true, true]
  | (.L1, 3) => [true, true, true, true]
  | (.L1, _ + 4) => [true, true, true, true, true]
  | (.L01, 0) => [false, true]
  | (.L01, 1) => [false, true, false, true]
  | (.L01, _ + 2) => [false, true, false, true, false, true]

private theorem frameKeyBits_pos (f : TokL × ℕ) : 1 ≤ (frameKeyBits f).length := by
  rcases f with ⟨t, d⟩
  cases t with
  | LV => simp [frameKeyBits]
  | L0 => rcases d with _ | _ | _ | _ <;> simp [frameKeyBits]
  | L1 => rcases d with _ | _ | _ | _ | _ <;> simp [frameKeyBits]
  | L01 => rcases d with _ | _ | _ <;> simp [frameKeyBits]

private theorem lKeyFrame_eq_bits (f : TokL × ℕ) (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 31) :
    lKeyStepTag (f.1, tagWordStackCount f.2) x = keyPushBits (frameKeyBits f) x := by
  rcases f with ⟨t, d⟩
  cases t with
  | LV => exact (keyPush01_3_eq x h1 h2).symm
  | L0 =>
      rcases d with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · simp [lKeyStepTag, tagWordStackCount, frameKeyBits, keyPushBits]
        have hx0 : (x == 0) = false := beq_false_of_ne (by omega)
        have hm : min (k + 3) 4 = 3 ∨ min (k + 3) 4 = 4 := by omega
        rcases hm with h | h <;> rw [h] <;> simp [PriorGuarded.keyPush0n, hx0, keyPush0_4_eq x h1 h2]
  | L1 =>
      rcases d with _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [lKeyStepTag, tagWordStackCount, frameKeyBits, keyPushBits,
          PriorGuarded.keyPush1n, keyPush1_5_eq x h1 h2]
  | L01 =>
      rcases d with _ | _ | k
      · rfl
      · rfl
      · have hm : min (k + 2) 4 = 2 ∨ min (k + 2) 4 = 3 ∨ min (k + 2) 4 = 4 := by omega
        rcases hm with h | h | h <;> simp [lKeyStepTag, tagWordStackCount, frameKeyBits, h,
          PriorGuarded.keyPush01n, keyPush01_3_eq x h1 h2]

private theorem lKeyStep_tag_eq (t : TokL) (d x : ℕ) :
    lKeyStepTag (t, tagWordStackCount d) x =
      match toPGTokL t with
      | .LV => 18
      | .L01 => PriorGuarded.keyPush01n d x
      | .L1 => PriorGuarded.keyPush1n d x
      | .L0 => PriorGuarded.keyPush0n d x := by
  cases t with
  | LV => rfl
  | L01 =>
      rcases d with _ | _ | k
      · rfl
      · rfl
      · have hm : min (k + 2) 4 = 2 ∨ min (k + 2) 4 = 3 ∨ min (k + 2) 4 = 4 := by omega
        rcases hm with h | h | h <;> simp [lKeyStepTag, tagWordStackCount, h, PriorGuarded.keyPush01n, toPGTokL]
  | L1 =>
      rcases d with _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [lKeyStepTag, tagWordStackCount, PriorGuarded.keyPush1n, toPGTokL]
  | L0 =>
      rcases d with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · have hm : min (k + 3) 4 = 3 ∨ min (k + 3) 4 = 4 := by omega
        rcases hm with h | h <;> simp [lKeyStepTag, tagWordStackCount, h, PriorGuarded.keyPush0n, toPGTokL]

private theorem lKeyStep_cons (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    PriorGuarded.lKey (toPGPairsL (f :: rest)) =
      lKeyStepTag (f.1, tagWordStackCount f.2) (PriorGuarded.lKey (toPGPairsL rest)) := by
  rcases f with ⟨t, d⟩
  rw [lKeyStep_tag_eq]; cases t <;> rfl

private theorem lKeyTag_eq (L : List (TokL × ℕ)) (hv : PriorGuarded.validL (toPGPairsL L) = true) :
    lKeyTag ((L.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(L.drop 4).isEmpty) =
      PriorGuarded.lKey (toPGPairsL L) := by
  rcases L with _ | ⟨f1, L1⟩; · rfl
  rcases L1 with _ | ⟨f2, L2⟩; · rw [lKeyStep_cons]; rfl
  rcases L2 with _ | ⟨f3, L3⟩; · rw [lKeyStep_cons, lKeyStep_cons]; rfl
  rcases L3 with _ | ⟨f4, L4⟩; · rw [lKeyStep_cons, lKeyStep_cons, lKeyStep_cons]; rfl
  cases L4 with
  | nil => rw [lKeyStep_cons, lKeyStep_cons, lKeyStep_cons, lKeyStep_cons]; rfl
  | cons f5 L5 =>
      have hv4 : PriorGuarded.validL (toPGPairsL (f5 :: L5)) = true :=
        validL_tail (validL_tail (validL_tail (validL_tail hv)))
      have ⟨h1, h2⟩ := lKey_range (toPGPairsL (f5 :: L5)) hv4 (List.cons_ne_nil _ _)
      have collapse : ∀ x : ℕ, 1 ≤ x → x ≤ 31 →
          lKeyStepTag (f1.1, tagWordStackCount f1.2)
            (lKeyStepTag (f2.1, tagWordStackCount f2.2)
              (lKeyStepTag (f3.1, tagWordStackCount f3.2)
                (lKeyStepTag (f4.1, tagWordStackCount f4.2) x))) =
          keyPushBits (frameKeyBits f1 ++ frameKeyBits f2 ++ frameKeyBits f3 ++ frameKeyBits f4) x := fun x hx1 hx2 => by
        have p4 := keyPushBits_pos (frameKeyBits f4) x hx1 hx2
        have p3 := keyPushBits_pos (frameKeyBits f3) _ p4.1 p4.2
        have p2 := keyPushBits_pos (frameKeyBits f2) _ p3.1 p3.2
        rw [lKeyFrame_eq_bits f4 x hx1 hx2,
            lKeyFrame_eq_bits f3 _ p4.1 p4.2,
            lKeyFrame_eq_bits f2 _ p3.1 p3.2,
            lKeyFrame_eq_bits f1 _ p2.1 p2.2,
            keyPushBits_append, keyPushBits_append, keyPushBits_append]
      have hlen : 4 ≤ (frameKeyBits f1 ++ frameKeyBits f2 ++ frameKeyBits f3 ++ frameKeyBits f4).length := by
        simp only [List.length_append]
        have := frameKeyBits_pos f1; have := frameKeyBits_pos f2
        have := frameKeyBits_pos f3; have := frameKeyBits_pos f4; omega
      change lKeyStepTag (f1.1, tagWordStackCount f1.2)
          (lKeyStepTag (f2.1, tagWordStackCount f2.2)
            (lKeyStepTag (f3.1, tagWordStackCount f3.2)
              (lKeyStepTag (f4.1, tagWordStackCount f4.2) 1))) = PriorGuarded.lKey (toPGPairsL (f1 :: f2 :: f3 :: f4 :: f5 :: L5))
      rw [lKeyStep_cons, lKeyStep_cons, lKeyStep_cons, lKeyStep_cons]
      rw [collapse 1 (by decide) (by decide), collapse _ h1 h2]
      exact keyPushBits_ge4_indep _ hlen 1 _ (by decide) (by decide) h1 h2

private theorem toFin41_val {n : ℕ} (h : n < 41) : (toFin41 n).val = n := Nat.mod_eq_of_lt h

private theorem dfaStep16_eq (q : ℕ) (hq : q < 41) (t : TokR) (d : ℕ) :
    (dfaStep16 ⟨q, hq⟩ (t, tagWordStackCount d)).val =
      match toPGTokR t with
      | .RW => if d == 0 then PriorGuarded.dfaStepW q else PriorGuarded.dfaStepW (PriorGuarded.dfaStepW q)
      | .R1 => PriorGuarded.dfaStep1n d q
      | .R0 => PriorGuarded.dfaStep0n d q := by
  cases t with
  | RW =>
      cases d with
      | zero => exact toFin41_val (dfaStepW_lt q)
      | succ k =>
          have h0 : (min (k + 1) 4 == 0) = false := beq_false_of_ne (by omega)
          simp only [dfaStep16, tagWordStackCount, h0, Bool.false_eq_true, ↓reduceIte, toPGTokR]
          exact toFin41_val (dfaStepW_lt _)
  | R0 =>
      rcases d with _ | _ | _ | _ | k
      · exact toFin41_val (dfaNxt0_lt _)
      · exact toFin41_val (dfaNxt0_lt _)
      · exact toFin41_val (dfaNxt0_lt _)
      · exact toFin41_val (dfaNxt0_lt _)
      · simp only [dfaStep16, tagWordStackCount, show min (k + 4) 4 = 4 by omega, toPGTokR]
        exact toFin41_val (dfaNxt0_lt _)
  | R1 =>
      rcases d with _ | _ | _ | _ | k
      · exact toFin41_val (dfaNxt1_lt _)
      · exact toFin41_val (dfaNxt1_lt _)
      · exact toFin41_val (dfaNxt1_lt _)
      · exact toFin41_val (dfaNxt1_lt _)
      · have hm : min (k + 4) 4 = 4 := by omega
        have hpar : decide ((k + 4) % 2 = 0) = ((k + 4 + 1) % 2 == 1) := by
          cases h : (k + 4) % 2 == 0 <;> simp_all [Nat.add_mod]
        simp only [dfaStep16, tagWordStackCount, hm, toPGTokR, PriorGuarded.dfaStep1n, hpar]
        cases (k + 4 + 1) % 2 == 1 <;> exact toFin41_val (dfaNxt1_lt _)

private theorem dfaFold16_eq (R : List (TokR × ℕ)) (q : ℕ) (hq : q < 41) :
    (R.foldl (fun x f => dfaStep16 x (f.1, tagWordStackCount f.2)) ⟨q, hq⟩).val =
      PriorGuarded.runRDFA q (toPGPairsR R) := by
  induction R generalizing q hq with
  | nil => rfl
  | cons f ps ih =>
      rcases f with ⟨t, d⟩
      simp only [List.foldl_cons]
      have hstep := dfaStep16_eq q hq t d
      have hq' := (dfaStep16 ⟨q, hq⟩ (t, tagWordStackCount d)).isLt
      have hsub : dfaStep16 ⟨q, hq⟩ (t, tagWordStackCount d) = ⟨(dfaStep16 ⟨q, hq⟩ (t, tagWordStackCount d)).val, hq'⟩ := rfl
      rw [hsub, ih _ hq', hstep]
      cases t <;> rfl

private theorem evalOneSidedValid_eq_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = PriorGuarded.validState (toGLC s) := by
  rcases s with ⟨m, L, R⟩
  have hL := checkWinTailL_eq L
  have hR := checkWinTailR_eq R
  change (true && true && checkWordStackWindows guardSpec.winOkL L &&
    checkWordStackWindows guardSpec.winOkR R &&
    checkWordStackTail guardSpec.tailOkL L &&
    checkWordStackTail guardSpec.tailOkR R &&
    evalOneSidedDfa dfaSpec16 m R L) =
    (PriorGuarded.validL (toPGPairsL L) && PriorGuarded.validR (toPGPairsR R) &&
      PriorGuarded.dfaAcc (PriorGuarded.runRDFA (PriorGuarded.rootDFA (toPGMode m) (toPGPairsL L)) (toPGPairsR R)))
  rw [← hL, ← hR]
  cases hwL : checkWordStackWindows guardSpec.winOkL L <;>
    cases htL : checkWordStackTail guardSpec.tailOkL L <;>
    cases hwR : checkWordStackWindows guardSpec.winOkR R <;>
    cases htR : checkWordStackTail guardSpec.tailOkR R <;>
    first
    | rfl
    | (have hvL : PriorGuarded.validL (toPGPairsL L) = true := by rw [← hL, hwL, htL]; rfl
       have hlt : PriorGuarded.rootDFA (toPGMode m) (toPGPairsL L) < 41 := by
         cases m <;> [exact rootADir_lt _; exact rootCDir_lt _]
       have hseed : dfaSeed16 m ((L.take 4).map fun f => (f.1, tagWordStackCount f.2)) (!(L.drop 4).isEmpty) =
           ⟨PriorGuarded.rootDFA (toPGMode m) (toPGPairsL L), hlt⟩ := by
         apply Fin.ext
         cases m with
         | mAR => change (toFin41 (PriorGuarded.rootADir _)).val = PriorGuarded.rootADir (PriorGuarded.lKey (toPGPairsL L)); rw [lKeyTag_eq L hvL]; exact toFin41_val hlt
         | mCL => change (toFin41 (PriorGuarded.rootCDir _)).val = PriorGuarded.rootCDir (PriorGuarded.lKey (toPGPairsL L)); rw [lKeyTag_eq L hvL]; exact toFin41_val hlt
       have hdfa : evalOneSidedDfa dfaSpec16 m R L =
           PriorGuarded.dfaAcc (PriorGuarded.runRDFA (PriorGuarded.rootDFA (toPGMode m) (toPGPairsL L)) (toPGPairsR R)) := by
         simp only [evalOneSidedDfa, dfaSpec16, ↓reduceIte, hseed]
         exact congrArg PriorGuarded.dfaAcc (dfaFold16_eq R _ hlt)
       simp [hdfa])

private theorem evalOneSidedValid_iff_prior (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ PriorGuarded.validState (toGLC s) = true := by
  rw [evalOneSidedValid_eq_prior]

-- Section 3: Nowhere-Dense Bridge, Frame Hygiene & KMP Coalescing (`LV`, `RW`)
private theorem audit_nowhere_dense :
    match guardSpec.dfa.side with
    | .leftSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specL s.L)
    | .rightSide => IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specR s.R) := by
  intro s hs n
  have hs_pg : PriorGuarded.sys.validState (toGLC s) = true := (evalOneSidedValid_iff_prior s).mp hs
  obtain ⟨w, hne, hforb⟩ := PriorGuarded.right_truly_nowhere_dense (toGLC s) hs_pg n
  refine ⟨w, hne, fun s' hs' ⟨hp, hm⟩ => ?_⟩
  apply hforb (toGLC s') ((evalOneSidedValid_iff_prior s').mp hs')
  constructor
  · intro i hi; have := hp i hi; simpa [toGLC, PriorGuarded.sys, encGuardedHalf_R_eq] using this
  · intro j hj; have := hm j hj; simpa [toGLC, PriorGuarded.sys, encGuardedHalf_R_eq] using this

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


private theorem pow_drop_take_rot1 {α : Type*} (u : List α) (m : ℕ) (x : α) (xs : List α)
    (hu : u = x :: xs) : (u ^ m) = match m with | 0 => [] | k + 1 => x :: (xs ++ u ^ k) := by
  cases m with
  | zero => rfl
  | succ k => rw [pow_succ_l, hu]; rfl

private theorem list_rot1_pow {α : Type*} (x : α) (xs : List α) :
    ∀ m : ℕ, ((x :: xs) ^ m).drop 1 ++ ((x :: xs) ^ m).take 1 =
      match m with | 0 => [] | _ => (xs ++ [x]) ^ m
  | 0 => rfl
  | 1 => by simp [pow_one_l]
  | k + 2 => by
      have ih := list_rot1_pow x xs (k + 1)
      have hl : (x :: xs) ^ (k + 2) = x :: (xs ++ (x :: xs) ^ (k + 1)) := rfl
      have hdrop : ((x :: xs) ^ (k + 2)).drop 1 ++ ((x :: xs) ^ (k + 2)).take 1 =
          xs ++ ((x :: xs) ^ (k + 1) ++ [x]) := by
        rw [hl]; simp [List.append_assoc]
      have hd : (x :: xs) ^ (k + 1) ++ [x] = x :: ((xs ++ [x]) ^ (k + 1)) := by
        have h1 : (x :: xs) ^ (k + 1) = x :: (xs ++ (x :: xs) ^ k) := rfl
        have h2 : ((x :: xs) ^ (k + 1)).drop 1 ++ ((x :: xs) ^ (k + 1)).take 1 =
            xs ++ (x :: xs) ^ k ++ [x] := by
          rw [h1]; simp [List.append_assoc]
        rw [h1]
        change x :: ((xs ++ (x :: xs) ^ k) ++ [x]) = x :: ((xs ++ [x]) ^ (k + 1))
        exact congrArg (x :: ·) (h2.symm.trans ih)
      rw [hdrop, hd]
      change xs ++ ([x] ++ (xs ++ [x]) ^ (k + 1)) = (xs ++ [x]) ^ (k + 2)
      rw [← List.append_assoc]; rfl

private theorem proper_power_rot_cons {c : Fin 2} {xs : List (Fin 2)}
    (h : gsIsProperPower (c :: xs) = true) : gsIsProperPower (xs ++ [c]) = true := by
  obtain ⟨p, hp1, hp2, hmod, hrot⟩ := proper_power_witness h
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m'
    · rw [Nat.mul_zero] at hm; simp at hm
    · rw [Nat.mul_one] at hm; simp only [List.length_cons] at hm hp2; omega
    · omega
  have hpow := list_eq_pow_of_rot hp1 (c :: xs) (by rw [hm, Nat.mul_comm]) hrot
  cases hu : (c :: xs).take p with
  | nil =>
      have : ((c :: xs).take p).length = p := List.length_take_of_le (by omega)
      rw [hu] at this; simp at this; omega
  | cons u0 us =>
      have hu0 : u0 = c := by
        have hhd := congrArg List.head? hpow
        rcases m with _ | m'; · omega
        rw [pow_succ_l, hu] at hhd; simpa using hhd.symm
      subst u0
      have hrot_eq : xs ++ [c] = (us ++ [c]) ^ m := by
        have h1 := list_rot1_pow c us m
        have h2 : ((c :: us) ^ m).drop 1 ++ ((c :: us) ^ m).take 1 = xs ++ [c] := by
          rw [← hu, ← hpow]; rfl
        rw [h2] at h1
        cases m with
        | zero => omega
        | succ _ => exact h1
      rw [hrot_eq]
      apply proper_power_of_pow _ hm2
      simp

private theorem proper_power_append_comm {a b : List (Fin 2)}
    (h : gsIsProperPower (a ++ b) = true) : gsIsProperPower (b ++ a) = true := by
  induction a generalizing b with
  | nil => simpa using h
  | cons c cs ih =>
      have h1 : gsIsProperPower ((cs ++ b) ++ [c]) = true := by
        apply proper_power_rot_cons; simpa [List.cons_append] using h
      have h2 := ih (b := b ++ [c]) (by simpa [List.append_assoc] using h1)
      simpa [List.append_assoc] using h2

private theorem not_pp_swap {a b : List (Fin 2)}
    (h : gsIsProperPower (b ++ a) = false) : gsIsProperPower (a ++ b) = false := by
  by_contra hb
  have ht : gsIsProperPower (a ++ b) = true := by
    cases hpp : gsIsProperPower (a ++ b) <;> [exact absurd hpp hb; rfl]
  rw [proper_power_append_comm ht] at h; cases h

private theorem list_pow_getElem_01 (m i : ℕ) (hi : i < 2 * m) :
    (([0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 2 = 0 then 0 else 1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | i
      · rfl
      · rfl
      · have hi' : i < 2 * m := by omega
        change (([0, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 2) % 2 = 0 then 0 else 1
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_01 (m i : ℕ) (hi : i < 2 * m) :
    (([0, 1] : List (Fin 2)) ^ m)[i]? = some (if i % 2 = 0 then 0 else 1) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_01 m i hi]

private theorem not_pp_01_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := pow_len _ _
  have hlenB : (([1] : List (Fin 2)) ^ b).length = b := by simp [pow_len]
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hp1e : p = 1
  · subst hp1e
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + 1 < _)
    rw [get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a 1 (by omega)] at heq
    simp at heq
  · by_cases hpa : p ≤ 2 * a - 2
    · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      have heq0 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 2 < p by omega) hrot
      have hR1 : ((([0, 1] ^ a ++ [1] ^ b) : List (Fin 2)))[2 * a + b - p + (p - 1)]? = some 1 := by
        rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 1 b _ (by omega)]
      have hR2 : ((([0, 1] ^ a ++ [1] ^ b) : List (Fin 2)))[2 * a + b - p + (p - 2)]? = some 1 := by
        by_cases hb2 : 2 ≤ b
        · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 1 b _ (by omega)]
        · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a _ (by omega)]
          have : (2 * a + b - p + (p - 2)) % 2 = 1 := by omega
          simp [this]
      rw [hlen, hR1, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 1) (by omega)] at heq
      rw [hlen, hR2, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 2) (by omega)] at heq0
      by_cases hpar : (p - 1) % 2 = 0
      · simp [hpar] at heq
      · have hpar0 : (p - 2) % 2 = 0 := by omega
        simp [hpar0] at heq0
    · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a 0 (by omega)] at heq
      by_cases hlt : p < 2 * a
      · have hpv : p = 2 * a - 1 := by omega
        rw [hpv, get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (2 * a - 1) (by omega)] at heq
        have : (2 * a - 1) % 2 = 1 := by omega
        simp [this] at heq
      · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_bit 1 b (p - 2 * a) (by rw [hlen] at hp2; omega)] at heq
        simp at heq

private theorem not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false :=
  not_pp_swap (not_pp_01_1 b a hb ha)

private theorem not_pp_0_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 1] : List (Fin 2)) ^ b).length = 2 * b := pow_len _ _
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a + 1
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA,
      list_pow_getElem?_01 b _ (by omega)] at heq
    have hm1 : (a + 2 * b - p + (p - 1) - a) % 2 = 1 := by omega
    simp [hm1] at heq
    by_cases hlt : p - 1 < a
    · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) hlt] at heq; simp at heq
    · have hp_eq : p - 1 = a := by omega
      rw [hp_eq, get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_01 b 0 (by omega)] at heq
      simp at heq
  · have heq1 := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - 1) + p < _)
    have heq2 := rot_eq_period_lt' hrot (by rw [hlen]; omega : a + p < _)
    rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (a - 1) (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (a - 1 + p - a) (by rw [hlen] at hp2; omega)] at heq1
    rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_01 b 0 (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_01 b (a + p - a) (by rw [hlen] at hp2; omega)] at heq2
    by_cases hpar : (a - 1 + p - a) % 2 = 0
    · have hpar2 : (a + p - a) % 2 ≠ 0 := by omega
      rw [if_neg hpar2] at heq2; simp at heq2
    · rw [if_neg hpar] at heq1; simp at heq1

private theorem not_pp_01_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = false :=
  not_pp_swap (not_pp_0_01 b a hb ha)

private theorem list_pow_getElem_RW (m i : ℕ) (hi : i < 7 * m) :
    (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 7 < 2 then 0 else 1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · have hi' : i < 7 * m := by omega
        change (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 7) % 7 < 2 then 0 else 1
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_RW (m i : ℕ) (hi : i < 7 * m) :
    (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ m)[i]? = some (if i % 7 < 2 then 0 else 1) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_RW m i hi]

private theorem list_pow_getElem_LV (m i : ℕ) (hi : i < 7 * m) :
    (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi) =
      if i % 7 = 0 ∨ i % 7 = 2 then 0 else 1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · have hi' : i < 7 * m := by omega
        change (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ m)[i]'(by rw [pow_len]; exact hi') =
          if (i + 7) % 7 = 0 ∨ (i + 7) % 7 = 2 then 0 else 1
        simpa [Nat.add_mod] using ih i hi'

private theorem list_pow_getElem?_LV (m i : ℕ) (hi : i < 7 * m) :
    (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ m)[i]? = some (if i % 7 = 0 ∨ i % 7 = 2 then 0 else 1) := by
  rw [List.getElem?_eq_getElem (by rw [pow_len]; exact hi), list_pow_getElem_LV m i hi]

private theorem not_pp_0_RW (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b).length = 7 * b := pow_len _ _
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 7 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a + 2
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b _ (by omega),
      if_neg (by omega : ¬((a + 7 * b - p + (p - 1) - a) % 7 < 2))] at heq
    by_cases hlt : p - 1 < a
    · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) hlt] at heq; simp at heq
    · rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b (p - 1 - a) (by omega),
        if_pos (by omega : (p - 1 - a) % 7 < 2)] at heq; simp at heq
  · have h0 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : (a - 1) + p < _)
    have h1 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : a + p < _)
    have h2 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : (a + 1) + p < _)
    rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (a - 1) (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b _ (by rw [hlen] at hp2; omega)] at h0
    rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_RW b 0 (by omega),
      if_pos (by omega : 0 % 7 < 2),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b _ (by rw [hlen] at hp2; omega)] at h1
    rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b (a + 1 - a) (by omega),
      if_pos (by omega : (a + 1 - a) % 7 < 2),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b _ (by rw [hlen] at hp2; omega)] at h2
    have hlt0 : (a - 1 + p - a) % 7 < 2 := by by_contra hm; rw [if_neg hm] at h0; simp at h0
    have hlt1 : (a + p - a) % 7 < 2 := by by_contra hm; rw [if_neg hm] at h1; simp at h1
    have hlt2 : (a + 1 + p - a) % 7 < 2 := by by_contra hm; rw [if_neg hm] at h2; simp at h2
    omega

private theorem not_pp_RW_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = false :=
  not_pp_swap (not_pp_0_RW b a hb ha)

private theorem not_pp_1_RW (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([1] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b).length = 7 * b := pow_len _ _
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 7 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _)
    rw [Nat.sub_add_cancel hpa, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a (a - p) (by omega),
      get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_RW b 0 (by omega)] at heq
    simp at heq
  · by_cases hp5 : p ≤ a + 5
    · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show a < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b _ (by omega),
        if_neg (by omega : ¬((a + 7 * b - p + a - a) % 7 < 2)),
        get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_RW b 0 (by omega)] at heq
      simp at heq
    · have hk : ∀ k : ℕ, k ≤ 4 →
          (a + 7 * b - p + (p - 5 + k) - a) % 7 ≥ 2 ∧
          (([1] : List (Fin 2)) ^ a ++ ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)[p - 5 + k]? = some 1 := by
        intro k hk5
        refine ⟨by omega, ?_⟩
        have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 5 + k < p by omega) hrot
        rw [← heq, hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b _ (by omega),
          if_neg (by omega : ¬((a + 7 * b - p + (p - 5 + k) - a) % 7 < 2))]
      have hm : ∀ k : ℕ, k ≤ 4 → ¬((p - 5 + k - a) % 7 < 2) := by
        intro k hk5 hlt
        have heq := (hk k hk5).2
        rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b _ (by rw [hlen] at hp2; omega),
          if_pos hlt] at heq
        simp at heq
      have h0 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 0 (by omega),
        get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_RW b (p - a) (by rw [hlen] at hp2; omega)] at h0
      have hm5 : ¬((p - a) % 7 < 2) := by intro hlt; rw [if_pos hlt] at h0; simp at h0
      have c0 := hm 0 (by omega); have c1 := hm 1 (by omega); have c2 := hm 2 (by omega)
      have c3 := hm 3 (by omega); have c4 := hm 4 (by omega)
      omega

private theorem not_pp_RW_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = false :=
  not_pp_swap (not_pp_1_RW b a hb ha)

private theorem not_pp_0_LV (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b).length = 7 * b := pow_len _ _
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 7 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a + 1
  · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
    rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by omega),
      if_neg (by omega : ¬((a + 7 * b - p + (p - 1) - a) % 7 = 0 ∨ (a + 7 * b - p + (p - 1) - a) % 7 = 2))] at heq
    by_cases hlt : p - 1 < a
    · rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (p - 1) hlt] at heq; simp at heq
    · have : p - 1 = a := by omega
      rw [this, get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_LV b 0 (by omega)] at heq; simp at heq
  · have h0 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : (a - 1) + p < _)
    have h1 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : a + p < _)
    rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 0 a (a - 1) (by omega),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by rw [hlen] at hp2; omega)] at h0
    rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_LV b 0 (by omega),
      if_pos (by omega : 0 % 7 = 0 ∨ 0 % 7 = 2),
      get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by rw [hlen] at hp2; omega)] at h1
    have c0 : (a - 1 + p - a) % 7 = 0 ∨ (a - 1 + p - a) % 7 = 2 := by by_contra hm; rw [if_neg hm] at h0; simp at h0
    have c1 : (a + p - a) % 7 = 0 ∨ (a + p - a) % 7 = 2 := by by_contra hm; rw [if_neg hm] at h1; simp at h1
    omega

private theorem not_pp_LV_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = false :=
  not_pp_swap (not_pp_0_LV b a hb ha)

private theorem not_pp_1_LV (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([1] : List (Fin 2)) ^ a).length = a := by simp [pow_len]
  have hlenB : (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b).length = 7 * b := pow_len _ _
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 7 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hpa : p ≤ a
  · have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : (a - p) + p < _)
    rw [Nat.sub_add_cancel hpa, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a (a - p) (by omega),
      get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_LV b 0 (by omega)] at heq
    simp at heq
  · by_cases hp4 : p ≤ a + 4
    · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show a < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by omega),
        if_neg (by omega : ¬((a + 7 * b - p + a - a) % 7 = 0 ∨ (a + 7 * b - p + a - a) % 7 = 2)),
        get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_LV b 0 (by omega)] at heq
      simp at heq
    · have hm : ∀ k : ℕ, k ≤ 3 → ¬((p - 4 + k - a) % 7 = 0 ∨ (p - 4 + k - a) % 7 = 2) := by
        intro k hk3 hlt
        have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 4 + k < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by omega),
          if_neg (by omega : ¬((a + 7 * b - p + (p - 4 + k) - a) % 7 = 0 ∨ (a + 7 * b - p + (p - 4 + k) - a) % 7 = 2)),
          get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b (p - 4 + k - a) (by rw [hlen] at hp2; omega),
          if_pos hlt] at heq
        simp at heq
      have h0 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : 0 + p < _)
      rw [Nat.zero_add, get?_left (by rw [hlenA]; omega), list_pow_getElem?_bit 1 a 0 (by omega),
        get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b (p - a) (by rw [hlen] at hp2; omega)] at h0
      have hm4 : ¬((p - a) % 7 = 0 ∨ (p - a) % 7 = 2) := by intro hlt; rw [if_pos hlt] at h0; simp at h0
      have c0 := hm 0 (by omega); have c1 := hm 1 (by omega); have c2 := hm 2 (by omega); have c3 := hm 3 (by omega)
      omega

private theorem not_pp_LV_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = false :=
  not_pp_swap (not_pp_1_LV b a hb ha)

private theorem not_pp_01_LV (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = false := by
  by_contra h
  have htrue : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true := by
    cases hpp : gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) <;> [exact absurd hpp h; rfl]
  obtain ⟨p, hp1, hp2, _, hrot⟩ := proper_power_witness htrue
  have hlenA : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := pow_len _ _
  have hlenB : (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b).length = 7 * b := pow_len _ _
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = 2 * a + 7 * b := by
    rw [List.length_append, hlenA, hlenB]
  by_cases hp1e : p = 1
  · subst hp1e
    have heq := rot_eq_period_lt' hrot (by rw [hlen]; omega : 0 + 1 < _)
    rw [get?_left (by rw [hlenA]; omega), get?_left (by rw [hlenA]; omega),
      list_pow_getElem?_01 a 0 (by omega), list_pow_getElem?_01 a 1 (by omega)] at heq
    simp at heq
  · by_cases hpa : p ≤ 2 * a
    · have heq1 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 1 < p by omega) hrot
      have heq2 := rot_eq_period_tail' (by rw [hlen]; omega) (show p - 2 < p by omega) hrot
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by omega),
        if_neg (by omega : ¬((2 * a + 7 * b - p + (p - 1) - 2 * a) % 7 = 0 ∨ (2 * a + 7 * b - p + (p - 1) - 2 * a) % 7 = 2)),
        get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 1) (by omega)] at heq1
      rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by omega),
        if_neg (by omega : ¬((2 * a + 7 * b - p + (p - 2) - 2 * a) % 7 = 0 ∨ (2 * a + 7 * b - p + (p - 2) - 2 * a) % 7 = 2)),
        get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (p - 2) (by omega)] at heq2
      by_cases hpar : (p - 1) % 2 = 0
      · simp [hpar] at heq1
      · have hpar0 : (p - 2) % 2 = 0 := by omega
        simp [hpar0] at heq2
    · by_cases hp4 : p ≤ 2 * a + 4
      · have heq := rot_eq_period_tail' (by rw [hlen]; omega) (show 2 * a < p by omega) hrot
        rw [hlen, get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by omega),
          if_neg (by omega : ¬((2 * a + 7 * b - p + 2 * a - 2 * a) % 7 = 0 ∨ (2 * a + 7 * b - p + 2 * a - 2 * a) % 7 = 2)),
          get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_LV b 0 (by omega)] at heq
        simp at heq
      · have h0 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : (2 * a - 2) + p < _)
        have h1 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : (2 * a) + p < _)
        have h2 := rot_eq_period_lt' hrot (by rw [hlen] at hp2 ⊢; omega : (2 * a + 2) + p < _)
        rw [get?_left (by rw [hlenA]; omega), list_pow_getElem?_01 a (2 * a - 2) (by omega),
          if_pos (by omega : (2 * a - 2) % 2 = 0),
          get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by rw [hlen] at hp2; omega)] at h0
        rw [get?_right (by rw [hlenA]), hlenA, Nat.sub_self, list_pow_getElem?_LV b 0 (by omega),
          if_pos (by omega : 0 % 7 = 0 ∨ 0 % 7 = 2),
          get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by rw [hlen] at hp2; omega)] at h1
        rw [get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b (2 * a + 2 - 2 * a) (by omega),
          if_pos (by omega : (2 * a + 2 - 2 * a) % 7 = 0 ∨ (2 * a + 2 - 2 * a) % 7 = 2),
          get?_right (by rw [hlenA]; omega), hlenA, list_pow_getElem?_LV b _ (by rw [hlen] at hp2; omega)] at h2
        have c0 : (2 * a - 2 + p - 2 * a) % 7 = 0 ∨ (2 * a - 2 + p - 2 * a) % 7 = 2 := by by_contra hm; rw [if_neg hm] at h0; simp at h0
        have c1 : (2 * a + p - 2 * a) % 7 = 0 ∨ (2 * a + p - 2 * a) % 7 = 2 := by by_contra hm; rw [if_neg hm] at h1; simp at h1
        have c2 : (2 * a + 2 + p - 2 * a) % 7 = 0 ∨ (2 * a + 2 + p - 2 * a) % 7 = 2 := by by_contra hm; rw [if_neg hm] at h2; simp at h2
        omega

private theorem not_pp_LV_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = false :=
  not_pp_swap (not_pp_01_LV b a hb ha)

private theorem not_pp_pairL (t₁ t₂ : TokL) (hne : t₁ ≠ t₂) (d₁ d₂ : ℕ) :
    gsIsProperPower ((specL.word t₁ ^ (specL.stride t₁ * d₁ + specL.offset t₁)) ++
      (specL.word t₂ ^ (specL.stride t₂ * d₂ + specL.offset t₂))) = false := by
  cases t₁ <;> cases t₂
  · exact absurd rfl hne
  · exact not_pp_LV_01 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_LV_1 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_LV_0 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_01_LV (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne
  · exact not_pp_01_1 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_01_0 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_1_LV (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_1_01 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne
  · exact not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_0_LV (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_0_01 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne

private theorem not_pp_pairR (t₁ t₂ : TokR) (hne : t₁ ≠ t₂) (d₁ d₂ : ℕ) :
    gsIsProperPower ((specR.word t₁ ^ (specR.stride t₁ * d₁ + specR.offset t₁)) ++
      (specR.word t₂ ^ (specR.stride t₂ * d₂ + specR.offset t₂))) = false := by
  cases t₁ <;> cases t₂
  · exact absurd rfl hne
  · exact not_pp_RW_1 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_RW_0 (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_1_RW (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact absurd rfl hne
  · exact not_pp_bit_bit (by decide : (1 : Fin 2) ≠ 0) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_0_RW (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
  · exact not_pp_bit_bit (by decide : (0 : Fin 2) ≠ 1) (1 * d₁ + 1) (1 * d₂ + 1) (by omega) (by omega)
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
      | LV | L01 | L1 => exact ⟨(fun h => by cases h), trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp [specL], by decide⟩⟩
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
          rcases h with ⟨hl1, hl2, hl3, h12, h23, h13, _⟩
          rcases f₃ with ⟨t₃, _⟩; cases t₁ <;> cases t₂ <;> cases t₃ <;> first
            | exact absurd rfl h12 | exact absurd rfl h23 | exact absurd rfl h13
            | (simp [specL] at hl1 hl2 hl3)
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
      | RW | R1 => exact ⟨(fun h => by cases h), trivial, trivial, trivial, trivial, Or.inl ⟨1, by simp [specR], by decide⟩⟩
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

private theorem validR_tail {a : PriorGuarded.TokR × ℕ} {bs : List (PriorGuarded.TokR × ℕ)}
    (h : PriorGuarded.validR (a :: bs) = true) : PriorGuarded.validR bs = true := by
  rcases a with ⟨ta, _⟩
  cases ta <;> simp [PriorGuarded.validR] at h <;> exact h.2

private theorem kmpRW_nonTw (R : List (TokR × ℕ)) (q : Fin 8)
    (hv : PriorGuarded.validR (toPGPairsR R) = true)
    (hq : q = 0 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6)
    (h1 : ∀ d rest, R = (.R1, d) :: rest → q = 0) :
    kmpRWRun q (evalNonTw specR .RW R) ≠ 7 := by
  cases R with
  | nil => rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RW => change q ≠ 7; rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
      | R1 =>
          have hq0 : q = 0 := h1 d rest rfl; subst hq0
          change kmpRWRun 0 (([1] : List (Fin 2)) ^ (1 * d + 1) ++ evalNonTw specR .RW rest) ≠ 7
          rw [Nat.one_mul, kmpRWRun_append, kmpRWRun_ones01 0 d (Or.inl rfl)]
          exact kmpRW_nonTw rest 0 (validR_tail hv) (Or.inl rfl) (fun _ _ _ => rfl)
      | R0 =>
          change kmpRWRun q (([0] : List (Fin 2)) ^ (1 * d + 1) ++ evalNonTw specR .RW rest) ≠ 7
          rw [Nat.one_mul, kmpRWRun_append, kmpRWRun_zeros q d hq]
          cases rest with
          | nil => cases hv
          | cons b bs =>
              rcases b with ⟨tb, db⟩
              cases tb with
              | R0 => cases hv
              | RW =>
                  by_cases hd : d = 0
                  · rw [if_pos hd]; change (1 : Fin 8) ≠ 7; decide
                  · rw [if_neg hd]; change (2 : Fin 8) ≠ 7; decide
              | R1 =>
                  have hpair := (Bool.and_eq_true _ _).mp hv
                  have hor : d = 0 ∨ db < 4 := by
                    simp only [toPGPairsR, toPGTokR, List.map_cons, PriorGuarded.validR,
                      List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hv
                    exact hv.1
                  have hvb : PriorGuarded.validR (toPGPairsR ((.R1, db) :: bs)) = true := hpair.2
                  have hvbs : PriorGuarded.validR (toPGPairsR bs) = true := validR_tail hvb
                  have hnoR1 : ∀ d' rs, bs = (.R1, d') :: rs → False := by
                    intro d' rs heq; subst heq; simp [toPGPairsR, toPGTokR, PriorGuarded.validR] at hvb
                  change kmpRWRun (if d = 0 then 1 else 2) (([1] : List (Fin 2)) ^ (1 * db + 1) ++ evalNonTw specR .RW bs) ≠ 7
                  rw [Nat.one_mul, kmpRWRun_append]
                  by_cases hd0 : d = 0
                  · rw [if_pos hd0, kmpRWRun_ones01 1 db (Or.inr rfl)]
                    exact kmpRW_nonTw bs 0 hvbs (Or.inl rfl) (fun _ _ _ => rfl)
                  · have hlt : db < 4 := hor.resolve_left hd0
                    rw [if_neg hd0]
                    have hnext : kmpRWRun 2 (([1] : List (Fin 2)) ^ (db + 1)) = 3 ∨
                        kmpRWRun 2 (([1] : List (Fin 2)) ^ (db + 1)) = 4 ∨
                        kmpRWRun 2 (([1] : List (Fin 2)) ^ (db + 1)) = 5 ∨
                        kmpRWRun 2 (([1] : List (Fin 2)) ^ (db + 1)) = 6 := by
                      match db with
                      | 0 => exact Or.inl rfl
                      | 1 => exact Or.inr (Or.inl rfl)
                      | 2 => exact Or.inr (Or.inr (Or.inl rfl))
                      | 3 => exact Or.inr (Or.inr (Or.inr rfl))
                      | _ + 4 => omega
                    exact kmpRW_nonTw bs _ hvbs (Or.inr hnext) (fun d' rs heq => False.elim (hnoR1 d' rs heq))
termination_by R.length

private theorem kmpLV_nonTw (L : List (TokL × ℕ)) (q : Fin 8)
    (hv : PriorGuarded.validL (toPGPairsL L) = true)
    (hinv : match L with
      | (.L01, _) :: _ => q = 0 ∨ q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 6
      | (.L1, d) :: _ => q = 0 ∨ q = 2 ∨ (q = 4 ∧ d < 2)
      | _ => q ≠ 7)
    (hq : q ≠ 7) : kmpLVRun q (evalNonTw specL .LV L) ≠ 7 := by
  cases L with
  | nil => exact hq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LV => exact hq
      | L0 =>
          change kmpLVRun q (([0] : List (Fin 2)) ^ (1 * d + 1) ++ evalNonTw specL .LV rest) ≠ 7
          rw [Nat.one_mul, kmpLVRun_append]
          have hvr : PriorGuarded.validL (toPGPairsL rest) = true := validL_tail hv
          have hnext := kmpLVRun_0 q d hq
          cases rest with
          | nil => rcases hnext with h | h <;> (change kmpLVRun _ [] ≠ 7; rw [h]; decide)
          | cons b bs =>
              rcases b with ⟨tb, db⟩
              cases tb with
              | L0 | L1 => cases hv
              | LV => rcases hnext with h | h <;> (change kmpLVRun _ [] ≠ 7; rw [h]; decide)
              | L01 =>
                  rcases hnext with h | h
                  · rw [h]; exact kmpLV_nonTw ((.L01, db) :: bs) 1 hvr (Or.inr (Or.inl rfl)) (by decide)
                  · rw [h]; exact kmpLV_nonTw ((.L01, db) :: bs) 3 hvr (Or.inr (Or.inr (Or.inl rfl))) (by decide)
      | L01 =>
          change kmpLVRun q (([0, 1] : List (Fin 2)) ^ (1 * d + 1) ++ evalNonTw specL .LV rest) ≠ 7
          rw [Nat.one_mul, kmpLVRun_append]
          have hvr : PriorGuarded.validL (toPGPairsL rest) = true := validL_tail hv
          have h01 := kmpLVRun_01 q d hq
          cases rest with
          | nil => rcases h01.2 with h | h <;> (change kmpLVRun _ [] ≠ 7; rw [h]; decide)
          | cons b bs =>
              rcases b with ⟨tb, db⟩
              cases tb with
              | L01 => cases hv
              | LV => rcases h01.2 with h | h <;> (change kmpLVRun _ [] ≠ 7; rw [h]; decide)
              | L0 => rcases h01.2 with h | h <;> rw [h] <;> exact kmpLV_nonTw ((.L0, db) :: bs) _ hvr (by change _ ≠ 7; decide) (by decide)
              | L1 =>
                  have hor : d = 0 ∨ db < 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1
                  rcases hor with rfl | hlt
                  · rw [h01.1 ⟨rfl, hinv⟩]
                    exact kmpLV_nonTw ((.L1, db) :: bs) 2 hvr (Or.inr (Or.inl rfl)) (by decide)
                  · rcases h01.2 with h | h <;> rw [h]
                    · exact kmpLV_nonTw ((.L1, db) :: bs) 2 hvr (Or.inr (Or.inl rfl)) (by decide)
                    · exact kmpLV_nonTw ((.L1, db) :: bs) 4 hvr (Or.inr (Or.inr ⟨rfl, hlt⟩)) (by decide)
      | L1 =>
          change kmpLVRun q (([1] : List (Fin 2)) ^ (1 * d + 1) ++ evalNonTw specL .LV rest) ≠ 7
          rw [Nat.one_mul, kmpLVRun_append]
          have hvr : PriorGuarded.validL (toPGPairsL rest) = true := validL_tail hv
          have hres : kmpLVRun q (([1] : List (Fin 2)) ^ (d + 1)) = 0 ∨
              kmpLVRun q (([1] : List (Fin 2)) ^ (d + 1)) = 5 ∨
              kmpLVRun q (([1] : List (Fin 2)) ^ (d + 1)) = 6 := by
            rcases hinv with rfl | rfl | ⟨rfl, hlt⟩
            · exact Or.inl (kmpLVRun_1_02 0 d (Or.inl rfl))
            · exact Or.inl (kmpLVRun_1_02 2 d (Or.inr rfl))
            · match d with | 0 => exact Or.inr (Or.inl rfl) | 1 => exact Or.inr (Or.inr rfl) | _ + 2 => omega
          cases rest with
          | nil => rcases hres with h | h | h <;> (change kmpLVRun _ [] ≠ 7; rw [h]; decide)
          | cons b bs =>
              rcases b with ⟨tb, db⟩
              cases tb with
              | L1 => cases hv
              | LV => rcases hres with h | h | h <;> (change kmpLVRun _ [] ≠ 7; rw [h]; decide)
              | L0 => rcases hres with h | h | h <;> rw [h] <;> exact kmpLV_nonTw ((.L0, db) :: bs) _ hvr (by change _ ≠ 7; decide) (by decide)
              | L01 =>
                  rcases hres with h | h | h <;> rw [h]
                  · exact kmpLV_nonTw ((.L01, db) :: bs) 0 hvr (Or.inl rfl) (by decide)
                  · exact kmpLV_nonTw ((.L01, db) :: bs) 5 hvr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
                  · exact kmpLV_nonTw ((.L01, db) :: bs) 6 hvr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
termination_by L.length

private theorem coalesced_L : ∀ L : List (TokL × ℕ),
    PriorGuarded.validL (toPGPairsL L) = true → GuardedCoalescedWord specL .LV L
  | [], _ => trivial
  | f :: rest, hv => by
      have hv_rest : PriorGuarded.validL (toPGPairsL rest) = true := validL_tail hv
      have h0 : kmpLVRun 0 (evalNonTw specL .LV (f :: rest)) ≠ 7 :=
        kmpLV_nonTw (f :: rest) 0 hv (by rcases f with ⟨tf, _⟩; cases tf with | LV | L0 => dsimp; decide | L01 | L1 => exact Or.inl rfl) (by decide)
      exact ⟨not_infix_of_prefix (takeNonTw_prefix_eval specL .LV (f :: rest) _)
        (not_infix_double_of (kmpLVRun_not_infix h0)), coalesced_L rest hv_rest⟩

private theorem coalesced_R : ∀ R : List (TokR × ℕ),
    PriorGuarded.validR (toPGPairsR R) = true → GuardedCoalescedWord specR .RW R
  | [], _ => trivial
  | f :: rest, hv => by
      have hv_rest : PriorGuarded.validR (toPGPairsR rest) = true := validR_tail hv
      have h0 : kmpRWRun 0 (evalNonTw specR .RW (f :: rest)) ≠ 7 :=
        kmpRW_nonTw (f :: rest) 0 hv (Or.inl rfl) (fun _ _ _ => rfl)
      exact ⟨not_infix_of_prefix (takeNonTw_prefix_eval specR .RW (f :: rest) _)
        (not_infix_double_of (kmpRWRun_not_infix h0)), coalesced_R rest hv_rest⟩

-- Section 4: `HalfUpdate` Bridge & Direct Inductive Sweep (`mAR`, `RW`, 13 steps)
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

private theorem local_step_mAR_RW (d : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm ((([1, 1] : List (Fin 2)) +> L) {{0}}> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1) +> R)) (13 * (d + 1)) =
      some ((([1, 1] : List (Fin 2)) +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1) +> L)) {{0}}> R) := by
  have h1 : ∀ l r : ListBlank (Fin 2),
      multiStep target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{0}}> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) +> r)) 13 =
        some (((1 : Fin 2) >> ((1 : Fin 2) >> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l))) {{0}}> r) := by
    intro l r
    simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  have hloop : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      multiStep target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{0}}> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k +> r)) (13 * k) =
        some (((1 : Fin 2) >> ((1 : Fin 2) >> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k +> l))) {{0}}> r) := by
    intro k
    induction k with
    | zero => intro l r; rfl
    | succ k ih =>
        intro l r
        have hstep := h1 l (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k +> r)
        have htail := ih (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) r
        have hstep' : (((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{0}}> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1) +> r)) [target_tm]⊢^{13} (((1 : Fin 2) >> ((1 : Fin 2) >> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l))) {{0}}> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k +> r)) := by rw [show ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1) = [0, 0, 1, 1, 1, 1, 1] ++ ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k from rfl, append_assoc_lb]; exact hstep
        have hcomb := ms_add hstep' htail
        have hl : ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) =
            ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1) +> l := by
          have : ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k ++ [0, 1, 0, 1, 1, 1, 1] = ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1) := by
            rw [show ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k ++ [0, 1, 0, 1, 1, 1, 1] =
              ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k ++ ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ 1 from rfl,
              ← list_pow_add']
          rw [← append_assoc_lb, this]
        rw [show 13 + 13 * k = 13 * (k + 1) by omega, hl] at hcomb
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
  | mCL => exact ⟨hv', n, hj, hdL, hdR, hms⟩
  | mAR =>
      cases R with
      | nil => exact ⟨hv', n, hj, hdL, hdR, hms⟩
      | cons f Rs =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 | R1 => exact ⟨hv', n, hj, hdL, hdR, hms⟩
          | RW =>
              have hs' : s' = ⟨.mAR, ofPGPairsL (PriorGuarded.pushLV d (toPGPairsL L)), Rs⟩ := by
                change some ⟨.mAR, ofPGPairsL (PriorGuarded.pushLV d (toPGPairsL L)), ofPGPairsR (toPGPairsR Rs)⟩ = some s' at hs
                rw [of_toPGPairsR] at hs; injection hs with h; exact h.symm
              subst hs'
              set L' := ofPGPairsL (PriorGuarded.pushLV d (toPGPairsL L))
              have hpushL : encGuardedHalf specL L' = ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1) +> encGuardedHalf specL L := by
                cases L with
                | nil => change encGuardedHalf specL [(.LV, d)] = ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1) +> default; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
                | cons g Ls =>
                    rcases g with ⟨tg, dg⟩; cases tg with
                    | LV =>
                        have hsub : L' = (.LV, dg + d + 1) :: Ls := by
                          change (.LV, dg + d + 1) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                        rw [hsub]; simp only [encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul]
                        rw [show dg + d + 1 + 1 = (d + 1) + (dg + 1) by omega, list_pow_add', append_assoc_lb]
                    | L01 =>
                        have hsub : L' = (.LV, d) :: (.L01, dg) :: Ls := by change (.LV, d) :: (.L01, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                        rw [hsub]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
                    | L1 =>
                        have hsub : L' = (.LV, d) :: (.L1, dg) :: Ls := by change (.LV, d) :: (.L1, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                        rw [hsub]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
                    | L0 =>
                        have hsub : L' = (.LV, d) :: (.L0, dg) :: Ls := by change (.LV, d) :: (.L0, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                        rw [hsub]; simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]
              have hloc : (evalStackCfg ⟨.mAR, L, (.RW, d) :: Rs⟩) [target_tm]⊢^{13 * (d + 1)} evalStackCfg ⟨.mAR, L', Rs⟩ := by
                simpa [evalStackCfg, hpushL, encGuardedHalf_nil, encGuardedHalf_cons, specR] using
                  local_step_mAR_RW d (encGuardedHalf specL L) (encGuardedHalf specR Rs)
              have huL : HalfUpdate specL L L' 0 (7 * (d + 1)) false ∧
                  guardedStackBitLen specL L' = guardedStackBitLen specL L + 7 * (d + 1) := by
                cases L with
                | nil =>
                    have hsub : L' = [(.LV, d)] := rfl
                    refine ⟨Or.inl ⟨[], [(.LV, d)], [], rfl, hsub, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                      by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]⟩
                | cons g Ls => rcases g with ⟨tg, dg⟩; cases tg with
                  | LV =>
                      have hsub : L' = (.LV, dg + d + 1) :: Ls := by change (.LV, dg + d + 1) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                      refine ⟨Or.inr ⟨[], [], .LV, dg, dg + d + 1, Ls, rfl, hsub, by decide,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
                        by simp [show ¬(dg + d + 1 < dg) by omega]⟩, ?_⟩
                      rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  | L01 =>
                      have hsub : L' = (.LV, d) :: (.L01, dg) :: Ls := by change (.LV, d) :: (.L01, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                      refine ⟨Or.inl ⟨[], [(.LV, d)], (.L01, dg) :: Ls, rfl, hsub, rfl,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                        by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                  | L1 =>
                      have hsub : L' = (.LV, d) :: (.L1, dg) :: Ls := by change (.LV, d) :: (.L1, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                      refine ⟨Or.inl ⟨[], [(.LV, d)], (.L1, dg) :: Ls, rfl, hsub, rfl,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                        by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                  | L0 =>
                      have hsub : L' = (.LV, d) :: (.L0, dg) :: Ls := by change (.LV, d) :: (.L0, dg) :: ofPGPairsL (toPGPairsL Ls) = _; rw [of_toPGPairsL]
                      refine ⟨Or.inl ⟨[], [(.LV, d)], (.L0, dg) :: Ls, rfl, hsub, rfl,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
                        by rw [hsub]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
              have hcL_2 : ∀ X : List (TokL × ℕ), gsEffCushionLen specL (modePfxL .mAR) X = 2 := fun X => by cases X <;> rfl
              have hcR_0 : ∀ X : List (TokR × ℕ), gsEffCushionLen specR (modePfxR .mAR) X = 0 := fun X => by cases X <;> rfl
              have huR : HalfUpdate specR ((.RW, d) :: Rs) Rs (7 * (d + 1)) 0 false :=
                Or.inl ⟨[(.RW, d)], [], Rs, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩
              have hj' : UnifiedJBLU specL specR true true 2 0 2 0 L L' ((.RW, d) :: Rs) Rs (13 * (d + 1)) :=
                ⟨by omega, 0, 7 * (d + 1), 7 * (d + 1), 0, false, false, huL.1, huR,
                  by omega, by omega, by simp, fun _ => ⟨Or.inr (by omega), rfl⟩, by simp, by simp⟩
              refine ⟨hv', 13 * (d + 1), ?_, (fun _ h => by cases h), (fun h => by cases h), hloc⟩
              rw [show modeIsRight .mAR = true from rfl, hcL_2 L, hcL_2 L', hcR_0, hcR_0]
              exact hj'

-- Section 5: Depth, Sweep & Blank-Orbit Witnesses
private def repPair : ℕ → List (TokL × ℕ)
  | 0 => []
  | n + 1 => (.L01, 0) :: (.L1, 0) :: repPair n

private theorem validL_repPair : ∀ n : ℕ, PriorGuarded.validL (toPGPairsL (repPair n)) = true
  | 0 => rfl
  | n + 1 => by have ih := validL_repPair n; cases n with | zero => rfl | succ _ => exact ih

private theorem len_repPair : ∀ n : ℕ, (repPair n).length = 2 * n
  | 0 => rfl | n + 1 => by simp [repPair, len_repPair n]; omega

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mCL, (.L1, 4) :: repPair D, []⟩
private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mAR, [], [(.RW, D)]⟩

private theorem s_depth_sound (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨?_, by simp [s_depth, len_repPair]; omega⟩
  rw [evalOneSidedValid_eq_prior]
  have hvl : PriorGuarded.validL (toPGPairsL ((.L1, 4) :: repPair D)) = true := by
    cases D with | zero => rfl | succ D' => exact validL_repPair (D' + 1)
  have hlk : PriorGuarded.lKey (toPGPairsL ((.L1, 4) :: repPair D)) = 13 := rfl
  simp only [PriorGuarded.validState, toGLC, s_depth, toPGMode, toPGPairsR, List.map_nil,
    hvl, PriorGuarded.validR, PriorGuarded.rootDFA, hlk, PriorGuarded.runRDFA]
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
  have hv : evalOneSidedValid guardSpec (s_sweep D) = true := by
    rw [evalOneSidedValid_eq_prior]
    cases D <;> rfl
  refine ⟨hv, ⟨.mAR, [(.LV, D)], []⟩, 13 * (D + 1), rfl, by omega, ?_, (fun _ h => by cases h), (fun h => by cases h), ?_, ?_⟩
  · have hj : UnifiedJBLU specL specR true true 2 0 2 0 [] [(.LV, D)] [(.RW, D)] [] (13 * (D + 1)) :=
      ⟨by omega, 0, 7 * (D + 1), 7 * (D + 1), 0, false, false,
        Or.inl ⟨[], [(.LV, D)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩,
        Or.inl ⟨[(.RW, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl, rfl⟩,
        by omega, by omega, by simp, fun _ => ⟨Or.inr (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]), rfl⟩,
        by simp, by simp⟩
    exact hj
  · simpa [s_sweep, evalStackCfg, encGuardedHalf_nil, encGuardedHalf_cons, specL, specR] using local_step_mAR_RW D default default
  · exact Or.inr ⟨[(.RW, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩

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
  have ⟨s1, hs1, hp1⟩ := checkOrbitAt_exists stepStack s₀ 19
    (fun s => decide (guardedTotalBitLen specL specR s == 12) && decide (2 ≤ s.L.length + s.R.length)) (by decide +kernel)
  have ⟨s2, hs2, hp2⟩ := checkOrbitAt_exists stepStack s₀ 48
    (fun s => decide (24 ≤ guardedTotalBitLen specL specR s)) (by decide +kernel)
  have h1 := (Bool.and_eq_true _ _).mp hp1
  have hb1 : guardedTotalBitLen specL specR s1 = 12 := by simpa [beq_iff_eq] using of_decide_eq_true h1.1
  have hb2 : 24 ≤ guardedTotalBitLen specL specR s2 := of_decide_eq_true hp2
  exact ⟨19, 48, s1, s2, by omega, by omega, by omega, hs1, hs2, by omega, by omega, of_decide_eq_true h1.2⟩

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
  have ⟨s1, hs1, hp1⟩ := checkOrbitAt_exists stepStack s₀ 19
    (fun s => decide (2 ≤ s.R.length) && decide (guardedStackBitLen specR s.R == 12)) (by decide +kernel)
  have ⟨s2, hs2, hp2⟩ := checkOrbitAt_exists stepStack s₀ 80
    (fun s => decide (24 ≤ guardedStackBitLen specR s.R)) (by decide +kernel)
  have h1 := (Bool.and_eq_true _ _).mp hp1
  have hb1 : guardedStackBitLen specR s1.R = 12 := by simpa [beq_iff_eq] using of_decide_eq_true h1.2
  have hb2 : 24 ≤ guardedStackBitLen specR s2.R := of_decide_eq_true hp2
  exact ⟨19, 80, s1, s2, by omega, by omega, by omega, hs1, hs2, of_decide_eq_true h1.1, by omega, by omega⟩

private theorem orbit_word_sweep_L :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧ iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.LV, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 123
    (fun s => match s.L, stepStack s with
      | (.LV, d) :: rest, some s' => decide (3 ≤ d) && decide (s'.L == rest)
      | _, _ => false) (by decide +kernel)
  cases hL : s.L with
  | nil => rw [hL] at hp; cases hp
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | L01 | L1 | L0 => rw [hL] at hp; cases hp
      | LV =>
          cases hst : stepStack s with
          | none => rw [hL, hst] at hp; cases hp
          | some s' =>
              rw [hL, hst] at hp
              have h1 := (Bool.and_eq_true _ _).mp hp
              have hpop : s'.L = rest := by simpa [beq_iff_eq] using of_decide_eq_true h1.2
              exact ⟨123, s, s', by omega, hs, hst, d, rest, hL, of_decide_eq_true h1.1, by simp [PopsTop, hL, hpop]⟩

private theorem orbit_word_sweep_R :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧ iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.RW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 120
    (fun s => match s.R, stepStack s with
      | (.RW, d) :: rest, some s' => decide (3 ≤ d) && decide (s'.R == rest)
      | _, _ => false) (by decide +kernel)
  cases hR : s.R with
  | nil => rw [hR] at hp; cases hp
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 | R0 => rw [hR] at hp; cases hp
      | RW =>
          cases hst : stepStack s with
          | none => rw [hR, hst] at hp; cases hp
          | some s' =>
              rw [hR, hst] at hp
              have h1 := (Bool.and_eq_true _ _).mp hp
              have hpop : s'.R = rest := by simpa [beq_iff_eq] using of_decide_eq_true h1.2
              exact ⟨120, s, s', by omega, hs, hst, d, rest, hR, of_decide_eq_true h1.1, by simp [PopsTop, hR, hpop]⟩

private theorem modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m
  | .mCL => ⟨0, s₀, by omega, rfl, rfl⟩
  | .mAR => by
      have ⟨s, hs, hp⟩ := checkOrbitAt_exists stepStack s₀ 2 (fun s => s.mode == .mAR) (by decide +kernel)
      exact ⟨2, s, by omega, hs, beq_iff_eq.mp hp⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)
theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 40, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .LV, .RW,
    by decide,
    by decide, by decide,
    (fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> first | rfl | cases h),
    (fun t₁ t₂ h => by cases t₁ <;> cases t₂ <;> first | rfl | cases h),
    ⟨[.mAR, .mCL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩,
    ⟨[.LV, .L01, .L1, .L0], [.RW, .R1, .R0], by decide, by decide,
      by decide, by decide, by decide, by decide, by decide,
      (fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ => by decide, fun h => by first | exact ⟨0, by decide, 1, by decide, by decide⟩ | (simp [specL] at h)⟩),
      (fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ => by decide, fun h => by first | exact ⟨0, by decide, 1, by decide, by decide⟩ | (simp [specR] at h)⟩)⟩,
    fun m => by
      cases m with
      | mAR => exact ⟨0, [1, 1], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun L R => rfl⟩)⟩
      | mCL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun L R => rfl⟩⟩,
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
    ⟨1, fun s _ => by rcases s with ⟨m, _, _⟩; cases m <;> simp [evalStackCfg]⟩,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    ⟨s_depth, s_depth_sound⟩,
    ⟨s_sweep, s_sweep_sound⟩,
    ⟨s₀, by decide, by decide, init_reaches_one_sided_word_stack_system,
      orbit_growth_witness, orbit_nd_growth_witness,
      orbit_word_sweep_L, orbit_word_sweep_R, modes_visited⟩⟩

end BusyBeaver.M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD
