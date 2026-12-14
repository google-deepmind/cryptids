/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat

/-!
# Holdout `797:#626 / 608:#472` (`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`): `SolutionPart0`

Shared locked specification for `HasOneSidedWordStackReduction`:
- Zero-DFA local `OneSidedWordStackGuard` (`ndDfaStates = 0`, `.leftSide` nowhere-dense)
- Pure symbolic `stepStack` with 1-branch 12-step fusion on `(.mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR)`
- Exact `evalOneSidedValid guardSpec s = validState s` bridge
- Stack helper soundness (`valid`, `enc`, `bitLen`, `HalfUpdateGLC`) and raw `target_tm_204` transitions.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA

/-- Copy of `target_tm` for `797:#626 / 608:#472` inside `SolutionPart0` (`rfl`-equal to `target_tm`). -/
def target_tm_626 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)
/-- BB(6) holdout **`#204` (`608:#151`)**: `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`. -/
def target_tm_204 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => none
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)
/-- Cyclic state permutation `BCDEFA`: `q ↦ q + 1 (mod 6)` mapping `#204` identically onto `#626`! -/
def perm204to626 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0
def mapCfg (f : Fin 6 → Fin 6) (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map f, c.tape⟩
theorem perm_inj : Function.Injective perm204to626 := by
  intro a b h
  rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
  match av, ha, bv, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ => simp [perm204to626] at h
theorem tm_relabel_eq (q : Fin 6) (b : Fin 2) :
    target_tm_626 (perm204to626 q) b =
      (target_tm_204 q b).map (fun p => (p.1.map perm204to626, p.2)) := by
  rcases q with ⟨qv, hq⟩; rcases b with ⟨bv, hb⟩
  match qv, hq, bv, hb with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _
  | 3, _, 0, _ | 3, _, 1, _ | 4, _, 0, _ | 4, _, 1, _ | 5, _, 0, _ | 5, _, 1, _ => rfl
theorem step_relabel (c : Cfg (Fin 2) (Fin 6)) :
    step target_tm_626 (mapCfg perm204to626 c) =
      (step target_tm_204 c).map (mapCfg perm204to626) := by
  rcases c with ⟨oq, T⟩
  cases oq with
  | none => rfl
  | some q =>
      simp only [mapCfg, Option.map_some, step, tm_relabel_eq]
      cases h : target_tm_204 q T.1 with
      | none => rfl
      | some p =>
          rcases p with ⟨oq', st⟩
          cases st with
          | write a d => rfl
theorem multiStep_relabel (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm_626 (mapCfg perm204to626 c) n =
      (multiStep target_tm_204 c n).map (mapCfg perm204to626) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [multiStep, Function.iterate_succ_apply'] at ih ⊢
      rw [ih]
      cases h : (fun x => Option.bind x (step target_tm_204))^[k] (some c) with
      | none => rfl
      | some c' => exact step_relabel c'
theorem moveDir_relabel (c : Cfg (Fin 2) (Fin 6)) :
    gsStepMoveDir target_tm_626 (mapCfg perm204to626 c) = gsStepMoveDir target_tm_204 c := by
  rcases c with ⟨oq, T⟩
  cases oq with
  | none => rfl
  | some q =>
      simp only [mapCfg, Option.map_some, gsStepMoveDir, tm_relabel_eq]
      cases target_tm_204 q T.1 with
      | none => rfl
      | some p => rfl
theorem finalStepDir_relabel {c : Cfg (Fin 2) (Fin 6)} {n : ℕ} {d : Dir}
    (h : GSFinalStepDir target_tm_204 c n d) :
    GSFinalStepDir target_tm_626 (mapCfg perm204to626 c) n d := by
  rcases h with ⟨c_prev, hms, hdir⟩
  refine ⟨mapCfg perm204to626 c_prev, ?_, ?_⟩
  · rw [multiStep_relabel, hms]; rfl
  · rw [moveDir_relabel]; exact hdir
/-! ## Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
    (Strictly isolated for ComparatorMain Check 8l: `guardSpec` and `stepStack` do NOT reference
    each other, `target_tm`, TM semantics, or `ListBlank`.) -/
inductive StackMode where
  | mCL
  | mBL
  | mAR
  | mER
  deriving DecidableEq, Repr
inductive TokL where
  | o1
  | w10
  deriving DecidableEq, Repr
inductive TokR where
  | t1
  | t01
  | t0
  deriving DecidableEq, Repr
def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .o1 => [1]
    | .w10 => [1, 0]
  stride _ := 1
  offset _ := 1
  base := []
def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .t1 => [1]
    | .t01 => [0, 1]
    | .t0 => [0]
  stride _ := 1
  offset _ := 1
  base := []
def modeIsRight : StackMode → Bool
  | .mCL => false
  | .mBL => false
  | .mAR => true
  | .mER => true
def modePfxL : StackMode → List (Fin 2)
  | _ => []
def modePfxR : StackMode → List (Fin 2)
  | _ => []
def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | _, _ => true
def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | _, _ => true
def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.o1, _), (.w10, _), _ => true
  | (.w10, _), (.o1, _), _ => true
  | _, _, _ => false
def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.w10, _) => true
  | (.o1, _) => false
def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.t0, _), (.t01, _), _ => true
  | (.t1, _), (.t0, _), _ => true
  | (.t1, _), (.t01, _), _ => true
  | (.t01, _), (.t1, _), _ => true
  | (.t01, _), (.t0, _), _ => true
  | _, _, _ => false
def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.t0, _) => false
  | _ => true
def trivialDfaL : OneSidedWordStackDfa StackMode TokL TokR 0 where
  topDown := true
  seed := fun _ _ _ => ⟨0, Nat.zero_lt_one⟩
  step := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  acc := fun _ _ => true
def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := headOkL
  headOkR := headOkR
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .leftSide trivialDfaL
/-- Prepends `k` copies of `1` onto `L` (`encL (bumpL k L) = 1^k +> encL L`). -/
def bumpL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | 1, [] => [(.w10, 0)]
  | k + 2, [] => [(.o1, k), (.w10, 0)]
  | k + 1, (.o1, d) :: rest => (.o1, d + k + 1) :: rest
  | k + 1, (.w10, d) :: rest => (.o1, k) :: (.w10, d) :: rest
/-- Prepends `k` copies of `[1, 0]` onto `L` (`encL (pushW10 k L) = [1, 0]^k +> encL L`). -/
def pushW10 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.w10, d) :: rest => (.w10, d + k + 1) :: rest
  | k + 1, L => (.w10, k) :: L
/-- Prepends `k` copies of `1` onto `R` (`encR (pushT1 k R) = 1^k +> encR R`). -/
def pushT1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.t1, d) :: rest => (.t1, d + k + 1) :: rest
  | k + 1, R => (.t1, k) :: R
/-- Prepends `k` copies of `[0, 1]` onto `R` (`encR (pushT01 k R) = [0, 1]^k +> encR R`). -/
def pushT01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.t01, d) :: rest => (.t01, d + k + 1) :: rest
  | k + 1, R => (.t01, k) :: R
/-- Prepends a single `0` onto `R` (`encR (push0R R) = 0 >> encR R`). -/
def push0R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.t1, 0) :: rest => pushT01 1 rest
  | (.t1, d + 1) :: rest => (.t01, 0) :: (.t1, d) :: rest
  | (.t01, d) :: rest => (.t0, 0) :: (.t01, d) :: rest
  | (.t0, d) :: rest => (.t0, d + 1) :: rest
/-- Fully fused, machine-independent macro-transition function (`stepMacro`).
    Only returns `none` on genuine halting states (`k_halt ≤ 2`) or invalid states. -/
def stepMacroOrig (s : GuardedStackState StackMode TokL TokR) : Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode, s.L, s.R with
  | .mCL, [], [] => none
  | .mCL, [], (.t1, 0) :: rR => some ⟨.mER, [(.o1, 0), (.w10, 0)], rR⟩
  | .mCL, [], (.t1, 1) :: rR => some ⟨.mER, [(.o1, 0), (.w10, 0)], (.t1, 0) :: rR⟩
  | .mCL, [], (.t1, 2) :: rR => some ⟨.mAR, [(.w10, 0)], (.t1, 0) :: pushT01 1 (push0R rR)⟩
  | .mCL, [], (.t1, 3) :: rR => some ⟨.mAR, [(.w10, 0)], (.t1, 0) :: pushT01 2 rR⟩
  | .mCL, [], (.t1, d + 4) :: rR => some ⟨.mAR, [(.w10, 0)], (.t1, 0) :: (.t01, 1) :: (.t1, d) :: rR⟩
  | .mCL, [], (.t01, _) :: _ => none
  | .mCL, [], (.t0, _) :: _ => none
  | .mCL, (.o1, d) :: rL, R => some ⟨.mCL, rL, pushT1 (d + 1) R⟩
  | .mCL, (.w10, 0) :: rL, R => some ⟨.mER, bumpL 2 rL, R⟩
  | .mCL, (.w10, d + 1) :: rL, R => some ⟨.mER, (.o1, 1) :: (.w10, d) :: rL, R⟩
  | .mBL, [], R => some ⟨.mCL, [], pushT1 1 R⟩
  | .mBL, (.w10, 0) :: rL, R => some ⟨.mAR, bumpL 1 rL, pushT1 1 R⟩
  | .mBL, (.w10, d + 1) :: rL, R => some ⟨.mAR, (.o1, 0) :: (.w10, d) :: rL, pushT1 1 R⟩
  | .mBL, (.o1, d) :: rL, R =>
      if d % 2 == 1 then
        some ⟨.mBL, rL, pushT01 (d / 2 + 1) R⟩
      else
        match rL with
        | (.w10, 0) :: r2 => some ⟨.mCL, r2, pushT1 1 (pushT01 (d / 2 + 1) R)⟩
        | (.w10, 1) :: r2 => some ⟨.mER, bumpL 2 r2, pushT1 1 (pushT01 (d / 2 + 1) R)⟩
        | (.w10, r + 2) :: r2 =>
            some ⟨.mER, (.o1, 1) :: (.w10, r) :: r2, pushT1 1 (pushT01 (d / 2 + 1) R)⟩
        | _ => none
  | .mAR, L, [] => some ⟨.mCL, bumpL 1 L, [(.t1, 0)]⟩
  | .mAR, L, [(.t1, 0)] => some ⟨.mAR, pushW10 1 L, []⟩
  | .mAR, L, (.t1, 0) :: (.t01, m) :: rR =>
      some ⟨.mAR, pushW10 (m + 1) L, pushT1 1 rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR =>
      some ⟨.mBL, pushW10 1 L, (.t01, m) :: rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), pushT1 2 rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), (.t1, 1) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), (.t1, 0) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), (.t1, 0) :: (.t0, k) :: (.t01, m) :: rR⟩
  | .mAR, _, (.t1, 0) :: _ => none
  | .mAR, L, (.t1, 1) :: rR => some ⟨.mCL, L, pushT1 1 (push0R rR)⟩
  | .mAR, L, (.t1, 2) :: rR => some ⟨.mCL, L, (.t1, 0) :: pushT01 1 rR⟩
  | .mAR, L, (.t1, d + 3) :: rR => some ⟨.mCL, L, (.t1, 0) :: (.t01, 0) :: (.t1, d) :: rR⟩
  | .mAR, L, (.t01, m) :: rR => some ⟨.mBL, L, (.t01, m) :: rR⟩
  | .mAR, L, (.t0, 0) :: (.t01, 0) :: rR => some ⟨.mCL, bumpL 1 L, pushT1 2 rR⟩
  | .mAR, L, (.t0, 0) :: (.t01, m + 1) :: rR => some ⟨.mCL, bumpL 1 L, (.t1, 1) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t0, 1) :: (.t01, m) :: rR => some ⟨.mCL, bumpL 1 L, (.t1, 0) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t0, k + 2) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 1 L, (.t1, 0) :: (.t0, k) :: (.t01, m) :: rR⟩
  | .mAR, _, (.t0, _) :: _ => none
  | .mER, _, [] => none
  | .mER, L, [(.t1, 0)] => some ⟨.mAR, bumpL 2 L, []⟩
  | .mER, L, (.t1, 0) :: (.t01, m) :: rR =>
      some ⟨.mAR, pushW10 m (bumpL 2 L), pushT1 1 rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR =>
      some ⟨.mBL, bumpL 2 L, (.t01, m) :: rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR =>
      some ⟨.mCL, bumpL 3 L, pushT1 2 rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR =>
      some ⟨.mCL, bumpL 3 L, (.t1, 1) :: (.t01, m) :: rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 3 L, (.t1, 0) :: (.t01, m) :: rR⟩
  | .mER, L, (.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 3 L, (.t1, 0) :: (.t0, k) :: (.t01, m) :: rR⟩
  | .mER, _, (.t1, 0) :: _ => none
  | .mER, L, (.t1, 1) :: rR => some ⟨.mBL, bumpL 1 L, push0R rR⟩
  | .mER, L, (.t1, 2) :: rR => some ⟨.mBL, bumpL 1 L, pushT01 1 rR⟩
  | .mER, L, (.t1, d + 3) :: rR => some ⟨.mBL, bumpL 1 L, (.t01, 0) :: (.t1, d) :: rR⟩
  | .mER, L, (.t01, m) :: rR => some ⟨.mER, bumpL (2 * (m + 1)) L, rR⟩
  | .mER, L, (.t0, 0) :: (.t01, m) :: rR =>
      some ⟨.mER, bumpL (2 * m + 1) (pushW10 1 L), rR⟩
  | .mER, _, (.t0, _) :: _ => none
def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode, s.L, s.R with
  | .mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR =>
      some ⟨.mCL, rL, (.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩
  | _, _, _ => stepMacroOrig s
/-! ## Section 2: Proof-Side `validL`/`validR` Bridge, `stepMacroOrig`, `evalCfg`, & `HalfUpdateGLC` -/
def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.w10, _)] => true
  | [(.o1, _)] => false
  | (.o1, _) :: (.w10, d) :: rest => validL ((.w10, d) :: rest)
  | (.w10, _) :: (.o1, d) :: rest => validL ((.o1, d) :: rest)
  | _ :: _ :: _ => false
def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.t0, _)] => false
  | [_] => true
  | (.t0, _) :: (.t01, d) :: rest => validR ((.t01, d) :: rest)
  | (.t1, _) :: (.t0, d) :: rest => validR ((.t0, d) :: rest)
  | (.t1, _) :: (.t01, d) :: rest => validR ((.t01, d) :: rest)
  | (.t01, _) :: (.t1, d) :: rest => validR ((.t1, d) :: rest)
  | (.t01, _) :: (.t0, d) :: rest => validR ((.t0, d) :: rest)
  | _ :: _ :: _ => false
def validState (s : GuardedStackState StackMode TokL TokR) : Bool :=
  validL s.L && validR s.R
theorem checkL_eq_validL : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows winOkL L && checkWordStackTail tailOkL L) = validL L
  | [] => rfl
  | [(.w10, _)] => rfl
  | [(.o1, _)] => rfl
  | (.o1, _) :: (.w10, d) :: rest => by
      have ih := checkL_eq_validL ((.w10, d) :: rest)
      cases rest with
      | nil => rfl
      | cons z zs =>
          simp only [checkWordStackWindows, checkWordStackTail, winOkL, Bool.true_and, validL]
          exact ih
  | (.w10, _) :: (.o1, d) :: rest => by
      have ih := checkL_eq_validL ((.o1, d) :: rest)
      cases rest with
      | nil => rfl
      | cons z zs =>
          simp only [checkWordStackWindows, checkWordStackTail, winOkL, Bool.true_and, validL]
          exact ih
  | (.o1, _) :: (.o1, _) :: rest => by
      cases rest <;> simp [checkWordStackWindows, winOkL, validL]
  | (.w10, _) :: (.w10, _) :: rest => by
      cases rest <;> simp [checkWordStackWindows, winOkL, validL]
theorem checkR_eq_validR : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows winOkR R && checkWordStackTail tailOkR R) = validR R
  | [] => rfl
  | [(.t0, _)] => rfl
  | [(.t1, _)] => rfl
  | [(.t01, _)] => rfl
  | (.t0, _) :: (.t01, d) :: rest => by
      have ih := checkR_eq_validR ((.t01, d) :: rest)
      cases rest with
      | nil => rfl
      | cons z zs =>
          simp only [checkWordStackWindows, checkWordStackTail, winOkR, Bool.true_and, validR]
          exact ih
  | (.t1, _) :: (.t0, d) :: rest => by
      have ih := checkR_eq_validR ((.t0, d) :: rest)
      cases rest with
      | nil => rfl
      | cons z zs =>
          simp only [checkWordStackWindows, checkWordStackTail, winOkR, Bool.true_and, validR]
          exact ih
  | (.t1, _) :: (.t01, d) :: rest => by
      have ih := checkR_eq_validR ((.t01, d) :: rest)
      cases rest with
      | nil => rfl
      | cons z zs =>
          simp only [checkWordStackWindows, checkWordStackTail, winOkR, Bool.true_and, validR]
          exact ih
  | (.t01, _) :: (.t1, d) :: rest => by
      have ih := checkR_eq_validR ((.t1, d) :: rest)
      cases rest with
      | nil => rfl
      | cons z zs =>
          simp only [checkWordStackWindows, checkWordStackTail, winOkR, Bool.true_and, validR]
          exact ih
  | (.t01, _) :: (.t0, d) :: rest => by
      have ih := checkR_eq_validR ((.t0, d) :: rest)
      cases rest with
      | nil => rfl
      | cons z zs =>
          simp only [checkWordStackWindows, checkWordStackTail, winOkR, Bool.true_and, validR]
          exact ih
  | (.t0, _) :: (.t0, _) :: rest => by
      cases rest <;> simp [checkWordStackWindows, winOkR, validR]
  | (.t0, _) :: (.t1, _) :: rest => by
      cases rest <;> simp [checkWordStackWindows, winOkR, validR]
  | (.t1, _) :: (.t1, _) :: rest => by
      cases rest <;> simp [checkWordStackWindows, winOkR, validR]
  | (.t01, _) :: (.t01, _) :: rest => by
      cases rest <;> simp [checkWordStackWindows, winOkR, validR]
theorem evalOneSidedValid_eq_validState (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = validState s := by
  have hL := checkL_eq_validL s.L
  have hR := checkR_eq_validR s.R
  unfold evalOneSidedValid guardSpec validState
  simp only [headOkL, headOkR, evalOneSidedDfa, trivialDfaL, Bool.true_and, Bool.and_true]
  rw [← hL, ← hR]
  cases checkWordStackWindows winOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;>
    cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackTail tailOkR s.R <;> rfl
theorem evalOneSidedValid_iff_validState (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ validState s = true := by
  rw [evalOneSidedValid_eq_validState]
def evalCfg204 : GuardedStackState StackMode TokL TokR → Cfg (Fin 2) (Fin 6)
  | ⟨.mCL, L, R⟩ => encGuardedHalf specL L <{{(2 : Fin 6)}} encGuardedHalf specR R
  | ⟨.mBL, L, R⟩ => encGuardedHalf specL L <{{(1 : Fin 6)}} encGuardedHalf specR R
  | ⟨.mAR, L, R⟩ => encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR R
  | ⟨.mER, L, R⟩ => encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR R
def evalCfg626 (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  mapCfg perm204to626 (evalCfg204 s)
def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  evalCfg626 s

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s
/-- Local JBLU proof bridge matching `partial/guarded/` arity; converts cleanly to `UnifiedJBLU`. -/
def HalfUpdateGLC {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (xs xs' : List (Tok × ℕ))
    (rd wr : ℕ) (peeledSameTok : Bool) : Prop :=
  (∃ u v rest, xs = u ++ rest ∧ xs' = v ++ rest ∧
    v.length ≤ u.length + 4 ∧
    rd = guardedStackBitLen spec u ∧ wr = guardedStackBitLen spec v ∧
    peeledSameTok = false) ∨
  (∃ u v t d d' rest, xs = u ++ (t, d) :: rest ∧ xs' = v ++ (t, d') :: rest ∧
    1 ≤ spec.stride t ∧
    v.length ≤ u.length + 4 ∧
    rd = guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length ∧
    wr = guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length ∧
    peeledSameTok = decide (d' < d ∧ 2 ≤ d))
def SignedDirectedUnifiedJBLUGLC {Γ TokL TokR : Type*}
    (specL : GuardedStackSpec Γ TokL) (specR : GuardedStackSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (n : ℕ) : Prop :=
  1 ≤ n ∧
  ∃ rdL wrL rdR wrR peelL peelR,
    HalfUpdateGLC specL L L' rdL wrL peelL ∧
    HalfUpdateGLC specR R R' rdR wrR peelR ∧
    rdL + rdR ≤ n + 16 ∧
    wrL + wrR ≤ n + 16 ∧
    ¬ (peelL = true ∧ peelR = true) ∧
    (isRight = isRight' →
      if isRight then
        cL + guardedStackBitLen specL L ≤ cL' + guardedStackBitLen specL L' ∧ peelR = false
      else
        cR + guardedStackBitLen specR R ≤ cR' + guardedStackBitLen specR R' ∧ peelL = false) ∧
    (peelL = true →
      cL + guardedStackBitLen specL L < cL' + guardedStackBitLen specL L' ∨
      (isRight = false ∧ isRight' = true ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R')) ∧
    (peelR = true →
      cR + guardedStackBitLen specR R < cR' + guardedStackBitLen specR R' ∨
      (isRight = true ∧ isRight' = false ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R'))
theorem half_to_live {Γ Tok : Type*} {spec : GuardedStackSpec Γ Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdateGLC spec xs xs' rd wr p) :
    HalfUpdate spec xs xs' rd wr p := by
  rcases h with ⟨u, v, rest, h1, h2, _, hrd, hwr, hp⟩ |
    ⟨u, v, t, d, d', rest, h1, h2, hst, _, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩
  · exact Or.inr ⟨u, v, t, d, d', rest, h1, h2, hst, hrd, hwr, hp⟩
theorem jblu_to_live {Γ TokL TokR : Type*}
    {specL : GuardedStackSpec Γ TokL} {specR : GuardedStackSpec Γ TokR}
    {b1 b2 : Bool} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)} {k : ℕ}
    (h : SignedDirectedUnifiedJBLUGLC specL specR b1 b2 0 0 0 0 L L' R R' k) :
    UnifiedJBLU specL specR b1 b2 0 0 0 0 L L' R R' k := by
  rcases h with ⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, hnp, hsame, hpL, hpR⟩
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, pR, half_to_live hL, half_to_live hR, hrd, hwr,
    fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hnp ⟨h1, h2⟩, ?_, hpL, hpR⟩
  intro heq
  have hs := hsame heq
  cases b1 with
  | false => exact ⟨Or.inr hs.1, hs.2⟩
  | true => exact ⟨Or.inr hs.1, hs.2⟩
theorem gsEffCushionLen_L_zero (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := rfl
theorem gsEffCushionLen_R_zero (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := rfl
theorem list_pow_zero {α : Type*} (w : List α) : w ^ (0 : ℕ) = [] := rfl
theorem list_pow_succ {α : Type*} (w : List α) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl
theorem list_pow_add {α : Type*} (w : List α) (a b : ℕ) :
    (w ^ a) ++ (w ^ b) = w ^ (a + b) := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ k ih =>
      rw [show k + 1 + b = (k + b) + 1 by omega, list_pow_succ, list_pow_succ,
        List.append_assoc, ih]
theorem lb_append_append {α : Type*} [Inhabited α] (a b : List α) (t : ListBlank α) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      change x >> ((xs ++ b) +> t) = x >> (xs +> (b +> t))
      rw [ih]
theorem nth_cons_zero {Γ : Type*} [Inhabited Γ] (a : Γ) (t : ListBlank Γ) :
    (a >> t).nth 0 = a := by rw [ListBlank.nth_zero, ListBlank.head_cons]
theorem nth_cons_succ {Γ : Type*} [Inhabited Γ] (a : Γ) (t : ListBlank Γ) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by rw [ListBlank.nth_succ, ListBlank.tail_cons]
theorem nth_default {Γ : Type*} [Inhabited Γ] :
    ∀ i : ℕ, (default : ListBlank Γ).nth i = default
  | 0 => by rw [ListBlank.nth_zero]; exact ListBlank.head_mk []
  | i + 1 => by
      rw [ListBlank.nth_succ]
      have ht : (default : ListBlank Γ).tail = default := ListBlank.tail_mk []
      rw [ht]; exact nth_default i
theorem zero_cons_default_fin2 :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext
  intro i
  cases i with
  | zero =>
      rw [ListBlank.nth_zero, ListBlank.head_cons, ListBlank.nth_zero]
      exact (ListBlank.head_mk []).symm
  | succ j =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ]
      have ht : (default : ListBlank (Fin 2)).tail = default := ListBlank.tail_mk []
      rw [ht]
theorem guardedFrameBitLen_L_o1 (d : ℕ) : guardedFrameBitLen specL (.o1, d) = d + 1 := by
  unfold guardedFrameBitLen specL; simp
theorem guardedFrameBitLen_L_w10 (d : ℕ) : guardedFrameBitLen specL (.w10, d) = 2 * (d + 1) := by
  unfold guardedFrameBitLen specL; simp
theorem guardedFrameBitLen_R_t1 (d : ℕ) : guardedFrameBitLen specR (.t1, d) = d + 1 := by
  unfold guardedFrameBitLen specR; simp
theorem guardedFrameBitLen_R_t01 (d : ℕ) : guardedFrameBitLen specR (.t01, d) = 2 * (d + 1) := by
  unfold guardedFrameBitLen specR; simp

theorem guardedFrameBitLen_R_t0 (d : ℕ) : guardedFrameBitLen specR (.t0, d) = d + 1 := by
  unfold guardedFrameBitLen specR; simp

theorem guardedStackBitLen_append {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (a b : List (Tok × ℕ)) :
    guardedStackBitLen spec (a ++ b) =
      guardedStackBitLen spec a + guardedStackBitLen spec b := by
  induction a with
  | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | cons x xs ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih]; omega

/-! ### Encoding helper reductions (`rep1`, `rep0`, `rep01`, `rep10`) -/

def rep1 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | k + 1, t => (1 : Fin 2) >> rep1 k t

def rep0 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | k + 1, t => (0 : Fin 2) >> rep0 k t

def rep10 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | k + 1, t => (1 : Fin 2) >> (0 : Fin 2) >> rep10 k t

def rep01 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | k + 1, t => (0 : Fin 2) >> (1 : Fin 2) >> rep01 k t

theorem rep1_eq_pow (k : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ k) +> t = rep1 k t := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ, lb_append_append]
      change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> t) = (1 : Fin 2) >> rep1 m t
      rw [ih]

theorem rep0_eq_pow (k : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ k) +> t = rep0 k t := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ, lb_append_append]
      change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ m) +> t) = (0 : Fin 2) >> rep0 m t
      rw [ih]

theorem rep10_eq_pow (k : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ k) +> t = rep10 k t := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ, lb_append_append]
      change (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> t) =
        (1 : Fin 2) >> (0 : Fin 2) >> rep10 m t
      rw [ih]

theorem rep01_eq_pow (k : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ k) +> t = rep01 k t := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ, lb_append_append]
      change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ m) +> t) =
        (0 : Fin 2) >> (1 : Fin 2) >> rep01 m t
      rw [ih]

theorem rep1_add (a b : ℕ) (t : ListBlank (Fin 2)) :
    rep1 (a + b) t = rep1 a (rep1 b t) := by
  induction a with
  | zero => simp [rep1]
  | succ k ih => rw [Nat.succ_add]; exact congrArg ((1 : Fin 2) >> ·) ih

theorem rep0_add (a b : ℕ) (t : ListBlank (Fin 2)) :
    rep0 (a + b) t = rep0 a (rep0 b t) := by
  induction a with
  | zero => simp [rep0]
  | succ k ih => rw [Nat.succ_add]; exact congrArg ((0 : Fin 2) >> ·) ih

theorem rep10_add (a b : ℕ) (t : ListBlank (Fin 2)) :
    rep10 (a + b) t = rep10 a (rep10 b t) := by
  induction a with
  | zero => simp [rep10]
  | succ k ih => rw [Nat.succ_add]; exact congrArg (fun x => (1 : Fin 2) >> (0 : Fin 2) >> x) ih

theorem rep01_add (a b : ℕ) (t : ListBlank (Fin 2)) :
    rep01 (a + b) t = rep01 a (rep01 b t) := by
  induction a with
  | zero => simp [rep01]
  | succ k ih => rw [Nat.succ_add]; exact congrArg (fun x => (0 : Fin 2) >> (1 : Fin 2) >> x) ih

theorem encL_nil : encGuardedHalf specL [] = default := rfl
theorem encR_nil : encGuardedHalf specR [] = default := rfl

theorem encL_o1 (d : ℕ) (r : List (TokL × ℕ)) :
    encGuardedHalf specL ((.o1, d) :: r) = rep1 (d + 1) (encGuardedHalf specL r) := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL r = _
  simp only [Nat.one_mul]
  exact rep1_eq_pow (d + 1) _

theorem encL_w10 (d : ℕ) (r : List (TokL × ℕ)) :
    encGuardedHalf specL ((.w10, d) :: r) = rep10 (d + 1) (encGuardedHalf specL r) := by
  change (([1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL r = _
  simp only [Nat.one_mul]
  exact rep10_eq_pow (d + 1) _

theorem encR_t1 (d : ℕ) (r : List (TokR × ℕ)) :
    encGuardedHalf specR ((.t1, d) :: r) = rep1 (d + 1) (encGuardedHalf specR r) := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR r = _
  simp only [Nat.one_mul]
  exact rep1_eq_pow (d + 1) _

theorem encR_t01 (d : ℕ) (r : List (TokR × ℕ)) :
    encGuardedHalf specR ((.t01, d) :: r) = rep01 (d + 1) (encGuardedHalf specR r) := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR r = _
  simp only [Nat.one_mul]
  exact rep01_eq_pow (d + 1) _

theorem encR_t0 (d : ℕ) (r : List (TokR × ℕ)) :
    encGuardedHalf specR ((.t0, d) :: r) = rep0 (d + 1) (encGuardedHalf specR r) := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR r = _
  simp only [Nat.one_mul]
  exact rep0_eq_pow (d + 1) _

/-! ## Section 5: Stack Helper Soundness (`valid`, `enc`, `bitLen`, `HalfUpdateGLC`) -/

theorem validL_tail {x : TokL × ℕ} {r : List (TokL × ℕ)} (h : validL (x :: r) = true) :
    validL r = true := by
  cases x with
  | mk t d =>
      cases r with
      | nil => rfl
      | cons y ys =>
          rcases y with ⟨t2, d2⟩
          cases t <;> cases t2 <;> simp [validL] at h ⊢ <;> exact h

theorem validR_tail {x : TokR × ℕ} {r : List (TokR × ℕ)} (h : validR (x :: r) = true) :
    validR r = true := by
  cases x with
  | mk t d =>
      cases r with
      | nil => rfl
      | cons y ys =>
          rcases y with ⟨t2, d2⟩
          cases t <;> cases t2 <;> simp [validR] at h ⊢ <;> exact h

theorem validL_bumpL (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (bumpL k L) = true := by
  cases k with
  | zero => exact h
  | succ k' =>
      cases L with
      | nil => cases k' <;> rfl
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 =>
              cases xs with
              | nil => simp [validL] at h
              | cons y ys =>
                  rcases y with ⟨t2, d2⟩
                  cases t2 with
                  | o1 => simp [validL] at h
                  | w10 => simp only [bumpL, validL] at h ⊢; exact h
          | w10 =>
              cases xs with
              | nil => simp [bumpL, validL]
              | cons y ys =>
                  rcases y with ⟨t2, d2⟩
                  cases t2 with
                  | w10 => simp [validL] at h
                  | o1 => simp only [bumpL, validL] at h ⊢; exact h

theorem validL_pushW10 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushW10 k L) = true := by
  cases k with
  | zero => exact h
  | succ k' =>
      cases L with
      | nil => rfl
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 => exact h
          | w10 =>
              cases xs with
              | nil => rfl
              | cons y ys =>
                  rcases y with ⟨t2, d2⟩
                  cases t2 with
                  | w10 => simp [validL] at h
                  | o1 => exact h

theorem validR_pushT1 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushT1 k R) = true := by
  cases k with
  | zero => exact h
  | succ k' =>
      cases R with
      | nil => rfl
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | t1 =>
              cases xs with
              | nil => rfl
              | cons y ys =>
                  rcases y with ⟨t2, d2⟩
                  cases t2 with
                  | t1 => simp [validR] at h
                  | t01 => exact h
                  | t0 => exact h
          | t01 => exact h
          | t0 => exact h

theorem validR_pushT01 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushT01 k R) = true := by
  cases k with
  | zero => exact h
  | succ k' =>
      cases R with
      | nil => rfl
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | t01 =>
              cases xs with
              | nil => rfl
              | cons y ys =>
                  rcases y with ⟨t2, d2⟩
                  cases t2 with
                  | t01 => simp [validR] at h
                  | t1 => exact h
                  | t0 => exact h
          | t1 => exact h
          | t0 => exact h

theorem validR_push0R {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (push0R R) = true := by
  cases R with
  | nil => rfl
  | cons x xs =>
      rcases x with ⟨t, d⟩
      cases t with
      | t1 =>
          cases d with
          | zero => exact validR_pushT01 1 (validR_tail h)
          | succ d' =>
              cases xs with
              | nil => rfl
              | cons y ys =>
                  rcases y with ⟨t2, _⟩
                  cases t2 with
                  | t1 => simp [validR] at h
                  | t01 => exact h
                  | t0 => exact h
      | t01 => exact h
      | t0 =>
          cases xs with
          | nil => simp [validR] at h
          | cons y ys =>
              rcases y with ⟨t2, _⟩
              cases t2 with
              | t1 => simp [validR] at h
              | t0 => simp [validR] at h
              | t01 => exact h

theorem encL_bumpL (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (bumpL k L) = rep1 k (encGuardedHalf specL L) := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases L with
      | nil =>
          cases k' with
          | zero =>
              change (1 : Fin 2) >> (0 : Fin 2) >> default = (1 : Fin 2) >> default
              rw [zero_cons_default_fin2]
          | succ k'' =>
              simp only [bumpL, encL_o1, encL_w10, rep10]
              change rep1 (k'' + 1) ((1 : Fin 2) >> (0 : Fin 2) >> default) = rep1 (k'' + 2) default
              rw [zero_cons_default_fin2]
              exact (rep1_add (k'' + 1) 1 default).symm
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 =>
              simp only [bumpL, encL_o1]
              rw [show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, rep1_add]
          | w10 =>
              simp only [bumpL, encL_o1]

theorem encL_pushW10 (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushW10 k L) = rep10 k (encGuardedHalf specL L) := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases L with
      | nil => simp [pushW10, encL_w10]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 => simp [pushW10, encL_w10]
          | w10 =>
              simp only [pushW10, encL_w10]
              rw [show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, rep10_add]

theorem encR_pushT1 (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushT1 k R) = rep1 k (encGuardedHalf specR R) := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases R with
      | nil => simp [pushT1, encR_t1]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | t1 =>
              simp only [pushT1, encR_t1]
              rw [show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, rep1_add]
          | t01 => simp [pushT1, encR_t1]
          | t0 => simp [pushT1, encR_t1]

theorem encR_pushT01 (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushT01 k R) = rep01 k (encGuardedHalf specR R) := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases R with
      | nil => simp [pushT01, encR_t01]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | t01 =>
              simp only [pushT01, encR_t01]
              rw [show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, rep01_add]
          | t1 => simp [pushT01, encR_t01]
          | t0 => simp [pushT01, encR_t01]

theorem encR_push0R (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push0R R) = (0 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil => exact zero_cons_default_fin2.symm
  | cons x xs =>
      rcases x with ⟨t, d⟩
      cases t with
      | t1 =>
          cases d with
          | zero =>
              simp only [push0R, encR_pushT01, encR_t1, rep1, rep01]
          | succ d' =>
              simp only [push0R, encR_t01, encR_t1, rep01, rep1]
      | t01 => simp [push0R, encR_t0, rep0]
      | t0 => simp [push0R, encR_t0, rep0]

/-! ### Reusable `HalfUpdateGLC` + `bitLen` lemmas -/

theorem half_refl {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (xs : List (Tok × ℕ)) : HalfUpdateGLC spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, by omega, rfl, rfl, rfl⟩

theorem bitLen_bumpL (k : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL L + k ≤ guardedStackBitLen specL (bumpL k L) ∧
    guardedStackBitLen specL (bumpL k L) ≤ guardedStackBitLen specL L + k + 1 := by
  cases k with
  | zero => simp [bumpL]
  | succ k' =>
      cases L with
      | nil =>
          cases k' with
          | zero => simp [bumpL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]
          | succ k'' =>
              simp [bumpL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 => simp [bumpL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]; omega
          | w10 => simp [bumpL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]; omega

theorem half_bumpL (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, wr ≤ k + 1 ∧ HalfUpdateGLC specL L (bumpL k L) 0 wr false := by
  cases k with
  | zero => exact ⟨0, by omega, half_refl specL L⟩
  | succ k' =>
      cases L with
      | nil =>
          cases k' with
          | zero =>
              refine ⟨2, by omega, Or.inl ⟨[], [(.w10, 0)], [], rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]
          | succ k'' =>
              refine ⟨k'' + 3, by omega, Or.inl ⟨[], [(.o1, k''), (.w10, 0)], [], rfl, rfl,
                by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 =>
              refine ⟨k' + 1, by omega, Or.inr ⟨[], [], .o1, d, d + k' + 1, xs, rfl,
                by simp [bumpL], by decide, by simp, ?_, ?_, ?_⟩⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · simp; omega
          | w10 =>
              refine ⟨k' + 1, by omega, Or.inl ⟨[], [(.o1, k')], (.w10, d) :: xs, rfl,
                by simp [bumpL], by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]

theorem half_pushW10 (k : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushW10 k L) = guardedStackBitLen specL L + 2 * k ∧
    HalfUpdateGLC specL L (pushW10 k L) 0 (2 * k) false := by
  cases k with
  | zero => exact ⟨by simp [pushW10], half_refl specL L⟩
  | succ k' =>
      cases L with
      | nil =>
          refine ⟨by simp [pushW10, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10],
            Or.inl ⟨[], [(.w10, k')], [], rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 =>
              refine ⟨by simp [pushW10, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]; omega,
                Or.inl ⟨[], [(.w10, k')], (.o1, d) :: xs, rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]
          | w10 =>
              refine ⟨by simp [pushW10, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]; omega,
                Or.inr ⟨[], [], .w10, d, d + k' + 1, xs, rfl, by simp [pushW10], by decide,
                  by simp, ?_, ?_, ?_⟩⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · simp; omega

theorem half_bump_pushW10 (a : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (bumpL (a + 1) (pushW10 1 L)) = guardedStackBitLen specL L + (a + 3) ∧
    HalfUpdateGLC specL L (bumpL (a + 1) (pushW10 1 L)) 0 (a + 3) false := by
  cases L with
  | nil =>
      refine ⟨by simp [pushW10, bumpL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10],
        Or.inl ⟨[], [(.o1, a), (.w10, 0)], [], rfl, by simp [pushW10, bumpL], by simp, rfl, ?_, rfl⟩⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]
  | cons x xs =>
      rcases x with ⟨t, d⟩
      cases t with
      | o1 =>
          refine ⟨by simp [pushW10, bumpL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]; omega,
            Or.inl ⟨[], [(.o1, a), (.w10, 0)], (.o1, d) :: xs, rfl, by simp [pushW10, bumpL],
              by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]
      | w10 =>
          refine ⟨by simp [pushW10, bumpL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]; omega,
            Or.inr ⟨[], [(.o1, a)], .w10, d, d + 1, xs, rfl, by simp [pushW10, bumpL], by decide,
              by simp, ?_, ?_, ?_⟩⟩
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1]; simp [specL]
          · simp

theorem half_pushW10_bumpL2 (m : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL L + (2 * m + 2) ≤ guardedStackBitLen specL (pushW10 m (bumpL 2 L)) ∧
    ∃ wr, wr ≤ 2 * m + 3 ∧ HalfUpdateGLC specL L (pushW10 m (bumpL 2 L)) 0 wr false := by
  have hb := bitLen_bumpL 2 L
  have hp := half_pushW10 m (bumpL 2 L)
  refine ⟨by omega, ?_⟩
  cases m with
  | zero =>
      rcases half_bumpL 2 L with ⟨wr, hwr, hh⟩
      exact ⟨wr, by omega, hh⟩
  | succ m' =>
      cases L with
      | nil =>
          refine ⟨2 * (m' + 1) + 3, by omega,
            Or.inl ⟨[], [(.w10, m'), (.o1, 0), (.w10, 0)], [], rfl, by simp [pushW10, bumpL],
              by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | o1 =>
              refine ⟨2 * (m' + 1) + 2, by omega,
                Or.inr ⟨[], [(.w10, m')], .o1, d, d + 2, xs, rfl, by simp [pushW10, bumpL],
                  by decide, by simp, ?_, ?_, ?_⟩⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]
              · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_w10]; simp [specL]
              · simp
          | w10 =>
              refine ⟨2 * (m' + 1) + 2, by omega,
                Or.inl ⟨[], [(.w10, m'), (.o1, 1)], (.w10, d) :: xs, rfl, by simp [pushW10, bumpL],
                  by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_L_o1, guardedFrameBitLen_L_w10]

theorem half_pushT1 (k : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushT1 k R) = guardedStackBitLen specR R + k ∧
    HalfUpdateGLC specR R (pushT1 k R) 0 k false := by
  cases k with
  | zero => exact ⟨by simp [pushT1], half_refl specR R⟩
  | succ k' =>
      cases R with
      | nil =>
          refine ⟨by simp [pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1],
            Or.inl ⟨[], [(.t1, k')], [], rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | t1 =>
              refine ⟨by simp [pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; omega,
                Or.inr ⟨[], [], .t1, d, d + k' + 1, xs, rfl, by simp [pushT1], by decide,
                  by simp, ?_, ?_, ?_⟩⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · simp; omega
          | t01 =>
              refine ⟨by simp [pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; omega,
                Or.inl ⟨[], [(.t1, k')], (.t01, d) :: xs, rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]
          | t0 =>
              refine ⟨by simp [pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; omega,
                Or.inl ⟨[], [(.t1, k')], (.t0, d) :: xs, rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]

theorem half_pushT01 (k : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushT01 k R) = guardedStackBitLen specR R + 2 * k ∧
    HalfUpdateGLC specR R (pushT01 k R) 0 (2 * k) false := by
  cases k with
  | zero => exact ⟨by simp [pushT01], half_refl specR R⟩
  | succ k' =>
      cases R with
      | nil =>
          refine ⟨by simp [pushT01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01],
            Or.inl ⟨[], [(.t01, k')], [], rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]
      | cons x xs =>
          rcases x with ⟨t, d⟩
          cases t with
          | t01 =>
              refine ⟨by simp [pushT01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]; omega,
                Or.inr ⟨[], [], .t01, d, d + k' + 1, xs, rfl, by simp [pushT01], by decide,
                  by simp, ?_, ?_, ?_⟩⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · simp; omega
          | t1 =>
              refine ⟨by simp [pushT01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]; omega,
                Or.inl ⟨[], [(.t01, k')], (.t1, d) :: xs, rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]
          | t0 =>
              refine ⟨by simp [pushT01, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]; omega,
                Or.inl ⟨[], [(.t01, k')], (.t0, d) :: xs, rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t01]

theorem half_pushT1_pushT01 (q : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushT1 1 (pushT01 (q + 1) R)) =
      guardedStackBitLen specR R + (2 * q + 3) ∧
    HalfUpdateGLC specR R (pushT1 1 (pushT01 (q + 1) R)) 0 (2 * q + 3) false := by
  cases R with
  | nil =>
      refine ⟨by simp [pushT01, pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega,
        Or.inl ⟨[], [(.t1, 0), (.t01, q)], [], rfl, by simp [pushT01, pushT1], by simp, rfl, ?_, rfl⟩⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega
  | cons x xs =>
      rcases x with ⟨t, d⟩
      cases t with
      | t01 =>
          refine ⟨by simp [pushT01, pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega,
            Or.inr ⟨[], [(.t1, 0)], .t01, d, d + q + 1, xs, rfl, by simp [pushT01, pushT1],
              by decide, by simp, ?_, ?_, ?_⟩⟩
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1]; simp [specR]; omega
          · simp; omega
      | t1 =>
          refine ⟨by simp [pushT01, pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega,
            Or.inl ⟨[], [(.t1, 0), (.t01, q)], (.t1, d) :: xs, rfl, by simp [pushT01, pushT1],
              by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega
      | t0 =>
          refine ⟨by simp [pushT01, pushT1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega,
            Or.inl ⟨[], [(.t1, 0), (.t01, q)], (.t0, d) :: xs, rfl, by simp [pushT01, pushT1],
              by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t1, guardedFrameBitLen_R_t01]; omega

/-- Prepending `u` to the LHS of a `HalfUpdateGLC` (when `HalfUpdateGLC` touches `r` -> `r'`). -/
theorem half_prepend_u {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {r r' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (u : List (Tok × ℕ))
    (h : HalfUpdateGLC spec r r' rd wr p) :
    HalfUpdateGLC spec (u ++ r) r' (guardedStackBitLen spec u + rd) wr p := by
  rcases h with ⟨u0, v0, rest, h1, h2, hlen, hrd, hwr, hp⟩ |
    ⟨u0, v0, t, d, d', rest, h1, h2, hst, hlen, hrd, hwr, hp⟩
  · refine Or.inl ⟨u ++ u0, v0, rest, by rw [h1, List.append_assoc], h2,
      by simp; omega, by rw [guardedStackBitLen_append, hrd], hwr, hp⟩
  · refine Or.inr ⟨u ++ u0, v0, t, d, d', rest, by rw [h1, List.append_assoc], h2,
      hst, by simp; omega, by rw [guardedStackBitLen_append, hrd]; omega, hwr, hp⟩

/-- Prepending `v` to the RHS of a `HalfUpdateGLC` (if `v.length + v0.length ≤ u0.length + 4`). -/
theorem half_prepend_v {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    {u_pre v_pre r r' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdateGLC spec r r' rd wr p)
    (hlen_ok : ∀ u0 v0, v0.length ≤ u0.length + 4 →
      (v_pre ++ v0).length ≤ (u_pre ++ u0).length + 4) :
    HalfUpdateGLC spec (u_pre ++ r) (v_pre ++ r')
      (guardedStackBitLen spec u_pre + rd) (guardedStackBitLen spec v_pre + wr) p := by
  rcases h with ⟨u0, v0, rest, h1, h2, hlen, hrd, hwr, hp⟩ |
    ⟨u0, v0, t, d, d', rest, h1, h2, hst, hlen, hrd, hwr, hp⟩
  · refine Or.inl ⟨u_pre ++ u0, v_pre ++ v0, rest,
      by rw [h1, List.append_assoc], by rw [h2, List.append_assoc],
      hlen_ok u0 v0 hlen,
      by rw [guardedStackBitLen_append, hrd],
      by rw [guardedStackBitLen_append, hwr], hp⟩
  · refine Or.inr ⟨u_pre ++ u0, v_pre ++ v0, t, d, d', rest,
      by rw [h1, List.append_assoc], by rw [h2, List.append_assoc],
      hst, hlen_ok u0 v0 hlen,
      by rw [guardedStackBitLen_append, hrd]; omega,
      by rw [guardedStackBitLen_append, hwr]; omega, hp⟩

theorem half_push0R_after_t1 {r : List (TokR × ℕ)} (hv : validR ((.t1, 0) :: r) = true) :
    ∃ wr, wr ≤ 1 ∧ HalfUpdateGLC specR r (push0R r) 0 wr false := by
  cases r with
  | nil => exact ⟨0, by omega, half_refl specR []⟩
  | cons x xs =>
      rcases x with ⟨t, d⟩
      cases t with
      | t1 => simp [validR] at hv
      | t01 =>
          refine ⟨1, by omega, Or.inl ⟨[], [(.t0, 0)], (.t01, d) :: xs, rfl, rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen_R_t0]
      | t0 =>
          refine ⟨1, by omega, Or.inr ⟨[], [], .t0, d, d + 1, xs, rfl, rfl, by decide, by simp, ?_, ?_, ?_⟩⟩
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]
          · simp


/-! ## Section 6: `ReachesInLastDir` Combinators & Raw `target_tm_204` Transitions -/

/-- Exact `n`-step reachability PLUS unconditional `GSFinalStepDir` (`LastMoveMatchesDir`). -/
def ReachesInLastDir (n : ℕ) (d : Dir) (c₁ c₂ : Cfg (Fin 2) (Fin 6)) : Prop :=
  1 ≤ n ∧ multiStep target_tm_204 c₁ n = some c₂ ∧ GSFinalStepDir target_tm_204 c₁ n d

theorem multiStep_add {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (a b : ℕ) (c₁ c₂ c₃ : Cfg Γ Λ)
    (h1 : multiStep M c₁ a = some c₂) (h2 : multiStep M c₂ b = some c₃) :
    multiStep M c₁ (a + b) = some c₃ := by
  induction b generalizing c₃ with
  | zero =>
      simp only [multiStep, Function.iterate_zero_apply, Option.some.injEq] at h2
      subst h2; simpa using h1
  | succ k ih =>
      simp only [multiStep, Function.iterate_succ_apply'] at h2 ⊢
      cases hm : (fun x => Option.bind x (step M))^[k] (some c₂) with
      | none => rw [hm] at h2; cases h2
      | some cm =>
          rw [hm] at h2
          have hprev := ih cm hm
          have heq : a + (k + 1) = (a + k) + 1 := by omega
          rw [heq, Function.iterate_succ_apply']
          change Option.bind (multiStep M c₁ (a + k)) (step M) = some c₃
          rw [hprev]; exact h2

theorem rld_step1 (c₁ c₂ : Cfg (Fin 2) (Fin 6)) (d : Dir)
    (hstep : step target_tm_204 c₁ = some c₂)
    (hdir : gsStepMoveDir target_tm_204 c₁ = some d) :
    ReachesInLastDir 1 d c₁ c₂ :=
  ⟨le_refl 1, by simpa [multiStep] using hstep, ⟨c₁, rfl, hdir⟩⟩

theorem rld_trans {m n : ℕ} {d : Dir} {a b c : Cfg (Fin 2) (Fin 6)}
    (h1 : multiStep target_tm_204 a m = some b)
    (h2 : ReachesInLastDir n d b c) :
    ReachesInLastDir (m + n) d a c := by
  rcases h2 with ⟨hn, hms, c_prev, hprev, hdir⟩
  refine ⟨by omega, multiStep_add target_tm_204 m n a b c h1 hms,
    ⟨c_prev, ?_, hdir⟩⟩
  rw [show m + n - 1 = m + (n - 1) by omega]
  exact multiStep_add target_tm_204 m (n - 1) a b c_prev h1 hprev

theorem rld_cast {m n : ℕ} {d : Dir} {a b : Cfg (Fin 2) (Fin 6)}
    (h : ReachesInLastDir m d a b) (heq : m = n) : ReachesInLastDir n d a b := heq ▸ h

theorem head_default_fin2 : (default : ListBlank (Fin 2)).head = 0 := rfl
theorem tail_default_fin2 : (default : ListBlank (Fin 2)).tail = default := rfl

theorem step_mCL_nil_zero (r : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.right
      ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r))
      (((1 : Fin 2) >> (1 : Fin 2) >> default) {{(4 : Fin 6)}}> r) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> default) {{(3 : Fin 6)}}> ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mCL_zero (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 3 Dir.right
      (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{(2 : Fin 6)}} r)
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(4 : Fin 6)}}> r) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) {{(3 : Fin 6)}}> ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mCL_one (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 1 Dir.left
      (((1 : Fin 2) >> l) <{{(2 : Fin 6)}} r)
      (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  refine rld_step1 _ _ Dir.left ?_ ?_
  · simp [step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem phase_mCL_drain : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm_204 ((rep1 k l) <{{(2 : Fin 6)}} r) k =
      some (l <{{(2 : Fin 6)}} (rep1 k r))
  | 0, l, r => rfl
  | k + 1, l, r => by
      have h1 := (step_mCL_one (rep1 k l) r).2.1
      have h2 := phase_mCL_drain k l ((1 : Fin 2) >> r)
      have hrep : rep1 k ((1 : Fin 2) >> r) = rep1 (k + 1) r := (rep1_add k 1 r).symm
      rw [hrep] at h2
      have hm := multiStep_add target_tm_204 1 k _ _ _ h1 h2
      have hstep : 1 + k = k + 1 := by omega
      rwa [hstep] at hm

theorem phase_mCL_drain_dir (d : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesInLastDir (d + 1) Dir.left
      ((rep1 (d + 1) l) <{{(2 : Fin 6)}} r)
      (l <{{(2 : Fin 6)}} (rep1 (d + 1) r)) := by
  have h1 : multiStep target_tm_204 ((rep1 (d + 1) l) <{{(2 : Fin 6)}} r) d =
      some (((1 : Fin 2) >> l) <{{(2 : Fin 6)}} (rep1 d r)) := by
    have hp := phase_mCL_drain d ((1 : Fin 2) >> l) r
    have hl : rep1 d ((1 : Fin 2) >> l) = rep1 (d + 1) l := (rep1_add d 1 l).symm
    rw [hl] at hp; exact hp
  have h2 := step_mCL_one l (rep1 d r)
  have hr : (1 : Fin 2) >> rep1 d r = rep1 (d + 1) r := rfl
  rw [hr] at h2
  exact rld_trans h1 h2

theorem step_mBL_nil (r : ListBlank (Fin 2)) :
    ReachesInLastDir 1 Dir.left
      ((default : ListBlank (Fin 2)) <{{(1 : Fin 6)}} r)
      ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  refine rld_step1 _ _ Dir.left ?_ ?_
  · simp [step, target_tm_204, Tape.write, Tape.move, head_default_fin2, tail_default_fin2]
  · simp [gsStepMoveDir, target_tm_204, head_default_fin2]

theorem step_mBL_zero (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.right
      (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{(1 : Fin 6)}} r)
      (((1 : Fin 2) >> l) {{(0 : Fin 6)}}> ((1 : Fin 2) >> r)) := by
  refine ⟨by omega, ?_, ⟨((0 : Fin 2) >> l) <{{(5 : Fin 6)}} ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mBL_one (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 3 Dir.left
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{(1 : Fin 6)}} r)
      (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  refine ⟨by omega, ?_, ⟨((0 : Fin 2) >> l) <{{(1 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mBL_two (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.left
      (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{(1 : Fin 6)}} r)
      (l <{{(1 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) <{{(5 : Fin 6)}} ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem phase_mBL_drain : ∀ (q : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm_204 ((rep1 (2 * q) l) <{{(1 : Fin 6)}} r) (2 * q) =
      some (l <{{(1 : Fin 6)}} (rep01 q r))
  | 0, l, r => rfl
  | q + 1, l, r => by
      have hheq : rep1 (2 * (q + 1)) l = (1 : Fin 2) >> (1 : Fin 2) >> rep1 (2 * q) l := by
        rw [show 2 * (q + 1) = (2 * q) + 2 by omega]; rfl
      rw [hheq]
      have h1 := (step_mBL_two (rep1 (2 * q) l) r).2.1
      have h2 := phase_mBL_drain q l ((0 : Fin 2) >> (1 : Fin 2) >> r)
      have hr : rep01 q ((0 : Fin 2) >> (1 : Fin 2) >> r) = rep01 (q + 1) r := (rep01_add q 1 r).symm
      rw [hr] at h2
      have hm := multiStep_add target_tm_204 2 (2 * q) _ _ _ h1 h2
      exact (show 2 + 2 * q = 2 * (q + 1) by omega) ▸ hm

theorem phase_mBL_drain_dir (q : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesInLastDir (2 * (q + 1)) Dir.left
      ((rep1 (2 * (q + 1)) l) <{{(1 : Fin 6)}} r)
      (l <{{(1 : Fin 6)}} (rep01 (q + 1) r)) := by
  have h1 : multiStep target_tm_204 ((rep1 (2 * (q + 1)) l) <{{(1 : Fin 6)}} r) (2 * q) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{(1 : Fin 6)}} (rep01 q r)) := by
    have hp := phase_mBL_drain q ((1 : Fin 2) >> (1 : Fin 2) >> l) r
    have hl : rep1 (2 * q) ((1 : Fin 2) >> (1 : Fin 2) >> l) = rep1 (2 * (q + 1)) l := by
      rw [show 2 * (q + 1) = 2 * q + 2 by omega, rep1_add]; rfl
    rw [hl] at hp; exact hp
  have h2 := step_mBL_two l (rep01 q r)
  exact rld_cast (rld_trans h1 h2) (by omega)

theorem step_mAR_nil (l : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.left
      (l {{(0 : Fin 6)}}> (default : ListBlank (Fin 2)))
      (((1 : Fin 2) >> l) <{{(2 : Fin 6)}} ((1 : Fin 2) >> default)) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) {{(1 : Fin 6)}}> default, ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
  · simp [gsStepMoveDir, target_tm_204, head_default_fin2]

theorem step_mAR_10 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.right
      (l {{(0 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> r))
      (((1 : Fin 2) >> (0 : Fin 2) >> l) {{(0 : Fin 6)}}> r) := by
  refine ⟨by omega, ?_, ⟨((0 : Fin 2) >> l) {{(5 : Fin 6)}}> ((0 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mAR_11 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 3 Dir.left
      (l {{(0 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> r))
      (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  refine ⟨by omega, ?_, ⟨((0 : Fin 2) >> l) <{{(1 : Fin 6)}} ((0 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mAR_01 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 3 Dir.left
      (l {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> r))
      (l <{{(1 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) <{{(5 : Fin 6)}} ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mAR_00 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.left
      (l {{(0 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> r))
      (((1 : Fin 2) >> l) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((0 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem phase_mAR_sweep01 : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm_204
      (l {{(0 : Fin 6)}}> ((1 : Fin 2) >> rep01 k r)) (2 * k) =
      some ((rep10 k l) {{(0 : Fin 6)}}> ((1 : Fin 2) >> r))
  | 0, l, r => rfl
  | k + 1, l, r => by
      have h1 := (step_mAR_10 l ((1 : Fin 2) >> rep01 k r)).2.1
      have h2 := phase_mAR_sweep01 k ((1 : Fin 2) >> (0 : Fin 2) >> l) r
      have hl : rep10 k ((1 : Fin 2) >> (0 : Fin 2) >> l) = rep10 (k + 1) l := (rep10_add k 1 l).symm
      rw [hl] at h2
      have hm := multiStep_add target_tm_204 2 (2 * k) _ _ _ h1 h2
      exact (show 2 + 2 * k = 2 * (k + 1) by omega) ▸ hm

theorem phase_mAR_sweep01_dir (m : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesInLastDir (2 * (m + 1)) Dir.right
      (l {{(0 : Fin 6)}}> ((1 : Fin 2) >> rep01 (m + 1) r))
      ((rep10 (m + 1) l) {{(0 : Fin 6)}}> ((1 : Fin 2) >> r)) := by
  have h1 : multiStep target_tm_204
      (l {{(0 : Fin 6)}}> ((1 : Fin 2) >> rep01 (m + 1) r)) (2 * m) =
      some ((rep10 m l) {{(0 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) := by
    have hp := phase_mAR_sweep01 m l ((0 : Fin 2) >> (1 : Fin 2) >> r)
    have hr : rep01 m ((0 : Fin 2) >> (1 : Fin 2) >> r) = rep01 (m + 1) r := (rep01_add m 1 r).symm
    rw [hr] at hp; exact hp
  have h2 := step_mAR_10 (rep10 m l) ((1 : Fin 2) >> r)
  exact rld_cast (rld_trans h1 h2) (by omega)

theorem step_mER_10 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.right
      (l {{(4 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> r))
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(0 : Fin 6)}}> r) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) {{(5 : Fin 6)}}> ((0 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mER_11 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 2 Dir.left
      (l {{(4 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> l) <{{(1 : Fin 6)}} ((0 : Fin 2) >> r)) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) {{(5 : Fin 6)}}> ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mER_01 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 4 Dir.right
      (l {{(4 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{(4 : Fin 6)}}> r) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> l) {{(3 : Fin 6)}}> ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem step_mER_001 (l r : ListBlank (Fin 2)) :
    ReachesInLastDir 3 Dir.right
      (l {{(4 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) {{(4 : Fin 6)}}> r) := by
  refine ⟨by omega, ?_, ⟨((1 : Fin 2) >> (0 : Fin 2) >> l) {{(3 : Fin 6)}}> ((1 : Fin 2) >> r), ?_, ?_⟩⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [gsStepMoveDir, target_tm_204]

theorem phase_mER_sweep1 : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm_204 (l {{(4 : Fin 6)}}> (rep01 k r)) (4 * k) =
      some ((rep1 (2 * k) l) {{(4 : Fin 6)}}> r)
  | 0, l, r => rfl
  | k + 1, l, r => by
      have h1 := (step_mER_01 l (rep01 k r)).2.1
      have h2 := phase_mER_sweep1 k ((1 : Fin 2) >> (1 : Fin 2) >> l) r
      have hl : rep1 (2 * k) ((1 : Fin 2) >> (1 : Fin 2) >> l) = rep1 (2 * (k + 1)) l := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, rep1_add]; rfl
      rw [hl] at h2
      have hm := multiStep_add target_tm_204 4 (4 * k) _ _ _ h1 h2
      exact (show 4 + 4 * k = 4 * (k + 1) by omega) ▸ hm

theorem phase_mER_sweep1_dir (m : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesInLastDir (4 * (m + 1)) Dir.right
      (l {{(4 : Fin 6)}}> (rep01 (m + 1) r))
      ((rep1 (2 * (m + 1)) l) {{(4 : Fin 6)}}> r) := by
  have h1 : multiStep target_tm_204 (l {{(4 : Fin 6)}}> (rep01 (m + 1) r)) (4 * m) =
      some ((rep1 (2 * m) l) {{(4 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
    have hp := phase_mER_sweep1 m l ((0 : Fin 2) >> (1 : Fin 2) >> r)
    have hr : rep01 m ((0 : Fin 2) >> (1 : Fin 2) >> r) = rep01 (m + 1) r := (rep01_add m 1 r).symm
    rw [hr] at hp; exact hp
  have h2 := step_mER_01 (rep1 (2 * m) l) r
  have hl : (1 : Fin 2) >> (1 : Fin 2) >> rep1 (2 * m) l = rep1 (2 * (m + 1)) l := by
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, rep1_add]; rfl
  rw [hl] at h2
  exact rld_cast (rld_trans h1 h2) (by omega)

/-- Exact halting lemmas (`k_halt ≤ 2`)! -/
theorem halt_mCL_zero (r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm_204
      ((default : ListBlank (Fin 2)) <{{(2 : Fin 6)}} ((0 : Fin 2) >> r)) 1 = some cfg_h ∧
      (step target_tm_204 cfg_h).isNone := by
  refine ⟨((1 : Fin 2) >> default) {{(3 : Fin 6)}}> ((0 : Fin 2) >> r), ?_, ?_⟩
  · simp [multiStep, step, target_tm_204, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
  · simp [step, target_tm_204]

theorem halt_mER_000 (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm_204
      (l {{(4 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) 2 = some cfg_h ∧
      (step target_tm_204 cfg_h).isNone := by
  refine ⟨((1 : Fin 2) >> (0 : Fin 2) >> l) {{(3 : Fin 6)}}> ((0 : Fin 2) >> r), ?_, ?_⟩
  · simp [multiStep, Function.iterate_succ_apply', step, target_tm_204, Tape.write, Tape.move]
  · simp [step, target_tm_204]


end BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA
