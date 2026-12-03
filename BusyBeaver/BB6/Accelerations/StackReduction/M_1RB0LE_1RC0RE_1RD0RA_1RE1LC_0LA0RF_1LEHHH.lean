/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`.

In the **Halving Tower (2-Adic Stack)** family, the machine enters a 5-mode (`mCR0`..`mCR4`)
asymmetric pair-stack (`encStack1L` with single-`0` separators on the left, `encStack4R` with
`0`-separators in `{1, 2, 3, 4}` on the right) parameterized by the boundary zero run.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
-- this machine (1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---)

-- ============================================================================
-- Block A: Shared Stack & Internal `(Z, O)` Definitions (this machine)
-- ============================================================================

local notation "zB" => ListBlank (Fin 2)
set_option maxRecDepth 10000

open BusyBeaver.PairStack Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by
      (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))

/-- Five pair-stack hub modes corresponding to `0..4` leading zeros on the `Z`-stack. -/
private inductive StackMode where
  | mCR0
  | mCR1
  | mCR2
  | mCR3
  | mCR4
deriving DecidableEq, Repr

@[simp]
private def modeZero : StackMode → ℕ
  | .mCR0 => 0
  | .mCR1 => 1
  | .mCR2 => 2
  | .mCR3 => 3
  | .mCR4 => 4

@[simp]
private def modeOfZero : ℕ → StackMode
  | 0 => .mCR0
  | 1 => .mCR1
  | 2 => .mCR2
  | 3 => .mCR3
  | _ => .mCR4

private theorem modeZero_modeOfZero {z : ℕ} (hz : z ≤ 4) : modeZero (modeOfZero z) = z := by
  rcases z with _ | _ | _ | _ | _ | z <;> (simp [modeOfZero, modeZero]; try omega)

private def encStack4L : List (ℕ × ℕ) → zB := PairStack.encLeftParam 1 0 1 1 1 4
private def encStack4R : List (ℕ × ℕ) → zB := PairStack.encRightParam 1 0 1 1 1 4
private def encStack1L : List (ℕ × ℕ) → zB := PairStack.encLeftParam 1 0 1 1 1 1
private def encStack1R : List (ℕ × ℕ) → zB := PairStack.encRightParam 1 0 1 1 1 1

private theorem encLeftParam_eq_encRightParam (dSym sSym : Fin 2) (stride offset sep maxSep : ℕ) :
    ∀ S : List (ℕ × ℕ),
      PairStack.encLeftParam dSym sSym stride offset sep maxSep S =
        PairStack.encRightParam dSym sSym stride offset sep maxSep S
  | [] => rfl
  | (a, b) :: S => by
    simp only [PairStack.encLeftParam_cons, PairStack.encRightParam_cons,
      encLeftParam_eq_encRightParam dSym sSym stride offset sep maxSep S]

private theorem encStack4L_eq_R (S : List (ℕ × ℕ)) : encStack4L S = encStack4R S :=
  encLeftParam_eq_encRightParam 1 0 1 1 1 4 S

private theorem encStack1L_eq_R (S : List (ℕ × ℕ)) : encStack1L S = encStack1R S :=
  encLeftParam_eq_encRightParam 1 0 1 1 1 1 S

private theorem encStack4L_head (a b : ℕ) (S : List (ℕ × ℕ)) : (encStack4L ((a,
  b) :: S)).head = 1 :=
  PairStack.encLeftParam_head 1 0 1 1 1 4 (by decide) a b S

private theorem encStack4R_head (a b : ℕ) (S : List (ℕ × ℕ)) : (encStack4R ((a,
  b) :: S)).head = 1 :=
  PairStack.encRightParam_head 1 0 1 1 1 4 (by decide) a b S

private theorem encStack1L_head (d b : ℕ) (S : List (ℕ × ℕ)) : (encStack1L ((d,
  b) :: S)).head = 1 :=
  PairStack.encLeftParam_head 1 0 1 1 1 1 (by decide) d b S

private theorem encStack1R_head (d b : ℕ) (S : List (ℕ × ℕ)) : (encStack1R ((d,
  b) :: S)).head = 1 :=
  PairStack.encRightParam_head 1 0 1 1 1 1 (by decide) d b S

private theorem ones_add2_append_tail_head (n : ℕ) (t : zB) :
    ((([(1 : Fin 2)] : List (Fin 2)) ^ (n + 2)) +> t).tail.head = 1 := by
  rw [show n + 2 = 2 + n by omega, list_pow_add, listblank_append_right_assoc]
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons]

private theorem encStack1L_not_surjective :
    ∃ t : zB, t.head = 1 ∧ ∀ S : List (ℕ × ℕ), encStack1L S ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro S h
  rcases S with _ | ⟨⟨_ | d, b⟩, S_tail⟩
  · have hh := congrArg Turing.ListBlank.head h
    simp [encStack1L, PairStack.encLeftParam] at hh
  · rcases S_tail with _ | ⟨p2, S'⟩
    · have hh := congrArg (fun x : zB => x.tail.tail.tail.head) h
      have hmod : b % 1 = 0 := Nat.mod_one b
      simp [encStack1L, PairStack.encLeftParam, hmod, pow_succ_list] at hh
    · have hh := congrArg (fun x : zB => x.tail.tail.head) h
      have hmod : b % 1 = 0 := Nat.mod_one b
      have hp := encStack1L_head p2.1 p2.2 S'
      simp only [encStack1L, PairStack.encLeftParam_cons, hmod, Nat.mul_zero, Nat.zero_add,
        pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
        Turing.ListBlank.head_cons] at hh
      rw [encStack1L] at hp
      exact absurd (hp.symm.trans hh) (by decide)
  · have hh := congrArg (fun x : zB => x.tail.head) h
    simp only [encStack1L, PairStack.encLeftParam_cons, show 1 * (d + 1) + 1 = d + 2 by omega,
      ones_add2_append_tail_head] at hh
    exact absurd hh (by decide)

private theorem encStack1R_not_surjective :
    ∃ t : zB, t.head = 1 ∧ ∀ S : List (ℕ × ℕ), encStack1R S ≠ t := by
  rcases encStack1L_not_surjective with ⟨t, ht, hne⟩
  exact ⟨t, ht, fun S => by rw [← encStack1L_eq_R]; exact hne S⟩

private theorem encStack4L_not_surjective :
    ∃ t : zB, t.head = 1 ∧ ∀ S : List (ℕ × ℕ), encStack4L S ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro S h
  rcases S with _ | ⟨⟨_ | a, b⟩, S_tail⟩
  · have hh := congrArg Turing.ListBlank.head h
    simp [encStack4L, PairStack.encLeftParam] at hh
  · rcases S_tail with _ | ⟨p2, S'⟩
    · have hh := congrArg (fun x : zB => x.tail.tail.tail.tail.tail.tail.head) h
      have hlt : b % 4 < 4 := Nat.mod_lt b (by decide)
      rcases hmod : b % 4 with _ | _ | _ | _ | k
      · simp [encStack4L, PairStack.encLeftParam, hmod, pow_succ_list] at hh
      · simp [encStack4L, PairStack.encLeftParam, hmod, pow_succ_list] at hh
      · simp [encStack4L, PairStack.encLeftParam, hmod, pow_succ_list] at hh
      · simp [encStack4L, PairStack.encLeftParam, hmod, pow_succ_list] at hh
      · omega
    · have hlt : b % 4 < 4 := Nat.mod_lt b (by decide)
      have hp := encStack4L_head p2.1 p2.2 S'
      rw [encStack4L] at hp
      rcases hmod : b % 4 with _ | _ | _ | _ | k
      · have hh := congrArg (fun x : zB => x.tail.tail.head) h
        simp only [encStack4L, PairStack.encLeftParam_cons, hmod, Nat.mul_zero, Nat.zero_add,
          pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
          Turing.ListBlank.head_cons] at hh
        exact absurd (hp.symm.trans hh) (by decide)
      · have hh := congrArg (fun x : zB => x.tail.tail.tail.head) h
        simp only [encStack4L, PairStack.encLeftParam_cons, hmod, Nat.mul_zero, Nat.zero_add,
          pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
          Turing.ListBlank.head_cons] at hh
        exact absurd (hp.symm.trans hh) (by decide)
      · have hh := congrArg (fun x : zB => x.tail.tail.tail.tail.head) h
        simp only [encStack4L, PairStack.encLeftParam_cons, hmod, Nat.mul_zero, Nat.zero_add,
          pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
          Turing.ListBlank.head_cons] at hh
        exact absurd (hp.symm.trans hh) (by decide)
      · have hh := congrArg (fun x : zB => x.tail.tail.tail.tail.tail.head) h
        simp only [encStack4L, PairStack.encLeftParam_cons, hmod, Nat.mul_zero, Nat.zero_add,
          pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
          listblank_append_cons, listblank_append_nil, Turing.ListBlank.tail_cons,
          Turing.ListBlank.head_cons] at hh
        exact absurd (hp.symm.trans hh) (by decide)
      · omega
  · have hh := congrArg (fun x : zB => x.tail.head) h
    simp only [encStack4L, PairStack.encLeftParam_cons, show 1 * (a + 1) + 1 = a + 2 by omega,
      ones_add2_append_tail_head] at hh
    exact absurd hh (by decide)

private theorem encStack4R_not_surjective :
    ∃ t : zB, t.head = 1 ∧ ∀ S : List (ℕ × ℕ), encStack4R S ≠ t := by
  rcases encStack4L_not_surjective with ⟨t, ht, hne⟩
  exact ⟨t, ht, fun S => by rw [← encStack4L_eq_R]; exact hne S⟩

/-- `Z`-side zero-run word `0^z ++ [1]`. -/
@[simp]
private def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

/-- `O`-side one-run word `1^(d+1) ++ [0]` (`maxSep = 1`). -/
@[simp]
private def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: oWord d

@[simp]
private def encZ : List ℕ → zB
  | [] => default
  | z :: Z => zWord z +> encZ Z

@[simp]
private def encO : List ℕ → zB
  | [] => default
  | d :: O => oWord d +> encO O

@[simp]
private def bumpO : List ℕ → List ℕ
  | [] => [0]
  | d :: O => (d + 1) :: O

@[simp]
private def push0Z : List ℕ → List ℕ
  | [] => []
  | z :: Z => (z + 1) :: Z

private theorem one_cons_encO (O : List ℕ) : (1 : Fin 2) >> encO O = encO (bumpO O) := by
  rcases O with _ | ⟨_ | d, O'⟩ <;> simp [bumpO, encO, oWord, ListBlank.append]

private theorem zero_cons_encZ (Z : List ℕ) : (0 : Fin 2) >> encZ Z = encZ (push0Z Z) := by
  cases Z <;> simp [push0Z, encZ, zWord]

private theorem zWord_eq_zeros_one (z : ℕ) (t : zB) :
    (([(0 : Fin 2)] : List (Fin 2)) ^ z) +> ((1 : Fin 2) >> t) = zWord z +> t := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, zWord, ih]

private theorem ones_succ_append_encZ (a : ℕ) (Z : List ℕ) :
    (([(1 : Fin 2)] : List (Fin 2)) ^ (a + 1)) +> encZ Z =
      (1 : Fin 2) >> encZ (List.replicate a 0 ++ Z) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil, List.replicate_zero]
  | succ a ih =>
    rw [show a + 1 + 1 = 1 + (a + 1) by omega, list_pow_add, listblank_append_right_assoc, ih]
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil, List.replicate_succ, encZ, zWord]

private theorem oWord_eq_ones_zero (d : ℕ) (t : zB) :
    (([(1 : Fin 2)] : List (Fin 2)) ^ (1 * d + 1)) +> ((([(0 : Fin 2)] : List (Fin 2)) ^ 1) +> t) =
      oWord d +> t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 1 * (d + 1) + 1 = 1 + (1 * d + 1) by omega, list_pow_add,
        listblank_append_right_assoc, ih]
    rfl

private def toO (S : List (ℕ × ℕ)) : List ℕ := S.map Prod.fst
private def fromO (O : List ℕ) : List (ℕ × ℕ) := O.map (fun d => (d, 0))

private theorem encStack1L_eq_encO (S : List (ℕ × ℕ)) : encStack1L S = encO (toO S) := by
  induction S with
  | nil => rfl
  | cons p S' ih =>
    rcases p with ⟨d, b⟩
    have hmod : b % 1 = 0 := Nat.mod_one b
    simp only [encStack1L, PairStack.encLeftParam_cons, hmod, Nat.add_zero,
      toO, List.map_cons, encO]
    rw [← encStack1L]
    rw [ih]
    exact oWord_eq_ones_zero d (encO (toO S'))

private theorem encStack1R_eq_encO (S : List (ℕ × ℕ)) : encStack1R S = encO (toO S) := by
  rw [← encStack1L_eq_R, encStack1L_eq_encO]

private theorem toO_fromO (O : List ℕ) : toO (fromO O) = O := by
  induction O with
  | nil => rfl
  | cons d O' ih => simp only [toO, fromO, List.map_cons]; exact congrArg (d :: ·) ih

private theorem encStack1L_fromO (O : List ℕ) : encStack1L (fromO O) = encO O := by
  rw [encStack1L_eq_encO, toO_fromO]

private theorem encStack1R_fromO (O : List ℕ) : encStack1R (fromO O) = encO O := by
  rw [encStack1R_eq_encO, toO_fromO]

private def stack4ToZ : ℕ → List (ℕ × ℕ) → List ℕ
  | _, [] => []
  | z, (a, b) :: S => z :: (List.replicate a 0 ++ stack4ToZ (1 + b % 4) S)

private theorem zeros_append_encStack4L (z : ℕ) (S : List (ℕ × ℕ)) :
    (([(0 : Fin 2)] : List (Fin 2)) ^ z) +> encStack4L S = encZ (stack4ToZ z S) := by
  induction S generalizing z with
  | nil =>
    simp [stack4ToZ, encStack4L, PairStack.encLeftParam]
  | cons p S' ih =>
    rcases p with ⟨a, b⟩
    simp only [stack4ToZ, encZ]
    rw [← zWord_eq_zeros_one]
    congr 1
    simp only [encStack4L, PairStack.encLeftParam_cons, Nat.one_mul]
    change (([(1 : Fin 2)] : List (Fin 2)) ^ (a + 1)) +>
      ((([(0 : Fin 2)] : List (Fin 2)) ^ (1 + b % 4)) +> encStack4L S') =
      (1 : Fin 2) >> encZ (List.replicate a 0 ++ stack4ToZ (1 + b % 4) S')
    rw [ih (1 + b % 4), ones_succ_append_encZ]

private theorem zeros_append_encStack4R (z : ℕ) (S : List (ℕ × ℕ)) :
    (([(0 : Fin 2)] : List (Fin 2)) ^ z) +> encStack4R S = encZ (stack4ToZ z S) := by
  rw [← encStack4L_eq_R, zeros_append_encStack4L]

private def AllLe4 (Z : List ℕ) : Prop := ∀ z ∈ Z, z ≤ 4

private theorem allLe4_nil : AllLe4 [] := fun _ h => nomatch h

private theorem allLe4_cons {z : ℕ} {Z : List ℕ} : AllLe4 (z :: Z) ↔ z ≤ 4 ∧ AllLe4 Z :=
  ⟨fun h => ⟨h z (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩,
   fun ⟨hz, hZ⟩ x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exacts [hz, hZ x hx']⟩

private def decodeZAux : List ℕ → (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ((0, 0), [])
  | 0 :: zs =>
    let r := decodeZAux zs
    ((r.1.1 + 1, r.1.2), r.2)
  | (z1 + 1) :: zs =>
    let r := decodeZAux zs
    ((0, z1), r.1 :: r.2)

private theorem stack4ToZ_decodeZAux : ∀ (zs : List ℕ), AllLe4 zs →
    ∀ z0 : ℕ, stack4ToZ z0 ((decodeZAux zs).1 :: (decodeZAux zs).2) = z0 :: zs := by
  intro zs
  induction zs with
  | nil => intro _ z0; rfl
  | cons z zs' ih =>
    intro hAll z0
    rw [allLe4_cons] at hAll
    cases z with
    | zero =>
      have ih0 := ih hAll.2 0
      dsimp only [decodeZAux]
      rcases hdec : decodeZAux zs' with ⟨⟨a, b⟩, S'⟩
      rw [hdec] at ih0
      dsimp only [stack4ToZ] at ih0 ⊢
      have htail : List.replicate a 0 ++ stack4ToZ (1 + b % 4) S' = zs' :=
        (List.cons.inj ih0).2
      rw [List.replicate_succ, List.cons_append, htail]
    | succ z1 =>
      have hmod : 1 + z1 % 4 = z1 + 1 := by omega
      have ih1 := ih hAll.2 (z1 + 1)
      dsimp only [decodeZAux]
      change z0 :: stack4ToZ (1 + z1 % 4) ((decodeZAux zs').1 :: (decodeZAux zs').2) =
        z0 :: (z1 + 1) :: zs'
      rw [hmod, ih1]

private theorem decodeZ_exists {Z : List ℕ} (hZ : AllLe4 Z) :
    ∃ (m : StackMode) (S : List (ℕ × ℕ)), stack4ToZ (modeZero m) S = Z := by
  rcases Z with _ | ⟨z0, zs⟩
  · exact ⟨.mCR0, [], rfl⟩
  · rw [allLe4_cons] at hZ
    refine ⟨modeOfZero z0, (decodeZAux zs).1 :: (decodeZAux zs).2, ?_⟩
    rw [modeZero_modeOfZero hZ.1]
    exact stack4ToZ_decodeZAux zs hZ.2 z0

@[simp]
private def tok0 (W : zB) : zB := (0 : Fin 2) >> W

@[simp]
private def tok1 (W : zB) : zB := (1 : Fin 2) >> W

@[simp]
private def tok01 (W : zB) : zB := tok0 (tok1 W)

-- ============================================================================
-- Block B: Machine-Specific `FwdC`/`Ret*` Configurations (this machine)
-- ============================================================================

@[simp]
private def FwdC (L : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO L) <{{0}} W
@[simp]
private def RetD (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO M) {{1}}> W
@[simp]
private def RetE (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO M) {{2}}> W
@[simp]
private def RetF (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((1 : Fin 2) >> encO M) {{3}}> W
@[simp]
private def RetB (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO M) {{4}}> W
@[simp]
private def RetC (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((0 : Fin 2) >> encO M) {{0}}> W
@[simp]
private def RetA (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((0 : Fin 2) >> encO M) {{5}}> W
@[simp]
private def RetB0 (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((0 : Fin 2) >> encO M) {{4}}> W
@[simp]
private def RetA0 (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> (0 : Fin 2) >> encO M) {{5}}> W

private theorem reachPlus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

-- ============================================================================
-- Block C (Part 2a): Opaque-`W` `FwdC`/`Ret*` Step Equations & Odd-Head Rules
-- ============================================================================

private theorem step_FwdC_nil (W : zB) :
    (FwdC [] W) [target_tm]⊢⁺ RetD [0] W := by
  cases h : W.head
  simp only [FwdC, RetD, encO, oWord,
    ListBlank.append, zero_cons_default, default_head, default_tail]
  execute

private theorem step_FwdC_0 (Lp : List ℕ) (W : zB) :
    (FwdC (0 :: Lp) W) [target_tm]⊢⁺ FwdC Lp (tok0 (tok0 W)) := by
  rcases Lp with _ | ⟨_ | d, Lpp⟩ <;> (
    simp only [FwdC, tok0, encO, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

private theorem step_FwdC_1 (Lp : List ℕ) (W : zB) :
    (FwdC (1 :: Lp) W) [target_tm]⊢⁺ RetD (bumpO Lp) (tok01 W) := by
  simp only [FwdC, RetD, tok01, tok0, tok1, ← one_cons_encO, encO, oWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_FwdC_ge2 (a : ℕ) (Lp : List ℕ) (W : zB) :
    (FwdC ((a + 2) :: Lp) W) [target_tm]⊢⁺ FwdC (a :: Lp) (tok01 W) := by
  rcases a with _ | a <;> (
    simp only [FwdC, tok01, tok0, tok1, encO, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]; execute)

private theorem step_RetD_tok0 (M : List ℕ) (W : zB) :
    (RetD M (tok0 W)) [target_tm]⊢⁺ RetE (bumpO M) W := by
  simp only [RetD, RetE, tok0, ← one_cons_encO, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons]
  execute

private theorem step_RetE_tok0 (M : List ℕ) (W : zB) :
    (RetE M (tok0 W)) [target_tm]⊢⁺ RetF M W := by
  simp only [RetE, RetF, tok0, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_RetF_tok0 (M : List ℕ) (W : zB) :
    (RetF M (tok0 W)) [target_tm]⊢⁺ RetB (bumpO (bumpO M)) W := by
  simp only [RetF, RetB, tok0, ← one_cons_encO, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons]
  execute

private theorem step_RetC_tok0 (M : List ℕ) (W : zB) :
    (RetC M (tok0 W)) [target_tm]⊢⁺ RetD (0 :: M) W := by
  simp only [RetC, RetD, tok0, encO, oWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_RetB_tok0 (M : List ℕ) (W : zB) :
    (RetB M (tok0 W)) [target_tm]⊢⁺ FwdC M (tok0 W) := by
  rcases M with _ | ⟨_ | d, Mt⟩ <;> (
    simp only [RetB, FwdC, tok0, encO, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head,
        default_tail]; execute)

private theorem step_RetA_tok0 (M : List ℕ) (W : zB) :
    (RetA M (tok0 W)) [target_tm]⊢⁺ FwdC M (tok0 (tok1 W)) := by
  rcases M with _ | ⟨_ | d, Mt⟩ <;> (
    simp only [RetA, FwdC, tok0, tok1, encO, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

private theorem step_RetB0_tok0 (M : List ℕ) (W : zB) :
    (RetB0 M (tok0 W)) [target_tm]⊢⁺ RetE (bumpO (bumpO M)) W := by
  simp only [RetB0, RetE, tok0, ← one_cons_encO, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons]
  execute

private theorem step_RetA0_tok0 (M : List ℕ) (W : zB) :
    (RetA0 M (tok0 W)) [target_tm]⊢⁺ RetC (bumpO (bumpO M)) W := by
  simp only [RetA0, RetC, tok0, ← one_cons_encO, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons]
  execute

private theorem step_RetD_tok1 (M : List ℕ) (W : zB) :
    (RetD M (tok1 W)) [target_tm]⊢⁺ RetB0 M W := by
  simp only [RetD, RetB0, tok1, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_RetB0_tok1 (M : List ℕ) (W : zB) :
    (RetB0 M (tok1 W)) [target_tm]⊢⁺ RetA0 M W := by
  simp only [RetB0, RetA0, tok1, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_RetE_tok1 (M : List ℕ) (W : zB) :
    (RetE M (tok1 W)) [target_tm]⊢⁺ RetC M W := by
  simp only [RetE, RetC, tok1, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_RetC_tok1 (M : List ℕ) (W : zB) :
    (RetC M (tok1 W)) [target_tm]⊢⁺ FwdC M (tok0 (tok0 W)) := by
  rcases M with _ | ⟨_ | d, Mt⟩ <;> (
    simp only [RetC, FwdC, tok0, tok1, encO, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

private theorem step_RetF_tok1 (M : List ℕ) (W : zB) :
    (RetF M (tok1 W)) [target_tm]⊢⁺ FwdC M (tok0 (tok0 W)) := by
  refine reachPlus_trans ?_ (step_RetC_tok1 M W)
  simp only [RetF, RetC, tok1, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_RetB_tok1 (M : List ℕ) (W : zB) :
    (RetB M (tok1 W)) [target_tm]⊢⁺ RetA M W := by
  simp only [RetB, RetA, tok1, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

private theorem step_RetA_tok1_isNone (M : List ℕ) (W : zB) :
    (step target_tm (RetA M (tok1 W))).isNone := by
  simp [RetA, tok1, Turing.ListBlank.head_cons, step, target_tm]

private theorem step_RetA0_tok1_isNone (M : List ℕ) (W : zB) :
    (step target_tm (RetA0 M (tok1 W))).isNone := by
  simp [RetA0, tok1, Turing.ListBlank.head_cons, step, target_tm]

private theorem step_FwdC_1_retC (Lp : List ℕ) (W : zB) :
    (FwdC (1 :: Lp) W) [target_tm]⊢⁺ RetC (bumpO (bumpO Lp)) W :=
  reachPlus_trans (step_FwdC_1 Lp W)
    (reachPlus_trans (step_RetD_tok0 (bumpO Lp) (tok1 W))
      (step_RetE_tok1 (bumpO (bumpO Lp)) W))

private theorem step_mCR_0 (Z : List ℕ) (Ot : List ℕ) :
    (FwdC (0 :: Ot) (encZ Z)) [target_tm]⊢⁺ FwdC Ot (encZ (push0Z (push0Z Z))) := by
  have h := step_FwdC_0 Ot (encZ Z)
  dsimp only [tok0] at h
  rwa [zero_cons_encZ, zero_cons_encZ] at h

private theorem step_FwdC_3_retB0 (Lp : List ℕ) (W : zB) :
    (FwdC (3 :: Lp) W) [target_tm]⊢⁺ RetB0 (0 :: bumpO (bumpO Lp)) W :=
  reachPlus_trans (step_FwdC_ge2 1 Lp W)
    (reachPlus_trans (step_FwdC_1_retC Lp (tok01 W))
      (reachPlus_trans (step_RetC_tok0 (bumpO (bumpO Lp)) (tok1 W))
        (step_RetD_tok1 (0 :: bumpO (bumpO Lp)) W)))

private theorem step_FwdC_add4 (a : ℕ) (Lp : List ℕ) (W : zB) :
    (FwdC ((a + 4) :: Lp) W) [target_tm]⊢⁺ FwdC (a :: Lp) (tok01 (tok01 W)) :=
  reachPlus_trans (step_FwdC_ge2 (a + 2) Lp W) (step_FwdC_ge2 a Lp (tok01 W))

private theorem step_RetC_tok01 (M : List ℕ) (W : zB) :
    (RetC M (tok01 W)) [target_tm]⊢⁺ RetB0 (0 :: M) W :=
  reachPlus_trans (step_RetC_tok0 M (tok1 W)) (step_RetD_tok1 (0 :: M) W)

private theorem step_RetB0_0_tok01 (M : List ℕ) (W : zB) :
    (RetB0 (0 :: M) (tok01 W)) [target_tm]⊢⁺ RetC (2 :: M) W :=
  reachPlus_trans (step_RetB0_tok0 (0 :: M) (tok1 W)) (step_RetE_tok1 (2 :: M) W)

private theorem step_RetC_tok01_2 (M : List ℕ) (W : zB) :
    (RetC M (tok01 (tok01 W))) [target_tm]⊢⁺ RetC (2 :: M) W :=
  reachPlus_trans (step_RetC_tok01 M (tok01 W)) (step_RetB0_0_tok01 M W)

private theorem step_RetB0_0_tok01_2 (M : List ℕ) (W : zB) :
    (RetB0 (0 :: M) (tok01 (tok01 W))) [target_tm]⊢⁺ RetB0 (0 :: 2 :: M) W :=
  reachPlus_trans (step_RetB0_0_tok01 M (tok01 W)) (step_RetC_tok01 (2 :: M) W)

private theorem eval_FwdC_4k1 (k : ℕ) (Lp : List ℕ) (W : zB) :
    (FwdC ((4 * k + 1) :: Lp) W) [target_tm]⊢⁺
      RetC (List.replicate k 2 ++ bumpO (bumpO Lp)) W := by
  induction k generalizing W with
  | zero => exact step_FwdC_1_retC Lp W
  | succ k ih =>
    have h4 : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
    rw [h4, List.replicate_succ, List.cons_append]
    exact reachPlus_trans (step_FwdC_add4 (4 * k + 1) Lp W)
      (reachPlus_trans (ih (tok01 (tok01 W)))
        (step_RetC_tok01_2 (List.replicate k 2 ++ bumpO (bumpO Lp)) W))

private theorem eval_FwdC_4k3 (k : ℕ) (Lp : List ℕ) (W : zB) :
    (FwdC ((4 * k + 3) :: Lp) W) [target_tm]⊢⁺
      RetB0 (0 :: (List.replicate k 2 ++ bumpO (bumpO Lp))) W := by
  induction k generalizing W with
  | zero => exact step_FwdC_3_retB0 Lp W
  | succ k ih =>
    have h4 : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by omega
    rw [h4, List.replicate_succ, List.cons_append]
    exact reachPlus_trans (step_FwdC_add4 (4 * k + 3) Lp W)
      (reachPlus_trans (ih (tok01 (tok01 W)))
        (step_RetB0_0_tok01_2 (List.replicate k 2 ++ bumpO (bumpO Lp)) W))

-- ============================================================================
-- Block C (Part 2b): WF Measure `muC`/`muC0` & Symbolic Excursion Closure
-- ============================================================================

@[simp]
private def bump2 (L : List ℕ) : List ℕ := bumpO (bumpO L)

@[simp]
private theorem bump2_cons (a : ℕ) (Mp : List ℕ) : bump2 (a :: Mp) = (a + 2) :: Mp := rfl

private theorem bumpO_ne_nil (L : List ℕ) : bumpO L ≠ [] := by
  cases L <;> simp [bumpO]

private theorem bump2_ne_nil (L : List ℕ) : bump2 L ≠ [] :=
  bumpO_ne_nil (bumpO L)

private theorem one_le_headD_bumpO {M : List ℕ} (hM : M ≠ []) : 1 ≤ (bumpO M).headD 0 := by
  rcases M with _ | ⟨a, Mp⟩
  · exact absurd rfl hM
  · simp only [bumpO, List.headD_cons]; omega

private theorem one_le_headD_bump2 (M : List ℕ) : 1 ≤ (bump2 M).headD 0 := by
  rcases M with _ | ⟨a, Mp⟩ <;> simp only [bump2, bumpO, List.headD_cons] <;> omega

private theorem two_le_length_cons_append_bump2 (x : ℕ) (xs Lp : List ℕ) :
    2 ≤ (x :: (xs ++ bump2 Lp)).length := by
  have hne : bump2 Lp ≠ [] := bump2_ne_nil Lp
  have hpos : 1 ≤ (bump2 Lp).length := List.length_pos_iff.mpr hne
  simp only [List.length_cons, List.length_append]
  omega

private def lvAux : List ℕ → ℕ → ℕ
  | [], a => a / 4 + (if a % 4 = 1 then 2 else 3)
  | b :: rest, a =>
    if a % 2 = 0 then a / 4 + 1 + lvAux rest b
    else a / 4 + (if a % 4 = 1 then 0 else 1) + lvAux rest (b + 2)

private def lv : List ℕ → ℕ
  | [] => 2
  | a :: rest => lvAux rest a

private def botEven : List ℕ → ℕ
  | [] => 1
  | [a] => if a % 2 = 0 then 1 else 0
  | _ :: b :: rest => botEven (b :: rest)

private def rk (L : List ℕ) : ℕ := 2 * lv L + botEven L

private def rk1 : List ℕ → ℕ
  | [] => 5
  | d :: Lp => rk ((d + 2) :: Lp)

private def muSub : List ℕ → ℕ
  | [] => 4
  | a :: _ => if a % 2 = 1 then 0 else if a % 4 = 0 then 4 else 7

private def muC (L : List ℕ) : ℕ := 10 * rk L + muSub L

private def muC0 (L : List ℕ) : ℕ := muC L + 1

private theorem botEven_le_one : ∀ L : List ℕ, botEven L ≤ 1
  | [] => by decide
  | [a] => by simp only [botEven]; split <;> omega
  | _ :: b :: rest => botEven_le_one (b :: rest)

private theorem botEven_add2_cons (b : ℕ) (rest : List ℕ) :
    botEven ((b + 2) :: rest) = botEven (b :: rest) := by
  cases rest with
  | nil =>
    simp only [botEven]
    have hpar : (b + 2) % 2 = b % 2 := by omega
    rw [hpar]
  | cons c r => rfl

private theorem lvAux_ge_two : ∀ (rest : List ℕ) (a : ℕ), 2 ≤ lvAux rest a
  | [], a => by unfold lvAux; split <;> omega
  | b :: rest, a => by
    unfold lvAux
    split
    · have := lvAux_ge_two rest b; omega
    · have := lvAux_ge_two rest (b + 2); omega

private theorem lv_ge_two : ∀ L : List ℕ, 2 ≤ lv L
  | [] => by decide
  | a :: rest => lvAux_ge_two rest a

private theorem rk_ge_four (L : List ℕ) : 4 ≤ rk L := by
  have := lv_ge_two L
  unfold rk
  omega

private theorem rk_zero_cons (Lp : List ℕ) : rk (0 :: Lp) = rk Lp + 2 := by
  rcases Lp with _ | ⟨b, rest⟩
  · rfl
  · have hm : 0 % 2 = 0 := rfl
    have hd : 0 / 4 = 0 := rfl
    simp only [rk, lv, lvAux, botEven, hm, hd, ↓reduceIte]
    omega

private theorem rk_two_cons (Lp : List ℕ) : rk (2 :: Lp) = rk Lp + 2 := by
  rcases Lp with _ | ⟨b, rest⟩
  · rfl
  · have hm : 2 % 2 = 0 := rfl
    have hd : 2 / 4 = 0 := rfl
    simp only [rk, lv, lvAux, botEven, hm, hd, ↓reduceIte]
    omega

private theorem rk_add4_cons (a : ℕ) (Lp : List ℕ) : rk ((a + 4) :: Lp) = rk (a :: Lp) + 2 := by
  have hdiv : (a + 4) / 4 = a / 4 + 1 := by omega
  have hmod4 : (a + 4) % 4 = a % 4 := by omega
  have hmod2 : (a + 4) % 2 = a % 2 := by omega
  rcases Lp with _ | ⟨b, rest⟩ <;> (
    simp only [rk, lv, lvAux, botEven, hdiv, hmod4, hmod2]
    split <;> (try split) <;> omega)

private theorem rk_bump2_bump2 {M : List ℕ} (hM : M ≠ []) : rk (bump2 (bump2 M)) = rk M + 2 := by
  rcases M with _ | ⟨a, Mp⟩
  · exact absurd rfl hM
  · exact rk_add4_cons a Mp

private theorem rk_replicate_two_append (k : ℕ) (Lp : List ℕ) :
    rk (List.replicate k 2 ++ Lp) = 2 * k + rk Lp := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, rk_two_cons, ih]
    omega

private theorem rk_one_cons (Lp : List ℕ) : rk (1 :: Lp) = rk (bump2 Lp) := by
  rcases Lp with _ | ⟨b, rest⟩
  · rfl
  · rw [bump2_cons]
    have hb := botEven_add2_cons b rest
    have hbe : botEven (1 :: b :: rest) = botEven (b :: rest) := rfl
    have hm : ¬ (1 % 2 = 0) := by decide
    have hm4 : 1 % 4 = 1 := rfl
    have hd : 1 / 4 = 0 := rfl
    simp only [rk, lv, lvAux, hm, hm4, hd, ↓reduceIte]
    omega

private theorem rk_three_cons (Lp : List ℕ) : rk (3 :: Lp) = rk (bump2 Lp) + 2 := by
  rcases Lp with _ | ⟨b, rest⟩
  · rfl
  · rw [bump2_cons]
    have hb := botEven_add2_cons b rest
    have hbe : botEven (3 :: b :: rest) = botEven (b :: rest) := rfl
    have hm : ¬ (3 % 2 = 0) := by decide
    have hm4 : ¬ (3 % 4 = 1) := by decide
    have hd : 3 / 4 = 0 := rfl
    simp only [rk, lv, lvAux, hm, hm4, hd, ↓reduceIte]
    omega

private theorem rk_4k1_cons (k : ℕ) (Lp : List ℕ) :
    rk ((4 * k + 1) :: Lp) = 2 * k + rk (bump2 Lp) := by
  induction k with
  | zero => simp [rk_one_cons]
  | succ k ih =>
    rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by omega, rk_add4_cons, ih]
    omega

private theorem rk_4k3_cons (k : ℕ) (Lp : List ℕ) :
    rk ((4 * k + 3) :: Lp) = 2 * k + 2 + rk (bump2 Lp) := by
  induction k with
  | zero =>
    change rk (3 :: Lp) = 2 * 0 + 2 + rk (bump2 Lp)
    rw [rk_three_cons]; omega
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, rk_add4_cons, ih]
    omega

private theorem rk_mod4_0_bump2 {a : ℕ} (h : a % 4 = 0) (Mp : List ℕ) :
    rk ((a + 2) :: Mp) = rk (a :: Mp) := by
  have hd : (a + 2) / 4 = a / 4 := by omega
  have hna1 : ¬ (a % 4 = 1) := by omega
  have hnb1 : ¬ ((a + 2) % 4 = 1) := by omega
  have hm2a : a % 2 = 0 := by omega
  have hm2b : (a + 2) % 2 = 0 := by omega
  rcases Mp with _ | ⟨b, rest⟩
  · simp only [rk, lv, lvAux, botEven, hd, hna1, hnb1, hm2a, hm2b, ↓reduceIte]
  · simp only [rk, lv, lvAux, botEven, hd, hm2a, hm2b, ↓reduceIte]

private theorem rk_mod4_2_bump2 {a : ℕ} (h : a % 4 = 2) (Mp : List ℕ) :
    rk ((a + 2) :: Mp) = rk (a :: Mp) + 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 2 := ⟨a / 4, by omega⟩
  rw [show 4 * q + 2 + 2 = 4 * q + 4 by omega, rk_add4_cons]
  rw [← rk_mod4_0_bump2 (a := 4 * q) (by omega) Mp]

private theorem rk_mod4_1_bump2 {a : ℕ} (h : a % 4 = 1) (Mp : List ℕ) :
    rk ((a + 2) :: Mp) = rk (a :: Mp) + 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 1 := ⟨a / 4, by omega⟩
  rw [show 4 * q + 1 + 2 = 4 * q + 3 by omega, rk_4k3_cons, rk_4k1_cons]
  omega

private theorem rk_mod4_3_bump2 {a : ℕ} (h : a % 4 = 3) (Mp : List ℕ) :
    rk ((a + 2) :: Mp) = rk (a :: Mp) := by
  obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 3 := ⟨a / 4, by omega⟩
  rw [show 4 * q + 3 + 2 = 4 * (q + 1) + 1 by omega, rk_4k1_cons, rk_4k3_cons]
  omega

private theorem rk_bump2_bounds {M : List ℕ} (hM : M ≠ []) :
    rk M ≤ rk (bump2 M) ∧ rk (bump2 M) ≤ rk M + 2 := by
  rcases M with _ | ⟨a, Mp⟩
  · exact absurd rfl hM
  · dsimp only [bump2, bumpO]
    have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · rw [rk_mod4_0_bump2 h0]; omega
    · rw [rk_mod4_1_bump2 h1]; omega
    · rw [rk_mod4_2_bump2 h2]; omega
    · rw [rk_mod4_3_bump2 h3]; omega

private theorem rk1_eq_bump2 {M : List ℕ} (hM : M ≠ []) : rk1 M = rk (bump2 M) := by
  rcases M with _ | ⟨a, Mp⟩
  · exact absurd rfl hM
  · rfl

private theorem rk_le_rk1 (L : List ℕ) : rk L ≤ rk1 L ∧ rk1 L ≤ rk L + 2 := by
  rcases L with _ | ⟨a, Lp⟩
  · exact ⟨by decide, by decide⟩
  · rw [rk1_eq_bump2 (List.cons_ne_nil _ _)]
    exact rk_bump2_bounds (List.cons_ne_nil _ _)

private theorem muSub_bounds (L : List ℕ) : muSub L ≤ 7 := by
  rcases L with _ | ⟨a, Lp⟩
  · decide
  · simp only [muSub]; split <;> (try split) <;> omega

private theorem muC_bounds (L : List ℕ) : 10 * rk L ≤ muC L ∧ muC L ≤ 10 * rk L + 7 := by
  have := muSub_bounds L
  unfold muC
  omega

private theorem muC0_bounds (L : List ℕ) : 10 * rk L + 1 ≤ muC0 L ∧ muC0 L ≤ 10 * rk L + 8 := by
  have := muC_bounds L
  unfold muC0
  omega

private def SegHalts (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg, (c [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone

private theorem segHalts_stepPlus {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h12 : c1 [target_tm]⊢⁺ c2) (h2 : SegHalts c2) : SegHalts c1 := by
  rcases h2 with ⟨cfg, hs, hn⟩
  exact ⟨cfg, reachPlus_trans h12 hs, hn⟩

private def ReachesRetAll (c : Cfg (Fin 2) (Fin 6)) (W : zB) : Prop :=
  SegHalts c ∨
  (∃ M, c [target_tm]⊢⁺ RetD M W) ∨
  (∃ M, c [target_tm]⊢⁺ RetE M W) ∨
  (∃ M, c [target_tm]⊢⁺ RetF M W) ∨
  (∃ M, c [target_tm]⊢⁺ RetB M W) ∨
  (∃ M, c [target_tm]⊢⁺ RetC M W) ∨
  (∃ M, c [target_tm]⊢⁺ RetA M W) ∨
  (∃ M, c [target_tm]⊢⁺ RetB0 M W) ∨
  (∃ M, c [target_tm]⊢⁺ RetA0 M W)

private theorem reachesRetAll_stepPlus {c1 c2 : Cfg (Fin 2) (Fin 6)} {W : zB}
    (h12 : c1 [target_tm]⊢⁺ c2) (h2 : ReachesRetAll c2 W) : ReachesRetAll c1 W := by
  rcases h2 with hH | ⟨M, h⟩ | ⟨M, h⟩ | ⟨M, h⟩ | ⟨M, h⟩ |
      ⟨M, h⟩ | ⟨M, h⟩ | ⟨M, h⟩ | ⟨M, h⟩
  · exact Or.inl (segHalts_stepPlus h12 hH)
  · exact Or.inr (Or.inl ⟨M, reachPlus_trans h12 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 h⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans h12 h⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M, reachPlus_trans h12 h⟩)))))))

private theorem step_FwdC_nil_tok01 (W : zB) :
    (FwdC [] (tok01 W)) [target_tm]⊢⁺ RetC [1] W :=
  reachPlus_trans (step_FwdC_nil (tok0 (tok1 W)))
    (reachPlus_trans (step_RetD_tok0 [0] (tok1 W))
      (step_RetE_tok1 [1] W))

private def isMod4Zero : List ℕ → Prop
  | [] => False
  | a :: _ => a % 4 = 0

private theorem rk_bump2_le_rk_bumpO_add2 {M : List ℕ} (h2 : 2 ≤ M.length) :
    rk (bump2 M) ≤ rk (bumpO M) + 2 := by
  rcases M with _ | ⟨a, Mp⟩
  · simp at h2
  · have hMp : Mp ≠ [] := by
      rcases Mp with _ | ⟨b, rest⟩
      · simp at h2
      · exact List.cons_ne_nil b rest
    have hb_ne := rk_bump2_bounds hMp
    dsimp only [bump2, bumpO]
    have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2m | h3
    · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q := ⟨a / 4, by omega⟩
      have h_even : rk ((4 * q + 2) :: Mp) = 2 * q + rk Mp + 2 := by
        rw [rk_mod4_0_bump2 (by omega)]
        clear h0 h2 hMp hb_ne
        induction q with
        | zero => simpa using rk_zero_cons Mp
        | succ q ih =>
          rw [show 4 * (q + 1) = 4 * q + 4 by omega, rk_add4_cons, ih]; omega
      rw [h_even, rk_4k1_cons]
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 1 := ⟨a / 4, by omega⟩
      have h_even : rk ((4 * q + 1 + 1) :: Mp) = 2 * q + rk Mp + 2 := by
        rw [show 4 * q + 1 + 1 = 4 * q + 2 by omega, rk_mod4_0_bump2 (a := 4 * q) (by omega)]
        clear h1 h2 hMp hb_ne
        induction q with
        | zero => simpa using rk_zero_cons Mp
        | succ q ih =>
          rw [show 4 * (q + 1) = 4 * q + 4 by omega, rk_add4_cons, ih]; omega
      rw [show 4 * q + 1 + 2 = 4 * q + 3 by omega, rk_4k3_cons, h_even]
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 2 := ⟨a / 4, by omega⟩
      have h_even : rk ((4 * q + 2 + 2) :: Mp) = 2 * q + rk Mp + 4 := by
        rw [show 4 * q + 2 + 2 = 4 * q + 4 by omega, rk_add4_cons]
        clear h2m h2 hMp hb_ne
        induction q with
        | zero => simpa using rk_zero_cons Mp
        | succ q ih =>
          rw [show 4 * (q + 1) = 4 * q + 4 by omega, rk_add4_cons, ih]; omega
      rw [h_even, show 4 * q + 2 + 1 = 4 * q + 3 by omega, rk_4k3_cons]
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, a = 4 * q + 3 := ⟨a / 4, by omega⟩
      have h_even : rk ((4 * q + 3 + 1) :: Mp) = 2 * (q + 1) + rk Mp + 2 := by
        rw [show 4 * q + 3 + 1 = 4 * (q + 1) by omega]
        clear h3 h2 hMp hb_ne
        induction (q + 1) with
        | zero => simpa using rk_zero_cons Mp
        | succ m ih =>
          rw [show 4 * (m + 1) = 4 * m + 4 by omega, rk_add4_cons, ih]; omega
      rw [show 4 * q + 3 + 2 = 4 * (q + 1) + 1 by omega, rk_4k1_cons, h_even]
      omega

private theorem muC0_bump2_le {X : List ℕ} (hX : X ≠ []) : muC0 (bump2 X) ≤ 10 * rk X + 25 := by
  rcases X with _ | ⟨a, Mp⟩
  · exact absurd rfl hX
  · rw [bump2_cons]
    have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hrk := rk_mod4_0_bump2 h0 Mp
      have hb := (muC0_bounds ((a + 2) :: Mp)).2
      omega
    · have hrk := rk_mod4_1_bump2 h1 Mp
      have hodd : (a + 2) % 2 = 1 := by omega
      simp only [muC0, muC, muSub, hodd, ↓reduceIte, hrk]
      omega
    · have hrk := rk_mod4_2_bump2 h2 Mp
      have hne1 : ¬ ((a + 2) % 2 = 1) := by omega
      have hm4 : (a + 2) % 4 = 0 := by omega
      simp only [muC0, muC, muSub, hne1, hm4, ↓reduceIte, hrk]
      omega
    · have hrk := rk_mod4_3_bump2 h3 Mp
      have hodd : (a + 2) % 2 = 1 := by omega
      simp only [muC0, muC, muSub, hodd, ↓reduceIte, hrk]
      omega

private def OutC_at (L : List ℕ) (c : Cfg (Fin 2) (Fin 6)) (W : zB) : Prop :=
  let u := muC L
  let b := rk L
  let b1 := rk1 L
  SegHalts c ∨
  (∃ M, (c [target_tm]⊢⁺ RetD M W) ∧ M ≠ [] ∧
    rk (bumpO M) ≤ b ∧ ((L = [] ∧ M = [0]) ∨ 2 ≤ M.length)) ∨
  (∃ M, (c [target_tm]⊢⁺ RetE M W) ∧ M ≠ [] ∧ 1 ≤ M.headD 0 ∧
    rk M ≤ b ∧ muC0 M ≤ u ∧ (M.headD 0 = 1 ∨ rk M + 2 ≤ b) ∧
    (isMod4Zero L → ((∃ M0, M = 1 :: M0 ∧ (M0 = [] ∨ rk M0 + 2 ≤ b)) ∨ rk M + 2 ≤ b))) ∨
  (∃ M, (c [target_tm]⊢⁺ RetF M W) ∧ M ≠ [] ∧ 1 ≤ M.headD 0 ∧
    rk M + 2 ≤ b ∧ rk (bump2 M) ≤ b ∧ muC0 M ≤ u ∧ muC0 (bump2 M) ≤ u + 1) ∨
  (∃ M, (c [target_tm]⊢⁺ RetB M W) ∧ M ≠ [] ∧ 3 ≤ M.headD 0 ∧
    muC0 M ≤ u ∧ rk M ≤ b ∧ rk (bump2 M) ≤ b ∧
    (isMod4Zero L → ((∃ M0, M = 3 :: M0) ∨ rk M + 2 ≤ b))) ∨
  (∃ M, (c [target_tm]⊢⁺ RetC M W) ∧ M ≠ [] ∧
    rk M ≤ b ∧ rk (bump2 (0 :: M)) ≤ b1) ∨
  (∃ M, (c [target_tm]⊢⁺ RetA M W) ∧ M ≠ [] ∧ 3 ≤ M.headD 0 ∧
    10 * rk (bump2 M) + 7 ≤ u ∧ rk (bump2 M) + 2 ≤ b1 ∧
    rk (bump2 M) ≤ b ∧ rk1 (bump2 M) ≤ b + 2 ∧ rk1 (bump2 M) ≤ b1 ∧
    (isMod4Zero L → rk (bump2 M) + 2 ≤ b)) ∨
  (∃ M, (c [target_tm]⊢⁺ RetB0 M W) ∧ M ≠ [] ∧ rk (bump2 M) ≤ b) ∨
  (∃ M, (c [target_tm]⊢⁺ RetA0 M W) ∧ M ≠ [] ∧
    rk (bump2 M) ≤ b ∧ 10 * rk (bump2 M) + 7 ≤ u ∧
    (isMod4Zero L → rk (bump2 M) + 2 ≤ b))

private def OutC0_at (u0 b b1 : ℕ) (hz : Prop) (c : Cfg (Fin 2) (Fin 6)) (W : zB) : Prop :=
  SegHalts c ∨
  (∃ M, (c [target_tm]⊢⁺ RetD M W) ∧ 2 ≤ M.length ∧
    ((∃ M0, M = 0 :: M0 ∧ M0 ≠ [] ∧ rk M0 ≤ b) ∨ rk (bumpO M) ≤ b) ∧
    rk (bump2 M) ≤ b1) ∨
  (∃ M, (c [target_tm]⊢⁺ RetE M W) ∧ M ≠ [] ∧ 1 ≤ M.headD 0 ∧
    rk M ≤ b ∧ rk (bump2 M) ≤ b + 2 ∧ muC0 (bump2 M) ≤ 10 * b + 25) ∨
  (∃ M, (c [target_tm]⊢⁺ RetF M W) ∧ M ≠ [] ∧ 1 ≤ M.headD 0 ∧
    rk M ≤ b ∧ rk (bump2 M) ≤ b + 2 ∧ muC0 M ≤ u0 ∧
    (M.headD 0 = 1 ∨ rk M + 2 ≤ b) ∧
    (hz → ((∃ M0, M = 1 :: M0 ∧ (M0 = [] ∨ rk M0 + 2 ≤ b)) ∨ rk M + 2 ≤ b))) ∨
  (∃ M, (c [target_tm]⊢⁺ RetB M W) ∧ M ≠ [] ∧ 3 ≤ M.headD 0 ∧
    muC0 M ≤ u0 ∧ rk M ≤ b ∧ rk (bump2 M) ≤ b) ∨
  (∃ M, (c [target_tm]⊢⁺ RetC M W) ∧ M ≠ [] ∧
    rk M ≤ b ∧ muC0 M ≤ u0 ∧ rk (bump2 (0 :: M)) ≤ b + 2 ∧
    (hz → rk M + 2 ≤ b)) ∨
  (∃ M, (c [target_tm]⊢⁺ RetA M W) ∧ M ≠ [] ∧ 3 ≤ M.headD 0 ∧
    10 * rk (bump2 M) + 8 ≤ u0 ∧ rk (bump2 M) + 2 ≤ b1 ∧
    rk (bump2 M) ≤ b ∧ rk1 (bump2 M) ≤ b1 ∧
    (hz → rk (bump2 M) + 2 ≤ b)) ∨
  (∃ M, (c [target_tm]⊢⁺ RetB0 M W) ∧ M ≠ [] ∧ rk (bump2 M) ≤ b) ∨
  (∃ M, (c [target_tm]⊢⁺ RetA0 M W) ∧ M ≠ [] ∧
    rk (bump2 M) ≤ b ∧ 10 * rk (bump2 M) + 8 ≤ u0 ∧
    (hz → rk (bump2 M) + 2 ≤ b))

private theorem outC_stepPlus {L : List ℕ} {c1 c2 : Cfg (Fin 2) (Fin 6)} {W : zB}
    (h12 : c1 [target_tm]⊢⁺ c2) (h2 : OutC_at L c2 W) : OutC_at L c1 W := by
  rcases h2 with hH | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ |
      ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩
  · exact Or.inl (segHalts_stepPlus h12 hH)
  · exact Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans h12 hs, hr⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans h12 hs, hr⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M, reachPlus_trans h12 hs, hr⟩)))))))

private theorem outC0_stepPlus {u0 b b1 : ℕ} {hz : Prop} {c1 c2 : Cfg (Fin 2) (Fin 6)} {W : zB}
    (h12 : c1 [target_tm]⊢⁺ c2) (h2 : OutC0_at u0 b b1 hz c2 W) : OutC0_at u0 b b1 hz c1 W := by
  rcases h2 with hH | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ |
      ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩ | ⟨M, hs, hr⟩
  · exact Or.inl (segHalts_stepPlus h12 hH)
  · exact Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans h12 hs, hr⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans h12 hs, hr⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans h12 hs, hr⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M, reachPlus_trans h12 hs, hr⟩)))))))

private theorem outC_to_reaches {L : List ℕ} {c : Cfg (Fin 2) (Fin 6)} {W : zB}
    (h : OutC_at L c W) : ReachesRetAll c W := by
  rcases h with hH | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ |
      ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩
  · exact Or.inl hH
  · exact Or.inr (Or.inl ⟨M, hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨M, hs⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨M, hs⟩)))))))

private theorem outC0_to_reaches {u0 b b1 : ℕ} {hz : Prop} {c : Cfg (Fin 2) (Fin 6)} {W : zB}
    (h : OutC0_at u0 b b1 hz c W) : ReachesRetAll c W := by
  rcases h with hH | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ |
      ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩ | ⟨M, hs, _⟩
  · exact Or.inl hH
  · exact Or.inr (Or.inl ⟨M, hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨M, hs⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨M, hs⟩)))))))

private theorem step_S0_nil (W : zB) : OutC_at [] (FwdC [] W) W :=
  Or.inr (Or.inl ⟨[0], step_FwdC_nil W, List.cons_ne_nil _ _, by decide, Or.inl ⟨rfl, rfl⟩⟩)

private theorem step_S0_4k1 (k : ℕ) (Lp : List ℕ) (W : zB) :
    OutC_at ((4 * k + 1) :: Lp) (FwdC ((4 * k + 1) :: Lp) W) W := by
  set M := List.replicate k 2 ++ bump2 Lp
  have hM : M ≠ [] := fun hnil => bump2_ne_nil Lp (List.append_eq_nil_iff.mp hnil).2
  have hrkM : rk M = rk ((4 * k + 1) :: Lp) := by rw [rk_replicate_two_append, rk_4k1_cons]
  have hrk1 : rk1 ((4 * k + 1) :: Lp) = rk ((4 * k + 1) :: Lp) + 2 := by
    change rk ((4 * k + 3) :: Lp) = rk ((4 * k + 1) :: Lp) + 2
    rw [rk_4k3_cons, rk_4k1_cons]; omega
  have hrk0M : rk (bump2 (0 :: M)) = rk M + 2 := rk_two_cons M
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨M, eval_FwdC_4k1 k Lp W, hM, by omega, by omega⟩)))))

private theorem step_S0_4k3 (k : ℕ) (Lp : List ℕ) (W : zB) :
    OutC_at ((4 * k + 3) :: Lp) (FwdC ((4 * k + 3) :: Lp) W) W := by
  set X := List.replicate k 2 ++ bump2 Lp
  have hrkX : rk X = 2 * k + rk (bump2 Lp) := rk_replicate_two_append k (bump2 Lp)
  have hrkL : rk ((4 * k + 3) :: Lp) = 2 * k + 2 + rk (bump2 Lp) := rk_4k3_cons k Lp
  have hrk_b2 : rk (bump2 (0 :: X)) = rk X + 2 := rk_two_cons X
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨0 :: X, eval_FwdC_4k3 k Lp W, List.cons_ne_nil _ _, by omega⟩)))))))

private theorem eval_tok01_of_S3 {u_lim : ℕ} {M : List ℕ} (hM : M ≠ []) (W : zB)
    (hu : 10 * rk (bump2 M) + 8 ≤ u_lim)
    (hS3 : ∀ kv Mp W', muC ((2 * kv + 2) :: Mp) < u_lim →
      OutC_at ((2 * kv + 2) :: Mp) (FwdC ((2 * kv) :: Mp) (tok01 W')) W') :
    OutC_at (bump2 M) (FwdC M (tok01 W)) W := by
  rcases M with _ | ⟨a, Mp⟩
  · exact absurd rfl hM
  · rw [bump2_cons] at hu ⊢
    have hpar : a % 4 = 1 ∨ a % 4 = 3 ∨ a % 2 = 0 := by omega
    rcases hpar with h1 | h3 | hev
    · obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
      have hs : (FwdC ((4 * k + 1) :: Mp) (tok01 W)) [target_tm]⊢⁺
          RetB0 (0 :: (List.replicate k 2 ++ bump2 Mp)) W :=
        reachPlus_trans (eval_FwdC_4k1 k Mp (tok01 W))
          (step_RetC_tok01 (List.replicate k 2 ++ bump2 Mp) W)
      set X := List.replicate k 2 ++ bump2 Mp
      have hrkX : rk X = 2 * k + rk (bump2 Mp) := rk_replicate_two_append k (bump2 Mp)
      have hrkL : rk ((4 * k + 1 + 2) :: Mp) = 2 * k + 2 + rk (bump2 Mp) := by
        simpa [show 4 * k + 1 + 2 = 4 * k + 3 by omega] using rk_4k3_cons k Mp
      have hrk_b2 : rk (bump2 (0 :: X)) = rk X + 2 := rk_two_cons X
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨0 :: X, hs, List.cons_ne_nil _ _, by omega⟩)))))))
    · obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 3 := ⟨a / 4, by omega⟩
      have hs : (FwdC ((4 * k + 3) :: Mp) (tok01 W)) [target_tm]⊢⁺
          RetC (List.replicate (k + 1) 2 ++ bump2 Mp) W := by
        rw [List.replicate_succ, List.cons_append]
        exact reachPlus_trans (eval_FwdC_4k3 k Mp (tok01 W))
          (step_RetB0_0_tok01 (List.replicate k 2 ++ bump2 Mp) W)
      set X := List.replicate (k + 1) 2 ++ bump2 Mp
      have hX : X ≠ [] := fun hnil => bump2_ne_nil Mp (List.append_eq_nil_iff.mp hnil).2
      have hrkX : rk X = rk ((4 * k + 3 + 2) :: Mp) := by
        rw [rk_replicate_two_append, show 4 * k + 3 + 2 = 4 * (k + 1) + 1 by omega, rk_4k1_cons]
      have hrk1 : rk1 ((4 * k + 3 + 2) :: Mp) = rk ((4 * k + 3 + 2) :: Mp) + 2 := by
        change rk ((4 * k + 3 + 2 + 2) :: Mp) = rk ((4 * k + 3 + 2) :: Mp) + 2
        rw [show 4 * k + 3 + 2 + 2 = 4 * (k + 1) + 3 by omega,
            show 4 * k + 3 + 2 = 4 * (k + 1) + 1 by omega, rk_4k3_cons, rk_4k1_cons]; omega
      have hrk0X : rk (bump2 (0 :: X)) = rk X + 2 := rk_two_cons X
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨X, hs, hX, by omega, by omega⟩)))))
    · obtain ⟨kv, rfl⟩ : ∃ kv, a = 2 * kv := ⟨a / 2, by omega⟩
      have hm := (muC_bounds ((2 * kv + 2) :: Mp)).2
      exact hS3 kv Mp W (by omega)

private theorem outC_to_outC0_transfer {L2 : List ℕ} {u0 b b1 : ℕ} {hz : Prop}
    {c : Cfg (Fin 2) (Fin 6)} {W : zB}
    (hL2 : L2 ≠ [])
    (h10 : 10 * rk L2 + 8 ≤ u0)
    (hb : rk L2 ≤ b)
    (hb1_a : rk L2 + 2 ≤ b1)
    (hb1_b : rk1 L2 ≤ b + 2)
    (_hb1_c : rk1 L2 ≤ b1)
    (hhz : hz → rk L2 + 2 ≤ b)
    (h : OutC_at L2 c W) : OutC0_at u0 b b1 hz c W := by
  have huA : muC L2 + 1 ≤ u0 := by have := (muC_bounds L2).2; omega
  rcases h with hH |
      ⟨M2, hs, hne, hrkO, hlen_or⟩ |
      ⟨M2, hs, hne, hh1, hrkM, _, _, _⟩ |
      ⟨M2, hs, hne, hh1, hrkM2, hrkb2, hmuM, _⟩ |
      ⟨M2, hs, hne, hh3, hmuM, hrkM, hrkb2, _⟩ |
      ⟨M2, hs, hne, hrkM, hrk0M⟩ |
      ⟨M2, hs, hne, hh3, h10M, hrkb2_b1, hrkb2, _, hrk1_b1, _⟩ |
      ⟨M2, hs, hne, hrkb2⟩ |
      ⟨M2, hs, hne, hrkb2, _, _⟩
  · exact Or.inl hH
  · have hlen2 : 2 ≤ M2.length := hlen_or.elim (fun h => absurd h.1 hL2) id
    have hb2 := rk_bump2_le_rk_bumpO_add2 hlen2
    exact Or.inr (Or.inl ⟨M2, hs, hlen2, Or.inr (by omega), by omega⟩)
  · have hb2 := (rk_bump2_bounds hne).2
    have hmu2 := muC0_bump2_le hne
    exact Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh1, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh1, by omega, by omega,
      by omega, Or.inr (by omega), fun _ => Or.inr (by omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh3, by omega,
      by omega, by omega⟩))))
  · have hm0 := (muC0_bounds M2).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, by omega,
      by omega, by omega, fun hz' => by have := hhz hz'; omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh3,
      by omega, by omega, by omega, by omega, fun hz' => by have := hhz hz'; omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M2, hs, hne, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M2, hs, hne, by omega, by omega, fun hz' => by have := hhz hz'; omega⟩)))))))

private theorem outC_to_outC_transfer {L2 L_par : List ℕ} {c : Cfg (Fin 2) (Fin 6)} {W : zB}
    (hL2 : L2 ≠ [])
    (hu : 10 * rk L2 + 7 < muC L_par)
    (hb : rk L2 + 2 ≤ rk L_par)
    (hb1 : rk1 L2 ≤ rk L_par)
    (h : OutC_at L2 c W) : OutC_at L_par c W := by
  have huA : muC L2 < muC L_par := by have := (muC_bounds L2).2; omega
  have hb_le_b1 : rk L_par ≤ rk1 L_par := (rk_le_rk1 L_par).1
  rcases h with hH |
      ⟨M2, hs, hne, hrkO, hlen_or⟩ |
      ⟨M2, hs, hne, hh1, hrkM, hmuM, _, _⟩ |
      ⟨M2, hs, hne, hh1, hrkM2, hrkb2, hmuM, hmub2⟩ |
      ⟨M2, hs, hne, hh3, hmuM, hrkM, hrkb2, _⟩ |
      ⟨M2, hs, hne, hrkM, hrk0M⟩ |
      ⟨M2, hs, hne, hh3, h10M, hrkb2_b1, hrkb2, hrk1_b2, hrk1_b1, _⟩ |
      ⟨M2, hs, hne, hrkb2⟩ |
      ⟨M2, hs, hne, hrkb2, _, _⟩
  · exact Or.inl hH
  · have hlen2 : 2 ≤ M2.length := hlen_or.elim (fun h => absurd h.1 hL2) id
    exact Or.inr (Or.inl ⟨M2, hs, hne, by omega, Or.inr hlen2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh1, by omega, by omega,
      Or.inr (by omega), fun _ => Or.inr (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh1, by omega, by omega,
      by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh3, by omega,
      by omega, by omega, fun _ => Or.inr (by omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh3,
      by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M2, hs, hne, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M2, hs, hne, by omega, by omega, fun _ => by omega⟩)))))))

private theorem outC0_to_outC_transfer {u0_M b_M b1_M : ℕ} {hz : Prop} {L_par : List ℕ}
    {c : Cfg (Fin 2) (Fin 6)} {W : zB}
    (hu : u0_M < muC L_par)
    (hpar4 : 10 * rk L_par + 4 ≤ muC L_par)
    (hb : b_M + 2 ≤ rk L_par)
    (hb1 : b1_M ≤ rk L_par)
    (h : OutC0_at u0_M b_M b1_M hz c W) : OutC_at L_par c W := by
  have hb_le_b1 : rk L_par ≤ rk1 L_par := (rk_le_rk1 L_par).1
  rcases h with hH |
      ⟨M2, hs, hlen2, hd_or, _⟩ |
      ⟨M2, hs, hne, hh1, hrkM, _, _⟩ |
      ⟨M2, hs, hne, hh1, hrkM, hrkb2, hmuM, _, _⟩ |
      ⟨M2, hs, hne, hh3, hmuM, hrkM, hrkb2⟩ |
      ⟨M2, hs, hne, hrkM, _, hrk0M, _⟩ |
      ⟨M2, hs, hne, hh3, h10M, _, hrkb2, hrk1_b1, _⟩ |
      ⟨M2, hs, hne, hrkb2⟩ |
      ⟨M2, hs, hne, hrkb2, h10M, _⟩
  · exact Or.inl hH
  · have hne : M2 ≠ [] := by rcases M2 with _ | _ <;> simp at hlen2 ⊢
    have hrkO : rk (bumpO M2) ≤ rk L_par := by
      rcases hd_or with ⟨M0, rfl, hM0, hrk0⟩ | hrkO'
      · change rk (1 :: M0) ≤ _
        rw [rk_one_cons]
        have := (rk_bump2_bounds hM0).2
        omega
      · omega
    exact Or.inr (Or.inl ⟨M2, hs, hne, hrkO, Or.inr hlen2⟩)
  · have hm0 := (muC0_bounds M2).2
    exact Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh1, by omega, by omega,
      Or.inr (by omega), fun _ => Or.inr (by omega)⟩))
  · have hmub2 := muC0_bump2_le hne
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh1, by omega, by omega,
      by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh3, by omega,
      by omega, by omega, fun _ => Or.inr (by omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, hs, hne, hh3,
      by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M2, hs, hne, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M2, hs, hne, by omega, by omega, fun _ => by omega⟩)))))))

private theorem step_S1 (L : List ℕ) (W : zB)
    (hC : OutC_at L (FwdC L (tok0 W)) (tok0 W))
    (ihC0 : ∀ M' W', muC0 M' < muC0 L →
      OutC0_at (muC0 M') (rk M') (rk1 M') (isMod4Zero M') (FwdC M' (tok0 W')) W')
    (hS3 : ∀ kv Mp W', muC ((2 * kv + 2) :: Mp) < muC0 L →
      OutC_at ((2 * kv + 2) :: Mp) (FwdC ((2 * kv) :: Mp) (tok01 W')) W') :
    OutC0_at (muC0 L) (rk L) (rk1 L) (isMod4Zero L) (FwdC L (tok0 W)) W := by
  set u := muC L
  set u0 := muC0 L
  set b := rk L
  set b1 := rk1 L
  have hu0_eq : u0 = u + 1 := rfl
  have hb_le_b1 : b ≤ b1 := (rk_le_rk1 L).1
  rcases hC with hH |
      ⟨M, hs, hne, hrkO, _⟩ |
      ⟨M, hs, hne, hh1, hrkM, hmuM, hh1_or, hzE⟩ |
      ⟨M, hs, hne, hh1, hrkM2, hrkb2, _, hmub2⟩ |
      ⟨M, hs, hne, hh3, hmuM, hrkM, hrkb2, hzB⟩ |
      ⟨M, hs, hne, hrkM, hrk0M⟩ |
      ⟨M, hs, hne, hh3, h10M, hrkb2_b1, hrkb2, hrk1_b2, hrk1_b1, hzA⟩ |
      ⟨M, hs, hne, hrkb2⟩ |
      ⟨M, hs, hne, hrkb2, h10M, hzA0⟩
  · exact Or.inl hH
  · -- RetD M (tok0 W) -> RetE (bumpO M) W
    have hs' := reachPlus_trans hs (step_RetD_tok0 M W)
    have hneX : bumpO M ≠ [] := bumpO_ne_nil M
    have hh1X : 1 ≤ (bumpO M).headD 0 := one_le_headD_bumpO hne
    have hb2X := (rk_bump2_bounds hneX).2
    have hmu2X := muC0_bump2_le hneX
    exact Or.inr (Or.inr (Or.inl ⟨bumpO M, hs', hneX, hh1X, hrkO, by omega, by omega⟩))
  · -- RetE M (tok0 W) -> RetF M W
    have hs' := reachPlus_trans hs (step_RetE_tok0 M W)
    have hb2M := (rk_bump2_bounds hne).2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs', hne, hh1, hrkM, by omega,
      by omega, hh1_or, hzE⟩)))
  · -- RetF M (tok0 W) -> RetB (bump2 M) W
    have hs' := reachPlus_trans hs (step_RetF_tok0 M W)
    have hneX : bump2 M ≠ [] := bump2_ne_nil M
    have hh3X : 3 ≤ (bump2 M).headD 0 := by
      rcases M with _ | ⟨a, Mp⟩
      · exact absurd rfl hne
      · simp only [bump2, bumpO, List.headD_cons] at hh1 ⊢; omega
    have hrk_bb : rk (bump2 (bump2 M)) = rk M + 2 := rk_bump2_bump2 hne
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bump2 M, hs', hneX, hh3X,
      by omega, hrkb2, by omega⟩))))
  · -- RetB M (tok0 W) -> FwdC M (tok0 W)
    have hs' := reachPlus_trans hs (step_RetB_tok0 M W)
    by_cases h3 : ∃ M0, M = 3 :: M0
    · obtain ⟨M0, rfl⟩ := h3
      have hs3 : (FwdC (3 :: M0) (tok0 W)) [target_tm]⊢⁺ RetE (2 :: bump2 M0) W :=
        reachPlus_trans (step_FwdC_3_retB0 M0 (tok0 W)) (step_RetB0_tok0 (0 :: bump2 M0) W)
      set X := 2 :: bump2 M0
      have hneX : X ≠ [] := List.cons_ne_nil _ _
      have hrkX : rk X = rk (3 :: M0) := by
        change rk (2 :: bump2 M0) = rk (3 :: M0)
        rw [rk_two_cons, rk_three_cons]
      have hb2X := (rk_bump2_bounds hneX).2
      have hmu2X := muC0_bump2_le hneX
      have hh1X : 1 ≤ X.headD 0 := by simp [X]
      exact Or.inr (Or.inr (Or.inl ⟨X, reachPlus_trans hs' hs3, hneX, hh1X,
        by omega, by omega, by omega⟩))
    · have hhz_rk : isMod4Zero L → rk M + 2 ≤ b := fun hz' =>
        (hzB hz').elim (fun h => absurd h h3) id
      have hsub := ihC0 M W (by omega)
      have hrk1M : rk1 M = rk (bump2 M) := rk1_eq_bump2 hne
      rcases hsub with hH |
          ⟨M2, hs2, hlen2, hd_or, hrkb2_2⟩ |
          ⟨M2, hs2, hne2, hh1_2, hrk2, hrkb2_2, hmu2⟩ |
          ⟨M2, hs2, hne2, hh1_2, hrk2, hrkb2_2, hmu2, hh1_or2, _⟩ |
          ⟨M2, hs2, hne2, hh3_2, hmu2, hrk2, hrkb2_2⟩ |
          ⟨M2, hs2, hne2, hrk2, hmu2, hrk0_2, _⟩ |
          ⟨M2, hs2, hne2, hh3_2, h10_2, hrkb2_b1_2, hrkb2_2, hrk1_2, _⟩ |
          ⟨M2, hs2, hne2, hrkb2_2⟩ |
          ⟨M2, hs2, hne2, hrkb2_2, h10_2, _⟩
      · exact Or.inl (segHalts_stepPlus hs' hH)
      · refine Or.inr (Or.inl ⟨M2, reachPlus_trans hs' hs2, hlen2, ?_, by omega⟩)
        rcases hd_or with ⟨M0, rfl, hM0, hrk0⟩ | hrkO2
        · exact Or.inl ⟨M0, rfl, hM0, by omega⟩
        · exact Or.inr (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨M2, reachPlus_trans hs' hs2, hne2, hh1_2,
          by omega, by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, reachPlus_trans hs' hs2, hne2, hh1_2,
          by omega, by omega, by omega, hh1_or2.elim Or.inl (fun h => Or.inr (by omega)),
          fun hz' => Or.inr (by have := hhz_rk hz'; omega)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, reachPlus_trans hs' hs2, hne2, hh3_2,
          by omega, by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M2, reachPlus_trans hs' hs2, hne2,
          by omega, by omega, by omega, fun hz' => by have := hhz_rk hz'; omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨M2, reachPlus_trans hs' hs2, hne2,
          hh3_2, by omega, by omega, by omega, by omega,
          fun hz' => by have := hhz_rk hz'; omega⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨M2, reachPlus_trans hs' hs2, hne2, by omega⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨M2, reachPlus_trans hs' hs2, hne2, by omega, by omega,
           fun hz' => by have := hhz_rk hz'; omega⟩)))))))
  · -- RetC M (tok0 W) -> RetD (0 :: M) W
    have hs' := reachPlus_trans hs (step_RetC_tok0 M W)
    have hlen : 2 ≤ (0 :: M).length := by
      have hp : 1 ≤ M.length := List.length_pos_iff.mpr hne
      simp only [List.length_cons]; omega
    exact Or.inr (Or.inl ⟨0 :: M, hs', hlen, Or.inl ⟨M, rfl, hne, hrkM⟩, hrk0M⟩)
  · -- RetA M (tok0 W) -> FwdC M (tok01 W)
    have hs' : (FwdC L (tok0 W)) [target_tm]⊢⁺ FwdC M (tok01 W) :=
      reachPlus_trans hs (step_RetA_tok0 M W)
    have hOutA := eval_tok01_of_S3 (u_lim := u0) hne W (by omega) hS3
    exact outC0_stepPlus hs' (outC_to_outC0_transfer (bump2_ne_nil M)
      (by omega) hrkb2 hrkb2_b1 hrk1_b2 hrk1_b1 hzA hOutA)
  · -- RetB0 M (tok0 W) -> RetE (bump2 M) W
    have hs' := reachPlus_trans hs (step_RetB0_tok0 M W)
    have hneX : bump2 M ≠ [] := bump2_ne_nil M
    have hh1X : 1 ≤ (bump2 M).headD 0 := one_le_headD_bump2 M
    have hb2X := (rk_bump2_bounds hneX).2
    have hmu2X := muC0_bump2_le hneX
    exact Or.inr (Or.inr (Or.inl ⟨bump2 M, hs', hneX, hh1X, hrkb2, by omega, by omega⟩))
  · -- RetA0 M (tok0 W) -> RetC (bump2 M) W
    have hs' := reachPlus_trans hs (step_RetA0_tok0 M W)
    have hneX : bump2 M ≠ [] := bump2_ne_nil M
    have hm0X := (muC0_bounds (bump2 M)).2
    have hrk0X : rk (bump2 (0 :: bump2 M)) = rk (bump2 M) + 2 := rk_two_cons (bump2 M)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨bump2 M, hs', hneX, hrkb2, by omega, by omega, hzA0⟩)))))

private theorem step_peel0_to_C {M_sub L_par : List ℕ} {hz_sub : Prop} {c : Cfg (Fin 2) (Fin 6)} {W
  : zB}
    (hmu : muC0 M_sub < muC L_par)
    (hpar4 : 10 * rk L_par + 4 ≤ muC L_par)
    (hb : rk M_sub + 2 ≤ rk L_par)
    (hb1 : rk1 M_sub ≤ rk L_par)
    (h0 : OutC0_at (muC0 M_sub) (rk M_sub) (rk1 M_sub) hz_sub c (tok0 W))
    (ihC0 : ∀ M' W', muC0 M' < muC L_par →
      OutC0_at (muC0 M') (rk M') (rk1 M') (isMod4Zero M') (FwdC M' (tok0 W')) W')
    (hS3 : ∀ kv Mp W', muC ((2 * kv + 2) :: Mp) < muC L_par →
      OutC_at ((2 * kv + 2) :: Mp) (FwdC ((2 * kv) :: Mp) (tok01 W')) W') :
    OutC_at L_par c W := by
  set b_sub := rk M_sub
  set b1_sub := rk1 M_sub
  set u0_sub := muC0 M_sub
  set b_par := rk L_par
  set b1_par := rk1 L_par
  set u_par := muC L_par
  have hb_le_b1 : b_par ≤ b1_par := (rk_le_rk1 L_par).1
  rcases h0 with hH |
      ⟨M, hs, hlen2, hd_or, _⟩ |
      ⟨M, hs, hne, hh1, hrkM, hrkb2, hmub2⟩ |
      ⟨M, hs, hne, hh1, hrkM, hrkb2, _, hh1_or, _⟩ |
      ⟨M, hs, hne, _, hmuM, hrkM, hrkb2⟩ |
      ⟨M, hs, hne, hrkM, _, _, _⟩ |
      ⟨M, hs, hne, _, h10M, _, hrkb2, hrk1_b1, _⟩ |
      ⟨M, hs, hne, hrkb2⟩ |
      ⟨M, hs, hne, hrkb2, _, _⟩
  · exact Or.inl hH
  · -- RetD M (tok0 W) -> RetE (bumpO M) W
    have hs' := reachPlus_trans hs (step_RetD_tok0 M W)
    have hneM : M ≠ [] := by rcases M with _ | _ <;> simp at hlen2 ⊢
    have hneX : bumpO M ≠ [] := bumpO_ne_nil M
    have hh1X : 1 ≤ (bumpO M).headD 0 := one_le_headD_bumpO hneM
    rcases hd_or with ⟨M0, rfl, hM0, hrk0⟩ | hrkO
    · have hrk1M0 : rk (1 :: M0) ≤ b_sub + 2 := by
        rw [rk_one_cons]
        have := (rk_bump2_bounds hM0).2
        omega
      have hmu1M0 : muC0 (1 :: M0) ≤ u_par := by
        have hm : muC0 (1 :: M0) = 10 * rk (1 :: M0) + 1 := by simp [muC0, muC, muSub]
        omega
      have hh1_1 : 1 ≤ (1 :: M0).headD 0 := by simp
      exact Or.inr (Or.inr (Or.inl ⟨1 :: M0, hs', List.cons_ne_nil _ _, hh1_1,
        by omega, hmu1M0, Or.inl rfl, fun _ => Or.inl ⟨M0, rfl, Or.inr (by omega)⟩⟩))
    · have hmX := (muC0_bounds (bumpO M)).2
      exact Or.inr (Or.inr (Or.inl ⟨bumpO M, hs', hneX, hh1X, by omega, by omega,
        Or.inr (by omega), fun _ => Or.inr (by omega)⟩))
  · -- RetE M (tok0 W) -> RetF M W
    have hs' := reachPlus_trans hs (step_RetE_tok0 M W)
    have hmM := (muC0_bounds M).2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs', hne, hh1, by omega, by omega,
      by omega, by omega⟩)))
  · -- RetF M (tok0 W) -> RetB (bump2 M) W
    have hs' := reachPlus_trans hs (step_RetF_tok0 M W)
    have hneX : bump2 M ≠ [] := bump2_ne_nil M
    have hh3X : 3 ≤ (bump2 M).headD 0 := by
      rcases M with _ | ⟨a, Mp⟩
      · exact absurd rfl hne
      · simp only [bump2, bumpO, List.headD_cons] at hh1 ⊢; omega
    have hrk_bb : rk (bump2 (bump2 M)) = rk M + 2 := rk_bump2_bump2 hne
    rcases hh1_or with hh1_eq | hrkM_2
    · rcases M with _ | ⟨a, Mp⟩
      · exact absurd rfl hne
      · simp only [List.headD_cons] at hh1_eq
        subst hh1_eq
        have hmu3 : muC0 (bump2 (1 :: Mp)) = 10 * rk (bump2 (1 :: Mp)) + 1 := by
          simp [bump2, bumpO, muC0, muC, muSub]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bump2 (1 :: Mp), hs', hneX, hh3X,
          by omega, by omega, by omega, fun _ => Or.inl ⟨Mp, rfl⟩⟩))))
    · have hb2_le : rk (bump2 M) ≤ rk M + 2 := (rk_bump2_bounds hne).2
      have hmu_le : muC0 (bump2 M) ≤ 10 * rk (bump2 M) + 8 := (muC0_bounds (bump2 M)).2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bump2 M, hs', hneX, hh3X,
        by omega, by omega, by omega, fun _ => Or.inr (by omega)⟩))))
  · -- RetB M (tok0 W) -> FwdC M (tok0 W)
    have hs' := reachPlus_trans hs (step_RetB_tok0 M W)
    have hsub := ihC0 M W (by omega)
    have hrk1M : rk1 M = rk (bump2 M) := rk1_eq_bump2 hne
    exact outC_stepPlus hs' (outC0_to_outC_transfer (by omega) hpar4 (by omega) (by omega) hsub)
  · -- RetC M (tok0 W) -> RetD (0 :: M) W
    have hs' := reachPlus_trans hs (step_RetC_tok0 M W)
    have hlen : 2 ≤ (0 :: M).length := by
      have hp : 1 ≤ M.length := List.length_pos_iff.mpr hne
      simp only [List.length_cons]; omega
    have hrkO : rk (bumpO (0 :: M)) ≤ b_par := by
      change rk (1 :: M) ≤ _
      rw [rk_one_cons]
      have := (rk_bump2_bounds hne).2
      omega
    exact Or.inr (Or.inl ⟨0 :: M, hs', List.cons_ne_nil _ _, hrkO, Or.inr hlen⟩)
  · -- RetA M (tok0 W) -> FwdC M (tok01 W)
    have hs' := reachPlus_trans hs (step_RetA_tok0 M W)
    have hOutA := eval_tok01_of_S3 (u_lim := u_par) hne W (by omega) hS3
    exact outC_stepPlus hs' (outC_to_outC_transfer (bump2_ne_nil M) (by omega) (by omega)
      (by omega) hOutA)
  · -- RetB0 M (tok0 W) -> RetE (bump2 M) W
    have hs' := reachPlus_trans hs (step_RetB0_tok0 M W)
    have hneX : bump2 M ≠ [] := bump2_ne_nil M
    have hh1X : 1 ≤ (bump2 M).headD 0 := one_le_headD_bump2 M
    have hmX := (muC0_bounds (bump2 M)).2
    exact Or.inr (Or.inr (Or.inl ⟨bump2 M, hs', hneX, hh1X, by omega, by omega,
      Or.inr (by omega), fun _ => Or.inr (by omega)⟩))
  · -- RetA0 M (tok0 W) -> RetC (bump2 M) W
    have hs' := reachPlus_trans hs (step_RetA0_tok0 M W)
    have hneX : bump2 M ≠ [] := bump2_ne_nil M
    have hrk0X : rk (bump2 (0 :: bump2 M)) = rk (bump2 M) + 2 := rk_two_cons (bump2 M)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨bump2 M, hs', hneX, by omega, by omega⟩)))))

private theorem rk_2kv2_ge_six (kv : ℕ) (Mp : List ℕ) : 6 ≤ rk ((2 * kv + 2) :: Mp) := by
  have hev : (2 * kv + 2) % 2 = 0 := by omega
  have hne1 : ¬ ((2 * kv + 2) % 4 = 1) := by omega
  rcases Mp with _ | ⟨b, rest⟩
  · simp only [rk, lv, lvAux, botEven, hev, hne1, ↓reduceIte]; omega
  · have hlv := lvAux_ge_two rest b
    simp only [rk, lv, lvAux, hev, ↓reduceIte]; omega

private theorem step_S3 (kv : ℕ) (Mp : List ℕ) (W : zB)
    (ihC0 : ∀ M' W', muC0 M' < muC ((2 * kv + 2) :: Mp) →
      OutC0_at (muC0 M') (rk M') (rk1 M') (isMod4Zero M') (FwdC M' (tok0 W')) W')
    (hS3 : ∀ kv' Mp' W', muC ((2 * kv' + 2) :: Mp') < muC ((2 * kv + 2) :: Mp) →
      OutC_at ((2 * kv' + 2) :: Mp') (FwdC ((2 * kv') :: Mp') (tok01 W')) W') :
    OutC_at ((2 * kv + 2) :: Mp) (FwdC ((2 * kv) :: Mp) (tok01 W)) W := by
  set M_in := (2 * kv) :: Mp
  set L_par := (2 * kv + 2) :: Mp
  have hne_in : M_in ≠ [] := List.cons_ne_nil _ _
  have hb1_in : rk1 M_in = rk L_par := rfl
  have hb_in : rk M_in ≤ rk L_par := (rk_bump2_bounds hne_in).1
  have hb_par_le_b1 : rk L_par ≤ rk1 L_par := (rk_le_rk1 L_par).1
  have hpar4 : 10 * rk L_par + 4 ≤ muC L_par := by
    have hodd : ¬ ((2 * kv + 2) % 2 = 1) := by omega
    simp only [L_par, muC, muSub, hodd, ↓reduceIte]
    split <;> omega
  have hb_in_b1_par : rk M_in + 2 ≤ rk1 L_par := by
    have hcases : (2 * kv) % 4 = 0 ∨ (2 * kv) % 4 = 2 := by omega
    rcases hcases with hc0 | hc2
    · have hrk0 : rk L_par = rk M_in := rk_mod4_0_bump2 hc0 Mp
      have hc2' : (2 * kv + 2) % 4 = 2 := by omega
      have hrk2 : rk1 L_par = rk L_par + 2 := rk_mod4_2_bump2 hc2' Mp
      omega
    · have hrk2 : rk L_par = rk M_in + 2 := rk_mod4_2_bump2 hc2 Mp
      omega
  have hmu_in : muC0 M_in < muC L_par := by
    have hcases : (2 * kv) % 4 = 0 ∨ (2 * kv) % 4 = 2 := by omega
    rcases hcases with hc0 | hc2
    · have hrk0 := rk_mod4_0_bump2 hc0 Mp
      have hodd0 : ¬ ((2 * kv) % 2 = 1) := by omega
      have hodd2 : ¬ ((2 * kv + 2) % 2 = 1) := by omega
      have hm4_2 : ¬ ((2 * kv + 2) % 4 = 0) := by omega
      have hm0 : muC0 M_in = 10 * rk M_in + 5 := by
        simp [M_in, muC0, muC, muSub, hc0]
      have hm2 : muC L_par = 10 * rk L_par + 7 := by
        simp [L_par, muC, muSub, hm4_2]
      change rk L_par = rk M_in at hrk0
      omega
    · have hrk2 := rk_mod4_2_bump2 hc2 Mp
      have hm0 := (muC0_bounds M_in).2
      change rk L_par = rk M_in + 2 at hrk2
      omega
  have h0 := ihC0 M_in (tok1 W) hmu_in
  rcases h0 with hH |
      ⟨M, hs, hlen2, _, hrkb2⟩ |
      ⟨M, hs, hne, hh1, hrkM, _, _⟩ |
      ⟨M, hs, hne, hh1, hrkM, hrkb2, hmuM, hh1_or, hzF⟩ |
      ⟨M, hs, hne, hh3, hmuM, hrkM, hrkb2⟩ |
      ⟨M, hs, hne, hrkM, hmuM, _, hzC⟩ |
      ⟨M, hs, _⟩ |
      ⟨M, hs, hne, hrkb2⟩ |
      ⟨M, hs, _⟩
  · exact Or.inl hH
  · -- RetD M (tok1 W) -> RetB0 M W
    have hs' := reachPlus_trans hs (step_RetD_tok1 M W)
    have hneM : M ≠ [] := by rcases M with _ | _ <;> simp at hlen2 ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, hs', hneM, hrkb2⟩)))))))
  · -- RetE M (tok1 W) -> RetC M W
    have hs' := reachPlus_trans hs (step_RetE_tok1 M W)
    have hrk0M : rk (bump2 (0 :: M)) = rk M + 2 := rk_two_cons M
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs', hne, by omega, by omega⟩)))))
  · -- RetF M (tok1 W) -> FwdC M (tok0 (tok0 W))
    have hs' := reachPlus_trans hs (step_RetF_tok1 M W)
    have hrk1M : rk1 M ≤ rk M + 2 := (rk_le_rk1 M).2
    have hcases : (2 * kv) % 4 = 2 ∨ (2 * kv) % 4 = 0 := by omega
    rcases hcases with hc2 | hc0
    · have hrk2 : rk L_par = rk M_in + 2 := rk_mod4_2_bump2 hc2 Mp
      exact outC_stepPlus hs' (step_peel0_to_C (by omega) hpar4 (by omega) (by omega)
        (ihC0 M (tok0 W) (by omega)) ihC0 hS3)
    · have hz_in : isMod4Zero M_in := hc0
      have hrk0 : rk L_par = rk M_in := rk_mod4_0_bump2 hc0 Mp
      rcases hzF hz_in with ⟨M0, rfl, hM0_or⟩ | hrkM_2
      · have hsE : (FwdC (1 :: M0) (tok0 (tok0 W))) [target_tm]⊢⁺ RetE (1 :: bump2 M0) W :=
          reachPlus_trans (step_FwdC_1_retC M0 (tok0 (tok0 W)))
            (reachPlus_trans (step_RetC_tok0 (bump2 M0) (tok0 W))
              (step_RetD_tok0 (0 :: bump2 M0) W))
        set X := 1 :: bump2 M0
        have hrkX : rk X ≤ rk L_par := by
          rcases hM0_or with rfl | hrkM0
          · have h6 : rk [1, 1] = 6 := by decide
            have hge6 := rk_2kv2_ge_six kv Mp
            simpa [X, bump2, bumpO, h6, L_par] using hge6
          · by_cases hM0 : M0 = []
            · subst hM0
              have h6 : rk [1, 1] = 6 := by decide
              have hge6 := rk_2kv2_ge_six kv Mp
              simpa [X, bump2, bumpO, h6, L_par] using hge6
            · change rk (1 :: bump2 M0) ≤ _
              rw [rk_one_cons, rk_bump2_bump2 hM0]
              omega
        have hmuX : muC0 X = 10 * rk X + 1 := by simp [X, muC0, muC, muSub]
        have hnot_z : ¬ isMod4Zero L_par := by simp [L_par, isMod4Zero]; omega
        have hh1X : 1 ≤ X.headD 0 := by simp [X]
        exact Or.inr (Or.inr (Or.inl ⟨X, reachPlus_trans hs' hsE, List.cons_ne_nil _ _,
          hh1X, hrkX, by omega, Or.inl rfl, fun hzL => absurd hzL hnot_z⟩))
      · exact outC_stepPlus hs' (step_peel0_to_C (by omega) hpar4 (by omega) (by omega)
          (ihC0 M (tok0 W) (by omega)) ihC0 hS3)
  · -- RetB M (tok1 W) -> RetA M W
    have hs' := reachPlus_trans hs (step_RetB_tok1 M W)
    have hrk1_b2 : rk1 (bump2 M) = rk M + 2 := by
      rw [rk1_eq_bump2 (bump2_ne_nil M), rk_bump2_bump2 hne]
    have h10_A : 10 * rk (bump2 M) + 7 ≤ muC L_par := by
      have hcases : (2 * kv) % 4 = 0 ∨ (2 * kv) % 4 = 2 := by omega
      rcases hcases with hc0 | hc2
      · have hrk0 : rk L_par = rk M_in := rk_mod4_0_bump2 hc0 Mp
        have hodd2 : ¬ ((2 * kv + 2) % 2 = 1) := by omega
        have hm4_2 : ¬ ((2 * kv + 2) % 4 = 0) := by omega
        have hm2 : muC L_par = 10 * rk L_par + 7 := by
          simp [L_par, muC, muSub, hm4_2]
        omega
      · have hrk2 : rk L_par = rk M_in + 2 := rk_mod4_2_bump2 hc2 Mp
        omega
    have hz_A : isMod4Zero L_par → rk (bump2 M) + 2 ≤ rk L_par := by
      intro hzL
      have hc2 : (2 * kv) % 4 = 2 := by simp [L_par, isMod4Zero] at hzL; omega
      have hrk2 : rk L_par = rk M_in + 2 := rk_mod4_2_bump2 hc2 Mp
      omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hs', hne, hh3,
      h10_A, by omega, by omega, by omega, by omega, hz_A⟩))))))
  · -- RetC M (tok1 W) -> FwdC M (tok0 (tok0 W))
    have hs' := reachPlus_trans hs (step_RetC_tok1 M W)
    have hrk1M : rk1 M ≤ rk M + 2 := (rk_le_rk1 M).2
    have hrkM_par : rk M + 2 ≤ rk L_par := by
      have hcases : (2 * kv) % 4 = 2 ∨ (2 * kv) % 4 = 0 := by omega
      rcases hcases with hc2 | hc0
      · have hrk2 : rk L_par = rk M_in + 2 := rk_mod4_2_bump2 hc2 Mp
        omega
      · have hrk0 : rk L_par = rk M_in := rk_mod4_0_bump2 hc0 Mp
        have := hzC hc0
        omega
    exact outC_stepPlus hs' (step_peel0_to_C (by omega) hpar4 hrkM_par (by omega)
      (ihC0 M (tok0 W) (by omega)) ihC0 hS3)
  · -- RetA M (tok1 W) -> Halts immediately
    exact Or.inl ⟨RetA M (tok1 W), hs, step_RetA_tok1_isNone M W⟩
  · -- RetB0 M (tok1 W) -> RetA0 M W
    have hs' := reachPlus_trans hs (step_RetB0_tok1 M W)
    have h10_A0 : 10 * rk (bump2 M) + 7 ≤ muC L_par := by
      have hcases : (2 * kv) % 4 = 0 ∨ (2 * kv) % 4 = 2 := by omega
      rcases hcases with hc0 | hc2
      · have hrk0 : rk L_par = rk M_in := rk_mod4_0_bump2 hc0 Mp
        have hodd2 : ¬ ((2 * kv + 2) % 2 = 1) := by omega
        have hm4_2 : ¬ ((2 * kv + 2) % 4 = 0) := by omega
        have hm2 : muC L_par = 10 * rk L_par + 7 := by
          simp [L_par, muC, muSub, hm4_2]
        omega
      · have hrk2 : rk L_par = rk M_in + 2 := rk_mod4_2_bump2 hc2 Mp
        omega
    have hz_A0 : isMod4Zero L_par → rk (bump2 M) + 2 ≤ rk L_par := by
      intro hzL
      have hc2 : (2 * kv) % 4 = 2 := by simp [L_par, isMod4Zero] at hzL; omega
      have hrk2 : rk L_par = rk M_in + 2 := rk_mod4_2_bump2 hc2 Mp
      omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M, hs', hne, by omega, h10_A0, hz_A0⟩)))))))
  · -- RetA0 M (tok1 W) -> Halts immediately
    exact Or.inl ⟨RetA0 M (tok1 W), hs, step_RetA0_tok1_isNone M W⟩

private theorem eval_FwdC_both (n : ℕ) :
    (∀ kv Mp W, muC ((2 * kv + 2) :: Mp) = n →
      OutC_at ((2 * kv + 2) :: Mp) (FwdC ((2 * kv) :: Mp) (tok01 W)) W) ∧
    (∀ L W, muC L = n → OutC_at L (FwdC L W) W) ∧
    (∀ L W, muC0 L = n →
      OutC0_at (muC0 L) (rk L) (rk1 L) (isMod4Zero L) (FwdC L (tok0 W)) W) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hP_S3 : ∀ kv Mp W, muC ((2 * kv + 2) :: Mp) = n →
        OutC_at ((2 * kv + 2) :: Mp) (FwdC ((2 * kv) :: Mp) (tok01 W)) W := by
      intro kv Mp W hn
      exact step_S3 kv Mp W
        (fun M' W' hlt => (ih (muC0 M') (hn ▸ hlt)).2.2 M' W' rfl)
        (fun kv' Mp' W' hlt => (ih (muC ((2 * kv' + 2) :: Mp')) (hn ▸ hlt)).1 kv' Mp' W' rfl)
    have hP_C : ∀ L W, muC L = n → OutC_at L (FwdC L W) W := by
      intro L W hn
      rcases L with _ | ⟨a, Lp⟩
      · exact step_S0_nil W
      · have hpar : a % 4 = 1 ∨ a % 4 = 3 ∨ a = 0 ∨ (∃ kv, a = 2 * kv + 2) := by
          by_cases hodd : a % 2 = 1
          · have h13 : a % 4 = 1 ∨ a % 4 = 3 := by omega
            exact h13.elim Or.inl (Or.inr ∘ Or.inl)
          · by_cases ha0 : a = 0
            · exact Or.inr (Or.inr (Or.inl ha0))
            · exact Or.inr (Or.inr (Or.inr ⟨a / 2 - 1, by omega⟩))
        rcases hpar with h1 | h3 | rfl | ⟨kv, rfl⟩
        · obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
          exact step_S0_4k1 k Lp W
        · obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 3 := ⟨a / 4, by omega⟩
          exact step_S0_4k3 k Lp W
        · have hrk0 : rk (0 :: Lp) = rk Lp + 2 := rk_zero_cons Lp
          have hrk1_Lp : rk1 Lp ≤ rk Lp + 2 := (rk_le_rk1 Lp).2
          have hmu0 : muC (0 :: Lp) = 10 * rk (0 :: Lp) + 4 := by simp [muC, muSub]
          have hmLp := (muC0_bounds Lp).2
          have hltLp : muC0 Lp < muC (0 :: Lp) := by omega
          exact outC_stepPlus (step_FwdC_0 Lp W)
            (step_peel0_to_C hltLp (by omega) (by omega) (by omega)
              ((ih (muC0 Lp) (hn ▸ hltLp)).2.2 Lp (tok0 W) rfl)
              (fun M' W' hlt => (ih (muC0 M') (hn ▸ hlt)).2.2 M' W' rfl)
              (fun kv' Mp' W' hlt => (ih (muC ((2 * kv' + 2) :: Mp')) (hn ▸ hlt)).1 kv' Mp' W' rfl))
        · exact outC_stepPlus (step_FwdC_ge2 (2 * kv) Lp W) (hP_S3 kv Lp W hn)
    have hP_C0 : ∀ L W, muC0 L = n →
        OutC0_at (muC0 L) (rk L) (rk1 L) (isMod4Zero L) (FwdC L (tok0 W)) W := by
      intro L W hn
      have hltC : muC L < muC0 L := by unfold muC0; omega
      exact step_S1 L W
        ((ih (muC L) (hn ▸ hltC)).2.1 L (tok0 W) rfl)
        (fun M' W' hlt => (ih (muC0 M') (hn ▸ hlt)).2.2 M' W' rfl)
        (fun kv' Mp' W' hlt => (ih (muC ((2 * kv' + 2) :: Mp')) (hn ▸ hlt)).1 kv' Mp' W' rfl)
    exact ⟨hP_S3, hP_C, hP_C0⟩

private theorem eval_FwdC_reaches (L : List ℕ) (W : zB) : ReachesRetAll (FwdC L W) W :=
  outC_to_reaches ((eval_FwdC_both (muC L)).2.1 L W rfl)

private theorem eval_FwdC0_reaches (L : List ℕ) (W : zB) : ReachesRetAll (FwdC L (tok0 W)) W :=
  outC0_to_reaches ((eval_FwdC_both (muC0 L)).2.2 L W rfl)

private theorem eval_FwdC01_reaches (M : List ℕ) (W : zB) : ReachesRetAll (FwdC M (tok01 W)) W := by
  rcases M with _ | ⟨a, Mp⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨[1], step_FwdC_nil_tok01 W⟩)))))
  · exact outC_to_reaches (eval_tok01_of_S3 (u_lim := 10 * rk (bump2 (a :: Mp)) + 8)
      (List.cons_ne_nil a Mp) W le_rfl
      (fun kv' Mp' W' _ => (eval_FwdC_both (muC ((2 * kv' + 2) :: Mp'))).1 kv' Mp' W' rfl))

private theorem peel_tok0 {c : Cfg (Fin 2) (Fin 6)} {W : zB}
    (h : ReachesRetAll c (tok0 W)) : ReachesRetAll c W := by
  rcases h with hH | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ |
      ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩
  · exact Or.inl hH
  · exact Or.inr (Or.inr (Or.inl ⟨bumpO M, reachPlus_trans hs (step_RetD_tok0 M W)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, reachPlus_trans hs (step_RetE_tok0 M W)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨bump2 M, reachPlus_trans hs (step_RetF_tok0 M W)⟩))))
  · exact reachesRetAll_stepPlus (reachPlus_trans hs (step_RetB_tok0 M W)) (eval_FwdC0_reaches M W)
  · exact Or.inr (Or.inl ⟨0 :: M, reachPlus_trans hs (step_RetC_tok0 M W)⟩)
  · exact reachesRetAll_stepPlus (reachPlus_trans hs (step_RetA_tok0 M W)) (eval_FwdC01_reaches M W)
  · exact Or.inr (Or.inr (Or.inl ⟨bump2 M, reachPlus_trans hs (step_RetB0_tok0 M W)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨bump2 M, reachPlus_trans hs (step_RetA0_tok0 M W)⟩)))))

private theorem peel_tok1 {c : Cfg (Fin 2) (Fin 6)} {W : zB}
    (h : ReachesRetAll c (tok1 W)) : ReachesRetAll c W := by
  rcases h with hH | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ |
      ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩
  · exact Or.inl hH
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans hs (step_RetD_tok1 M W)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans hs (step_RetE_tok1 M W)⟩)))))
  · exact reachesRetAll_stepPlus (reachPlus_trans hs (step_RetF_tok1 M W))
      (peel_tok0 (eval_FwdC0_reaches M (tok0 W)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨M, reachPlus_trans hs (step_RetB_tok1 M W)⟩))))))
  · exact reachesRetAll_stepPlus (reachPlus_trans hs (step_RetC_tok1 M W))
      (peel_tok0 (eval_FwdC0_reaches M (tok0 W)))
  · exact Or.inl ⟨RetA M (tok1 W), hs, step_RetA_tok1_isNone M W⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨M, reachPlus_trans hs (step_RetB0_tok1 M W)⟩)))))))
  · exact Or.inl ⟨RetA0 M (tok1 W), hs, step_RetA0_tok1_isNone M W⟩

private theorem peel_zWord (z : ℕ) : ∀ {c : Cfg (Fin 2) (Fin 6)} {W : zB},
    ReachesRetAll c (zWord z +> W) → ReachesRetAll c W := by
  induction z with
  | zero => intro c W h; exact peel_tok1 h
  | succ z ih => intro c W h; exact ih (peel_tok0 h)

private theorem peel_encZ (Z : List ℕ) : ∀ {c : Cfg (Fin 2) (Fin 6)},
    ReachesRetAll c (encZ Z) → ReachesRetAll c default := by
  induction Z with
  | nil => intro c h; exact h
  | cons z Zt ih => intro c h; exact ih (peel_zWord z h)

-- ============================================================================
-- Block D: Outer `HasStackReduction` Definitions & Witnesses (this machine)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → zB := encStack1L
private def encRight : List (ℕ × ℕ) → zB := encStack4R

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (applyView (.id []) (encLeft L)) <{{0}}
    (applyView (.id (([(0 : Fin 2)] : List (Fin 2)) ^ modeZero m)) (encRight R))

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop := ∃ m L R, cfg = evalStackCfg m L R

private theorem evalStackCfg_eq_seg (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m L R = FwdC (toO L) (encZ (stack4ToZ (modeZero m) R)) := by
  simp only [evalStackCfg, FwdC, applyView, listblank_append_nil, encLeft, encRight,
    encStack1L_eq_encO, zeros_append_encStack4R]

private theorem evalSegCfg_mem_stackSystem {Z O : List ℕ} (hZ : AllLe4 Z) :
    IsInStackSystem (FwdC O (encZ Z)) := by
  rcases decodeZ_exists hZ with ⟨m, R, hR⟩
  refine ⟨m, fromO O, R, ?_⟩
  rw [evalStackCfg_eq_seg, hR, toO_fromO]

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 :=
  encStack1L_head a b L

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 :=
  encStack4R_head d b R

private theorem audit_encLeft_not_surjective :
    ∃ t : zB, t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t :=
  encStack1L_not_surjective

private theorem audit_encRight_not_surjective :
    ∃ t : zB, t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t :=
  encStack4R_not_surjective

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a (b : StackTuple 1) L, encLeft ((a, b) :: L) =
        ListBlank.append (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))
          (ListBlank.append
            (([(0 : Fin 2)] : List (Fin 2)) ^ (stackSepLen sepL maxSepL b))
            (encLeft L))) ∧
      (∀ d (b : StackTuple 1) R, encRight ((d, b) :: R) =
        ListBlank.append (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR))
          (ListBlank.append
            (([(0 : Fin 2)] : List (Fin 2)) ^ (stackSepLen sepR maxSepR b))
            (encRight R))) :=
  PairStack.blockEncodingParam 1 1 1 1 1 1 1 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 0

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mCR0, .mCR1, .mCR2, .mCR3, .mCR4], by decide, fun m => by cases m <;> decide⟩

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m <;>
    exact ⟨0, .id [], .id (([(0 : Fin 2)] : List (Fin 2)) ^ modeZero _),
      by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

private theorem stack4ToZ_two_eq_push0Z (R : List (ℕ × ℕ)) :
    stack4ToZ 2 R = push0Z (push0Z (stack4ToZ 0 R)) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩ <;> rfl

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧
      (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.mCR1, [(2, 0), (1, 0)], [(0, 0)], ?_, by decide, ⟨(2, 0), by decide, by decide⟩⟩
  rw [evalStackCfg_eq_seg]
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [modeZero, stack4ToZ, List.replicate_zero, List.nil_append]
  simp only [toO, List.map_cons, List.map_nil, FwdC, encZ, encO, zWord, oWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute
  execute
  execute
  execute

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ)
        (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
        (∀ s, s.length ≤ (f s).length) ∧
        ∀ z L R,
          ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R)
            (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ)
        (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
        (∀ s, s.length ≤ (f s).length) ∧
        ∀ z L R,
          ReachesPlus target_tm (evalStackCfg m L (x :: z :: R))
            (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inl ⟨.mCR0, .mCR2, (0, 0), id, id, fun _ => le_rfl, ?_⟩
  intro z L R
  rw [evalStackCfg_eq_seg, evalStackCfg_eq_seg]
  dsimp only [modeZero, id, toO, List.map_cons]
  rw [stack4ToZ_two_eq_push0Z R]
  exact step_mCR_0 (stack4ToZ 0 R) (z.1 :: toO L)

private def ClosesFrom (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ReachesPlus target_tm c cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private theorem closesFrom_of_reachesRetAll_default {c : Cfg (Fin 2) (Fin 6)}
    (h : ReachesRetAll c default) : ClosesFrom c := by
  have htok0 : tok0 default = default := zero_cons_default
  have hall0 : AllLe4 [] := allLe4_nil
  have hall1 : AllLe4 [1] := allLe4_cons.mpr ⟨by decide, allLe4_nil⟩
  have hRB : ∀ M, (RetB M default) [target_tm]⊢⁺ FwdC M (encZ []) := by
    intro M; have hs := step_RetB_tok0 M default; dsimp only [encZ] at *; rwa [htok0] at hs
  have hRF : ∀ M, (RetF M default) [target_tm]⊢⁺ FwdC (bump2 M) (encZ []) := by
    intro M; have hs := step_RetF_tok0 M default; rw [htok0] at hs
    exact reachPlus_trans hs (hRB (bump2 M))
  have hRE : ∀ M, (RetE M default) [target_tm]⊢⁺ FwdC (bump2 M) (encZ []) := by
    intro M; have hs := step_RetE_tok0 M default; rw [htok0] at hs
    exact reachPlus_trans hs (hRF M)
  have hRD : ∀ M, (RetD M default) [target_tm]⊢⁺ FwdC (bump2 (bumpO M)) (encZ []) := by
    intro M; have hs := step_RetD_tok0 M default; rw [htok0] at hs
    exact reachPlus_trans hs (hRE (bumpO M))
  have hRC : ∀ M, (RetC M default) [target_tm]⊢⁺ FwdC (bump2 (bumpO (0 :: M))) (encZ []) := by
    intro M; have hs := step_RetC_tok0 M default; rw [htok0] at hs
    exact reachPlus_trans hs (hRD (0 :: M))
  have hRA : ∀ M, (RetA M default) [target_tm]⊢⁺ FwdC M (encZ [1]) := by
    intro M; have hs := step_RetA_tok0 M default; rw [htok0] at hs; exact hs
  have hRB0 : ∀ M, (RetB0 M default) [target_tm]⊢⁺ FwdC (bump2 (bump2 M)) (encZ []) := by
    intro M; have hs := step_RetB0_tok0 M default; rw [htok0] at hs
    exact reachPlus_trans hs (hRE (bump2 M))
  have hRA0 : ∀ M,
    (RetA0 M default) [target_tm]⊢⁺ FwdC (bump2 (bumpO (0 :: bump2 M))) (encZ []) := by
    intro M; have hs := step_RetA0_tok0 M default; rw [htok0] at hs
    exact reachPlus_trans hs (hRC (bump2 M))
  rcases h with ⟨cfg, hs, hn⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ |
      ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩ | ⟨M, hs⟩
  · exact ⟨cfg, hs, Or.inr hn⟩
  · exact ⟨_, reachPlus_trans hs (hRD M), Or.inl (evalSegCfg_mem_stackSystem hall0)⟩
  · exact ⟨_, reachPlus_trans hs (hRE M), Or.inl (evalSegCfg_mem_stackSystem hall0)⟩
  · exact ⟨_, reachPlus_trans hs (hRF M), Or.inl (evalSegCfg_mem_stackSystem hall0)⟩
  · exact ⟨_, reachPlus_trans hs (hRB M), Or.inl (evalSegCfg_mem_stackSystem hall0)⟩
  · exact ⟨_, reachPlus_trans hs (hRC M), Or.inl (evalSegCfg_mem_stackSystem hall0)⟩
  · exact ⟨_, reachPlus_trans hs (hRA M), Or.inl (evalSegCfg_mem_stackSystem hall1)⟩
  · exact ⟨_, reachPlus_trans hs (hRB0 M), Or.inl (evalSegCfg_mem_stackSystem hall0)⟩
  · exact ⟨_, reachPlus_trans hs (hRA0 M), Or.inl (evalSegCfg_mem_stackSystem hall0)⟩

private theorem mCR_closes (Z O : List ℕ) : ClosesFrom (FwdC O (encZ Z)) :=
  closesFrom_of_reachesRetAll_default (peel_encZ Z (eval_FwdC_reaches O (encZ Z)))

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', ReachesPlus target_tm cfg cfg' ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  rw [evalStackCfg_eq_seg]
  exact mCR_closes (stack4ToZ (modeZero m) R) (toO L)

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl,
    audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH
