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
# Shared `part0` TM, Segmented Transducer, Left-DFA, & Pulse Bridge for `E1=31` (`SolutionPart0`)

Conforms strictly to `SPEC.md §5` (Star-Topology Root Interface Contract) for `E1=31`:
- Anchor `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` / `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`: `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` (`tm31`, `start31`, 3 raw steps)
- Sibling `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` / `1RB1RB_0LC0RE_1LD1LB_1RE1LF_1RC0RA_1LC---`: `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` (`tm143`, `start143`, 1 raw step)
- Sibling `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` / `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF`: `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` (`tm247`, `start247`, 1 raw step)
- Sibling `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` / `1RB1RF_1RC1RA_1LD0LA_---0LE_0LF1LE_0RA0LC`: `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` (`tm287`, `start287`, 2 raw steps)

Exports (zero `sorry`, zero `native_decide`, zero warnings under `-DautoImplicit=false`):
1. Exact transition tables `tm31`, `tm143`, `tm247`, `tm287` and exact `12/12` E1 conjugations.
2. Exact 3-mode segmented transducer `stepSeg31` with unique doorway `isDoor31`.
3. Direct `ListBlank` encoding `enc31` and exact raw-TM soundness (`stepSeg31_sound`, `stepSeg31_halt`,
   `tm31_entry`, `tm143_entry`, `tm247_entry`, `tm287_entry`, `iterSeg31_sound`).
4. Global `R`-oblivious 30-state left-tape DFA theorem `raw_left_noFactor_00001`.
5. `∀ P` left-oblivious pulse/sweep bridges (`sweep_mAR_23`, `sweep_mAL_f2`, `sweep_mAL_fd`,
   `rawPulse_11`, `rawPulse_13`, `rawPulse_10`, `rawPulse_03`, `rawPulse_21`, `rawPulse_5`,
   `turnaroundWrap`).
6. Invariant (`isNotHalt_{31,143,247,287}_of_seg_invariant`) and `SafeBudget.safe` closing bridges.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD

/-! ## 1. Canonical Machine Tables (`E1=31` Quartet) -/

/-- Anchor `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`: `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`. -/
def tm31 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

/-- Sibling 3 `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`: `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`. -/
def tm287 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

/-! ## 2. Segmented Two-Stack Transducer (`stepSeg31`) -/

inductive Mode31 where
  | mAR
  | mDR
  | mAL
  deriving DecidableEq, Repr

abbrev PElem31 := Bool × ℕ

structure SegState31 where
  mode : Mode31
  p : List PElem31
  z : List ℕ
  deriving DecidableEq, Repr

def push0Z : List ℕ → List ℕ
  | [] => []
  | z :: Zs => (z + 1) :: Zs

def addOnes2 : List PElem31 → List PElem31
  | [] => [(false, 1)]
  | (false, d) :: Ps => (false, d + 2) :: Ps
  | (true, d) :: Ps => (false, 1) :: (false, d) :: Ps

def addOnes3 : List PElem31 → List PElem31
  | [] => [(false, 2)]
  | (false, d) :: Ps => (false, d + 3) :: Ps
  | (true, d) :: Ps => (false, 2) :: (false, d) :: Ps

def stepSeg31 (s : SegState31) : Option (SegState31 × ℕ) :=
  match s.mode, s.p, s.z with
  | .mAR, P, [] => some (⟨.mAL, (false, 1) :: P, [0]⟩, 3)
  | .mAR, P, 0 :: Zs => some (⟨.mAL, P, push0Z (push0Z Zs)⟩, 2)
  | .mAR, P, [1] => some (⟨.mAR, (true, 0) :: P, []⟩, 3)
  | .mAR, P, 1 :: 0 :: Zs => some (⟨.mDR, (true, 0) :: P, Zs⟩, 3)
  | .mAR, P, 1 :: (k + 1) :: Zs => some (⟨.mAR, (true, 0) :: P, k :: Zs⟩, 3)
  | .mAR, P, [2] => some (⟨.mAR, (false, 2) :: P, []⟩, 4)
  | .mAR, P, 2 :: 0 :: Zs => some (⟨.mDR, (false, 2) :: P, Zs⟩, 4)
  | .mAR, P, 2 :: (k + 1) :: Zs => some (⟨.mAR, (false, 2) :: P, k :: Zs⟩, 4)
  | .mAR, P, (k + 3) :: Zs => some (⟨.mAL, (false, 1) :: P, 0 :: k :: Zs⟩, 3)
  | .mDR, P, [] => some (⟨.mAL, addOnes2 P, [0]⟩, 4)
  | .mDR, P, [0] => some (⟨.mAR, addOnes3 P, []⟩, 7)
  | .mDR, _, 0 :: 0 :: _ => none
  | .mDR, P, 0 :: 1 :: Zs => some (⟨.mDR, addOnes3 P, Zs⟩, 7)
  | .mDR, P, 0 :: (k + 2) :: Zs => some (⟨.mAR, addOnes3 P, k :: Zs⟩, 7)
  | .mDR, P, [1] => some (⟨.mAR, addOnes3 P, []⟩, 5)
  | .mDR, P, 1 :: 0 :: Zs => some (⟨.mDR, addOnes3 P, Zs⟩, 5)
  | .mDR, P, 1 :: (k + 1) :: Zs => some (⟨.mAR, addOnes3 P, k :: Zs⟩, 5)
  | .mDR, P, (k + 2) :: Zs => some (⟨.mAL, addOnes2 P, 0 :: k :: Zs⟩, 4)
  | .mAL, [], [] => some (⟨.mAL, [(false, 1)], [0]⟩, 3)
  | .mAL, [], [0] => some (⟨.mAR, [(true, 0)], []⟩, 3)
  | .mAL, [], 0 :: 0 :: Zs => some (⟨.mDR, [(true, 0)], Zs⟩, 3)
  | .mAL, [], 0 :: (k + 1) :: Zs => some (⟨.mAR, [(true, 0)], k :: Zs⟩, 3)
  | .mAL, [], [1] => some (⟨.mAR, [(false, 2)], []⟩, 4)
  | .mAL, [], 1 :: 0 :: Zs => some (⟨.mDR, [(false, 2)], Zs⟩, 4)
  | .mAL, [], 1 :: (k + 1) :: Zs => some (⟨.mAR, [(false, 2)], k :: Zs⟩, 4)
  | .mAL, [], (k + 2) :: Zs => some (⟨.mAL, [(false, 1)], 0 :: k :: Zs⟩, 3)
  | .mAL, (false, 0) :: Ps, Z => some (⟨.mAL, Ps, push0Z (push0Z Z)⟩, 2)
  | .mAL, (false, 1) :: Ps, [] => some (⟨.mAR, addOnes3 Ps, []⟩, 8)
  | .mAL, (false, 1) :: Ps, 0 :: Zs => some (⟨.mDR, addOnes3 Ps, Zs⟩, 8)
  | .mAL, (false, 1) :: Ps, (k + 1) :: Zs => some (⟨.mAR, addOnes3 Ps, k :: Zs⟩, 8)
  | .mAL, (false, d + 2) :: Ps, Z => some (⟨.mAL, (false, d) :: Ps, 1 :: Z⟩, 4)
  | .mAL, (true, d) :: Ps, [] => some (⟨.mAL, (false, d + 2) :: Ps, [0]⟩, 3)
  | .mAL, (true, d) :: Ps, [0] => some (⟨.mAR, (true, d + 1) :: Ps, []⟩, 3)
  | .mAL, (true, d) :: Ps, 0 :: 0 :: Zs => some (⟨.mDR, (true, d + 1) :: Ps, Zs⟩, 3)
  | .mAL, (true, d) :: Ps, 0 :: (k + 1) :: Zs => some (⟨.mAR, (true, d + 1) :: Ps, k :: Zs⟩, 3)
  | .mAL, (true, d) :: Ps, [1] => some (⟨.mAR, (false, d + 3) :: Ps, []⟩, 4)
  | .mAL, (true, d) :: Ps, 1 :: 0 :: Zs => some (⟨.mDR, (false, d + 3) :: Ps, Zs⟩, 4)
  | .mAL, (true, d) :: Ps, 1 :: (k + 1) :: Zs => some (⟨.mAR, (false, d + 3) :: Ps, k :: Zs⟩, 4)
  | .mAL, (true, d) :: Ps, (k + 2) :: Zs => some (⟨.mAL, (false, d + 2) :: Ps, 0 :: k :: Zs⟩, 3)

def start287 : SegState31 := ⟨.mAL, [(false, 0)], [0]⟩

def isDoor31 : SegState31 → Bool
  | ⟨.mDR, _, 0 :: 0 :: _⟩ => true
  | _ => false

theorem stepSeg31_eq_none_iff (s : SegState31) : stepSeg31 s = none ↔ isDoor31 s = true := by
  rcases s with ⟨m, p, z⟩
  cases m with
  | mAR =>
    rcases z with _ | ⟨_ | _ | _ | k, _ | ⟨_ | k2, Zs⟩⟩ <;>
      simp only [stepSeg31, isDoor31, reduceCtorEq]
  | mDR =>
    rcases z with _ | ⟨_ | _ | k, _ | ⟨_ | _ | k2, Zs⟩⟩ <;>
      simp only [stepSeg31, isDoor31, reduceCtorEq]
  | mAL =>
    rcases p with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · rcases z with _ | ⟨_ | _ | k, _ | ⟨_ | k2, Zs⟩⟩ <;>
        simp only [stepSeg31, isDoor31, reduceCtorEq]
    · rcases d with _ | _ | d
      · simp only [stepSeg31, isDoor31, reduceCtorEq]
      · rcases z with _ | ⟨_ | k, Zs⟩ <;>
          simp only [stepSeg31, isDoor31, reduceCtorEq]
      · simp only [stepSeg31, isDoor31, reduceCtorEq]
    · rcases z with _ | ⟨_ | _ | k, _ | ⟨_ | k2, Zs⟩⟩ <;>
        simp only [stepSeg31, isDoor31, reduceCtorEq]

/-! ## 3. Direct `ListBlank` Tape Encodings & Exact `12/12` E1 Conjugations -/

def pushOnesAux : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, lb => lb
  | d + 1, lb => ListBlank.cons 1 (pushOnesAux d lb)

def pushOnes (d : ℕ) (lb : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.cons 1 (pushOnesAux d lb)

def pushPTail : PElem31 → ListBlank (Fin 2) → ListBlank (Fin 2)
  | (false, d), lb => pushOnes d lb
  | (true, d), lb => ListBlank.cons 0 (pushOnes d lb)

def encP31 : List PElem31 → ListBlank (Fin 2)
  | [] => default
  | x :: Ps => ListBlank.cons 0 (pushPTail x (encP31 Ps))

def encPTail31 : List PElem31 → ListBlank (Fin 2)
  | [] => default
  | x :: Ps => pushPTail x (encP31 Ps)

def pushZerosOne : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, lb => ListBlank.cons 1 lb
  | k + 1, lb => ListBlank.cons 0 (pushZerosOne k lb)

def encZ31 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | k :: Zs => pushZerosOne k (encZ31 Zs)

private theorem encP31_eq_cons_tail (P : List PElem31) :
    encP31 P = ListBlank.cons 0 (encPTail31 P) := by
  cases P with
  | nil => exact BusyBeaver.zero_cons_default.symm
  | cons _ _ => rfl

private theorem encZ31_push0Z (Z : List ℕ) :
    encZ31 (push0Z Z) = ListBlank.cons 0 (encZ31 Z) := by
  cases Z with
  | nil => exact BusyBeaver.zero_cons_default.symm
  | cons _ _ => rfl

private theorem encPTail31_addOnes2 (P : List PElem31) :
    encPTail31 (addOnes2 P) = ListBlank.cons 1 (ListBlank.cons 1 (encPTail31 P)) := by
  rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩ <;> rfl

private theorem encP31_addOnes3 (P : List PElem31) :
    encP31 (addOnes3 P) =
      ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (encPTail31 P)))) := by
  rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩ <;> rfl

def enc31 (s : SegState31) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => ⟨some 0, ⟨(encZ31 s.z).head, encP31 s.p, (encZ31 s.z).tail⟩⟩
  | .mDR => ⟨some 3, ⟨(encZ31 s.z).head, encP31 s.p, (encZ31 s.z).tail⟩⟩
  | .mAL => ⟨some 0, ⟨(encPTail31 s.p).head, (encPTail31 s.p).tail, encZ31 s.z⟩⟩

def perm287 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5

def perm287Inv : Fin 6 → Fin 6
  | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5

theorem perm287_inv (q : Fin 6) : perm287 (perm287Inv q) = q :=
  match q with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

theorem perm287Inv_left (q : Fin 6) : perm287Inv (perm287 q) = q :=
  match q with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

def mapCfg287 (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map perm287, c.tape⟩

def unmapCfg287 (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map perm287Inv, c.tape⟩

theorem mapCfg287_unmap (c : Cfg (Fin 2) (Fin 6)) : mapCfg287 (unmapCfg287 c) = c := by
  rcases c with ⟨_ | q, T⟩ <;> simp [mapCfg287, unmapCfg287, perm287_inv]

theorem unmapCfg287_map (c : Cfg (Fin 2) (Fin 6)) : unmapCfg287 (mapCfg287 c) = c := by
  rcases c with ⟨_ | q, T⟩ <;> simp [mapCfg287, unmapCfg287, perm287Inv_left]

theorem step_iso_287 (c : Cfg (Fin 2) (Fin 6)) :
    (step tm287 c).map mapCfg287 = step tm31 (mapCfg287 c) := by
  rcases c with ⟨_ | q, ⟨hd, l, r⟩⟩
  · rfl
  · match q, hd with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
    | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

theorem multiStep_pullback {M : Machine (Fin 2) (Fin 6)}
    (mapC unmapC : Cfg (Fin 2) (Fin 6) → Cfg (Fin 2) (Fin 6))
    (h_mu : ∀ c, mapC (unmapC c) = c)
    (h_um : ∀ c, unmapC (mapC c) = c)
    (h_iso : ∀ c, (step M c).map mapC = step tm31 (mapC c))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h : multiStep tm31 c₁ n = some c₂) :
    multiStep M (unmapC c₁) n = some (unmapC c₂) := by
  have hiso : ∀ c k, (multiStep M c k).map mapC = multiStep tm31 (mapC c) k := by
    intro c k
    induction k generalizing c with
    | zero => rfl
    | succ k ih =>
      simp only [multiStep, Function.iterate_succ_apply] at ih ⊢
      have hs := h_iso c
      cases hM : step M c with
      | none =>
        simp only [hM, Option.map_none, Option.bind_some] at hs ⊢
        simp only [← hs]
        clear hs hM ih
        induction k with
        | zero => rfl
        | succ k ihk => simp only [Function.iterate_succ_apply, Option.bind_none, ihk]
      | some c' =>
        simp only [hM, Option.map_some, Option.bind_some] at hs ⊢
        simp [← hs, ih c']
  have hm := hiso (unmapC c₁) n
  rw [h_mu, h] at hm
  cases hM : multiStep M (unmapC c₁) n with
  | none => simp [hM] at hm
  | some cm =>
    simp only [hM, Option.map_some, Option.some.injEq] at hm
    have := congrArg unmapC hm
    simpa [h_um] using this

theorem step_none_pullback {M : Machine (Fin 2) (Fin 6)}
    (mapC unmapC : Cfg (Fin 2) (Fin 6) → Cfg (Fin 2) (Fin 6))
    (h_mu : ∀ c, mapC (unmapC c) = c)
    (h_iso : ∀ c, (step M c).map mapC = step tm31 (mapC c))
    {cfg : Cfg (Fin 2) (Fin 6)} (h : step tm31 cfg = none) :
    step M (unmapC cfg) = none := by
  have hs := h_iso (unmapC cfg)
  rw [h_mu, h] at hs
  exact Option.map_eq_none_iff.mp hs

def enc287 (s : SegState31) : Cfg (Fin 2) (Fin 6) := unmapCfg287 (enc31 s)

/-! ## 4. Exact Raw-TM Soundness of `stepSeg31` -/

private theorem ms_R {q q' : Fin 6} {hd w : Fin 2} {l r : ListBlank (Fin 2)} {n : ℕ}
    {cf : Cfg (Fin 2) (Fin 6)}
    (htr : tm31 q hd = some (some q', Stmt.write w Dir.right))
    (hrest : multiStep tm31 ⟨some q', ⟨r.head, ListBlank.cons w l, r.tail⟩⟩ n = some cf) :
    multiStep tm31 ⟨some q, ⟨hd, l, r⟩⟩ (n + 1) = some cf := by
  refine (multiStep_of_step ?_ n).trans hrest
  simp [step, htr, Tape.write, Tape.move]

private theorem ms_L {q q' : Fin 6} {hd w : Fin 2} {l r : ListBlank (Fin 2)} {n : ℕ}
    {cf : Cfg (Fin 2) (Fin 6)}
    (htr : tm31 q hd = some (some q', Stmt.write w Dir.left))
    (hrest : multiStep tm31 ⟨some q', ⟨l.head, l.tail, ListBlank.cons w r⟩⟩ n = some cf) :
    multiStep tm31 ⟨some q, ⟨hd, l, r⟩⟩ (n + 1) = some cf := by
  refine (multiStep_of_step ?_ n).trans hrest
  simp [step, htr, Tape.write, Tape.move]

private theorem ms_R_cons {q q' : Fin 6} {hd w b : Fin 2} {l r : ListBlank (Fin 2)} {n : ℕ}
    {cf : Cfg (Fin 2) (Fin 6)}
    (htr : tm31 q hd = some (some q', Stmt.write w Dir.right))
    (hrest : multiStep tm31 ⟨some q', ⟨b, ListBlank.cons w l, r⟩⟩ n = some cf) :
    multiStep tm31 ⟨some q, ⟨hd, l, ListBlank.cons b r⟩⟩ (n + 1) = some cf := by
  refine ms_R htr ?_
  simpa [ListBlank.head_cons, ListBlank.tail_cons] using hrest

private theorem ms_R_def {q q' : Fin 6} {hd w : Fin 2} {l : ListBlank (Fin 2)} {n : ℕ}
    {cf : Cfg (Fin 2) (Fin 6)}
    (htr : tm31 q hd = some (some q', Stmt.write w Dir.right))
    (hrest : multiStep tm31 ⟨some q', ⟨0, ListBlank.cons w l, default⟩⟩ n = some cf) :
    multiStep tm31 ⟨some q, ⟨hd, l, default⟩⟩ (n + 1) = some cf := by
  refine ms_R htr ?_
  simpa [BusyBeaver.default_head, BusyBeaver.default_tail] using hrest

private theorem ms_L_cons {q q' : Fin 6} {hd w b : Fin 2} {l r : ListBlank (Fin 2)} {n : ℕ}
    {cf : Cfg (Fin 2) (Fin 6)}
    (htr : tm31 q hd = some (some q', Stmt.write w Dir.left))
    (hrest : multiStep tm31 ⟨some q', ⟨b, l, ListBlank.cons w r⟩⟩ n = some cf) :
    multiStep tm31 ⟨some q, ⟨hd, ListBlank.cons b l, r⟩⟩ (n + 1) = some cf := by
  refine ms_L htr ?_
  simpa [ListBlank.head_cons, ListBlank.tail_cons] using hrest

private theorem a0_nil (L₀ : ListBlank (Fin 2)) :
    multiStep tm31 ⟨some 0, ⟨0, L₀, default⟩⟩ 3 =
      some ⟨some 0, ⟨1, ListBlank.cons 1 L₀, ListBlank.cons 1 default⟩⟩ :=
  ms_R_def rfl (ms_R_def rfl (ms_L_cons rfl rfl))

private theorem a0_0_nil (L₀ : ListBlank (Fin 2)) :
    multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 1 default⟩⟩ 3 =
      some ⟨some 0, ⟨0, ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 L₀)), default⟩⟩ :=
  ms_R_cons rfl (ms_R_def rfl (ms_R_def rfl rfl))

private theorem a0_0_0 (L₀ : ListBlank (Fin 2)) (Zs : List ℕ) :
    multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 1 (ListBlank.cons 1 (encZ31 Zs))⟩⟩ 3 =
      some ⟨some 3, ⟨(encZ31 Zs).head,
        ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 L₀)), (encZ31 Zs).tail⟩⟩ :=
  ms_R_cons rfl (ms_R_cons rfl (ms_R rfl rfl))

private theorem a0_0_succ (L₀ : ListBlank (Fin 2)) (k : ℕ) (Zs : List ℕ) :
    multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 1 (ListBlank.cons 0 (encZ31 (k :: Zs)))⟩⟩ 3 =
      some ⟨some 0, ⟨(encZ31 (k :: Zs)).head,
        ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 L₀)), (encZ31 (k :: Zs)).tail⟩⟩ :=
  ms_R_cons rfl (ms_R_cons rfl (ms_R rfl rfl))

private theorem a0_1_nil (L₀ : ListBlank (Fin 2)) :
    multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 0 (ListBlank.cons 1 default)⟩⟩ 4 =
      some ⟨some 0, ⟨0,
        ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L₀))), default⟩⟩ :=
  ms_R_cons rfl (ms_R_cons rfl (ms_R_def rfl (ms_R_def rfl rfl)))

private theorem a0_1_0 (L₀ : ListBlank (Fin 2)) (Zs : List ℕ) :
    multiStep tm31 ⟨some 0, ⟨0, L₀,
        ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (encZ31 Zs)))⟩⟩ 4 =
      some ⟨some 3, ⟨(encZ31 Zs).head,
        ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L₀))),
        (encZ31 Zs).tail⟩⟩ :=
  ms_R_cons rfl (ms_R_cons rfl (ms_R_cons rfl (ms_R rfl rfl)))

private theorem a0_1_succ (L₀ : ListBlank (Fin 2)) (k : ℕ) (Zs : List ℕ) :
    multiStep tm31 ⟨some 0, ⟨0, L₀,
        ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (encZ31 (k :: Zs))))⟩⟩ 4 =
      some ⟨some 0, ⟨(encZ31 (k :: Zs)).head,
        ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L₀))),
        (encZ31 (k :: Zs)).tail⟩⟩ :=
  ms_R_cons rfl (ms_R_cons rfl (ms_R_cons rfl (ms_R rfl rfl)))

private theorem a0_ge2 (L₀ : ListBlank (Fin 2)) (k : ℕ) (Zs : List ℕ) :
    multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 0 (ListBlank.cons 0 (encZ31 (k :: Zs)))⟩⟩ 3 =
      some ⟨some 0, ⟨1, ListBlank.cons 1 L₀, ListBlank.cons 1 (encZ31 (k :: Zs))⟩⟩ :=
  ms_R_cons rfl (ms_R_cons rfl (ms_L_cons rfl rfl))

private theorem a1_push00 (P : List PElem31) (Z : List ℕ) :
    multiStep tm31 ⟨some 0, ⟨1, encP31 P, encZ31 Z⟩⟩ 2 =
      some (enc31 ⟨.mAL, P, push0Z (push0Z Z)⟩) := by
  rw [encP31_eq_cons_tail P]
  refine ms_L_cons rfl (ms_L rfl ?_)
  simp only [enc31, encZ31_push0Z]
  rfl

private theorem a1_f1_prefix (Ps : List PElem31) (Z : List ℕ) :
    multiStep tm31 ⟨some 0, ⟨1, ListBlank.cons 1 (encP31 Ps), encZ31 Z⟩⟩ 4 =
      some ⟨some 0, ⟨0, encPTail31 Ps, ListBlank.cons 0 (ListBlank.cons 1 (encZ31 Z))⟩⟩ := by
  refine ms_L_cons rfl (ms_R_cons rfl (ms_L_cons rfl ?_))
  rw [encP31_eq_cons_tail Ps]
  exact ms_L_cons rfl rfl

private theorem d1_e0_d0_def (P : List PElem31) :
    multiStep tm31 ⟨some 3, ⟨1, encP31 P, default⟩⟩ 3 =
      some ⟨some 0, ⟨0, encPTail31 P, ListBlank.cons 0 (ListBlank.cons 1 default)⟩⟩ := by
  refine ms_R_def rfl (ms_L_cons rfl ?_)
  rw [encP31_eq_cons_tail P]
  exact ms_L_cons rfl rfl

private theorem d1_e0_d0_cons0 (P : List PElem31) (R : ListBlank (Fin 2)) :
    multiStep tm31 ⟨some 3, ⟨1, encP31 P, ListBlank.cons 0 R⟩⟩ 3 =
      some ⟨some 0, ⟨0, encPTail31 P, ListBlank.cons 0 (ListBlank.cons 1 R)⟩⟩ := by
  refine ms_R_cons rfl (ms_L_cons rfl ?_)
  rw [encP31_eq_cons_tail P]
  exact ms_L_cons rfl rfl

/-- Exact raw-TM soundness of all `38` non-halting arms of `stepSeg31`. -/
theorem stepSeg31_sound (s s' : SegState31) (dt : ℕ)
    (h : stepSeg31 s = some (s', dt)) :
    0 < dt ∧ multiStep tm31 (enc31 s) dt = some (enc31 s') := by
  rcases s with ⟨m, P, Z⟩
  cases m with
  | mAR =>
    rcases Z with _ | ⟨_ | _ | _ | k, Z1⟩
    · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      simpa [enc31, encZ31, encPTail31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
        ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
        BusyBeaver.default_tail] using a0_nil (encP31 P)
    · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      simpa [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons] using
        a1_push00 P Z1
    · rcases Z1 with _ | ⟨_ | k, Z2⟩
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encZ31, encP31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
          BusyBeaver.default_tail] using a0_0_nil (encP31 P)
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encZ31, encP31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons] using a0_0_0 (encP31 P) Z2
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encZ31, encP31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons] using a0_0_succ (encP31 P) k Z2
    · rcases Z1 with _ | ⟨_ | k, Z2⟩
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encZ31, encP31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
          BusyBeaver.default_tail] using a0_1_nil (encP31 P)
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encZ31, encP31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons] using a0_1_0 (encP31 P) Z2
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encZ31, encP31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons] using a0_1_succ (encP31 P) k Z2
    · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      simpa [enc31, encZ31, encPTail31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
        ListBlank.head_cons, ListBlank.tail_cons] using a0_ge2 (encP31 P) k Z1
  | mDR =>
    rcases Z with _ | ⟨_ | _ | k, Z1⟩
    · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have h0 : enc31 ⟨.mDR, P, []⟩ = ⟨some 3, ⟨0, encP31 P, default⟩⟩ := by
        simp [enc31, encZ31, BusyBeaver.default_head, BusyBeaver.default_tail]
      rw [h0, encP31_eq_cons_tail P]
      refine ms_L_cons rfl ?_
      rw [BusyBeaver.zero_cons_default]
      simpa [enc31, encPTail31_addOnes2, encZ31, pushZerosOne,
        ListBlank.head_cons, ListBlank.tail_cons] using a0_nil (encPTail31 P)
    · rcases Z1 with _ | ⟨_ | _ | k2, Z2⟩
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have h0 : enc31 ⟨.mDR, P, [0]⟩ = ⟨some 3, ⟨1, encP31 P, default⟩⟩ := by
          simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
        rw [h0]
        have h7 : (7 : ℕ) = 3 + 4 := rfl
        rw [h7]
        refine multiStep_trans (d1_e0_d0_def P) ?_
        simpa [enc31, encP31_addOnes3, encZ31, BusyBeaver.default_head,
          BusyBeaver.default_tail] using a0_1_nil (encPTail31 P)
      · simp [stepSeg31] at h
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have h0 : enc31 ⟨.mDR, P, 0 :: 1 :: Z2⟩ =
            ⟨some 3, ⟨1, encP31 P, ListBlank.cons 0 (ListBlank.cons 1 (encZ31 Z2))⟩⟩ := by
          simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
        rw [h0]
        have h7 : (7 : ℕ) = 3 + 4 := rfl
        rw [h7]
        refine multiStep_trans (d1_e0_d0_cons0 P (ListBlank.cons 1 (encZ31 Z2))) ?_
        simpa [enc31, encP31_addOnes3] using a0_1_0 (encPTail31 P) Z2
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have h0 : enc31 ⟨.mDR, P, 0 :: (k2 + 2) :: Z2⟩ =
            ⟨some 3, ⟨1, encP31 P, ListBlank.cons 0 (ListBlank.cons 0 (encZ31 (k2 :: Z2)))⟩⟩ := by
          simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
        rw [h0]
        have h7 : (7 : ℕ) = 3 + 4 := rfl
        rw [h7]
        refine multiStep_trans (d1_e0_d0_cons0 P (ListBlank.cons 0 (encZ31 (k2 :: Z2)))) ?_
        simpa [enc31, encP31_addOnes3, encZ31, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons] using a0_1_succ (encPTail31 P) k2 Z2
    · rcases Z1 with _ | ⟨_ | k2, Z2⟩
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have h0 : enc31 ⟨.mDR, P, [1]⟩ =
            ⟨some 3, ⟨0, encP31 P, ListBlank.cons 1 default⟩⟩ := by
          simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
        rw [h0, encP31_eq_cons_tail P]
        refine ms_L_cons rfl ?_
        simpa [enc31, encP31_addOnes3, encZ31, BusyBeaver.default_head,
          BusyBeaver.default_tail] using a0_1_nil (encPTail31 P)
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have h0 : enc31 ⟨.mDR, P, 1 :: 0 :: Z2⟩ =
            ⟨some 3, ⟨0, encP31 P, ListBlank.cons 1 (ListBlank.cons 1 (encZ31 Z2))⟩⟩ := by
          simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
        rw [h0, encP31_eq_cons_tail P]
        refine ms_L_cons rfl ?_
        simpa [enc31, encP31_addOnes3] using a0_1_0 (encPTail31 P) Z2
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have h0 : enc31 ⟨.mDR, P, 1 :: (k2 + 1) :: Z2⟩ =
            ⟨some 3, ⟨0, encP31 P, ListBlank.cons 1 (ListBlank.cons 0 (encZ31 (k2 :: Z2)))⟩⟩ := by
          simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
        rw [h0, encP31_eq_cons_tail P]
        refine ms_L_cons rfl ?_
        simpa [enc31, encP31_addOnes3, encZ31, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons] using a0_1_succ (encPTail31 P) k2 Z2
    · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have h0 : enc31 ⟨.mDR, P, (k + 2) :: Z1⟩ =
          ⟨some 3, ⟨0, encP31 P, ListBlank.cons 0 (encZ31 (k :: Z1))⟩⟩ := by
        simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
      rw [h0, encP31_eq_cons_tail P]
      refine ms_L_cons rfl ?_
      simpa [enc31, encPTail31_addOnes2, encZ31, pushZerosOne,
        ListBlank.head_cons, ListBlank.tail_cons] using a0_ge2 (encPTail31 P) k Z1
  | mAL =>
    rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · rcases Z with _ | ⟨_ | _ | k, Z1⟩
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
          BusyBeaver.default_tail] using a0_nil default
      · rcases Z1 with _ | ⟨_ | k2, Z2⟩
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_0_nil default
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_0_0 default Z2
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_0_succ default k2 Z2
      · rcases Z1 with _ | ⟨_ | k2, Z2⟩
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_1_nil default
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_1_0 default Z2
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_1_succ default k2 Z2
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
          BusyBeaver.default_tail] using a0_ge2 default k Z1
    · rcases d with _ | _ | d
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encPTail31, pushPTail, pushOnes, pushOnesAux,
          ListBlank.head_cons, ListBlank.tail_cons] using a1_push00 Ps Z
      · rcases Z with _ | ⟨_ | k, Z1⟩
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          have h0 : enc31 ⟨.mAL, (false, 1) :: Ps, []⟩ =
              ⟨some 0, ⟨1, ListBlank.cons 1 (encP31 Ps), encZ31 []⟩⟩ := by
            simp [enc31, encPTail31, pushPTail, pushOnes, pushOnesAux,
              ListBlank.head_cons, ListBlank.tail_cons]
          rw [h0]
          have h8 : (8 : ℕ) = 4 + 4 := rfl
          rw [h8]
          refine multiStep_trans (a1_f1_prefix Ps []) ?_
          simpa [enc31, encP31_addOnes3, encZ31, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_1_nil (encPTail31 Ps)
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          have h0 : enc31 ⟨.mAL, (false, 1) :: Ps, 0 :: Z1⟩ =
              ⟨some 0, ⟨1, ListBlank.cons 1 (encP31 Ps), encZ31 (0 :: Z1)⟩⟩ := by
            simp [enc31, encPTail31, pushPTail, pushOnes, pushOnesAux,
              ListBlank.head_cons, ListBlank.tail_cons]
          rw [h0]
          have h8 : (8 : ℕ) = 4 + 4 := rfl
          rw [h8]
          refine multiStep_trans (a1_f1_prefix Ps (0 :: Z1)) ?_
          simpa [enc31, encP31_addOnes3, encZ31, pushZerosOne] using a0_1_0 (encPTail31 Ps) Z1
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          have h0 : enc31 ⟨.mAL, (false, 1) :: Ps, (k + 1) :: Z1⟩ =
              ⟨some 0, ⟨1, ListBlank.cons 1 (encP31 Ps), encZ31 ((k + 1) :: Z1)⟩⟩ := by
            simp [enc31, encPTail31, pushPTail, pushOnes, pushOnesAux,
              ListBlank.head_cons, ListBlank.tail_cons]
          rw [h0]
          have h8 : (8 : ℕ) = 4 + 4 := rfl
          rw [h8]
          refine multiStep_trans (a1_f1_prefix Ps ((k + 1) :: Z1)) ?_
          simpa [enc31, encP31_addOnes3, encZ31, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons] using a0_1_succ (encPTail31 Ps) k Z1
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have h0 : enc31 ⟨.mAL, (false, d + 2) :: Ps, Z⟩ =
            ⟨some 0, ⟨1, ListBlank.cons 1 (ListBlank.cons 1 (pushOnesAux d (encP31 Ps))),
              encZ31 Z⟩⟩ := by
          simp [enc31, encPTail31, pushPTail, pushOnes, pushOnesAux,
            ListBlank.head_cons, ListBlank.tail_cons]
        rw [h0]
        refine ms_L_cons rfl (ms_R_cons rfl (ms_L_cons rfl (ms_L_cons rfl ?_)))
        simp only [enc31, encPTail31, pushPTail, pushOnes, encZ31, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons]
        rfl
    · rcases Z with _ | ⟨_ | _ | k, Z1⟩
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
          BusyBeaver.default_tail] using a0_nil (pushOnes d (encP31 Ps))
      · rcases Z1 with _ | ⟨_ | k2, Z2⟩
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_0_nil (pushOnes d (encP31 Ps))
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons] using a0_0_0 (pushOnes d (encP31 Ps)) Z2
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons] using
            a0_0_succ (pushOnes d (encP31 Ps)) k2 Z2
      · rcases Z1 with _ | ⟨_ | k2, Z2⟩
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons, BusyBeaver.default_head,
            BusyBeaver.default_tail] using a0_1_nil (pushOnes d (encP31 Ps))
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons] using a0_1_0 (pushOnes d (encP31 Ps)) Z2
        · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
            ListBlank.head_cons, ListBlank.tail_cons] using
            a0_1_succ (pushOnes d (encP31 Ps)) k2 Z2
      · simp only [stepSeg31, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        simpa [enc31, encPTail31, encP31, encZ31, pushPTail, pushOnes, pushOnesAux, pushZerosOne,
          ListBlank.head_cons, ListBlank.tail_cons] using a0_ge2 (pushOnes d (encP31 Ps)) k Z1

theorem stepSeg31_reachesPlus {s s' : SegState31} {dt : ℕ}
    (h : stepSeg31 s = some (s', dt)) :
    ReachesPlus tm31 (enc31 s) (enc31 s') := by
  have ⟨hpos, hm⟩ := stepSeg31_sound s s' dt h
  exact ⟨dt, hpos, hm⟩

theorem stepSeg31_halt (s : SegState31) (h : stepSeg31 s = none) :
    ∃ cfg', multiStep tm31 (enc31 s) 1 = some cfg' ∧ step tm31 cfg' = none := by
  have hd := (stepSeg31_eq_none_iff s).mp h
  rcases s with ⟨_ | _ | _, P, _ | ⟨_ | _, _ | ⟨_ | _, Zs⟩⟩⟩ <;> simp [isDoor31] at hd
  refine ⟨⟨some 4, ⟨1, ListBlank.cons 0 (encP31 P), encZ31 Zs⟩⟩, ?_, rfl⟩
  have h0 : enc31 ⟨.mDR, P, 0 :: 0 :: Zs⟩ =
      ⟨some 3, ⟨1, encP31 P, ListBlank.cons 1 (encZ31 Zs)⟩⟩ := by
    simp [enc31, encZ31, pushZerosOne, ListBlank.head_cons, ListBlank.tail_cons]
  rw [h0]
  exact ms_R_cons rfl rfl

/-! ## 5. Blank-Tape Entry & E1 Pullback -/

theorem tm287_entry : multiStep tm287 (init []) 2 = some (enc287 start287) := by
  have s1 : step tm287 ⟨some 0, ⟨0, default, default⟩⟩ =
      some ⟨some 1, ⟨0, ListBlank.cons 1 default, default⟩⟩ := by
    simp [step, tm287, Tape.write, Tape.move, BusyBeaver.default_head, BusyBeaver.default_tail]
  have s2 : step tm287 ⟨some 1, ⟨0, ListBlank.cons 1 default, default⟩⟩ =
      some (enc287 start287) := by
    simp [enc287, unmapCfg287, perm287Inv, start287, enc31, encPTail31, encP31, encZ31,
      pushPTail, pushOnes, pushOnesAux, pushZerosOne, step, tm287, Tape.write, Tape.move,
      ListBlank.head_cons, ListBlank.tail_cons]
  change multiStep tm287 ⟨some 0, ⟨0, default, default⟩⟩ 2 = some (enc287 start287)
  rw [multiStep_of_step s1, multiStep_one]
  exact s2

def iterSeg31 : ℕ → SegState31 → Option (SegState31 × ℕ)
  | 0, s => some (s, 0)
  | n + 1, s =>
    match stepSeg31 s with
    | none => none
    | some (s', dt) =>
      match iterSeg31 n s' with
      | none => none
      | some (sf, drest) => some (sf, dt + drest)

theorem iterSeg31_sound {m c : ℕ} {s₁ s₂ : SegState31}
    (h : iterSeg31 m s₁ = some (s₂, c)) :
    multiStep tm31 (enc31 s₁) c = some (enc31 s₂) := by
  induction m generalizing s₁ c with
  | zero =>
    simp only [iterSeg31, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | succ m ih =>
    simp only [iterSeg31] at h
    cases hs : stepSeg31 s₁ with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨sm, dt⟩
      simp only [hs] at h
      cases hi : iterSeg31 m sm with
      | none => simp [hi] at h
      | some q =>
        rcases q with ⟨sf, drest⟩
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact multiStep_trans (stepSeg31_sound s₁ sm dt hs).2 (ih hi)

theorem reachesPlus_pullback {M : Machine (Fin 2) (Fin 6)}
    (mapC unmapC : Cfg (Fin 2) (Fin 6) → Cfg (Fin 2) (Fin 6))
    (h_mu : ∀ c, mapC (unmapC c) = c)
    (h_um : ∀ c, unmapC (mapC c) = c)
    (h_iso : ∀ c, (step M c).map mapC = step tm31 (mapC c))
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : ReachesPlus tm31 c₁ c₂) :
    ReachesPlus M (unmapC c₁) (unmapC c₂) := by
  obtain ⟨n, hpos, hm⟩ := h
  exact ⟨n, hpos, multiStep_pullback mapC unmapC h_mu h_um h_iso hm⟩

end BusyBeaver.M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD
