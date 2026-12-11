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
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB.SolutionPart1
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB.SolutionPart2

/-!
# Busy Beaver Machine `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

private theorem tm247_eq_target : tm247 = target_tm := by
  funext q h
  match q, h with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem step_iso_target (c : Cfg (Fin 2) (Fin 6)) :
    (step target_tm c).map mapCfg247 = step tm31 (mapCfg247 c) := by
  rw [← tm247_eq_target]
  exact step_iso_247 c

/-- Four empty-side segmented modes covering all `Z = []` configurations under E1 conjugation. -/
inductive SegMode where
  | mAR
  | mDR
  | mAL0
  | mAL1
  deriving DecidableEq

/-- Three prefix-free tokens encoding `S1{1,2}` runs over `[0, 1]`, `[0, 0, 1]`, `[1]`. -/
inductive LTok where
  | t1
  | t01
  | t001
  deriving DecidableEq

/-- Bit-word of each token. -/
def lWord : LTok → List (Fin 2)
  | .t1 => [1]
  | .t01 => [0, 1]
  | .t001 => [0, 0, 1]

/-- Segmented empty-side state: `(mode, topOneCount, tokens)`. -/
abbrev SegState := SegMode × ℕ × List LTok

/-- A token stream begins cleanly with a delimiter (`t01` or `t001`) or is empty. -/
def NoLeadingT1 : List LTok → Prop
  | .t1 :: _ => False
  | _ => True

/-- Validity invariant on empty-side segmented states. -/
def ValidSeg : SegState → Prop
  | (.mAR, d, ts) => d = 0 ∧ NoLeadingT1 ts
  | (.mDR, d, ts) => d = 0 ∧ NoLeadingT1 ts
  | (.mAL0, _, ts) => NoLeadingT1 ts
  | (.mAL1, _, ts) => NoLeadingT1 ts

/-- Mode projection of a `SegState`. -/
def modeOf (s : SegState) : SegMode := s.1

/-- Empty left half-tape (`default`). -/
def segsL (_ : SegState) : List (SegRegionKind (Fin 2)) := []

/-- Two-region segmented right half-tape: leading `1^d` register followed by `LTok` words. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.map lWord)]

/-- Evaluates a `SegState` to its raw `tm247` Turing-machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let body := evalSegmentedHalf (segsR s)
  match s.1 with
  | .mAR => ⟨some 2, ⟨0, default, body⟩⟩
  | .mDR => ⟨some 1, ⟨0, default, body⟩⟩
  | .mAL0 => ⟨some 2, ⟨0, default, ListBlank.cons 1 body⟩⟩
  | .mAL1 => default {{2}}> (ListBlank.cons 1 body)

private theorem eval_reg_one_append (d : ℕ) (lb : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ d) +> lb = pushOnesAux d lb := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((1 : Fin 2) :: ([1] ^ d)) +> lb = ListBlank.cons 1 (pushOnesAux d lb)
    simp only [ListBlank.append]
    exact congrArg (ListBlank.cons 1) ih

private theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = pushOnesAux s.2.1 (WordRunStack.encWords lWord s.2.2) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  rw [WordRunStack.evalSegRegion_finWord_map lWord s.2.2 default]
  exact eval_reg_one_append s.2.1 (WordRunStack.encWords lWord s.2.2)

private theorem noFactor_0001_encWords : ∀ ts : List LTok,
    WordRunStack.NoFactor ([0, 0, 0, 1] : List (Fin 2)) (WordRunStack.encWords lWord ts)
  | [] => WordRunStack.noFactor_0001_default
  | .t1 :: ts => WordRunStack.noFactor_0001_one_cons (noFactor_0001_encWords ts)
  | .t01 :: ts => WordRunStack.noFactor_0001_zero_oWord 0 (noFactor_0001_encWords ts)
  | .t001 :: ts => WordRunStack.noFactor_0001_zero_zero_oWord 0 (noFactor_0001_encWords ts)

private theorem noFactor_0001_pushOnesAux : ∀ (d : ℕ) {lb : ListBlank (Fin 2)},
    WordRunStack.NoFactor ([0, 0, 0, 1] : List (Fin 2)) lb →
    WordRunStack.NoFactor ([0, 0, 0, 1] : List (Fin 2)) (pushOnesAux d lb)
  | 0, _, h => h
  | d + 1, _, h => WordRunStack.noFactor_0001_one_cons (noFactor_0001_pushOnesAux d h)

private theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseFamily_of_noFactor ValidSeg
    (fun s => evalSegmentedHalf (segsL s)) [1]
    (fun _ _ => WordRunStack.noFactor_default [1] 0 (by decide) (by decide))

private theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseFamily_of_noFactor ValidSeg
    (fun s => evalSegmentedHalf (segsR s)) [0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_0001_pushOnesAux s.2.1 (noFactor_0001_encWords s.2.2))

private theorem pushOnesAux_succ_right (d : ℕ) (lb : ListBlank (Fin 2)) :
    pushOnesAux (d + 1) lb = pushOnesAux d (ListBlank.cons 1 lb) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pushOnesAux]
    exact congrArg (ListBlank.cons 1) ih

/-- Converts a token stream after an opening `(b, d)` header into a `List PElem31`. -/
def toksToPClose : Bool → ℕ → List LTok → List PElem31
  | b, d, [] => [(b, d)]
  | b, d, .t1 :: ts => toksToPClose b (d + 1) ts
  | b, d, .t01 :: ts => (b, d) :: toksToPClose false 0 ts
  | b, d, .t001 :: ts => (b, d) :: toksToPClose true 0 ts

/-- Converts a `NoLeadingT1` token stream into a `List PElem31`. -/
def toksToP : List LTok → List PElem31
  | [] => []
  | .t1 :: ts => toksToP ts
  | .t01 :: ts => toksToPClose false 0 ts
  | .t001 :: ts => toksToPClose true 0 ts

private theorem encP31_toksToPClose : ∀ (ts : List LTok) (b : Bool) (d : ℕ),
    encP31 (toksToPClose b d ts) =
      ListBlank.cons 0 (pushPTail (b, d) (WordRunStack.encWords lWord ts))
  | [], b, d => by rfl
  | .t1 :: ts, false, d => by
    simp only [toksToPClose, WordRunStack.encWords_cons, lWord, ListBlank.append]
    rw [encP31_toksToPClose ts false (d + 1)]
    simp only [pushPTail, pushOnes, pushOnesAux_succ_right]
  | .t1 :: ts, true, d => by
    simp only [toksToPClose, WordRunStack.encWords_cons, lWord, ListBlank.append]
    rw [encP31_toksToPClose ts true (d + 1)]
    simp only [pushPTail, pushOnes, pushOnesAux_succ_right]
  | .t01 :: ts, b, d => by
    simp only [toksToPClose, encP31, WordRunStack.encWords_cons, lWord, ListBlank.append]
    rw [encP31_toksToPClose ts false 0]
    rfl
  | .t001 :: ts, b, d => by
    simp only [toksToPClose, encP31, WordRunStack.encWords_cons, lWord, ListBlank.append]
    rw [encP31_toksToPClose ts true 0]
    rfl

private theorem encP31_toksToP (ts : List LTok) (h : NoLeadingT1 ts) :
    encP31 (toksToP ts) = WordRunStack.encWords lWord ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    cases t with
    | t1 => exact False.elim h
    | t01 =>
      simp only [toksToP, WordRunStack.encWords_cons, lWord, ListBlank.append]
      exact encP31_toksToPClose ts false 0
    | t001 =>
      simp only [toksToP, WordRunStack.encWords_cons, lWord, ListBlank.append]
      exact encP31_toksToPClose ts true 0

/-- Encodes a `List PElem31` back into a `NoLeadingT1` token stream. -/
def pToToks : List PElem31 → List LTok
  | [] => []
  | (false, d) :: Ps => .t01 :: List.replicate d .t1 ++ pToToks Ps
  | (true, d) :: Ps => .t001 :: List.replicate d .t1 ++ pToToks Ps

private theorem pToToks_noLeadingT1 : ∀ P : List PElem31, NoLeadingT1 (pToToks P)
  | [] => trivial
  | (false, _) :: _ => trivial
  | (true, _) :: _ => trivial

private theorem encWords_replicate_t1 (d : ℕ) (ts : List LTok) :
    WordRunStack.encWords lWord (List.replicate d .t1 ++ ts) =
      pushOnesAux d (WordRunStack.encWords lWord ts) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, WordRunStack.encWords_cons, lWord,
      ListBlank.append, pushOnesAux]
    exact congrArg (ListBlank.cons 1) ih

private theorem encWords_pToToks : ∀ P : List PElem31,
    WordRunStack.encWords lWord (pToToks P) = encP31 P
  | [] => rfl
  | (false, d) :: Ps => by
    simp only [pToToks, List.cons_append, WordRunStack.encWords_cons, lWord, ListBlank.append,
      encP31, pushPTail, pushOnes]
    rw [encWords_replicate_t1, encWords_pToToks Ps]
  | (true, d) :: Ps => by
    simp only [pToToks, List.cons_append, WordRunStack.encWords_cons, lWord, ListBlank.append,
      encP31, pushPTail, pushOnes]
    rw [encWords_replicate_t1, encWords_pToToks Ps]

private theorem evalCfg_eq_enc247 (s : SegState) (hv : ValidSeg s) :
    match s with
    | (.mAR, _, ts) => evalCfg s = enc247 ⟨.mAR, toksToP ts, []⟩
    | (.mDR, _, ts) => evalCfg s = enc247 ⟨.mDR, toksToP ts, []⟩
    | (.mAL0, d, ts) => evalCfg s = enc247 ⟨.mAL, (true, d) :: toksToP ts, []⟩
    | (.mAL1, d, ts) => evalCfg s = enc247 ⟨.mAL, (false, d) :: toksToP ts, []⟩ := by
  rcases s with ⟨m, d, ts⟩
  cases m with
  | mAR =>
    rcases hv with ⟨rfl, hno⟩
    simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, pushOnesAux, enc31, encZ31, Option.map_some,
      BusyBeaver.default_head, BusyBeaver.default_tail]
    rw [encP31_toksToP ts hno]
  | mDR =>
    rcases hv with ⟨rfl, hno⟩
    simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, pushOnesAux, enc31, encZ31, Option.map_some,
      BusyBeaver.default_head, BusyBeaver.default_tail]
    rw [encP31_toksToP ts hno]
  | mAL0 =>
    simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, enc31, encPTail31, encZ31, pushPTail, pushOnes, Option.map_some,
      ListBlank.head_cons, ListBlank.tail_cons]
    rw [encP31_toksToP ts hv]
  | mAL1 =>
    simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, enc31, encPTail31, encZ31, pushPTail, pushOnes, Option.map_some,
      ListBlank.head_cons, ListBlank.tail_cons]
    rw [encP31_toksToP ts hv]

private theorem exists_validSeg_of_empR (m : Mode31) (P : List PElem31) :
    ∃ s' : SegState, ValidSeg s' ∧ enc247 ⟨m, P, []⟩ = evalCfg s' := by
  cases m with
  | mAR =>
    refine ⟨(.mAR, 0, pToToks P), ⟨rfl, pToToks_noLeadingT1 P⟩, ?_⟩
    simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, pushOnesAux, enc31, encZ31, Option.map_some,
      BusyBeaver.default_head, BusyBeaver.default_tail, encWords_pToToks]
  | mDR =>
    refine ⟨(.mDR, 0, pToToks P), ⟨rfl, pToToks_noLeadingT1 P⟩, ?_⟩
    simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, pushOnesAux, enc31, encZ31, Option.map_some,
      BusyBeaver.default_head, BusyBeaver.default_tail, encWords_pToToks]
  | mAL =>
    cases P with
    | nil =>
      refine ⟨(.mAR, 0, []), ⟨rfl, trivial⟩, ?_⟩
      simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, pushOnesAux, WordRunStack.encWords_nil,
        enc31, encPTail31, encZ31, Option.map_some, BusyBeaver.default_head, BusyBeaver.default_tail]
    | cons hd Ps =>
      rcases hd with ⟨b, d⟩
      cases b with
      | false =>
        refine ⟨(.mAL1, d, pToToks Ps), pToToks_noLeadingT1 Ps, ?_⟩
        simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, enc31, encPTail31, encZ31, pushPTail,
          pushOnes, Option.map_some, ListBlank.head_cons, ListBlank.tail_cons, encWords_pToToks]
      | true =>
        refine ⟨(.mAL0, d, pToToks Ps), pToToks_noLeadingT1 Ps, ?_⟩
        simp only [enc247, unmapCfg247, mirrorTape, perm247Inv, evalCfg, evalSegmentedHalf_segsR, enc31, encPTail31, encZ31, pushPTail,
          pushOnes, Option.map_some, ListBlank.head_cons, ListBlank.tail_cons, encWords_pToToks]

private theorem reachesPlus_trans_star {c1 c2 c3 : Cfg (Fin 2) (Fin 6)}
    (h1 : ReachesPlus tm31 c1 c2) (h2 : ReachesStar tm31 c2 c3) :
    ReachesPlus tm31 c1 c3 := by
  rcases h1 with ⟨n1, hn1, hm1⟩
  rcases h2 with ⟨n2, hm2⟩
  exact ⟨n1 + n2, by omega, multiStep_trans hm1 hm2⟩

private theorem empR_alF_f2 (Pbot : List PElem31) (W : List ℕ)
    (hbot : ∀ Z, EmpRReachable (enc31 ⟨.mAL, Pbot, Z⟩)) :
    EmpRReachable (enc31 ⟨.mAL, (false, 2) :: Pbot, W⟩) :=
  empR_of_stepSeg31 rfl (empR_of_stepSeg31 rfl (hbot _))

private theorem empR_alF_f3_on_F (dBot : ℕ) (Ps : List PElem31) (W : List ℕ)
    (ih : ∀ b d Z, EmpRReachable (enc31 ⟨.mAL, (b, d) :: Ps, Z⟩)) :
    EmpRReachable (enc31 ⟨.mAL, (false, 3) :: (false, dBot) :: Ps, W⟩) :=
  empR_of_stepSeg31 (show stepSeg31 ⟨.mAL, (false, 1 + 2) :: (false, dBot) :: Ps, W⟩ = _ from rfl)
    (empR_of_stepSeg31 rfl
      (empR_of_stepSeg31 rfl (ih false (dBot + 3) (push0Z (push0Z W)))))

private theorem empR_alF_f3_nil (W : List ℕ) :
    EmpRReachable (enc31 ⟨.mAL, [(false, 3)], W⟩) :=
  empR_of_stepSeg31 (show stepSeg31 ⟨.mAL, (false, 1 + 2) :: [], W⟩ = _ from rfl)
    (empR_of_stepSeg31 rfl
      (empR_of_stepSeg31 rfl (empR_alF_f2 [] (push0Z (push0Z W)) bounce_terminates_gb)))

private theorem empR_alF_1_nil (W : List ℕ) :
    EmpRReachable (enc31 ⟨.mAL, [(false, 1)], W⟩) := by
  cases W with
  | nil => exact empR_of_empty .mAL [(false, 1)]
  | cons w Ws =>
    cases w with
    | zero =>
      have hs := callF_sound true Ws 2 []
      cases hcf : callF true Ws with
      | halt => rw [hcf] at hs; exact empR_of_stepSeg31 rfl hs
      | empty => rw [hcf] at hs; exact empR_of_stepSeg31 rfl hs
      | r0 W' =>
        rw [hcf] at hs
        exact empR_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) hs)
          (empR_alF_f2 [] W' bounce_terminates_gb)
      | r1 W' =>
        rw [hcf] at hs
        exact empR_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) hs)
          (empR_alF_f3_nil W')
    | succ k =>
      have hs := callF_sound false (k :: Ws) 2 []
      cases hcf : callF false (k :: Ws) with
      | halt => rw [hcf] at hs; exact empR_of_stepSeg31 rfl hs
      | empty => rw [hcf] at hs; exact empR_of_stepSeg31 rfl hs
      | r0 W' =>
        rw [hcf] at hs
        exact empR_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) hs)
          (empR_alF_f2 [] W' bounce_terminates_gb)
      | r1 W' =>
        rw [hcf] at hs
        exact empR_of_reachesStar (ReachesStar.trans (reachesStar_of_stepSeg31 rfl) hs)
          (empR_alF_f3_nil W')

private theorem empR_callF_step (isDR : Bool) (W : List ℕ) (bBot : Bool) (dBot : ℕ)
    (Ps : List PElem31)
    (ih : ∀ b d Z, EmpRReachable (enc31 ⟨.mAL, (b, d) :: Ps, Z⟩)) :
    EmpRReachable (enc31 ⟨if isDR then .mDR else .mAR, addOnes3 ((bBot, dBot) :: Ps), W⟩) := by
  cases bBot with
  | false =>
    have hs := callF_sound isDR W (dBot + 3) Ps
    cases hcf : callF isDR W with
    | halt => rw [hcf] at hs; exact hs
    | empty => rw [hcf] at hs; exact hs
    | r0 W' => rw [hcf] at hs; exact empR_of_reachesStar hs (ih false (dBot + 3) W')
    | r1 W' => rw [hcf] at hs; exact empR_of_reachesStar hs (ih false (dBot + 4) W')
  | true =>
    have hs := callF_sound isDR W 2 ((false, dBot) :: Ps)
    cases hcf : callF isDR W with
    | halt => rw [hcf] at hs; exact hs
    | empty => rw [hcf] at hs; exact hs
    | r0 W' =>
      rw [hcf] at hs
      exact empR_of_reachesStar hs (empR_alF_f2 ((false, dBot) :: Ps) W' (ih false dBot))
    | r1 W' =>
      rw [hcf] at hs
      exact empR_of_reachesStar hs (empR_alF_f3_on_F dBot Ps W' ih)

/-- Structural `List`-inductive sweep lifting `bounce_terminates_gb` (`P = []`) to every stack
`P : List PElem31`, closing every `mAL` state to either `Z = []` or halting. -/
theorem sweep_mAL_to_empR (P : List PElem31) (b : Bool) (d : ℕ) (Z : List ℕ) :
    (∃ m P', ReachesStar tm31 (enc31 ⟨.mAL, (b, d) :: P, Z⟩) (enc31 ⟨m, P', []⟩)) ∨
    (∃ cfg', ReachesStar tm31 (enc31 ⟨.mAL, (b, d) :: P, Z⟩) cfg' ∧ step tm31 cfg' = none) := by
  induction P generalizing b d Z with
  | nil =>
    cases b with
    | true =>
      rcases alTOnEmptyCore d Z with ⟨r, hr⟩
      cases r with
      | halt => exact hr
      | empty => exact hr
      | next W => exact empR_of_reachesStar hr (bounce_terminates_gb W)
    | false =>
      have hdeq : d = 2 * (d / 2) + d % 2 := by omega
      have hunw := unwind_false_even (d / 2) (d % 2) [] Z
      rw [← hdeq] at hunw
      by_cases hev : d % 2 = 0
      · rw [hev] at hunw
        exact empR_of_reachesStar hunw (empR_of_stepSeg31 rfl (bounce_terminates_gb _))
      · have hodd : d % 2 = 1 := by omega
        rw [hodd] at hunw
        exact empR_of_reachesStar hunw (empR_alF_1_nil _)
  | cons bot Ps ih =>
    rcases bot with ⟨bBot, dBot⟩
    cases b with
    | true =>
      cases bBot with
      | false =>
        have hs := alTOnF_sound d Z dBot Ps
        cases hres : alTOnF d Z with
        | halt => rw [hres] at hs; exact hs
        | empty => rw [hres] at hs; exact hs
        | r0 W => rw [hres] at hs; exact empR_of_reachesStar hs (ih false dBot W)
        | r1 W => rw [hres] at hs; exact empR_of_reachesStar hs (ih false (dBot + 1) W)
      | true =>
        have hs := alTOnT_sound d Z dBot Ps
        cases hres : alTOnT d Z with
        | halt => rw [hres] at hs; exact hs
        | empty => rw [hres] at hs; exact hs
        | rT W => rw [hres] at hs; exact empR_of_reachesStar hs (ih true dBot W)
        | rF0 W => rw [hres] at hs; exact empR_of_reachesStar hs (ih false dBot W)
        | rF1 W => rw [hres] at hs; exact empR_of_reachesStar hs (ih false (dBot + 1) W)
    | false =>
      have hdeq : d = 2 * (d / 2) + d % 2 := by omega
      have hunw := unwind_false_even (d / 2) (d % 2) ((bBot, dBot) :: Ps) Z
      rw [← hdeq] at hunw
      by_cases hev : d % 2 = 0
      · rw [hev] at hunw
        exact empR_of_reachesStar hunw (empR_of_stepSeg31 rfl (ih bBot dBot _))
      · have hodd : d % 2 = 1 := by omega
        rw [hodd] at hunw
        refine empR_of_reachesStar hunw ?_
        cases hW : List.replicate (d / 2) 1 ++ Z with
        | nil => exact empR_of_empty .mAL ((false, 1) :: (bBot, dBot) :: Ps)
        | cons w Ws =>
          cases w with
          | zero => exact empR_of_stepSeg31 rfl (empR_callF_step true Ws bBot dBot Ps ih)
          | succ k => exact empR_of_stepSeg31 rfl (empR_callF_step false (k :: Ws) bBot dBot Ps ih)

theorem segmented_step_sound (m : Mode31) (P : List PElem31) :
    ∃ cfg', ReachesPlus target_tm (enc247 ⟨m, P, []⟩) cfg' ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  have finish : ∀ {c : Cfg (Fin 2) (Fin 6)},
      ReachesPlus tm31 (enc31 ⟨m, P, []⟩) c → EmpRReachable c →
      ∃ cfg', ReachesPlus target_tm (enc247 ⟨m, P, []⟩) cfg' ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
    intro c hplus hr
    rcases hr with ⟨m', P', hstar⟩ | ⟨cf, hstar, hnone⟩
    · rcases exists_validSeg_of_empR m' P' with ⟨s', hv', heq⟩
      have hp := reachesPlus_pullback mapCfg247 unmapCfg247 mapCfg247_unmap unmapCfg247_map step_iso_target
        (reachesPlus_trans_star hplus hstar)
      exact ⟨enc247 ⟨m', P', []⟩, hp, Or.inl ⟨s', hv', heq⟩⟩
    · have hp := reachesPlus_pullback mapCfg247 unmapCfg247 mapCfg247_unmap unmapCfg247_map step_iso_target
        (reachesPlus_trans_star hplus hstar)
      have hn := step_none_pullback mapCfg247 unmapCfg247 mapCfg247_unmap step_iso_target hnone
      exact ⟨unmapCfg247 cf, hp, Or.inr (by rw [hn]; rfl)⟩
  cases m with
  | mAR =>
    exact finish (stepSeg31_reachesPlus (s' := ⟨.mAL, (false, 1) :: P, [0]⟩) (dt := 3) rfl)
      (sweep_mAL_to_empR P false 1 [0])
  | mDR =>
    have hplus := stepSeg31_reachesPlus (s := ⟨.mDR, P, []⟩) (s' := ⟨.mAL, addOnes2 P, [0]⟩)
      (dt := 4) rfl
    rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · exact finish hplus (sweep_mAL_to_empR [] false 1 [0])
    · exact finish hplus (sweep_mAL_to_empR Ps false (d + 2) [0])
    · exact finish hplus (sweep_mAL_to_empR ((false, d) :: Ps) false 1 [0])
  | mAL =>
    rcases P with _ | ⟨⟨_ | _, d⟩, Ps⟩
    · exact finish (stepSeg31_reachesPlus (s' := ⟨.mAL, [(false, 1)], [0]⟩) (dt := 3) rfl)
        (sweep_mAL_to_empR [] false 1 [0])
    · rcases d with _ | _ | d
      · exact finish (stepSeg31_reachesPlus (s' := ⟨.mAL, Ps, []⟩) (dt := 2) rfl)
          (empR_of_empty .mAL Ps)
      · exact finish (stepSeg31_reachesPlus (s' := ⟨.mAR, addOnes3 Ps, []⟩) (dt := 8) rfl)
          (empR_of_empty .mAR (addOnes3 Ps))
      · exact finish (stepSeg31_reachesPlus (s' := ⟨.mAL, (false, d) :: Ps, [1]⟩) (dt := 4) rfl)
          (sweep_mAL_to_empR Ps false d [1])
    · exact finish (stepSeg31_reachesPlus (s' := ⟨.mAL, (false, d + 2) :: Ps, [0]⟩) (dt := 3) rfl)
        (sweep_mAL_to_empR Ps false (d + 2) [0])

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ReachesPlus target_tm (evalCfg s) cfg' ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  have heq := evalCfg_eq_enc247 s hv
  rcases s with ⟨m, d, ts⟩
  cases m with
  | mAR => rw [heq]; exact segmented_step_sound .mAR (toksToP ts)
  | mDR => rw [heq]; exact segmented_step_sound .mDR (toksToP ts)
  | mAL0 => rw [heq]; exact segmented_step_sound .mAL ((true, d) :: toksToP ts)
  | mAL1 => rw [heq]; exact segmented_step_sound .mAL ((false, d) :: toksToP ts)

private theorem init_reaches_s0 :
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ReachesPlus target_tm (init []) (evalCfg s₀) := by
  rw [← tm247_eq_target]
  have h6 : multiStep tm247 (init []) 6 = some (enc247 ⟨.mAR, [(false, 2)], []⟩) :=
    multiStep_trans tm247_entry
      (multiStep_pullback mapCfg247 unmapCfg247 mapCfg247_unmap unmapCfg247_map step_iso_247
        (stepSeg31_sound start247 ⟨.mAR, [(false, 2)], []⟩ 5 rfl).2)
  rcases exists_validSeg_of_empR .mAR [(false, 2)] with ⟨s₀, hv₀, heq₀⟩
  refine ⟨s₀, hv₀, 6, by omega, ?_⟩
  rw [← heq₀]
  exact h6

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm := by
  refine WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg ?_ ?_ ?_ (Or.inl segsL_nowhere_dense) (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense) init_reaches_s0 segmented_system_closed
  · refine ⟨[.mAR, .mDR, .mAL0, .mAL1], by decide, by decide, ?_⟩
    intro m; cases m <;> decide
  · intro s _; simp only [segsL, segsR, List.length_cons, List.length_nil]; omega
  · intro m
    cases m with
    | mAR =>
      refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨m', d, ts⟩
      cases hm
      exact Or.inl rfl
    | mDR =>
      refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨m', d, ts⟩
      cases hm
      exact Or.inl rfl
    | mAL0 =>
      refine ⟨2, .id [], .id [1], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨m', d, ts⟩
      cases hm
      exact Or.inl rfl
    | mAL1 =>
      refine ⟨2, .id [], .id [1], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨m', d, ts⟩
      cases hm
      exact Or.inr (Or.inr rfl)

end BusyBeaver.M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB
