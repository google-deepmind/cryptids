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
# Shared Dominant-Wall Core (`SolutionPart0`) for `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`

Machine: `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` (`m_1rb1ra_1lc0rb_1ld0lb_1ra0le_hhh1lf_1lb0la`).
Exports:
- `tm`: transition table (bridged to `target_tm` in `has_segmented_reduction.lean`),
- `SegMode = {.even, .odd}` (2 strictly nullary constructors), `SegState = SegMode × ℕ × List (Fin 2)`,
- `ValidSeg`: `40 ≤ wallLen s ∧ tailWStar s.2.2 ≤ 20 * wallLen s` (run-weighted span
  `tailWStar tail = tail.length + 8 * runs1 tail + (if runs1 tail = 0 then 8 else 0)`),
- `segsL`: 2/3-region dominant-wall `[1, 1]^k` (+ `[1]` gadget for `.odd`) + `.wordRun`,
- `segsR _ := []` (with right half-tape view `vR = .id [1, 1]`, `viewPrefixLen = 2 ≤ 8`),
- Constructive bilateral `segsL_nowhere_dense` and `segsR_nowhere_dense` (zero `Classical.em`),
- `cfgHubC0`, `evalCfg`, `evalCfg_eq_cfgHubC0`, `mkSegState`, `wallLen_mkSegState`,
  `evalCfg_mkSegState`, `validSeg_mkSegState`, `segs_len_le_three`, `valid_seg_modes`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA

open BusyBeaver

abbrev zB := ListBlank (Fin 2)

/-- Transition table for `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`. -/
def tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)

/-- Canonical `C0 [1, 1]` hub configuration: state `C = 2` scanning `0` with right half-tape `1 >> 1 >> default`. -/
def cfgHubC0 (l : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 2, ⟨0, l, (1 : Fin 2) >> (1 : Fin 2) >> default⟩⟩

/-- Parity modes of the leading left `1`-wall (`even` = `1^(2k)`, `odd` = `1^(2k+1)`). -/
inductive SegMode where
  | even
  | odd
  deriving DecidableEq

/-- Canonical segmented state `(mode, halfWall, tailBits)`. -/
abbrev SegState := SegMode × ℕ × List (Fin 2)

/-- Mode projection. -/
@[simp] def modeOf (s : SegState) : SegMode := s.1

/-- Exact length of the leading `1`-wall encoded by `s`. -/
def wallLen (s : SegState) : ℕ :=
  match s.1 with
  | .even => 2 * s.2.1
  | .odd => 2 * s.2.1 + 1

/-- Construct a `SegState` with exact wall length `a` and arbitrary `tail`. -/
def mkSegState (a : ℕ) (tail : List (Fin 2)) : SegState :=
  if a % 2 = 0 then (.even, a / 2, tail) else (.odd, a / 2, tail)

theorem wallLen_mkSegState (a : ℕ) (tail : List (Fin 2)) :
    wallLen (mkSegState a tail) = a := by
  unfold mkSegState
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · simp [h0, wallLen]; omega
  · have hne : ¬ (a % 2 = 0) := by omega
    simp [hne, wallLen]; omega

/-- Convert an arbitrary bit-list tail into `.wordRun` singleton frames. -/
def bitsToFrames : List (Fin 2) → List (List (Fin 2) × ℕ)
  | [] => []
  | b :: bs => ([b], 1) :: bitsToFrames bs

/-- Auxiliary counter for maximal `1`-runs in a bit list given the preceding bit. -/
def runs1Aux : Fin 2 → List (Fin 2) → ℕ
  | _, [] => 0
  | 0, 1 :: xs => 1 + runs1Aux 1 xs
  | _, b :: xs => runs1Aux b xs

/-- Number of maximal `1`-runs in `tail`. -/
def runs1 (tail : List (Fin 2)) : ℕ :=
  runs1Aux 0 tail

/-- Run-weighted tail potential `W*(tail) = tail.length + 8 * runs1 tail + (if runs1 tail = 0 then 8 else 0)`. -/
def tailWStar (tail : List (Fin 2)) : ℕ :=
  tail.length + 8 * runs1 tail + if runs1 tail = 0 then 8 else 0

theorem length_le_tailWStar (tail : List (Fin 2)) : tail.length ≤ tailWStar tail := by
  unfold tailWStar
  omega

/-- Dominant-wall invariant: leading left `1`-wall has length ≥ 40 and bounds `tailWStar tail ≤ 20 * wallLen s`. -/
def ValidSeg (s : SegState) : Prop :=
  40 ≤ wallLen s ∧ tailWStar s.2.2 ≤ 20 * wallLen s

/-- Multi-region dominant-wall left half-tape (`2` regions for `.even`, `3` regions for `.odd`). -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.1 with
  | .even => [.reg [1, 1] s.2.1, .wordRun (bitsToFrames s.2.2)]
  | .odd => [.gadget [1], .reg [1, 1] s.2.1, .wordRun (bitsToFrames s.2.2)]

/-- Blank right half-tape (`default`, viewed through `vR = .id [1, 1]`). -/
def segsR (_ : SegState) : List (SegRegionKind (Fin 2)) := []

/-- Direct configuration evaluator on the `C0 [1, 1]` boundary. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  cfgHubC0 (evalSegmentedHalf (segsL s))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨m, a, tail⟩
  cases m <;> simp [segsL, segsR]

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  refine ⟨2, .id [], .id [1, 1], by decide, by decide, ?_⟩
  intro s _ _
  exact Or.inl (by
    simp [evalCfg, cfgHubC0, applyView, segsR, evalSegmentedHalf])

/-! ### Exact Tape Bridge: `evalCfg s = cfgHubC0 ((([1] ^ wallLen s) +> (tail +> default)))` -/

theorem evalSegRegion_bitsToFrames (tail : List (Fin 2)) :
    evalSegRegion (.wordRun (bitsToFrames tail)) = tail := by
  induction tail with
  | nil => simp [bitsToFrames, evalSegRegion]
  | cons b bs ih =>
    simp [bitsToFrames, evalSegRegion, HPow.hPow, List.replicate, List.flatten, ih]

theorem pow11_eq_pow1_double (k : ℕ) :
    (([1, 1] : List (Fin 2)) ^ k) = (([1] : List (Fin 2)) ^ (2 * k)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2]
    simp only [BusyBeaver.pow_succ_list, ih]
    rfl

theorem evalCfg_eq_cfgHubC0 (s : SegState) :
    evalCfg s = cfgHubC0 ((([1] : List (Fin 2)) ^ wallLen s) +> (s.2.2 +> default)) := by
  rcases s with ⟨m, k, tail⟩
  cases m with
  | even =>
    simp only [evalCfg, cfgHubC0, segsL, wallLen, evalSegmentedHalf, evalSegRegion,
      evalSegRegion_bitsToFrames, pow11_eq_pow1_double]
  | odd =>
    simp only [evalCfg, cfgHubC0, segsL, wallLen, evalSegmentedHalf, evalSegRegion,
      evalSegRegion_bitsToFrames, pow11_eq_pow1_double]
    have hpow : (([1] : List (Fin 2)) ^ (2 * k + 1)) =
        (1 : Fin 2) :: (([1] : List (Fin 2)) ^ (2 * k)) := by
      simp [BusyBeaver.pow_succ_list]
    rw [hpow, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]

theorem evalCfg_mkSegState (a : ℕ) (tail : List (Fin 2)) :
    evalCfg (mkSegState a tail) = cfgHubC0 ((([1] : List (Fin 2)) ^ a) +> (tail +> default)) := by
  have htail : (mkSegState a tail).2.2 = tail := by
    unfold mkSegState
    split <;> rfl
  rw [evalCfg_eq_cfgHubC0, wallLen_mkSegState, htail]

theorem validSeg_mkSegState (a : ℕ) (tail : List (Fin 2))
    (ha : 40 ≤ a) (hw : tailWStar tail ≤ 20 * a) :
    ValidSeg (mkSegState a tail) := by
  have htail : (mkSegState a tail).2.2 = tail := by
    unfold mkSegState
    split <;> rfl
  unfold ValidSeg
  rw [wallLen_mkSegState, htail]
  exact ⟨ha, hw⟩

/-! ### Constructive Bilateral `IsNowhereDenseHalf` Proofs -/

def segsFlat : List (SegRegionKind (Fin 2)) → List (Fin 2)
  | [] => []
  | r :: rs => evalSegRegion r ++ segsFlat rs

theorem evalSegmentedHalf_eq_flat (rs : List (SegRegionKind (Fin 2))) :
    evalSegmentedHalf rs = (segsFlat rs) +> (default : zB) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [evalSegmentedHalf, segsFlat, ih, BusyBeaver.listblank_append_right_assoc]

theorem list_pow_length (u : List (Fin 2)) (n : ℕ) : (u ^ n).length = n * u.length := by
  induction n with
  | zero => simp [HPow.hPow, List.replicate, List.flatten]
  | succ k ih =>
    simp only [BusyBeaver.pow_succ_list, List.length_append, ih, Nat.succ_mul]
    omega

theorem list_pow_getD (u : List (Fin 2)) (a k : ℕ) (hk : k < a * u.length) :
    (u ^ a).getD k 0 = u.getD (k % u.length) 0 := by
  induction a generalizing k with
  | zero => simp at hk
  | succ m ih =>
    simp only [BusyBeaver.pow_succ_list]
    rcases Nat.lt_or_ge k u.length with hlt | hge
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
          List.getD_eq_getElem _ _ (by rw [Nat.mod_eq_of_lt hlt]; exact hlt)]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hk' : k - u.length < m * u.length := by
        rw [Nat.succ_mul] at hk; omega
      have hlen : (u ++ u ^ m).length = u.length + (u ^ m).length := List.length_append
      have hpow : (u ^ m).length = m * u.length := list_pow_length u m
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right hge,
          ← List.getD_eq_getElem _ _ (by omega), ih (k - u.length) hk']
      congr 1
      have hsub : k = (k - u.length) + u.length := by omega
      conv_rhs => rw [hsub, Nat.add_mod_right]

theorem nth_append_right (l : List (Fin 2)) (t : zB) (i : ℕ) (hi : l.length ≤ i) :
    (l +> t).nth i = t.nth (i - l.length) := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      simp only [BusyBeaver.listblank_append_cons, ListBlank.nth_succ, ListBlank.tail_cons,
        List.length_cons] at hi ⊢
      have hj : xs.length ≤ j := by omega
      rw [ih j hj]
      congr 1
      omega

theorem nth_append_default_ge (l : List (Fin 2)) (i : ℕ) (hi : l.length ≤ i) :
    (l +> (default : zB)).nth i = 0 := by
  rw [nth_append_right l default i hi]
  exact WordRunStack.nth_default (i - l.length)

theorem nth_prefix_wall_suffix (pref w suf : List (Fin 2)) (a k : ℕ) (hk : k < a * w.length) :
    ((pref ++ (w ^ a ++ suf)) +> (default : zB)).nth (pref.length + k) =
      w.getD (k % w.length) 0 := by
  have hpow : (w ^ a).length = a * w.length := list_pow_length w a
  have hlt : pref.length + k < (pref ++ (w ^ a ++ suf)).length := by
    simp [hpow]; omega
  rw [WordRunStack.nth_append_of_lt _ default (pref.length + k) hlt]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
  have hsub : pref.length + k - pref.length = k := by omega
  simp only [hsub]
  rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
  exact list_pow_getD w a k hk

theorem isNowhereDenseHalf_of_dominant_wall
    {S : Type} (Valid : S → Prop) (segs : S → List (SegRegionKind (Fin 2)))
    (G L M C : ℕ)
    (hdom : ∀ s, Valid s →
      ∃ (w : List (Fin 2)) (off a r : ℕ),
        off ≤ G ∧ 1 ≤ w.length ∧ w.length ≤ L ∧ r < w.length ∧ w.getD r 0 = 1 ∧
        (∀ k, k < a * w.length →
          (evalSegmentedHalf (segs s)).nth (off + k) = w.getD (k % w.length) 0) ∧
        (∀ i, M * a + C ≤ i → (evalSegmentedHalf (segs s)).nth i = 0)) :
    IsNowhereDenseHalf Valid segs := by
  intro s _ n
  let Z := M * (n + G + L) + C + G + L + 1
  let v : List (Fin 2) := List.replicate Z (0 : Fin 2) ++ [1]
  let bad : zB := (WordRunStack.takeBlank n (evalSegmentedHalf (segs s)) ++ v) +> default
  refine ⟨bad, ?_, ?_⟩
  · intro i hi
    exact WordRunStack.nth_takeBlank_append_of_lt n (evalSegmentedHalf (segs s)) v default i hi
  · intro s' hv' heq
    dsimp only at heq
    obtain ⟨w, off, a, r, hoff, hw1, hwL, hr, hwr, hwall, htail⟩ := hdom s' hv'
    have ha_le : a ≤ n + G + L := by
      rcases Nat.lt_or_ge (n + G + L) a with hgt | hle
      · exfalso
        let base := n + G - off
        let d := (r + w.length - base % w.length) % w.length
        let k := base + d
        have hd_lt : d < w.length := Nat.mod_lt _ (by omega)
        have hbmod : base % w.length < w.length := Nat.mod_lt _ (by omega)
        have hk_mod : k % w.length = r := by
          dsimp only [k, d]
          calc (base + (r + w.length - base % w.length) % w.length) % w.length
              = (base % w.length + (r + w.length - base % w.length) % w.length) % w.length := by
                rw [Nat.add_mod, Nat.mod_mod]
            _ = (base % w.length % w.length +
                  (r + w.length - base % w.length) % w.length) % w.length := by
                rw [Nat.mod_mod]
            _ = (base % w.length + (r + w.length - base % w.length)) % w.length := by
                rw [← Nat.add_mod]
            _ = (r + w.length) % w.length := by congr 1; omega
            _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        have hk_lt : k < a * w.length := by
          have hmul : a ≤ a * w.length := Nat.le_mul_of_pos_right a (by omega)
          dsimp only [k, base]; omega
        have hcell1 : (evalSegmentedHalf (segs s')).nth (off + k) = 1 := by
          rw [hwall k hk_lt, hk_mod, hwr]
        have hidx : off + k = n + (G + d) := by dsimp only [k, base]; omega
        rw [hidx, heq] at hcell1
        have hcell0 : bad.nth (n + (G + d)) = 0 := by
          dsimp only [bad]
          rw [WordRunStack.nth_takeBlank_append_add]
          have hj_lt : G + d < v.length := by dsimp only [v, Z]; simp; omega
          rw [WordRunStack.nth_append_of_lt v default (G + d) hj_lt]
          dsimp only [v]
          rw [List.getD_eq_getElem _ _ (by simp [Z]; omega),
              List.getElem_append_left (by simp [Z]; omega)]
          simp
        rw [hcell0] at hcell1
        exact absurd hcell1 (by decide)
      · exact hle
    have hzero : (evalSegmentedHalf (segs s')).nth (n + Z) = 0 :=
      htail (n + Z) (by
        have hmul : M * a ≤ M * (n + G + L) := Nat.mul_le_mul_left M ha_le
        dsimp only [Z]; omega)
    have hone : bad.nth (n + Z) = 1 := by
      dsimp only [bad]
      rw [WordRunStack.nth_takeBlank_append_add]
      have hj_lt : Z < v.length := by dsimp only [v]; simp
      rw [WordRunStack.nth_append_of_lt v default Z hj_lt]
      dsimp only [v]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
      simp
    rw [heq, hone] at hzero
    exact absurd hzero (by decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1] (fun _ _ =>
    WordRunStack.noFactor_default [1] 0 (by decide) (by decide))

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply isNowhereDenseHalf_of_dominant_wall ValidSeg segsL 1 2 42 21
  intro s hv
  rcases s with ⟨m, k, tail⟩
  have hlen_le : tail.length ≤ tailWStar tail := length_le_tailWStar tail
  simp only [ValidSeg, wallLen] at hv
  cases m with
  | even =>
    dsimp only at hv
    refine ⟨[1, 1], 0, k, 0, by omega, by decide, by decide, by decide, rfl, ?_, ?_⟩
    · intro j hj
      rw [evalSegmentedHalf_eq_flat]
      simpa [segsL, segsFlat, evalSegRegion] using
        nth_prefix_wall_suffix [] [1, 1] (evalSegRegion (.wordRun (bitsToFrames tail))) k j hj
    · intro i hi
      rw [evalSegmentedHalf_eq_flat]
      apply nth_append_default_ge
      simp only [segsL, segsFlat, evalSegRegion, evalSegRegion_bitsToFrames, List.length_append,
        list_pow_length, List.length_cons, List.length_nil]
      omega
  | odd =>
    dsimp only at hv
    refine ⟨[1, 1], 1, k, 0, by omega, by decide, by decide, by decide, rfl, ?_, ?_⟩
    · intro j hj
      rw [evalSegmentedHalf_eq_flat]
      simpa [segsL, segsFlat, evalSegRegion] using
        nth_prefix_wall_suffix [1] [1, 1] (evalSegRegion (.wordRun (bitsToFrames tail))) k j hj
    · intro i hi
      rw [evalSegmentedHalf_eq_flat]
      apply nth_append_default_ge
      simp only [segsL, segsFlat, evalSegRegion, evalSegRegion_bitsToFrames, List.length_append,
        list_pow_length, List.length_cons, List.length_nil]
      omega

end BusyBeaver.M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA
