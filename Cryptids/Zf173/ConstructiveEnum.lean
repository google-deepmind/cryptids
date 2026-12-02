/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Bridge
public import Cryptids.Zf173.CGB2Calc

/-!
# Constructive `zf_173` Enumerator Simulation (`Cryptids.Zf173.ConstructiveEnum`)

Purely constructive (`permitted_axioms = ["propext", "Quot.sound"]`, zero `Classical.choice`,
zero `by_contra`) simulation of `recordTree` (`zf_173` `C_NEQ + G_B2` enumerator) on `ℕ`,
proving:
- `rmHalts_iff_cEnumHalts : RMHalts recordLogicalProg recordCanonicalState ↔ CEnumHalts`
- **`ConjectureMachines.Zf173.halts_candidate_iff_cGB2Inconsistent`** :
  `ConjectureMachines.BundledMachine.Halts ConjectureMachines.Zf173.candidate ↔ CGB2Inconsistent`
-/

@[expose] public section

namespace ConjectureMachines.Zf173

open ConjectureMachines
open ZfcIndependentTm
open ZfcIndependentTm.VMCorrectness
open ConjectureMachines.Zf173.CGB2Calc

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

/-! ## 1. Register Helpers & `rmSteps` Algebra -/

def mkRegsNat (np t w a d h s1 s2 pl : ℕ) : Fin recordNumRegs → ℕ
  | ⟨0, _⟩ => np
  | ⟨1, _⟩ => t
  | ⟨2, _⟩ => w
  | ⟨3, _⟩ => a
  | ⟨4, _⟩ => d
  | ⟨5, _⟩ => h
  | ⟨6, _⟩ => s1
  | ⟨7, _⟩ => s2
  | ⟨8, _⟩ => pl

private theorem updateReg_mkRegsNat_0 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨0, by decide⟩ v =
      mkRegsNat v t w a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_1 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨1, by decide⟩ v =
      mkRegsNat np v w a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_2 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨2, by decide⟩ v =
      mkRegsNat np t v a d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_3 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨3, by decide⟩ v =
      mkRegsNat np t w v d h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_4 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨4, by decide⟩ v =
      mkRegsNat np t w a v h s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_5 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨5, by decide⟩ v =
      mkRegsNat np t w a d v s1 s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_6 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨6, by decide⟩ v =
      mkRegsNat np t w a d h v s2 pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_7 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨7, by decide⟩ v =
      mkRegsNat np t w a d h s1 v pl := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem updateReg_mkRegsNat_8 (np t w a d h s1 s2 pl v : ℕ) :
    updateReg (mkRegsNat np t w a d h s1 s2 pl) ⟨8, by decide⟩ v =
      mkRegsNat np t w a d h s1 s2 v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem rmSteps_add {R P : ℕ} (prog : RMProg R P) (m n : ℕ) (s₀ s₁ : RMState R P)
    (hm : rmSteps prog m s₀ = some s₁) :
    rmSteps prog (m + n) s₀ = rmSteps prog n s₁ := by
  induction m generalizing s₀ with
  | zero =>
    simp only [rmSteps, Option.some.injEq] at hm
    subst hm; simp
  | succ m ih =>
    simp only [rmSteps] at hm
    cases hs : rmStep prog s₀ with
    | none => rw [hs] at hm; cases hm
    | some sm =>
      rw [hs] at hm
      rw [Nat.succ_add, rmSteps, hs]
      exact ih sm hm

private def RMReachesPos (s₁ s₂ : RMState recordNumRegs recordTree.size) : Prop :=
  ∃ k : ℕ, 0 < k ∧ rmSteps (recordTree.toRMProg id) k s₁ = some s₂

private theorem rmReachesPos_step {s₁ s₂ : RMState recordNumRegs recordTree.size}
    (h : rmStep (recordTree.toRMProg id) s₁ = some s₂) : RMReachesPos s₁ s₂ :=
  ⟨1, Nat.zero_lt_one, by simp [rmSteps, h]⟩

private theorem rmReachesPos_trans {s₁ s₂ s₃ : RMState recordNumRegs recordTree.size}
    (h1 : RMReachesPos s₁ s₂) (h2 : RMReachesPos s₂ s₃) : RMReachesPos s₁ s₃ := by
  rcases h1 with ⟨k₁, hk₁, hr1⟩
  rcases h2 with ⟨k₂, hk₂, hr2⟩
  exact ⟨k₁ + k₂, by omega, by rw [rmSteps_add _ k₁ k₂ _ _ hr1]; exact hr2⟩

private theorem rmHalts_of_reachesPos {s₁ s₂ : RMState recordNumRegs recordTree.size}
    (h1 : RMReachesPos s₁ s₂) (h2 : RMHalts (recordTree.toRMProg id) s₂) :
    RMHalts (recordTree.toRMProg id) s₁ := by
  rcases h1 with ⟨k, _, hr⟩
  exact (rmHalts_of_steps hr).mpr h2

/-! ## 2. Static `DAGTree` Resolution Helpers & Constructive `SubExecNat` -/

inductive DAGExit : Type where
  | norm
  | brk (depth : ℕ)
  | cont (depth : ℕ)
  | contBrk (depth : ℕ)
  | halt
  deriving DecidableEq, Repr

private def dagSubTree {R : ℕ} (t : DAGTree R) : List Bool → Option (DAGTree R)
  | [] => some t
  | false :: p => match t with | .node _ l _ => dagSubTree l p | .leaf _ => none
  | true :: p => match t with | .node _ _ r => dagSubTree r p | .leaf _ => none

private def dagExitTarget {R : ℕ} (root : DAGTree R) (pref : List Bool) :
    DAGExit → Option (Fin root.size)
  | .halt => none
  | .norm => (root.afterPath pref).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .brk d => (DAGTree.cutPath pref false d).bind fun sc =>
      (root.afterPath sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .cont d => (DAGTree.cutPath pref true d).bind fun sc =>
      (root.locate sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none
  | .contBrk d => (DAGTree.cutPath pref true d).bind fun sc =>
      (root.afterPath sc).bind fun k => if h : k < root.size then some ⟨k, h⟩ else none

private theorem dagTree_size_pos {R : ℕ} (t : DAGTree R) (hw : t.wellFormed = true) :
    0 < t.size := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node n l r ihl _ =>
    have hw1 : l.wellFormed = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hw).1).2
    have hn : (DAGTree.node n l r).size = l.size + r.size :=
      beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hw).1).1
    rw [hn]
    exact Nat.add_pos_left (ihl hw1) r.size

private theorem dagSubTree_append_node {R : ℕ} (root l r : DAGTree R) (n : ℕ) (pref : List Bool)
    (h : dagSubTree root pref = some (.node n l r)) :
    dagSubTree root (pref ++ [false]) = some l ∧ dagSubTree root (pref ++ [true]) = some r := by
  induction pref generalizing root with
  | nil => simp only [dagSubTree, Option.some.injEq] at h; subst h; simp [dagSubTree]
  | cons b p ih =>
    cases root with
    | leaf _ => cases b <;> simp [dagSubTree] at h
    | node m rl rr =>
      cases b <;> simp only [dagSubTree, List.cons_append] at h ⊢
      · exact ih rl h
      · exact ih rr h

private theorem dagLocate_subTree_node {R : ℕ} (root l r : DAGTree R) (n : ℕ) (pref : List Bool)
    (b k : ℕ) (hsub : dagSubTree root pref = some (.node n l r))
    (hloc : root.locate pref b = some k) :
    root.locate (pref ++ [false]) b = some k ∧
    root.locate (pref ++ [true]) b = some (k + l.size) := by
  induction pref generalizing root b with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub; subst hsub
    simp only [DAGTree.locate, Option.some.injEq] at hloc; subst hloc
    simp [DAGTree.locate]
  | cons c p ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node m rl rr =>
      cases c <;> simp only [dagSubTree] at hsub <;> simp only [DAGTree.locate,
        List.cons_append] at hloc ⊢
      · exact ih rl b hsub hloc
      · exact ih rr (b + rl.size) hsub hloc

private theorem dagLocate_lt_size {R : ℕ} (root : DAGTree R) (hw : root.wellFormed = true)
    (path : List Bool) (b k : ℕ) (hloc : root.locate path b = some k) :
    b ≤ k ∧ k < b + root.size := by
  induction path generalizing root b with
  | nil =>
    simp only [DAGTree.locate] at hloc
    have hk : b = k := Option.some.inj hloc
    subst hk
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (dagTree_size_pos root hw)⟩
  | cons c p ih =>
    cases root with
    | leaf op =>
      change (if (c :: p).all (! ·) then some b else none) = some k at hloc
      cases hall : (c :: p).all (! ·)
      · rw [hall] at hloc; cases hloc
      · rw [hall] at hloc
        have hk : b = k := Option.some.inj hloc
        subst hk
        exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    | node n l r =>
      have hw12 := (Bool.and_eq_true _ _).mp hw
      have hw1 := (Bool.and_eq_true _ _).mp hw12.1
      have hn : (DAGTree.node n l r).size = l.size + r.size := beq_iff_eq.mp hw1.1
      cases c
      · rcases ih l hw1.2 b hloc with ⟨h1, h2⟩
        rw [hn]
        exact ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (Nat.le_add_right l.size r.size) b)⟩
      · rcases ih r hw12.2 (b + l.size) hloc with ⟨h1, h2⟩
        rw [hn, ← Nat.add_assoc]
        exact ⟨Nat.le_trans (Nat.le_add_right b l.size) h1, h2⟩

private theorem dagNthSiteAux_of_subTree_leaf {R : ℕ} (root : DAGTree R) (hw : root.wellFormed =
    true)
    (op : DAGPrim R) (b i : ℕ) (revPre pref : List Bool)
    (hsub : dagSubTree root pref = some (.leaf op))
    (hloc : root.locate pref b = some i) :
    root.nthSiteAux (i - b) revPre = some (revPre.reverse ++ pref, op) := by
  induction pref generalizing root b revPre with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub; subst hsub
    simp only [DAGTree.locate, Option.some.injEq] at hloc; subst hloc
    simp [DAGTree.nthSiteAux]
  | cons c p ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node n l r =>
      simp only [DAGTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hw
      cases c <;> simp only [dagSubTree] at hsub <;> simp only [DAGTree.locate] at hloc
      · rcases dagLocate_lt_size l hw.1.2 p b i hloc with ⟨hle, hlt⟩
        have hlt' : i - b < l.size := by omega
        simp only [DAGTree.nthSiteAux, hlt', ↓reduceIte]
        simpa [List.reverse_cons, List.append_assoc] using ih l hw.1.2 b (false :: revPre) hsub hloc
      · rcases dagLocate_lt_size r hw.2 p (b + l.size) i hloc with ⟨hle, hlt⟩
        have hnlt : ¬ (i - b < l.size) := by omega
        simp only [DAGTree.nthSiteAux, hnlt, ↓reduceIte]
        have hsub_eq : i - b - l.size = i - (b + l.size) := by omega
        rw [hsub_eq]
        simpa [List.reverse_cons,
          List.append_assoc] using ih r hw.2 (b + l.size) (true :: revPre) hsub hloc

private theorem dagLocate_append_false_eq {R : ℕ} (t : DAGTree R) (p : List Bool) (b : ℕ) :
    t.locate (p ++ [false]) b = t.locate p b := by
  induction t generalizing p b with
  | leaf op => cases p <;> simp [DAGTree.locate]
  | node n l r ihl ihr =>
    cases p with
    | nil => simp [DAGTree.locate]
    | cons c p' => cases c <;> simp [DAGTree.locate, ihl, ihr]

private theorem dagAfterPath_append_true {R : ℕ} (t : DAGTree R) (pref : List Bool) :
    t.afterPath (pref ++ [true]) = t.afterPath pref := by
  simp only [DAGTree.afterPath, DAGTree.succPath, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, DAGTree.succPathRev]
  cases h : DAGTree.succPathRev pref.reverse with
  | none => simp
  | some q =>
    simp only [Option.map_some, Option.bind_some, List.reverse_cons]
    exact dagLocate_append_false_eq t q.reverse 0

private theorem dagAfterPath_append_false {R : ℕ} (t : DAGTree R) (pref : List Bool) :
    t.afterPath (pref ++ [false]) = t.locate (pref ++ [true]) 0 := by
  simp [DAGTree.afterPath, DAGTree.succPath, DAGTree.succPathRev]

private theorem dagCutPath_append_false_one (pref : List Bool) :
    DAGTree.cutPath (pref ++ [false]) false 1 = some pref := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_false_succ (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [false]) false (d + 2) = DAGTree.cutPath pref false (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_false_true (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [false]) true (d + 1) = DAGTree.cutPath pref true (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_true_one (pref : List Bool) :
    DAGTree.cutPath (pref ++ [true]) true 1 = some pref := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_true_succ (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [true]) true (d + 2) = DAGTree.cutPath pref true (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagCutPath_append_true_false (pref : List Bool) (d : ℕ) :
    DAGTree.cutPath (pref ++ [true]) false (d + 1) = DAGTree.cutPath pref false (d + 1) := by
  simp [DAGTree.cutPath, DAGTree.cutPathRev]

private theorem dagExitTarget_norm_append_false {R : ℕ} {root l r : DAGTree R} {n : ℕ}
    (hw : root.wellFormed = true) (pref : List Bool)
    (hsub : dagSubTree root pref = some (.node n l r))
    (entryPC : Fin root.size) (hloc : root.locate pref 0 = some entryPC.val) :
    ∃ rPC : Fin root.size,
      root.locate (pref ++ [true]) 0 = some rPC.val ∧
      rPC.val = entryPC.val + l.size ∧
      dagExitTarget root (pref ++ [false]) .norm = some rPC := by
  have hlt_locs := dagLocate_subTree_node root l r n pref 0 entryPC.val hsub hloc
  rcases dagLocate_lt_size root hw (pref ++ [true]) 0 _ hlt_locs.2 with ⟨_, hlt⟩
  have hlt' : entryPC.val + l.size < root.size := by omega
  refine ⟨⟨entryPC.val + l.size, hlt'⟩, hlt_locs.2, rfl, ?_⟩
  simp [dagExitTarget, dagAfterPath_append_false, hlt_locs.2, hlt']

private theorem dagExitTarget_cont_one_append_true {R : ℕ} (root : DAGTree R) (pref : List Bool)
    (entryPC : Fin root.size) (hloc : root.locate pref 0 = some entryPC.val) :
    dagExitTarget root (pref ++ [true]) (.cont 1) = some entryPC := by
  simp only [dagExitTarget, dagCutPath_append_true_one, Option.bind_some, hloc,
    entryPC.isLt, ↓reduceDIte]

private def dagReqCounts {R : ℕ} : DAGTree R → ℕ × ℕ
  | .leaf op =>
    match op with
    | .inc _ => (1, 0)
    | .dec _ => (2, 0)
    | .clrDec _ => (1, 0)
    | .decCont1 _ => (1, 2)
    | .jmpSib => (1, 0)
    | .jmpLR => (0, 0)
    | .jmpRZ => (1, 2)
    | .breakTo d => (d + 1, 0)
    | .continueTo d => (0, d)
    | .incContinue _ d => (0, d)
    | .incBreak _ d => (d + 1, 0)
    | .halt => (0, 0)
  | .node _ l r =>
    let (lb, lc) := dagReqCounts l
    let (rb, rc) := dagReqCounts r
    (max (lb - 1) rb, max lc (rc - 1))

private theorem recordTree_reqCounts : dagReqCounts recordTree = (0, 0) := by
  decide +kernel

private theorem dagReqCounts_le_of_subTree {R : ℕ} (root u : DAGTree R) (pref : List Bool)
    (b₀ c₀ : ℕ) (hsub : dagSubTree root pref = some u)
    (hb : (dagReqCounts root).1 ≤ b₀) (hc : (dagReqCounts root).2 ≤ c₀) :
    (dagReqCounts u).1 ≤ b₀ + pref.count false ∧ (dagReqCounts u).2 ≤ c₀ + pref.count true := by
  induction pref generalizing root b₀ c₀ with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub; subst hsub; simp only [List.count_nil,
      add_zero]; exact ⟨hb, hc⟩
  | cons x p ih =>
    cases root with
    | leaf _ => cases x <;> simp [dagSubTree] at hsub
    | node _ l r =>
      simp only [dagReqCounts] at hb hc
      cases x <;> simp only [dagSubTree] at hsub
      · simpa [List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih l (b₀ + 1) c₀ hsub (by omega) (by omega)
      · simpa [List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih r b₀ (c₀ + 1) hsub (by omega) (by omega)

private theorem dagSubTree_append_exists {R : ℕ} (root u : DAGTree R) (p : List Bool) (x : Bool)
    (hsub : dagSubTree root (p ++ [x]) = some u) :
    ∃ n l r, dagSubTree root p = some (.node n l r) := by
  induction p generalizing root with
  | nil =>
    cases root with
    | leaf _ => cases x <;> simp [dagSubTree] at hsub
    | node n l r => exact ⟨n, l, r, rfl⟩
  | cons c p' ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node n l r =>
      cases c <;> simp only [List.cons_append, dagSubTree] at hsub ⊢
      · exact ih l hsub
      · exact ih r hsub

private theorem dagLocate_of_subTree {R : ℕ} (root u : DAGTree R) (p : List Bool) (b : ℕ)
    (hsub : dagSubTree root p = some u) : ∃ k, root.locate p b = some k := by
  induction p generalizing root b with
  | nil => exact ⟨b, by simp [DAGTree.locate]⟩
  | cons c p' ih =>
    cases root with
    | leaf _ => cases c <;> simp [dagSubTree] at hsub
    | node _ l r =>
      cases c <;> simp only [dagSubTree, DAGTree.locate] at hsub ⊢
      · exact ih l b hsub
      · exact ih r _ hsub

private theorem dagAfterPath_some_of_count_false {R : ℕ} (root u : DAGTree R)
    (hw : root.wellFormed = true) (p : List Bool)
    (hsub : dagSubTree root p = some u) (hcnt : 1 ≤ p.count false) :
    ∃ k, k < root.size ∧ root.afterPath p = some k := by
  induction p using List.reverseRecOn generalizing u with
  | nil => simp at hcnt
  | append_singleton pref x ih =>
    rcases dagSubTree_append_exists root u pref x hsub with ⟨n, l, r, hnode⟩
    cases x
    · have hrt := (dagSubTree_append_node root l r n pref hnode).2
      rcases dagLocate_of_subTree root r (pref ++ [true]) 0 hrt with ⟨k, hloc⟩
      have hlt := (dagLocate_lt_size root hw (pref ++ [true]) 0 k hloc).2
      simp only [Nat.zero_add] at hlt
      exact ⟨k, hlt, by simpa [dagAfterPath_append_false] using hloc⟩
    · have hcnt' : 1 ≤ pref.count false := by
        rw [List.count_append] at hcnt
        have h0 : ([true] : List Bool).count false = 0 := rfl
        rw [h0, Nat.add_zero] at hcnt
        exact hcnt
      rcases ih (.node n l r) hnode hcnt' with ⟨k, hlt, ha⟩
      exact ⟨k, hlt, by simpa [dagAfterPath_append_true] using ha⟩

private theorem dagCutPath_false_one_some {R : ℕ} (root u : DAGTree R) (p : List Bool)
    (hsub : dagSubTree root p = some u) (hcnt : 1 ≤ p.count false) :
    ∃ sc usc, DAGTree.cutPath p false 1 = some sc ∧ dagSubTree root sc = some usc ∧
      sc.count false = p.count false - 1 := by
  induction p using List.reverseRecOn generalizing u with
  | nil => simp at hcnt
  | append_singleton pref x ih =>
    rcases dagSubTree_append_exists root u pref x hsub with ⟨n, l, r, hnode⟩
    cases x
    · refine ⟨pref, .node n l r, dagCutPath_append_false_one pref, hnode, ?_⟩
      rw [List.count_append]
      have h1 : ([false] : List Bool).count false = 1 := rfl
      rw [h1, Nat.add_sub_cancel]
    · have hcnt' : 1 ≤ pref.count false := by
        rw [List.count_append] at hcnt
        have h0 : ([true] : List Bool).count false = 0 := rfl
        rw [h0, Nat.add_zero] at hcnt
        exact hcnt
      rcases ih (.node n l r) hnode hcnt' with ⟨sc, usc, hcut, hsc_sub, hsc_cnt⟩
      refine ⟨sc, usc, by simpa [DAGTree.cutPath, DAGTree.cutPathRev] using hcut, hsc_sub, ?_⟩
      rw [List.count_append]
      have h0 : ([true] : List Bool).count false = 0 := rfl
      rw [h0, Nat.add_zero]
      exact hsc_cnt

private def SubExecNat (u : DAGTree recordNumRegs) (regs₀ : Fin recordNumRegs → ℕ)
    (ex : DAGExit) (regs₁ : Fin recordNumRegs → ℕ) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin recordTree.size),
    dagSubTree recordTree pref = some u →
    recordTree.locate pref 0 = some k₀.val →
    match ex with
    | .halt => RMHalts (recordTree.toRMProg id) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin recordTree.size,
        dagExitTarget recordTree pref ex = some tgt →
        RMReachesPos ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

private theorem subExecNat_inc (r : Fin recordNumRegs) (regs : Fin recordNumRegs → ℕ) :
    SubExecNat (.leaf (.inc r)) regs .norm (updateReg regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .inc r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.inc r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin; subst hfin
    have hprog : recordTree.toRMProg id k₀ = .inc r ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hk, hklt]
    exact rmReachesPos_step (by simp [rmStep, hprog])
  · cases hfin

private theorem subExecNat_decZero (r : Fin recordNumRegs) {regs : Fin recordNumRegs → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .dec r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.dec r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin; subst hfin
    have hreq := (dagReqCounts_le_of_subTree recordTree (.leaf (.dec r)) pref 0 0 hsub
      (by rw [recordTree_reqCounts]) (by rw [recordTree_reqCounts])).1
    simp only [dagReqCounts, Nat.zero_add] at hreq
    rcases dagAfterPath_some_of_count_false recordTree (.leaf (.dec r)) recordTree_wellFormed pref
      hsub (by omega) with ⟨nz, hnzlt, hnz⟩
    have hprog : recordTree.toRMProg id k₀ = .decNZ r ⟨k, hklt⟩ ⟨nz, hnzlt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hnz, hklt, hnzlt]
    exact rmReachesPos_step (by simp [rmStep, hprog, hz])
  · cases hfin

private theorem subExecNat_decSucc {r : Fin recordNumRegs} {regs : Fin recordNumRegs → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) : SubExecNat (.leaf (.dec r)) regs .norm (updateReg regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .dec r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.dec r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin; subst hfin
    have hreq := (dagReqCounts_le_of_subTree recordTree (.leaf (.dec r)) pref 0 0 hsub
      (by rw [recordTree_reqCounts]) (by rw [recordTree_reqCounts])).1
    simp only [dagReqCounts, Nat.zero_add] at hreq
    rcases dagCutPath_false_one_some recordTree (.leaf (.dec r)) pref hsub (by omega) with
      ⟨sc, usc, hsc, hsc_sub, hsc_cnt⟩
    rcases dagAfterPath_some_of_count_false recordTree usc recordTree_wellFormed sc hsc_sub
      (by omega) with ⟨z, hzlt, hz⟩
    have hprog : recordTree.toRMProg id k₀ = .decNZ r ⟨z, hzlt⟩ ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hz, hk, hzlt, hklt]
    exact rmReachesPos_step (by simp [rmStep, hprog, hsucc])
  · cases hfin

private theorem subExecNat_clrDec (r : Fin recordNumRegs) (regs : Fin recordNumRegs → ℕ) :
    SubExecNat (.leaf (.clrDec r)) regs .norm (updateReg regs r 0) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .clrDec r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.clrDec r) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin; subst hfin
    have hprog : recordTree.toRMProg id k₀ = .decNZ r ⟨k, hklt⟩ k₀ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hk, hklt, hloc, k₀.isLt]
    have hloop : ∀ v : ℕ, ∀ rs : Fin recordNumRegs → ℕ, rs r = v →
        RMReachesPos ⟨k₀, rs⟩ ⟨⟨k, hklt⟩, updateReg rs r 0⟩ := by
      intro v
      induction v with
      | zero =>
        intro rs hrz
        have hupd : updateReg rs r 0 = rs := by
          funext i; unfold updateReg; split_ifs with hi
          · subst hi; exact hrz.symm
          · rfl
        rw [hupd]
        exact rmReachesPos_step (by simp [rmStep, hprog, hrz])
      | succ m ih =>
        intro rs hrsucc
        have h1 : RMReachesPos ⟨k₀, rs⟩ ⟨k₀, updateReg rs r m⟩ :=
          rmReachesPos_step (by simp [rmStep, hprog, hrsucc])
        have h2 := ih (updateReg rs r m) (by simp [updateReg])
        have hupd : updateReg (updateReg rs r m) r 0 = updateReg rs r 0 := by
          funext i; unfold updateReg; split_ifs <;> rfl
        rw [hupd] at h2
        exact rmReachesPos_trans h1 h2
    exact hloop (regs r) regs rfl
  · cases hfin

private theorem subExecNat_breakTo (d : ℕ) (regs : Fin recordNumRegs → ℕ) :
    SubExecNat (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .breakTo d) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.breakTo d) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin; subst hfin
    have hprog : recordTree.toRMProg id k₀ = .jmp ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hklt]
    exact rmReachesPos_step (by simp [rmStep, hprog])
  · cases hfin

private theorem subExecNat_continueTo (d : ℕ) (regs : Fin recordNumRegs → ℕ) :
    SubExecNat (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .continueTo d) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.continueTo d) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin; subst hfin
    have hprog : recordTree.toRMProg id k₀ = .jmp ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hklt]
    exact rmReachesPos_step (by simp [rmStep, hprog])
  · cases hfin

private theorem subExecNat_incContinue (r : Fin recordNumRegs) (d : ℕ) (regs : Fin recordNumRegs →
    ℕ) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) (updateReg regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .incContinue r d) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.incContinue r d) 0 k₀.val
        [] pref hsub hloc
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨sc, hsc, k, hk, hfin⟩
  split at hfin
  · rename_i hklt
    simp only [Option.some.injEq] at hfin; subst hfin
    have hprog : recordTree.toRMProg id k₀ = .inc r ⟨k, hklt⟩ := by
      simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite, hsc, hk, hklt]
    exact rmReachesPos_step (by simp [rmStep, hprog])
  · cases hfin

private theorem subExecNat_halt (regs : Fin recordNumRegs → ℕ) :
    SubExecNat (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have hsite : recordTree.nthSite k₀.val = some (pref, .halt) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed .halt 0 k₀.val
        [] pref hsub hloc
  have hprog : recordTree.toRMProg id k₀ = .halt := by
    simp [DAGTree.toRMProg, hsite, DAGTree.resolveSite]
  exact ZfcIndependentTm.TM.Terminates.halt (by simp [rmStep, hprog])

private theorem subExecNat_inc_eq {r : Fin recordNumRegs} {regs regs₁ : Fin recordNumRegs → ℕ}
    (hupd : updateReg regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.inc r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_inc r regs

private theorem subExecNat_decSucc_eq {r : Fin recordNumRegs} {regs regs₁ : Fin recordNumRegs →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : updateReg regs r v = regs₁) :
    SubExecNat (.leaf (.dec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_decSucc hsucc

private theorem subExecNat_incContinue_eq {r : Fin recordNumRegs} {d : ℕ}
    {regs regs₁ : Fin recordNumRegs → ℕ}
    (hupd : updateReg regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) regs₁ :=
  hupd ▸ subExecNat_incContinue r d regs

private theorem subExecNat_clrDec_eq {r : Fin recordNumRegs} {regs regs₁ : Fin recordNumRegs → ℕ}
    (hupd : updateReg regs r 0 = regs₁) :
    SubExecNat (.leaf (.clrDec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_clrDec r regs

private theorem subExecNat_nodeLeftHalt {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ : Fin recordNumRegs → ℕ} (hl : SubExecNat l regs₀ .halt regs₁) :
    SubExecNat (.node n l r) regs₀ .halt regs₁ := by
  intro pref k₀ hsub hloc
  exact hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1

private theorem subExecNat_nodeLeftBrk1 {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ : Fin recordNumRegs → ℕ} (hl : SubExecNat l regs₀ (.brk 1) regs₁) :
    SubExecNat (.node n l r) regs₀ .norm regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 tgt
  simpa [dagExitTarget, dagCutPath_append_false_one] using htgt

private theorem subExecNat_nodeLeftCont {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ : Fin recordNumRegs → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ (.cont d) regs₁) :
    SubExecNat (.node n l r) regs₀ (.cont d) regs₁ := by
  intro pref k₀ hsub hloc tgt htgt
  apply hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 tgt
  cases d with
  | zero => omega
  | succ d' => simpa [dagExitTarget, dagCutPath_append_false_true] using htgt

private theorem subExecNat_nodeSeqHalt {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .halt regs₂) :
    SubExecNat (.node n l r) regs₀ .halt regs₂ := by
  intro pref k₀ hsub hloc
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have h2 := hr (pref ++ [true]) rPC (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc
  exact rmHalts_of_reachesPos h1 h2

private theorem subExecNat_nodeSeqNorm {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .norm regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have htgtR : dagExitTarget recordTree (pref ++ [true]) .norm = some tgt := by
    simpa [dagExitTarget, dagAfterPath_append_true] using htgt
  have h2 :=
    hr (pref ++ [true]) rPC (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR
  exact rmReachesPos_trans h1 h2

private theorem subExecNat_nodeSeqBrk {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.brk d) regs₂) :
    SubExecNat (.node n l r) regs₀ (.brk d) regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.brk d) = some tgt := by
    cases d with
    | zero => omega
    | succ d' => simpa [dagExitTarget, dagCutPath_append_true_false] using htgt
  have h2 :=
    hr (pref ++ [true]) rPC (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR
  exact rmReachesPos_trans h1 h2

private theorem subExecNat_nodeSeqContEsc {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.cont (d + 1)) regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.cont (d + 2)) = some tgt := by
    simpa [dagExitTarget, dagCutPath_append_true_succ] using htgt
  have h2 :=
    hr (pref ++ [true]) rPC (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR
  exact rmReachesPos_trans h1 h2

private theorem subExecNat_nodeSeqContLoop {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ regs₃ : Fin recordNumRegs → ℕ} {ex : DAGExit}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont 1) regs₂)
    (ih : SubExecNat (.node n l r) regs₂ ex regs₃) :
    SubExecNat (.node n l r) regs₀ ex regs₃ := by
  intro pref k₀ hsub hloc
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have h2 := hr (pref ++ [true]) rPC
    (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc
    k₀ (dagExitTarget_cont_one_append_true recordTree pref k₀ hloc)
  have h12 := rmReachesPos_trans h1 h2
  cases ex with
  | halt => exact rmHalts_of_reachesPos h12 (ih pref k₀ hsub hloc)
  | norm => intro tgt htgt; exact rmReachesPos_trans h12 (ih pref k₀ hsub hloc tgt htgt)
  | brk _ => intro tgt htgt; exact rmReachesPos_trans h12 (ih pref k₀ hsub hloc tgt htgt)
  | cont _ => intro tgt htgt; exact rmReachesPos_trans h12 (ih pref k₀ hsub hloc tgt htgt)
  | contBrk _ => intro tgt htgt; exact rmReachesPos_trans h12 (ih pref k₀ hsub hloc tgt htgt)


private def checkDecCont1Aux {R : ℕ} (root : DAGTree R) (revPre : List Bool) : DAGTree R → Bool
  | .leaf (.decCont1 r) => (root.resolveSite id (revPre.reverse, .decCont1 r)).isSome
  | .leaf _ => true
  | .node _ l r =>
    checkDecCont1Aux root (false :: revPre) l && checkDecCont1Aux root (true :: revPre) r

private theorem recordTree_decCont1_resolved :
    checkDecCont1Aux recordTree [] recordTree = true := by
  decide +kernel

private theorem checkDecCont1Aux_sound {R : ℕ} (root t : DAGTree R) (revPre pref : List Bool)
    (r : Fin R) (hchk : checkDecCont1Aux root revPre t = true)
    (hsub : dagSubTree t pref = some (.leaf (.decCont1 r))) :
    (root.resolveSite id (revPre.reverse ++ pref, .decCont1 r)).isSome = true := by
  induction pref generalizing t revPre with
  | nil =>
    simp only [dagSubTree, Option.some.injEq] at hsub; subst hsub
    simpa [checkDecCont1Aux] using hchk
  | cons b p ih =>
    cases t with
    | leaf _ => cases b <;> simp [dagSubTree] at hsub
    | node _ l r =>
      simp only [checkDecCont1Aux, Bool.and_eq_true] at hchk
      cases b
      · simpa [List.reverse_cons, List.append_assoc] using ih l (false :: revPre) hchk.1 hsub
      · simpa [List.reverse_cons, List.append_assoc] using ih r (true :: revPre) hchk.2 hsub

private theorem subExecNat_decCont1_zero (r : Fin recordNumRegs) {regs : Fin recordNumRegs → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .decCont1 r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.decCont1 r) 0 k₀.val
        [] pref hsub hloc
  have hall : (recordTree.resolveSite id (pref, .decCont1 r)).isSome = true := by
    simpa using checkDecCont1Aux_sound recordTree recordTree
      [] pref r recordTree_decCont1_resolved hsub
  rcases Option.isSome_iff_exists.mp hall with ⟨ins, hins⟩
  have hins' := hins
  simp only [DAGTree.resolveSite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hins'
  rcases hins' with ⟨zSc, hzSc, z, hz_a, nzSc, hnzSc, nz, hnz_l, zF, hzF, nzF, hnzF, hins_eq⟩
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨zSc', hzSc', z', hz_a', hzF'⟩
  rw [hzSc] at hzSc'; cases hzSc'
  rw [hz_a] at hz_a'; cases hz_a'
  rw [hzF] at hzF'; cases hzF'
  have hprog : recordTree.toRMProg id k₀ = .decNZ r tgt nzF := by
    rw [DAGTree.toRMProg, hsite, Option.bind_some, hins, Option.getD_some, ← hins_eq]; rfl
  exact rmReachesPos_step (by simp [rmStep, hprog, hz])

private theorem subExecNat_decCont1_succ {r : Fin recordNumRegs} {regs : Fin recordNumRegs →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) :
      SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) (updateReg regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  have hsite : recordTree.nthSite k₀.val = some (pref, .decCont1 r) := by
    simpa [DAGTree.nthSite] using
      dagNthSiteAux_of_subTree_leaf recordTree recordTree_wellFormed (.decCont1 r) 0 k₀.val
        [] pref hsub hloc
  have hall : (recordTree.resolveSite id (pref, .decCont1 r)).isSome = true := by
    simpa using checkDecCont1Aux_sound recordTree recordTree
      [] pref r recordTree_decCont1_resolved hsub
  rcases Option.isSome_iff_exists.mp hall with ⟨ins, hins⟩
  have hins' := hins
  simp only [DAGTree.resolveSite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hins'
  rcases hins' with ⟨zSc, hzSc, z, hz_a, nzSc, hnzSc, nz, hnz_l, zF, hzF, nzF, hnzF, hins_eq⟩
  simp only [dagExitTarget, Option.bind_eq_some_iff] at htgt
  rcases htgt with ⟨nzSc', hnzSc', nz', hnz_l', hnzF'⟩
  rw [hnzSc] at hnzSc'; cases hnzSc'
  rw [hnz_l] at hnz_l'; cases hnz_l'
  rw [hnzF] at hnzF'; cases hnzF'
  have hprog : recordTree.toRMProg id k₀ = .decNZ r zF tgt := by
    rw [DAGTree.toRMProg, hsite, Option.bind_some, hins, Option.getD_some, ← hins_eq]; rfl
  exact rmReachesPos_step (by simp [rmStep, hprog, hsucc])

private theorem subExecNat_decCont1_succ_eq {r : Fin recordNumRegs}
    {regs regs₁ : Fin recordNumRegs → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : updateReg regs r v = regs₁) :
    SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) regs₁ :=
  hupd ▸ subExecNat_decCont1_succ hsucc

private theorem subExecNat_nodeSeqContBrk1 {n : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk 1) regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.contBrk 1) = some tgt := by
    simpa [dagExitTarget, dagCutPath_append_true_one] using htgt
  have h2 :=
    hr (pref ++ [true]) rPC (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR
  exact rmReachesPos_trans h1 h2

private theorem subExecNat_nodeSeqContBrkEsc {n d : ℕ} {l r : DAGTree recordNumRegs}
    {regs₀ regs₁ regs₂ : Fin recordNumRegs → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ := by
  intro pref k₀ hsub hloc tgt htgt
  rcases dagExitTarget_norm_append_false recordTree_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  have h1 := hl (pref ++ [false]) k₀
    (dagSubTree_append_node recordTree l r n pref hsub).1
    (dagLocate_subTree_node recordTree l r n pref 0 k₀.val hsub hloc).1 rPC hrTgt
  have htgtR : dagExitTarget recordTree (pref ++ [true]) (.contBrk (d + 2)) = some tgt := by
    simpa [dagExitTarget, dagCutPath_append_true_succ] using htgt
  have h2 :=
    hr (pref ++ [true]) rPC (dagSubTree_append_node recordTree l r n pref hsub).2 hrLoc tgt htgtR
  exact rmReachesPos_trans h1 h2

/-! ## 3. Constructive `recordTree` Block Proofs (`dagNd_3 .. dagNd_146`) on `ℕ` -/

private theorem dagNd_3_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat dagNd_3 (mkRegsNat np t w a d h 0 s2 pl) .norm (mkRegsNat np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

private theorem dagNd_3_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat dagNd_3 (mkRegsNat np t w a d h (v + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h v s2 pl) := by
  have hdec : SubExecNat dagNd_1 (mkRegsNat np t w a d h (v + 1) s2 pl) .norm
      (mkRegsNat np t w a d h v s2 pl) :=
    subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqContEsc hdec (subExecNat_continueTo 2 _)

private theorem dagNd_5_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat dagNd_5 (mkRegsNat np t w a d h 0 s2 pl) (.brk 1) (mkRegsNat np t w a d h 0 s2 pl) :=
  subExecNat_nodeSeqBrk (by decide) (dagNd_3_zero np t w a d h s2 pl) (subExecNat_breakTo 1 _)

private theorem dagNd_5_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat dagNd_5 (mkRegsNat np t w a d h (v + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h v s2 pl) :=
  subExecNat_nodeLeftCont (by decide) (dagNd_3_succ np t w a d h v s2 pl)

private theorem dagNd_6_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    (h = s1 → SubExecNat dagNd_6 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 →
      (∃ h' : ℕ, SubExecNat dagNd_6 (mkRegsNat np t w a d h s1 s2 pl) (.brk 1)
        (mkRegsNat np t w a d h' 0 s2 pl)) ∨
      (∃ s1' : ℕ, 0 < s1' ∧ SubExecNat dagNd_6 (mkRegsNat np t w a d h s1 s2 pl) .norm
        (mkRegsNat np t w a d 0 s1' s2 pl))) := by
  have heq_case : ∀ n : ℕ, SubExecNat dagNd_6 (mkRegsNat np t w a d n n s2 pl) .norm
      (mkRegsNat np t w a d 0 0 s2 pl) := by
    intro n; induction n with
    | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat dagNd_0 (mkRegsNat np t w a d (m + 1) (m + 1) s2 pl) .norm
          (mkRegsNat np t w a d m (m + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
      exact subExecNat_nodeSeqContLoop hdec (dagNd_5_succ np t w a d m m s2 pl) ih
  have hlt_case : ∀ n d1 : ℕ, SubExecNat dagNd_6 (mkRegsNat np t w a d n (n + d1) s2 pl) .norm
      (mkRegsNat np t w a d 0 d1 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by
        decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat dagNd_0 (mkRegsNat np t w a d (m + 1) (m + 1 + d1) s2 pl) .norm
          (mkRegsNat np t w a d m (m + 1 + d1) s2 pl) :=
        subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
      have h5 : SubExecNat dagNd_5 (mkRegsNat np t w a d m (m + 1 + d1) s2 pl) (.cont 1)
          (mkRegsNat np t w a d m (m + d1) s2 pl) := by
        rw [show m + 1 + d1 = m + d1 + 1 by omega]
        exact dagNd_5_succ np t w a d m (m + d1) s2 pl
      exact subExecNat_nodeSeqContLoop hdec h5 ih
  have hgt_case : ∀ n d1 : ℕ,
    SubExecNat dagNd_6 (mkRegsNat np t w a d (n + (d1 + 1)) n s2 pl) (.brk 1)
      (mkRegsNat np t w a d d1 0 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]
      have hdec : SubExecNat dagNd_0 (mkRegsNat np t w a d (d1 + 1) 0 s2 pl) .norm
          (mkRegsNat np t w a d d1 0 s2 pl) :=
        subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
      exact subExecNat_nodeSeqBrk (by decide) hdec (dagNd_5_zero np t w a d d1 s2 pl)
    | succ m ih =>
      have hdec : SubExecNat dagNd_0 (mkRegsNat np t w a d (m + 1 + (d1 + 1)) (m + 1) s2 pl) .norm
          (mkRegsNat np t w a d (m + (d1 + 1)) (m + 1) s2 pl) := by
        rw [show m + 1 + (d1 + 1) = (m + (d1 + 1)) + 1 by omega]
        exact subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
      exact subExecNat_nodeSeqContLoop hdec (dagNd_5_succ np t w a d (m + (d1 + 1)) m s2 pl) ih
  constructor
  · rintro rfl; exact heq_case h
  · intro hne
    by_cases hlt : h < s1
    · refine Or.inr ⟨s1 - h, by omega, ?_⟩
      simpa [show h + (s1 - h) = s1 by omega] using hlt_case h (s1 - h)
    · refine Or.inl ⟨h - s1 - 1, ?_⟩
      simpa [show s1 + (h - s1 - 1 + 1) = h by omega] using hgt_case s1 (h - s1 - 1)

private theorem dagNd_9_runs (np t w a d s1 s2 pl : ℕ) (h : ℕ) :
    SubExecNat dagNd_9 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d 0 s1 s2 pl) := by
  induction h with
  | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_0 (mkRegsNat np t w a d (m + 1) s1 s2 pl) .norm
        (mkRegsNat np t w a d m s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_continueTo 1 _) ih

private theorem dagNd_10_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    SubExecNat dagNd_10 (mkRegsNat np t w a d h s1 s2 pl) (.brk 1)
      (mkRegsNat np t w a d 0 0 s2 pl) := by
  induction s1 generalizing h with
  | zero =>
    exact subExecNat_nodeSeqBrk (by decide) (dagNd_9_runs np t w a d 0 s2 pl h)
      (dagNd_5_zero np t w a d 0 s2 pl)
  | succ m ih =>
    exact subExecNat_nodeSeqContLoop (dagNd_9_runs np t w a d (m + 1) s2 pl h)
      (dagNd_5_succ np t w a d 0 m s2 pl) (ih 0)

private theorem dagNd_11_runs (np t w a d h s1 s2 pl : ℕ) :
    (h = s1 → SubExecNat dagNd_11 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 → SubExecNat dagNd_11 (mkRegsNat np t w a d h s1 s2 pl) (.brk 1)
      (mkRegsNat np t w a d 0 0 s2 pl)) := by
  constructor
  · intro heq
    have h6 := (dagNd_6_runs np t w a d s2 pl h s1).1 heq
    exact subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) h6 (subExecNat_decZero ⟨6, by
      decide⟩ rfl))
  · intro hne
    rcases (dagNd_6_runs np t w a d s2 pl h s1).2 hne with ⟨h', h6⟩ | ⟨s1', hs1', h6⟩
    · exact subExecNat_nodeSeqBrk (by decide) (subExecNat_nodeLeftBrk1 h6)
        (dagNd_10_runs np t w a d s2 pl h' 0)
    · cases s1' with
      | zero => cases hs1'
      | succ v' =>
        have hdec : SubExecNat dagNd_1 (mkRegsNat np t w a d 0 (v' + 1) s2 pl) .norm
            (mkRegsNat np t w a d 0 v' s2 pl) :=
          subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
        exact subExecNat_nodeSeqBrk (by decide) (subExecNat_nodeSeqNorm h6 hdec)
          (dagNd_10_runs np t w a d s2 pl 0 v')

private theorem dagNd_19_runs (np t w a d h pl : ℕ) (s1 s2 : ℕ) :
    SubExecNat dagNd_19 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d h (s1 + s2) 0 pl) := by
  induction s2 generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_17 (mkRegsNat np t w a d h s1 (m + 1) pl) .norm
        (mkRegsNat np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_7 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_18 (mkRegsNat np t w a d h s1 m pl) (.cont 1)
        (mkRegsNat np t w a d h (s1 + 1) m pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_25_runs (np t a d h s1 pl : ℕ) (w s2 : ℕ) :
    SubExecNat dagNd_25 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t (w + s2) a d h s1 0 pl) := by
  induction s2 generalizing w with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_17 (mkRegsNat np t w a d h s1 (m + 1) pl) .norm
        (mkRegsNat np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_7 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_24 (mkRegsNat np t w a d h s1 m pl) (.cont 1)
        (mkRegsNat np t (w + 1) a d h s1 m pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_2 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (w + 1); rw [show w + 1 + m = w + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_28_runs (np t w a d pl : ℕ) (h s1 s2 : ℕ) :
    SubExecNat dagNd_28 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d (h + s1) 0 s2 pl) := by
  induction s1 generalizing h with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_1 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_27 (mkRegsNat np t w a d h m s2 pl) (.cont 1)
        (mkRegsNat np t w a d (h + 1) m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (h + 1); rw [show h + 1 + m = h + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_16_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat dagNd_16 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

private theorem dagNd_16_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat dagNd_16 (mkRegsNat np t w a d h (c + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h c (s2 + 1) pl) := by
  have hdec : SubExecNat dagNd_1 (mkRegsNat np t w a d h (c + 1) s2 pl) .norm
      (mkRegsNat np t w a d h c s2 pl) :=
    subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
  have hinc : SubExecNat dagNd_15 (mkRegsNat np t w a d h c s2 pl) (.cont 2)
      (mkRegsNat np t w a d h c (s2 + 1) pl) :=
    subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_7 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqContEsc hdec hinc

private theorem dagNd_22_step_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat dagNd_22 (mkRegsNat np t w a d h 0 s2 pl) (.cont 1)
      (mkRegsNat np t w a d h (s2 + 1) 0 pl) := by
  have h19 := dagNd_19_runs np t w a d h pl 0 s2
  rw [Nat.zero_add] at h19
  have h20 : SubExecNat dagNd_20 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np t w a d h s2 0 pl) :=
    subExecNat_nodeSeqNorm (dagNd_16_zero np t w a d h s2 pl) h19
  have hinc : SubExecNat dagNd_21 (mkRegsNat np t w a d h s2 0 pl) (.cont 2)
      (mkRegsNat np t w a d h (s2 + 1) 0 pl) :=
    subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqContEsc h20 hinc

private theorem dagNd_22_step_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat dagNd_22 (mkRegsNat np t w a d h (c + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (dagNd_16_succ np t w a d h c s2 pl))

private theorem dagNd_23_le (np t a d_r h pl : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat dagNd_23 (mkRegsNat np t k a d_r h c s2 pl) .norm
        (mkRegsNat np t 0 a d_r h (c - k) (s2 + k) pl) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨2, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat dagNd_14 (mkRegsNat np t (m + 1) a d_r h (c' + 1) s2 pl) .norm
          (mkRegsNat np t m a d_r h (c' + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_2 _ _ _ _ _ _ _ _ _ _)
      have h22 := dagNd_22_step_succ np t m a d_r h c' s2 pl
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem dagNd_23_step_diag (np t a d_r h pl : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat dagNd_23 (mkRegsNat np t k' a d_r h (c + s2 + 1) 0 pl) .norm
        (mkRegsNat np t 0 a d_r h r1 r2 pl) →
      SubExecNat dagNd_23 (mkRegsNat np t (k' + (c + 1)) a d_r h c s2 pl) .norm
        (mkRegsNat np t 0 a d_r h r1 r2 pl) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat dagNd_14 (mkRegsNat np t (k' + 1) a d_r h 0 s2 pl) .norm
        (mkRegsNat np t k' a d_r h 0 s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_2 _ _ _ _ _ _ _ _ _ _)
    have h22 := dagNd_22_step_zero np t k' a d_r h s2 pl
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat dagNd_14 (mkRegsNat np t (k' + (m + 1 + 1)) a d_r h (m + 1) s2 pl) .norm
        (mkRegsNat np t (k' + (m + 1)) a d_r h (m + 1) s2 pl) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_2 _ _ _ _ _ _ _ _ _ _)
    have h22 := dagNd_22_step_succ np t (k' + (m + 1)) a d_r h m s2 pl
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem dagNd_23_diag (np t a d_r h pl w : ℕ) :
    SubExecNat dagNd_23 (mkRegsNat np t w a d_r h 0 0 pl) .norm
      (mkRegsNat np t 0 a d_r h (cFst w) (cSnd w) pl) := by
  set x := cFst w; set y := cSnd w
  have hw_eq : tri (x + y) + y = w := cPair_cFst_cSnd w
  have hloop : ∀ rem d : ℕ, d + rem = x + y →
      SubExecNat dagNd_23 (mkRegsNat np t (tri (x + y) - tri d + y) a d_r h d 0 pl) .norm
        (mkRegsNat np t 0 a d_r h x y pl) := by
    intro rem; induction rem with
    | zero =>
      intro d hd
      have hdeq : d = x + y := by omega
      subst hdeq
      have hle23 := dagNd_23_le np t a d_r h pl y (x + y) 0 (by omega)
      simp only [show x + y - y = x by omega, Nat.zero_add] at hle23
      simp only [Nat.sub_self, Nat.zero_add]; exact hle23
    | succ m ih =>
      intro d hd
      have htle : tri (d + 1) ≤ tri (x + y) := tri_mono (by omega)
      have hts : tri (d + 1) = tri d + d + 1 := tri_succ d
      have hk : tri (x + y) - tri d + y = (tri (x + y) - tri (d + 1) + y) + (d + 1) := by omega
      rw [hk]
      exact dagNd_23_step_diag np t a d_r h pl d 0 (tri (x + y) - tri (d + 1) + y) x y
        (ih (d + 1) (by omega))
  have hl := hloop (x + y) 0 (by omega); simp only [tri_zero, Nat.sub_zero, hw_eq] at hl; exact hl

private theorem dagNd_26_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_26 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t (cSnd w) a d h (cFst w) 0 pl) := by
  have h23 := dagNd_23_diag np t a d h pl w
  have h25 := dagNd_25_runs np t a d h (cFst w) pl 0 (cSnd w)
  rw [Nat.zero_add] at h25
  exact subExecNat_nodeSeqNorm h23 h25

private theorem dagNd_29_runs (np t w a d pl : ℕ) :
    SubExecNat dagNd_29 (mkRegsNat np t w a d 0 0 0 pl) .norm
      (mkRegsNat np t (cSnd w) a d (cFst w) 0 0 pl) := by
  have h26 := dagNd_26_runs np t w a d 0 pl
  have h28 := dagNd_28_runs np t (cSnd w) a d pl 0 (cFst w) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h26 h28

private theorem dagNd_30_runs (np t w a d h s1 pl : ℕ) :
    (h = s1 → SubExecNat dagNd_30 (mkRegsNat np t w a d h s1 0 pl) .halt
      (mkRegsNat np t w a d 0 0 0 pl)) ∧
    (h ≠ s1 → SubExecNat dagNd_30 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np t (cSnd w) a d (cFst w) 0 0 pl)) := by
  constructor
  · intro heq
    exact subExecNat_nodeLeftHalt (subExecNat_nodeSeqHalt
      ((dagNd_11_runs np t w a d h s1 0 pl).1 heq) (subExecNat_halt _))
  · intro hne
    exact subExecNat_nodeSeqNorm
      (subExecNat_nodeLeftBrk1 ((dagNd_11_runs np t w a d h s1 0 pl).2 hne))
      (dagNd_29_runs np t w a d pl)

private theorem dagNd_36_runs (t w a d h s2 : ℕ) (np s1 pl : ℕ) :
    SubExecNat dagNd_36 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat 0 t w a d h (s1 + np) s2 (pl + np)) := by
  induction np generalizing s1 pl with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨0, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_33 (mkRegsNat (m + 1) t w a d h s1 s2 pl) .norm
        (mkRegsNat m t w a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_0 _ _ _ _ _ _ _ _ _ _)
    have hinc8 : SubExecNat dagNd_34 (mkRegsNat m t w a d h s1 s2 pl) .norm
        (mkRegsNat m t w a d h s1 s2 (pl + 1)) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_8 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat dagNd_21 (mkRegsNat m t w a d h s1 s2 (pl + 1)) (.cont 2)
        (mkRegsNat m t w a d h (s1 + 1) s2 (pl + 1)) :=
      subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1) (pl + 1)
    rw [show s1 + 1 + m = s1 + (m + 1) by omega, show pl + 1 + m = pl + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc8 hinc6) ih'

private theorem dagNd_39_runs (t w a d h s2 pl : ℕ) (s1 np : ℕ) :
    SubExecNat dagNd_39 (mkRegsNat np t w a d h s1 s2 pl) (.contBrk 1)
      (mkRegsNat (np + s1 + 1) t w a d h 0 s2 pl) := by
  induction s1 generalizing np with
  | zero =>
    have hinc0 : SubExecNat dagNd_37 (mkRegsNat np t w a d h 0 s2 pl) .norm
        (mkRegsNat (np + 1) t w a d h 0 s2 pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_0 _ _ _ _ _ _ _ _ _ _)
    rw [Nat.add_zero]
    exact subExecNat_nodeSeqContBrkEsc hinc0 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hinc0 : SubExecNat dagNd_37 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat (np + 1) t w a d h (m + 1) s2 pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_0 _ _ _ _ _ _ _ _ _ _)
    have hdec6 : SubExecNat dagNd_38 (mkRegsNat (np + 1) t w a d h (m + 1) s2 pl) (.cont 1)
        (mkRegsNat (np + 1) t w a d h m s2 pl) :=
      subExecNat_decCont1_succ_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (np + 1)
    rw [show np + 1 + m + 1 = np + (m + 1) + 1 by omega] at ih'
    exact subExecNat_nodeSeqContLoop hinc0 hdec6 ih'

private theorem dagNd_41_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_41 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat (if pl = 0 then np + 1 else np) t w a d h 0 0 (if pl = 0 then np else pl - 1)) :=
        by
  cases pl with
  | zero =>
    simp only [↓reduceIte]
    have h32 : SubExecNat dagNd_32 (mkRegsNat np t w a d h 0 0 0) .norm
        (mkRegsNat np t w a d h 0 0 0) :=
      subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
    have h36 := dagNd_36_runs t w a d h 0 np 0 0
    have h39 := dagNd_39_runs t w a d h 0 np np 0
    simp only [Nat.zero_add] at h36 h39
    exact subExecNat_nodeSeqNorm h32 (subExecNat_nodeSeqContBrk1 h36 h39)
  | succ p =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hdec : SubExecNat dagNd_31 (mkRegsNat np t w a d h 0 0 (p + 1)) .norm
        (mkRegsNat np t w a d h 0 0 p) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_8 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec (subExecNat_breakTo 1 _))

private theorem dagNd_42_le (np t w a d h : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat dagNd_42 (mkRegsNat np t w a d h c s2 k) .norm
        (mkRegsNat np t w a d h (c - k) (s2 + k) 0) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat dagNd_31 (mkRegsNat np t w a d h (c' + 1) s2 (m + 1)) .norm
          (mkRegsNat np t w a d h (c' + 1) s2 m) :=
        subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_8 _ _ _ _ _ _ _ _ _ _)
      have h22 := dagNd_22_step_succ np t w a d h c' s2 m
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem dagNd_42_step_diag (np t w a d h : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat dagNd_42 (mkRegsNat np t w a d h (c + s2 + 1) 0 k') .norm
        (mkRegsNat np t w a d h r1 r2 0) →
      SubExecNat dagNd_42 (mkRegsNat np t w a d h c s2 (k' + (c + 1))) .norm
        (mkRegsNat np t w a d h r1 r2 0) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat dagNd_31 (mkRegsNat np t w a d h 0 s2 (k' + 1)) .norm
        (mkRegsNat np t w a d h 0 s2 k') :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_8 _ _ _ _ _ _ _ _ _ _)
    have h22 := dagNd_22_step_zero np t w a d h s2 k'
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat dagNd_31 (mkRegsNat np t w a d h (m + 1) s2 (k' + (m + 1 + 1))) .norm
        (mkRegsNat np t w a d h (m + 1) s2 (k' + (m + 1))) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_8 _ _ _ _ _ _ _ _ _ _)
    have h22 := dagNd_22_step_succ np t w a d h m s2 (k' + (m + 1))
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem dagNd_42_diag (np t w a d h pl : ℕ) :
    SubExecNat dagNd_42 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t w a d h (cFst pl) (cSnd pl) 0) := by
  set x := cFst pl; set y := cSnd pl
  have hpl_eq : tri (x + y) + y = pl := cPair_cFst_cSnd pl
  have hloop : ∀ rem d_l : ℕ, d_l + rem = x + y →
      SubExecNat dagNd_42 (mkRegsNat np t w a d h d_l 0 (tri (x + y) - tri d_l + y)) .norm
        (mkRegsNat np t w a d h x y 0) := by
    intro rem; induction rem with
    | zero =>
      intro d_l hd
      have hdeq : d_l = x + y := by omega
      subst hdeq
      have hle42 := dagNd_42_le np t w a d h y (x + y) 0 (by omega)
      simp only [show x + y - y = x by omega, Nat.zero_add] at hle42
      simp only [Nat.sub_self, Nat.zero_add]; exact hle42
    | succ m ih =>
      intro d_l hd
      have htle : tri (d_l + 1) ≤ tri (x + y) := tri_mono (by omega)
      have hts : tri (d_l + 1) = tri d_l + d_l + 1 := tri_succ d_l
      have hk : tri (x + y) - tri d_l + y = (tri (x + y) - tri (d_l + 1) + y) + (d_l + 1) := by
        omega
      rw [hk]
      exact dagNd_42_step_diag np t w a d h d_l 0 (tri (x + y) - tri (d_l + 1) + y) x y
        (ih (d_l + 1) (by omega))
  have hl := hloop (x + y) 0 (by omega); simp only [tri_zero, Nat.sub_zero, hpl_eq] at hl; exact hl

private theorem dagNd_44_runs (np t w a d h s1 : ℕ) (pl s2 : ℕ) :
    SubExecNat dagNd_44 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d h s1 0 (pl + s2)) := by
  induction s2 generalizing pl with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_17 (mkRegsNat np t w a d h s1 (m + 1) pl) .norm
        (mkRegsNat np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_7 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_43 (mkRegsNat np t w a d h s1 m pl) (.cont 1)
        (mkRegsNat np t w a d h s1 m (pl + 1)) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_8 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (pl + 1); rw [show pl + 1 + m = pl + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_45_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_45 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t w a d h (cFst pl) 0 (cSnd pl)) := by
  have h42 := dagNd_42_diag np t w a d h pl
  have h44 := dagNd_44_runs np t w a d h (cFst pl) 0 (cSnd pl)
  rw [Nat.zero_add] at h44
  exact subExecNat_nodeSeqNorm h42 h44

private theorem dagNd_47_runs (np t w d h s2 pl : ℕ) (a s1 : ℕ) :
    SubExecNat dagNd_47 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w (a + s1) d h 0 s2 pl) := by
  induction s1 generalizing a with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_1 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_46 (mkRegsNat np t w a d h m s2 pl) (.cont 1)
        (mkRegsNat np t w (a + 1) d h m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_3 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (a + 1); rw [show a + 1 + m = a + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_49_runs (np t w d h pl : ℕ) :
    let code := if pl = 0 then np else pl - 1
    let np' := if pl = 0 then np + 1 else np
    SubExecNat dagNd_49 (mkRegsNat np t w 0 d h 0 0 pl) .norm
      (mkRegsNat np' t w (cFst code) d h 0 0 (cSnd code)) := by
  intro code np'
  have h41 := dagNd_41_runs np t w 0 d h pl
  have h45 := dagNd_45_runs np' t w 0 d h code
  have h47 := dagNd_47_runs np' t w d h 0 (cSnd code) 0 (cFst code)
  rw [Nat.zero_add] at h47
  exact subExecNat_nodeSeqNorm h41 (subExecNat_nodeSeqNorm h45 h47)

private theorem dagNd_51_runs (np t a d h s2 pl : ℕ) (w s1 : ℕ) :
    SubExecNat dagNd_51 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t 0 a d h (s1 + w) s2 pl) := by
  induction w generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨2, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_14 (mkRegsNat np t (m + 1) a d h s1 s2 pl) .norm
        (mkRegsNat np t m a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_2 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_18 (mkRegsNat np t m a d h s1 s2 pl) (.cont 1)
        (mkRegsNat np t m a d h (s1 + 1) s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_54_runs (np w a d h s2 pl : ℕ) (t s1 : ℕ) :
    SubExecNat dagNd_54 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np 0 w a d h (s1 + t) s2 pl) := by
  induction t generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨1, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_53 (mkRegsNat np (m + 1) w a d h s1 s2 pl) .norm
        (mkRegsNat np m w a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_18 (mkRegsNat np m w a d h s1 s2 pl) (.cont 1)
        (mkRegsNat np m w a d h (s1 + 1) s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_56_step_succ (np t w ar d h c s2 pl : ℕ) :
    SubExecNat dagNd_56 (mkRegsNat np t w ar d h (c + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w ar d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (dagNd_16_succ np t w ar d h c s2 pl))

private theorem dagNd_56_zero_zero (np w ar d h k pl : ℕ) :
    SubExecNat dagNd_56 (mkRegsNat np 0 w ar d h 0 k pl) (.contBrk 1)
      (mkRegsNat np 0 w ar d h 0 k pl) := by
  have h54 := dagNd_54_runs np w ar d h k pl 0 0
  rw [Nat.add_zero] at h54
  have h55 : SubExecNat dagNd_55 (mkRegsNat np 0 w ar d h 0 k pl) .norm
      (mkRegsNat np 0 w ar d h 0 k pl) :=
    subExecNat_nodeSeqNorm (dagNd_16_zero np 0 w ar d h k pl) h54
  exact subExecNat_nodeSeqContBrkEsc h55 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)

private theorem dagNd_57_drain (np w ar d h pl : ℕ) :
    ∀ s1 t k r_end,
      SubExecNat dagNd_56 (mkRegsNat np 0 w ar d h (t + s1) (k + s1) pl) (.contBrk 1) r_end →
      SubExecNat dagNd_57 (mkRegsNat np t w ar d h s1 k pl) .norm r_end := by
  intro s1; induction s1 with
  | zero =>
    intro t k r_end h56_end
    simp only [Nat.add_zero] at h56_end
    have hinc1 : SubExecNat dagNd_52 (mkRegsNat np t w ar d h 0 k pl) .norm
        (mkRegsNat np (t + 1) w ar d h 0 k pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
    have h54 := dagNd_54_runs np w ar d h k pl (t + 1) 0
    rw [Nat.zero_add] at h54
    have h55 : SubExecNat dagNd_55 (mkRegsNat np (t + 1) w ar d h 0 k pl) .norm
        (mkRegsNat np 0 w ar d h (t + 1) k pl) :=
      subExecNat_nodeSeqNorm (dagNd_16_zero np (t + 1) w ar d h k pl) h54
    have hdec6 : SubExecNat dagNd_38 (mkRegsNat np 0 w ar d h (t + 1) k pl) (.cont 1)
        (mkRegsNat np 0 w ar d h t k pl) :=
      subExecNat_decCont1_succ_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeSeqContBrk1 hinc1 (subExecNat_nodeSeqContLoop h55 hdec6 h56_end)
  | succ m ih =>
    intro t k r_end h56_end
    have hinc1 : SubExecNat dagNd_52 (mkRegsNat np t w ar d h (m + 1) k pl) .norm
        (mkRegsNat np (t + 1) w ar d h (m + 1) k pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
    have h56s := dagNd_56_step_succ np (t + 1) w ar d h m k pl
    have ih' := ih (t + 1) (k + 1) r_end
      (by
        rw [show t + 1 + m = t + (m + 1) by omega,
          show k + 1 + m = k + (m + 1) by omega]; exact h56_end)
    exact subExecNat_nodeSeqContLoop hinc1 h56s ih'

/-- `PAIR_CORE_5` (`dagNd_57`): `(t, s1, s2) → (0, 0, s2 + cPair t s1)`. -/
private theorem dagNd_57_runs (np w ar d h pl : ℕ) (t s1 k : ℕ) :
    SubExecNat dagNd_57 (mkRegsNat np t w ar d h s1 k pl) .norm
      (mkRegsNat np 0 w ar d h 0 (k + cPair t s1) pl) := by
  have hloop : ∀ S t0 s10 k0 : ℕ, t0 + s10 = S →
      SubExecNat dagNd_57 (mkRegsNat np t0 w ar d h s10 k0 pl) .norm
        (mkRegsNat np 0 w ar d h 0 (k0 + cPair t0 s10) pl) := by
    intro S; induction S with
    | zero =>
      intro t0 s10 k0 hsum
      have ht0 : t0 = 0 := by omega
      have hs0 : s10 = 0 := by omega
      subst ht0; subst hs0
      have hcp : k0 + cPair 0 0 = k0 := by simp only [cPair, tri_zero, Nat.add_zero]
      rw [hcp]
      exact dagNd_57_drain np w ar d h pl 0 0 k0 _ (dagNd_56_zero_zero np w ar d h k0 pl)
    | succ m ih =>
      intro t0 s10 k0 hsum
      have hinc1 : SubExecNat dagNd_52 (mkRegsNat np t0 w ar d h s10 k0 pl) .norm
          (mkRegsNat np (t0 + 1) w ar d h s10 k0 pl) :=
        subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
      -- Lift the diagonal drain directly on `dagNd_57` via `dagNd_57_step_diag`, since
      -- `(0, m + 1, k0 + s10)` loops `.cont 1` back to `dagNd_57` rather than breaking.
      have hstep_to_next : ∀ c t_c k_c, t_c + c = m + 1 →
          SubExecNat dagNd_57 (mkRegsNat np 0 w ar d h m (k_c + c + 1) pl) .norm
            (mkRegsNat np 0 w ar d h 0 (k0 + cPair t0 s10) pl) →
          SubExecNat dagNd_57 (mkRegsNat np t_c w ar d h c k_c pl) .norm
            (mkRegsNat np 0 w ar d h 0 (k0 + cPair t0 s10) pl) := by
        intro c; induction c with
        | zero =>
          intro t_c k_c htc hnx
          simp only [Nat.add_zero] at htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            (updateReg_mkRegsNat_1 np t_c w ar d h 0 k_c pl (t_c + 1))
          have h54 := dagNd_54_runs np w ar d h k_c pl (t_c + 1) 0
          rw [Nat.zero_add] at h54
          have h55 : SubExecNat dagNd_55 (mkRegsNat np (t_c + 1) w ar d h 0 k_c pl) .norm
              (mkRegsNat np 0 w ar d h (t_c + 1) k_c pl) :=
            subExecNat_nodeSeqNorm (dagNd_16_zero np (t_c + 1) w ar d h k_c pl) h54
          have hdec6 : SubExecNat dagNd_38 (mkRegsNat np 0 w ar d h (t_c + 1) k_c pl) (.cont 1)
              (mkRegsNat np 0 w ar d h t_c k_c pl) :=
            subExecNat_decCont1_succ_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
          have h56s : SubExecNat dagNd_56 (mkRegsNat np 0 w ar d h t_c k_c pl) (.cont 1)
              (mkRegsNat np 0 w ar d h m (k_c + 1) pl) := by
            rw [htc]; exact dagNd_56_step_succ np 0 w ar d h m k_c pl
          exact subExecNat_nodeSeqContLoop hi (subExecNat_nodeSeqContLoop h55 hdec6 h56s) hnx
        | succ c' ihc =>
          intro t_c k_c htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            (updateReg_mkRegsNat_1 np t_c w ar d h (c' + 1) k_c pl (t_c + 1))
          have h56s := dagNd_56_step_succ np (t_c + 1) w ar d h c' k_c pl
          have ihc' := ihc (t_c + 1) (k_c + 1) (by omega)
            (by rw [show k_c + 1 + c' + 1 = k_c + (c' + 1) + 1 by omega]; exact hnx)
          exact subExecNat_nodeSeqContLoop hi h56s ihc'
      have ih' := ih 0 m (k0 + s10 + 1) (by omega)
      have hcp : k0 + s10 + 1 + cPair 0 m = k0 + cPair t0 s10 := by
        unfold cPair
        rw [hsum, Nat.zero_add, tri_succ]
        omega
      rw [hcp] at ih'
      exact hstep_to_next s10 t0 k0 hsum ih'
  exact hloop (t + s1) t s1 k rfl

private theorem dagNd_59_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_59 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np 0 (cPair t w) a d h 0 0 pl) := by
  have h51 := dagNd_51_runs np t a d h 0 pl w 0
  have h57 := dagNd_57_runs np 0 a d h pl t w 0
  have h25 := dagNd_25_runs np 0 a d h 0 pl 0 (cPair t w)
  simp only [Nat.zero_add] at h51 h57 h25
  exact subExecNat_nodeSeqNorm h51 (subExecNat_nodeSeqNorm h57 h25)

private theorem dagNd_61_runs (np w a d pl : ℕ) (t h s1 : ℕ) :
    SubExecNat dagNd_61 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + h) w a d 0 (s1 + h) 0 pl) := by
  induction h generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_0 (mkRegsNat np t w a d (m + 1) s1 0 pl) .norm
        (mkRegsNat np t w a d m s1 0 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
    have hinc1 : SubExecNat dagNd_52 (mkRegsNat np t w a d m s1 0 pl) .norm
        (mkRegsNat np (t + 1) w a d m s1 0 pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat dagNd_21 (mkRegsNat np (t + 1) w a d m s1 0 pl) (.cont 2)
        (mkRegsNat np (t + 1) w a d m (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem dagNd_62_runs (np t w a d h s1 pl : ℕ) :
    SubExecNat dagNd_62 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + h) w a d (s1 + h) 0 0 pl) := by
  have h61 := dagNd_61_runs np w a d pl t h s1
  have h28 := dagNd_28_runs np (t + h) w a d pl 0 (s1 + h) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h61 h28

private theorem dagNd_63_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_63 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np h (cPair t w) a d h 0 0 pl) := by
  have h59 := dagNd_59_runs np t w a d h pl
  have h62 := dagNd_62_runs np 0 (cPair t w) a d h 0 pl
  simp only [Nat.zero_add] at h62
  exact subExecNat_nodeSeqNorm h59 h62

private theorem dagNd_65_runs (np w a h pl : ℕ) (t d s1 : ℕ) :
    SubExecNat dagNd_65 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + d) w a 0 h (s1 + d) 0 pl) := by
  induction d generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨4, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_64 (mkRegsNat np t w a (m + 1) h s1 0 pl) .norm
        (mkRegsNat np t w a m h s1 0 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_4 _ _ _ _ _ _ _ _ _ _)
    have hinc1 : SubExecNat dagNd_52 (mkRegsNat np t w a m h s1 0 pl) .norm
        (mkRegsNat np (t + 1) w a m h s1 0 pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat dagNd_21 (mkRegsNat np (t + 1) w a m h s1 0 pl) (.cont 2)
        (mkRegsNat np (t + 1) w a m h (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem dagNd_67_runs (np t w a h s2 pl : ℕ) (d s1 : ℕ) :
    SubExecNat dagNd_67 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a (d + s1) h 0 s2 pl) := by
  induction s1 generalizing d with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_1 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_66 (mkRegsNat np t w a d h m s2 pl) (.cont 1)
        (mkRegsNat np t w a (d + 1) h m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_4 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (d + 1); rw [show d + 1 + m = d + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_69_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_69 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np d (cPair t w) a d h 0 0 pl) := by
  have h59 := dagNd_59_runs np t w a d h pl
  have h65 := dagNd_65_runs np (cPair t w) a h pl 0 d 0
  have h67 := dagNd_67_runs np d (cPair t w) a h 0 pl 0 d
  simp only [Nat.zero_add] at h65 h67
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h65 h67)

private theorem dagNd_71_runs (np w a d h s2 pl : ℕ) (t : ℕ) :
    SubExecNat dagNd_71 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 4) w a d h 0 s2 pl) := by
  have hi1 : SubExecNat dagNd_52 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 1) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
  have hi2 : SubExecNat dagNd_52 (mkRegsNat np (t + 1) w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 2) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
  have hi3 : SubExecNat dagNd_52 (mkRegsNat np (t + 2) w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 3) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
  have hi4 : SubExecNat dagNd_52 (mkRegsNat np (t + 3) w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 4) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm hi1 hi2) (subExecNat_nodeSeqNorm hi3 hi4)

private theorem dagNd_73_runs (np w a d h pl : ℕ) (m t : ℕ) :
    SubExecNat dagNd_73 (mkRegsNat np t w a d h 0 m pl) (.contBrk 1)
      (mkRegsNat np (t + 4 * (m + 1)) w a d h 0 0 pl) := by
  induction m generalizing t with
  | zero =>
    have h71 := dagNd_71_runs np w a d h 0 pl t
    exact subExecNat_nodeSeqContBrkEsc h71 (subExecNat_decCont1_zero ⟨7, by decide⟩ rfl)
  | succ m' ih =>
    have h71 := dagNd_71_runs np w a d h (m' + 1) pl t
    have hdec7 : SubExecNat dagNd_72 (mkRegsNat np (t + 4) w a d h 0 (m' + 1) pl) (.cont 1)
        (mkRegsNat np (t + 4) w a d h 0 m' pl) :=
      subExecNat_decCont1_succ_eq rfl (updateReg_mkRegsNat_7 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 4)
    rw [show t + 4 + 4 * (m' + 1) = t + 4 * (m' + 1 + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop h71 hdec7 ih'

private theorem dagNd_75_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_75 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np (cI (cFst w) t) (cSnd w) a d h 0 0 pl) := by
  have h26 := dagNd_26_runs np t w a d h pl
  have h57 := dagNd_57_runs np (cSnd w) a d h pl t (cFst w) 0
  have h73 := dagNd_73_runs np (cSnd w) a d h pl (cPair t (cFst w)) 0
  simp only [Nat.zero_add] at h57 h73
  have hci : 4 * (cPair t (cFst w) + 1) = cI (cFst w) t := by unfold cI; omega
  rw [hci] at h73
  exact subExecNat_nodeSeqNorm h26 (subExecNat_nodeSeqContBrk1 h57 h73)

private theorem dagNd_79_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_79 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t w a d (h + cFst pl) 0 0 (cSnd pl)) :=
  subExecNat_nodeSeqNorm (dagNd_45_runs np t w a d h pl)
    (dagNd_28_runs np t w a d (cSnd pl) h (cFst pl) 0)

private theorem dagNd_86_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_86 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np (cI t (d + cFst pl)) w a (d + cFst pl) h 0 0 (cSnd pl)) := by
  have h45 := dagNd_45_runs np t w a d h pl
  have h67 := dagNd_67_runs np t w a h 0 (cSnd pl) d (cFst pl)
  have h69 := dagNd_69_runs np t w a (d + cFst pl) h (cSnd pl)
  have h76 := dagNd_75_runs np (d + cFst pl) (cPair t w) a (d + cFst pl) h (cSnd pl)
  simp only [cFst_cPair, cSnd_cPair] at h76
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm h45 h67) (subExecNat_nodeSeqNorm h69 h76)

private theorem dagNd_81_runs (np w d h pl : ℕ) (t a s1 : ℕ) :
    SubExecNat dagNd_81 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + a) w 0 d h (s1 + a) 0 pl) := by
  induction a generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_50 (mkRegsNat np t w (m + 1) d h s1 0 pl) .norm
        (mkRegsNat np t w m d h s1 0 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_3 _ _ _ _ _ _ _ _ _ _)
    have hinc1 : SubExecNat dagNd_52 (mkRegsNat np t w m d h s1 0 pl) .norm
        (mkRegsNat np (t + 1) w m d h s1 0 pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat dagNd_21 (mkRegsNat np (t + 1) w m d h s1 0 pl) (.cont 2)
        (mkRegsNat np (t + 1) w m d h (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem dagNd_83_runs (np t w a d h pl : ℕ) :
    SubExecNat dagNd_83 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np a (cPair t w) a d h 0 0 pl) := by
  have h59 := dagNd_59_runs np t w a d h pl
  have h82 := dagNd_81_runs np (cPair t w) d h pl 0 a 0
  have h47 := dagNd_47_runs np a (cPair t w) d h 0 pl 0 a
  simp only [Nat.zero_add] at h82 h47
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h82 h47)

private theorem dagNd_141_runs (np t w d h pl : ℕ) (a s1 s2 : ℕ) :
    SubExecNat dagNd_141 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w 0 d h (s1 + a) (s2 + a) pl) := by
  induction a generalizing s1 s2 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_50 (mkRegsNat np t w (m + 1) d h s1 s2 pl) .norm
        (mkRegsNat np t w m d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_3 _ _ _ _ _ _ _ _ _ _)
    have hinc7 : SubExecNat dagNd_139 (mkRegsNat np t w m d h s1 s2 pl) .norm
        (mkRegsNat np t w m d h s1 (s2 + 1) pl) :=
      subExecNat_inc_eq (updateReg_mkRegsNat_7 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat dagNd_21 (mkRegsNat np t w m d h s1 (s2 + 1) pl) (.cont 2)
        (mkRegsNat np t w m d h (s1 + 1) (s2 + 1) pl) :=
      subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1) (s2 + 1)
    rw [show s1 + 1 + m = s1 + (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc7 hinc6) ih'

private theorem dagNd_144_runs (np t w a d h s1 s2 pl : ℕ) :
    SubExecNat dagNd_144 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np (if h = s1 then 0 else t) w a d 0 0 s2 pl) := by
  by_cases heq : h = s1
  · rw [ite_eq_left heq]
    have h11 := (dagNd_11_runs np t w a d h s1 s2 pl).1 heq
    have hclr : SubExecNat dagNd_143 (mkRegsNat np t w a d 0 0 s2 pl) .norm
        (mkRegsNat np 0 w a d 0 0 s2 pl) :=
      subExecNat_clrDec_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeSeqNorm h11 hclr
  · rw [ite_eq_right heq]
    exact subExecNat_nodeLeftBrk1 ((dagNd_11_runs np t w a d h s1 s2 pl).2 heq)

private theorem dagNd_146_runs (np t w a s1 s2 pl : ℕ) (h d : ℕ) :
    SubExecNat dagNd_146 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a 0 (h + d) s1 s2 pl) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨4, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat dagNd_64 (mkRegsNat np t w a (m + 1) h s1 s2 pl) .norm
        (mkRegsNat np t w a m h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_4 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat dagNd_27 (mkRegsNat np t w a m h s1 s2 pl) (.cont 1)
        (mkRegsNat np t w a m (h + 1) s1 s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (updateReg_mkRegsNat_5 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (h + 1); rw [show h + 1 + m = h + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem dagNd_148_runs (np t w d h a pl : ℕ) :
    SubExecNat dagNd_148 (mkRegsNat np t w 0 d h a a pl)
      (if a = d then .norm else .brk 1)
      (mkRegsNat np (if a = h then 0 else t) w 0 0 0 0 0 pl) := by
  have h141a := dagNd_144_runs np t w 0 d h a a pl
  have h19 := dagNd_19_runs np (if h = a then 0 else t) w 0 d 0 pl 0 a
  have h143 := dagNd_146_runs np (if h = a then 0 else t) w 0 a 0 pl 0 d
  simp only [Nat.zero_add] at h19 h143
  have h141 : SubExecNat dagNd_145 (mkRegsNat np t w 0 d h a a pl) .norm
      (mkRegsNat np (if h = a then 0 else t) w 0 d 0 a 0 pl) :=
    subExecNat_nodeSeqNorm h141a h19
  have hha : (if h = a then 0 else t) = (if a = h then 0 else t) := by
    by_cases hh : a = h <;> simp [hh, Ne.symm]
  rw [hha] at h141 h143
  have h11 := dagNd_11_runs np (if a = h then 0 else t) w 0 0 d a 0 pl
  by_cases had : a = d
  · rw [ite_eq_left had]
    exact subExecNat_nodeSeqNorm h141 (subExecNat_nodeSeqNorm h143 (h11.1 had.symm))
  · rw [ite_eq_right had]
    exact subExecNat_nodeSeqBrk (by decide) h141
      (subExecNat_nodeSeqBrk (by decide) h143 (h11.2 (Ne.symm had)))

/-! ## 4. Constructive Reflection for `dagNd_167` (`233 AxAtoms`, `decide +kernel`) -/

private inductive AxAtom : Type
  | inc1 | p0 | ph | pd | pa | opI | unpH | a7Head | aToT | gate
  deriving DecidableEq, Repr

private def dagTreeEq {R : ℕ} : DAGTree R → DAGTree R → Bool
  | .leaf o₁, .leaf o₂ => o₁ == o₂
  | .node n₁ l₁ r₁, .node n₂ l₂ r₂ => (n₁ == n₂) && dagTreeEq l₁ l₂ && dagTreeEq r₁ r₂
  | _, _ => false

private theorem dagTreeEq_eq {R : ℕ} {t₁ t₂ : DAGTree R} (h : dagTreeEq t₁ t₂ = true) :
    t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf o₁ =>
    cases t₂ with
    | leaf o₂ => simp only [dagTreeEq, beq_iff_eq] at h; rw [h]
    | node _ _ _ => simp [dagTreeEq] at h
  | node n₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [dagTreeEq] at h
    | node n₂ l₂ r₂ =>
      simp only [dagTreeEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, ihl h.1.2, ihr h.2]

private def parseAxAtoms : DAGTree recordNumRegs → Option (List AxAtom)
  | .leaf op => if op == .inc ⟨1, by decide⟩ then some [.inc1] else none
  | .node n l r =>
    let t := DAGTree.node n l r
    if dagTreeEq t dagNd_59 then some [.p0]
    else if dagTreeEq t dagNd_63 then some [.ph]
    else if dagTreeEq t dagNd_69 then some [.pd]
    else if dagTreeEq t dagNd_83 then some [.pa]
    else if dagTreeEq t dagNd_75 then some [.opI]
    else if dagTreeEq t dagNd_79 then some [.unpH]
    else if dagTreeEq t dagNd_86 then some [.a7Head]
    else if dagTreeEq t dagNd_141 then some [.aToT]
    else if dagTreeEq t dagNd_148 then some [.gate]
    else
      match parseAxAtoms l, parseAxAtoms r with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none

private theorem parseAxAtoms_ne_nil {t : DAGTree recordNumRegs} {xs : List AxAtom}
    (hp : parseAxAtoms t = some xs) : xs ≠ [] := by
  induction t generalizing xs with
  | leaf op =>
    simp only [parseAxAtoms] at hp; split_ifs at hp
    simp only [Option.some.injEq] at hp; subst hp; simp
  | node n l r ihl ihr =>
    simp only [parseAxAtoms] at hp; split_ifs at hp
    all_goals try (simp only [Option.some.injEq] at hp; subst hp; simp)
    cases hpl : parseAxAtoms l <;> cases hpr : parseAxAtoms r <;> simp only [hpl, hpr,
      Option.some.injEq, reduceCtorEq] at hp
    subst hp; intro hnil; exact ihl hpl (List.append_eq_nil_iff.mp hnil).1

private def axTk1 : List AxAtom := [.ph, .pd, .opI, .inc1, .unpH, .pa, .pd, .opI, .a7Head, .pd, .pa,
    .opI, .ph, .pa, .opI, .opI, .opI]
private def axTk2 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI]
private def axTk3 : List AxAtom := [.ph, .pa, .opI, .inc1, .pd, .opI, .inc1, .ph, .pd, .opI, .inc1,
    .pa, .opI, .inc1, .opI]
private def axTk4a : List AxAtom := [.pa, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pd, .opI, .ph,
    .opI, .inc1]
private def axTk4b : List AxAtom := [.pd, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pa, .opI,
    .opI]
private def axTk5 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .pd, .ph, .opI, .inc1, .inc1, .pa,
    .opI, .inc1, .opI]
private def axTk6a : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .pa, .pd, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
private def axTk6b : List AxAtom := [.ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI]
private def axTk6c : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .opI]
private def axTk7 : List AxAtom := [.pa, .pa, .pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1,
    .p0, .inc1, .inc1, .opI, .opI, .ph, .opI, .inc1]
private def axTk8 : List AxAtom := [.pa, .ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
private def axTk9 : List AxAtom := axTk7
private def axTk10 : List AxAtom := [.opI, .pd, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI, .pd,
    .opI, .inc1]
private def axTk11 : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI, .opI, .pa, .opI, .inc1, .opI, .opI, .p0, .inc1, .inc1, .opI, .aToT]

private def axTokensBody : List AxAtom :=
  axTk1 ++ axTk2 ++ axTk3 ++ axTk4a ++ axTk4b ++ axTk5 ++ axTk6a ++ axTk6b ++ axTk6c ++
  axTk7 ++ axTk8 ++ axTk9 ++ axTk10 ++ axTk11

private def axTokensGate : List AxAtom := axTokensBody ++ [.gate]

private theorem parseAxAtoms_dagNd_164 : parseAxAtoms dagNd_164 = some axTokensGate := by
  decide +kernel

private structure AxSymNat where
  np : ℕ
  t : ℕ
  stk : List ℕ
  w0 : ℕ
  a : ℕ
  d : ℕ
  h : ℕ
  s1 : ℕ
  s2 : ℕ
  pl : ℕ

private def foldStkNat (w0 : ℕ) : List ℕ → ℕ
  | [] => w0
  | x :: xs => cPair x (foldStkNat w0 xs)

private def AxSymNat.toRegs (s : AxSymNat) : Fin recordNumRegs → ℕ :=
  mkRegsNat s.np s.t (foldStkNat s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

private def axSymStepNormNat (s : AxSymNat) : AxAtom → Option AxSymNat
  | .inc1 => some { s with t := s.t + 1 }
  | .p0 => if s.s1 = 0 ∧ s.s2 = 0 then some { s with stk := s.t :: s.stk, t := 0 } else none
  | .ph => if s.s1 = 0 ∧ s.s2 = 0 then some { s with stk := s.t :: s.stk, t := s.h } else none
  | .pd => if s.s1 = 0 ∧ s.s2 = 0 then some { s with stk := s.t :: s.stk, t := s.d } else none
  | .pa => if s.s1 = 0 ∧ s.s2 = 0 then some { s with stk := s.t :: s.stk, t := s.a } else none
  | .opI =>
    if s.s1 = 0 ∧ s.s2 = 0 then
      match s.stk with
      | top :: rest => some { s with t := cI top s.t, stk := rest }
      | [] => none
    else none
  | .unpH =>
    if s.s1 = 0 ∧ s.s2 = 0 then some { s with h := s.h + cFst s.pl, pl := cSnd s.pl } else none
  | .a7Head =>
    if s.s1 = 0 ∧ s.s2 = 0 then
      let d' := s.d + cFst s.pl
      some { s with d := d', t := cI s.t d', pl := cSnd s.pl }
    else none
  | .aToT => if s.s1 = 0 ∧ s.s2 = 0 then some { s with s1 := s.a, s2 := s.a, a := 0 } else none
  | .gate => none

private def axSymExecNat : List AxAtom → AxSymNat → Option (DAGExit × AxSymNat)
  | [], s => some (.norm, s)
  | [.gate], s =>
    if s.a = 0 ∧ s.s1 = s.s2 then
      some (if s.s1 = s.d then .norm else .brk 1, { s with
        t := if s.s1 = s.h then 0 else s.t,
        d := 0, h := 0, s1 := 0, s2 := 0 })
    else none
  | a :: xs, s => (axSymStepNormNat s a).bind fun s' => axSymExecNat xs s'

private theorem axSymExecNat_cons_cons (a b : AxAtom) (xs : List AxAtom) (s : AxSymNat) :
    axSymExecNat (a :: b :: xs) s = (axSymStepNormNat s a).bind fun s' =>
      axSymExecNat (b :: xs) s' := by
  cases a <;> rfl

private theorem axSymExecNat_append_split (xs ys : List AxAtom) (hxs : xs ≠ []) (hys : ys ≠ [])
    (s : AxSymNat) (res : DAGExit × AxSymNat) (h : axSymExecNat (xs ++ ys) s = some res) :
    ∃ smid, axSymExecNat xs s = some (.norm, smid) ∧ axSymExecNat ys smid = some res := by
  induction xs generalizing s with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' =>
        simp only [List.singleton_append, axSymExecNat, Option.bind_eq_some_iff] at h
        rcases h with ⟨smid, ha, hrest⟩
        refine ⟨smid, ?_, hrest⟩
        cases a <;> simp_all [axSymExecNat, axSymStepNormNat]
    | cons b xs' =>
      simp only [List.cons_append, axSymExecNat, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨s1, ha, hrest⟩
      rcases ih (by simp) s1 hrest with ⟨smid, h1, h2⟩
      exact ⟨smid, ⟨s1, ha, h1⟩, h2⟩

private theorem axSymExecNat_append_norm (xs ys : List AxAtom)
    (hng : xs.all (fun a => a != .gate) = true) (hy2 : 2 ≤ ys.length)
    (s s1 : AxSymNat) (res : DAGExit × AxSymNat)
    (hx : axSymExecNat xs s = some (.norm, s1)) (hy : axSymExecNat ys s1 = some res) :
    axSymExecNat (xs ++ ys) s = some res := by
  induction xs generalizing s with
  | nil =>
    simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl⟩; exact hy
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hng
    cases xs with
    | nil =>
      rcases ys with _ | ⟨y1, _ | ⟨y2, ys''⟩⟩
      · cases hy2
      · exact absurd hy2 (Nat.not_succ_le_self 1)
      · cases a
        case gate => exact absurd rfl hng.1
        all_goals
          simp only [List.singleton_append, axSymExecNat] at hx ⊢
          rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hrest
          rcases hrest with ⟨_, rfl⟩
          rw [ha, Option.bind_some, ← axSymExecNat_cons_cons]
          exact hy
    | cons b xs' =>
      simp only [List.cons_append, axSymExecNat] at hx ⊢
      rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
      rw [ha, Option.bind_some]; exact ih hng.2 s' hrest

private theorem axSymExecNat_append_gate (xs : List AxAtom)
    (hxs : xs ≠ []) (hng : xs.all (fun a => a != .gate) = true) (s s1 : AxSymNat)
    (hx : axSymExecNat xs s = some (.norm, s1)) :
    axSymExecNat (xs ++ [.gate]) s = axSymExecNat [.gate] s1 := by
  induction xs generalizing s with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hng
    cases xs with
    | nil =>
      cases a
      case gate => exact absurd rfl hng.1
      all_goals
        simp only [axSymExecNat, List.singleton_append] at hx ⊢
        rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hrest
        rcases hrest with ⟨_, rfl⟩; simp [ha]
    | cons b xs' =>
      simp only [List.cons_append, axSymExecNat] at hx ⊢
      rcases Option.bind_eq_some_iff.mp hx with ⟨s', ha, hrest⟩
      rw [ha, Option.bind_some]; exact ih (by simp) hng.2 s' hrest

private theorem axSymExecNat_exit_ne_cont_halt (xs : List AxAtom) (s : AxSymNat)
    (ex : DAGExit) (s' : AxSymNat) (h : axSymExecNat xs s = some (ex, s')) :
    (∀ d, ex ≠ .cont d) ∧ (∀ d, ex ≠ .contBrk d) ∧ ex ≠ .halt ∧ (∀ d, ex = .brk d → d = 1) := by
  induction xs generalizing s with
  | nil =>
    simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
      (fun _ hb => by cases hb)⟩
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases a
      case gate =>
        dsimp only [axSymExecNat] at h
        by_cases hc0 : s.a = 0 ∧ s.s1 = s.s2
        · rw [ite_eq_left hc0] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          by_cases hd : s.s1 = s.d
          · rw [ite_eq_left hd]; exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc),
              (fun hc => by cases hc), (fun _ hb => by cases hb)⟩
          · rw [ite_eq_right hd]; exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc),
              (fun hc => by cases hc), (fun _ hb => by cases hb; rfl)⟩
        · rw [ite_eq_right hc0] at h; cases h
      all_goals
        simp only [axSymExecNat] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h1⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩
        exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun hc => by cases hc),
          (fun _ hb => by cases hb)⟩
    | cons b xs' =>
      rw [axSymExecNat_cons_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨s1, _, h1⟩
      exact ih s1 h1

private theorem axSymStepNormNat_runs (a : AxAtom) (s s' : AxSymNat)
    (h : axSymStepNormNat s a = some s') :
    match a with
    | .inc1 => SubExecNat dagNd_52 s.toRegs .norm s'.toRegs
    | .p0 => SubExecNat dagNd_59 s.toRegs .norm s'.toRegs
    | .ph => SubExecNat dagNd_63 s.toRegs .norm s'.toRegs
    | .pd => SubExecNat dagNd_69 s.toRegs .norm s'.toRegs
    | .pa => SubExecNat dagNd_83 s.toRegs .norm s'.toRegs
    | .opI => SubExecNat dagNd_75 s.toRegs .norm s'.toRegs
    | .unpH => SubExecNat dagNd_79 s.toRegs .norm s'.toRegs
    | .a7Head => SubExecNat dagNd_86 s.toRegs .norm s'.toRegs
    | .aToT => SubExecNat dagNd_141 s.toRegs .norm s'.toRegs
    | .gate => True := by
  cases a
  · simp only [axSymStepNormNat, Option.some.injEq] at h; subst h
    dsimp only [AxSymNat.toRegs]
    exact subExecNat_inc_eq (updateReg_mkRegsNat_1 _ _ _ _ _ _ _ _ _ _)
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormNat] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_59_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormNat] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_63_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormNat] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_69_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormNat] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_83_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormNat] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    cases stk with
    | nil => cases h
    | cons top rest =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [AxSymNat.toRegs, foldStkNat, cFst_cPair, cSnd_cPair] using
        dagNd_75_runs np t (cPair top (foldStkNat w0 rest)) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormNat] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_79_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [axSymStepNormNat] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact dagNd_86_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases hss : s1 = 0 ∧ s2 = 0
    · rcases hss with ⟨rfl, rfl⟩
      have h' : some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : AxSymNat) = some s' := h
      injection h' with hs; subst hs
      simpa only [AxSymNat.toRegs, Nat.zero_add] using
        dagNd_141_runs np t (foldStkNat w0 stk) d h0 pl a0 0 0
    · have h' : (if s1 = 0 ∧ s2 = 0 then some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : AxSymNat)
          else none) = some s' := h
      rw [ite_eq_right hss] at h'; cases h'
  · cases h

private theorem parseAxAtoms_soundNat (t : DAGTree recordNumRegs) :
    ∀ (xs : List AxAtom) (s s' : AxSymNat) (ex : DAGExit),
      parseAxAtoms t = some xs → axSymExecNat xs s = some (ex, s') →
      SubExecNat t s.toRegs ex s'.toRegs := by
  induction t with
  | leaf op =>
    intro xs s s' ex hp hex
    simp only [parseAxAtoms] at hp; split_ifs at hp with h0
    · simp only [Option.some.injEq] at hp; subst hp
      simp only [beq_iff_eq] at h0; subst h0
      simp only [axSymExecNat] at hex
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .inc1 s smid ha
  | node n l r ihl ihr =>
    intro xs s s' ex hp hex
    simp only [parseAxAtoms] at hp
    split_ifs at hp with h1 h2 h3 h4 h5 h6 h7 h8 h9
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h1]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .p0 s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h2]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .ph s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h3]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .pd s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h4]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .pa s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h5]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .opI s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h6]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .unpH s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h7]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .a7Head s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h8]
      rcases Option.bind_eq_some_iff.mp hex with ⟨smid, ha, hrest⟩
      simp only [axSymExecNat, Option.some.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      exact axSymStepNormNat_runs .aToT s smid ha
    · simp only [Option.some.injEq] at hp; subst hp; rw [dagTreeEq_eq h9]
      rcases s with ⟨np, t0, stk, w0, sa, d, h0, s1, s2, pl⟩
      simp only [axSymExecNat] at hex
      by_cases hok : sa = 0 ∧ s1 = s2
      · rw [ite_eq_left hok] at hex; rcases hok with ⟨rfl, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; subst hs
        exact dagNd_148_runs np t0 (foldStkNat w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at hex; cases hex
    · cases hpl : parseAxAtoms l <;> cases hpr : parseAxAtoms r <;> simp only [hpl, hpr,
        Option.some.injEq, reduceCtorEq] at hp
      subst hp
      rcases axSymExecNat_append_split _ _ (parseAxAtoms_ne_nil hpl) (parseAxAtoms_ne_nil hpr) s
        (ex, s') hex with
        ⟨smid, hL, hR⟩
      have dL := ihl _ s smid .norm hpl hL
      have dR := ihr _ smid s' ex hpr hR
      cases ex with
      | norm => exact subExecNat_nodeSeqNorm dL dR
      | brk d =>
        have hd1 : d = 1 := (axSymExecNat_exit_ne_cont_halt _ _ _ _ hR).2.2.2 d rfl
        subst hd1; exact subExecNat_nodeSeqBrk (by decide) dL dR
      | cont d => exact absurd rfl ((axSymExecNat_exit_ne_cont_halt _ _ _ _ hR).1 d)
      | contBrk d => exact absurd rfl ((axSymExecNat_exit_ne_cont_halt _ _ _ _ hR).2.1 d)
      | halt => exact absurd rfl (axSymExecNat_exit_ne_cont_halt _ _ _ _ hR).2.2.1

private theorem cI_add_one (x y : ℕ) : cI x y + 1 = cQ y x := rfl
private theorem cQ_add_one (y x : ℕ) : cQ y x + 1 = cM x y := rfl
private theorem cM_add_one (x y : ℕ) : cM x y + 1 = cE x y := rfl

private theorem true_and_true : (True ∧ True) = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
private theorem ite_true_nat {α : Type*} (t f : α) : (if True then t else f) = t := rfl

private theorem axSymExecNat_brk_of_ax (np t w a d h pl : ℕ) :
    let p1 := cUnpair pl
    let p2 := cUnpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let stk5 := [cAxA16 a d2 h2, cAxA5' a d2 h2, cAxA2 d2 h2, cAxA7 a d2 h2 d, cQ d h, t]
    let t' := if a = h2 then 0 else cAxG a d2 h2
    axSymExecNat axTokensGate ⟨np, t, [], w, a, d, h, 0, 0, pl⟩ =
      some (if a = d2 then .norm else .brk 1, ⟨np, t', stk5, w, 0, 0, 0, 0, 0, p2.2⟩) := by
  dsimp only
  set p1 := cUnpair pl
  set p2 := cUnpair p1.2
  set d2 := d + p2.1
  set h2 := h + p1.1
  let stk1 := [cQ d h, t]
  let stk2 := cAxA7 a d2 h2 d :: stk1
  let stk3 := cAxA2 d2 h2 :: stk2
  let stk4 := cAxA5' a d2 h2 :: stk3
  let stk5 := cAxA16 a d2 h2 :: stk4
  let a16l := cQ h2 (cI (cI (cQ h2 a) cF) d2)
  let vmq  := cVMQ a d2 h2
  let a3q  := cQ a (cI (cM a h2) (cM a d2))
  let a34p := cI a3q (cI (cQ a (cI (cM h2 a) (cM d2 a))) cF)
  let a34q := cA34Q a d2 h2
  let hb   := cHB a h2
  let subq := cSubQ a d2 h2
  let hs   := cHS a d2 h2
  let s0  : AxSymNat := ⟨np, t, [], w, a, d, h, 0, 0, pl⟩
  let s1  : AxSymNat := ⟨np, cAxA7 a d2 h2 d, stk1, w, a, d2, h2, 0, 0, p2.2⟩
  let s2  : AxSymNat := ⟨np, cAxA2 d2 h2, stk2, w, a, d2, h2, 0, 0, p2.2⟩
  let s3  : AxSymNat := ⟨np, cAxA5' a d2 h2, stk3, w, a, d2, h2, 0, 0, p2.2⟩
  let s4a : AxSymNat := ⟨np, a16l, stk4, w, a, d2, h2, 0, 0, p2.2⟩
  let s4b : AxSymNat := ⟨np, cAxA16 a d2 h2, stk4, w, a, d2, h2, 0, 0, p2.2⟩
  let s5  : AxSymNat := ⟨np, vmq, stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s6a : AxSymNat := ⟨np, a3q, vmq :: stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s6b : AxSymNat := ⟨np, a34p, vmq :: stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s6c : AxSymNat := ⟨np, a34q, vmq :: stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s7  : AxSymNat := ⟨np, hb, a34q :: vmq :: stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s8  : AxSymNat := ⟨np, subq, a :: hb :: a34q :: vmq :: stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s9  : AxSymNat := ⟨np, hb, subq :: a :: hb :: a34q :: vmq :: stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s10 : AxSymNat := ⟨np, hs, hb :: a34q :: vmq :: stk5, w, a, d2, h2, 0, 0, p2.2⟩
  let s11 : AxSymNat := ⟨np, cAxG a d2 h2, stk5, w, 0, d2, h2, a, a, p2.2⟩
  have h1 : axSymExecNat axTk1 s0 = some (.norm, s1) := by
    dsimp only [axTk1, axSymExecNat, axSymStepNormNat, s0, s1, stk1, cAxA7, cFst, cSnd, d2, h2, p1,
      p2]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one]
  have h2_ : axSymExecNat axTk2 s1 = some (.norm, s2) := by
    dsimp only [axTk2, axSymExecNat, axSymStepNormNat, s1, s2, stk2, cAxA2, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one, cM_add_one]
  have h3 : axSymExecNat axTk3 s2 = some (.norm, s3) := by
    dsimp only [axTk3, axSymExecNat, axSymStepNormNat, s2, s3, stk3, cAxA5']
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one]
  have h4a : axSymExecNat axTk4a s3 = some (.norm, s4a) := by
    dsimp only [axTk4a, axSymExecNat, axSymStepNormNat, s3, s4a, stk4, a16l, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one]
  have h4b : axSymExecNat axTk4b s4a = some (.norm, s4b) := by
    dsimp only [axTk4b, axSymExecNat, axSymStepNormNat, s4a, s4b, cAxA16, a16l, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one]
  have h5 : axSymExecNat axTk5 s4b = some (.norm, s5) := by
    dsimp only [axTk5, axSymExecNat, axSymStepNormNat, s4b, s5, stk5, vmq, cVMQ]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one]
  have h6a : axSymExecNat axTk6a s5 = some (.norm, s6a) := by
    dsimp only [axTk6a, axSymExecNat, axSymStepNormNat, s5, s6a, a3q]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one]
  have h6b : axSymExecNat axTk6b s6a = some (.norm, s6b) := by
    dsimp only [axTk6b, axSymExecNat, axSymStepNormNat, s6a, s6b, a34p, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one]
  have h6c : axSymExecNat axTk6c s6b = some (.norm, s6c) := by
    dsimp only [axTk6c, axSymExecNat, axSymStepNormNat, s6b, s6c, a34q, cA34Q, a34p, a3q]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one, cM_add_one]
  have h7 : axSymExecNat axTk7 s6c = some (.norm, s7) := by
    dsimp only [axTk7, axSymExecNat, axSymStepNormNat, s6c, s7, hb, cHB, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one]
  have h8 : axSymExecNat axTk8 s7 = some (.norm, s8) := by
    dsimp only [axTk8, axSymExecNat, axSymStepNormNat, s7, s8, subq, cSubQ]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one]
  have h9 : axSymExecNat axTk9 s8 = some (.norm, s9) := by
    dsimp only [axTk9, axTk7, axSymExecNat, axSymStepNormNat, s8, s9, hb, cHB, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one]
  have h10 : axSymExecNat axTk10 s9 = some (.norm, s10) := by
    dsimp only [axTk10, axSymExecNat, axSymStepNormNat, s9, s10, hs, cHS, subq, hb, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one]
  have h11 : axSymExecNat axTk11 s10 = some (.norm, s11) := by
    dsimp only [axTk11, axSymExecNat, axSymStepNormNat, s10, s11, cAxG, cCoreQ, cHP, vmq, a34q, hb,
      hs, cF]
    simp only [true_and_true, ite_true_nat, Option.bind_some, cI_add_one, cQ_add_one]
  have h10_11 := axSymExecNat_append_norm axTk10 axTk11 (by decide) (by decide) s9 s10 (.norm,
    s11) h10 h11
  have h9_11  := axSymExecNat_append_norm axTk9 _ (by decide) (by decide) s8 s9 _ h9 h10_11
  have h8_11  := axSymExecNat_append_norm axTk8 _ (by decide) (by decide) s7 s8 _ h8 h9_11
  have h7_11  := axSymExecNat_append_norm axTk7 _ (by decide) (by decide) s6c s7 _ h7 h8_11
  have h6c_11 := axSymExecNat_append_norm axTk6c _ (by decide) (by decide) s6b s6c _ h6c h7_11
  have h6b_11 := axSymExecNat_append_norm axTk6b _ (by decide) (by decide) s6a s6b _ h6b h6c_11
  have h6a_11 := axSymExecNat_append_norm axTk6a _ (by decide) (by decide) s5 s6a _ h6a h6b_11
  have h5_11  := axSymExecNat_append_norm axTk5 _ (by decide) (by decide) s4b s5 _ h5 h6a_11
  have h4b_11 := axSymExecNat_append_norm axTk4b _ (by decide) (by decide) s4a s4b _ h4b h5_11
  have h4a_11 := axSymExecNat_append_norm axTk4a _ (by decide) (by decide) s3 s4a _ h4a h4b_11
  have h3_11  := axSymExecNat_append_norm axTk3 _ (by decide) (by decide) s2 s3 _ h3 h4a_11
  have h2_11  := axSymExecNat_append_norm axTk2 _ (by decide) (by decide) s1 s2 _ h2_ h3_11
  have hbody  := axSymExecNat_append_norm axTk1 _ (by decide) (by decide) s0 s1 _ h1 h2_11
  change axSymExecNat axTokensBody s0 = some (.norm, s11) at hbody
  rw [axTokensGate, axSymExecNat_append_gate axTokensBody (by decide) (by decide) _ _ hbody]
  dsimp only [axSymExecNat, s11, stk5, stk4, stk3, stk2, stk1]
  rw [ite_eq_left ⟨rfl, rfl⟩]

private theorem dagNd_164_runs (np t w a d h pl : ℕ) :
    let p1 := cUnpair pl
    let p2 := cUnpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let mem' := (cStepCmd (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat dagNd_164 (mkRegsNat np t w a d h 0 0 pl)
      (if a = d2 then .norm else .brk 1)
      (mkRegsNat np (if a = h2 then 0 else cAxG a d2 h2) mem'.w 0 0 0 0 0 p2.2) := by
  have hd := parseAxAtoms_soundNat dagNd_164 axTokensGate _ _ _
    parseAxAtoms_dagNd_164 (axSymExecNat_brk_of_ax np t w a d h pl)
  exact hd

private theorem cStepCmd_mp_pos {x : ℕ} {m : CMem} (he : m.h = cI m.t (m.d + x)) :
    cStepCmd (.mp x) m = some ⟨m.d + x, cPair 0 m.w, m.d + x, 0⟩ := ite_eq_left he

private theorem cStepCmd_mp_neg {x : ℕ} {m : CMem} (he : ¬ m.h = cI m.t (m.d + x)) :
    cStepCmd (.mp x) m = some ⟨0, m.w, m.d + x, 0⟩ := ite_eq_right he

private theorem dagNd_168_runs (np t w d h pl : ℕ) :
    let p := cUnpair pl
    let mem' := (cStepCmd (.mp p.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat dagNd_168 (mkRegsNat np t w 0 d h 0 0 pl) .norm
      (mkRegsNat np mem'.t mem'.w 0 mem'.d mem'.h 0 0 p.2) := by
  intro p mem'
  have h93 := dagNd_86_runs np t w 0 d h pl
  have h53 := dagNd_54_runs np w 0 (d + cFst pl) h 0 (cSnd pl) (cI t (d + cFst pl)) 0
  rw [Nat.zero_add] at h53
  have h11 := dagNd_11_runs np 0 w 0 (d + cFst pl) h (cI t (d + cFst pl)) 0 (cSnd pl)
  by_cases heq : h = cI t (d + cFst pl)
  · have h178 : SubExecNat dagNd_168 (mkRegsNat np t w 0 d h 0 0 pl) .norm
        (mkRegsNat np (d + cFst pl) (cPair 0 w) 0 (d + cFst pl) 0 0 0 (cSnd pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeSeqNorm (h11.1 heq) (dagNd_69_runs np 0 w 0 (d + cFst pl) 0 (cSnd pl))))
    have hm : mem' = ⟨d + cFst pl, cPair 0 w, d + cFst pl, 0⟩ :=
      congrArg (fun o : Option CMem => o.getD ⟨0, 0, 0, 0⟩)
        (cStepCmd_mp_pos (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178
  · have h178 : SubExecNat dagNd_168 (mkRegsNat np t w 0 d h 0 0 pl) .norm
        (mkRegsNat np 0 w 0 (d + cFst pl) 0 0 0 (cSnd pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeLeftBrk1 (h11.2 heq)))
    have hm : mem' = ⟨0, w, d + cFst pl, 0⟩ :=
      congrArg (fun o : Option CMem => o.getD ⟨0, 0, 0, 0⟩)
        (cStepCmd_mp_neg (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178

private theorem dagNd_173_runs (np t w d h pl : ℕ) :
    SubExecNat dagNd_173 (mkRegsNat np t w 0 d h 0 0 pl) .norm
      (mkRegsNat np h w 0 d (t + h) 0 0 pl) := by
  have h53 := dagNd_54_runs np w 0 d h 0 pl t 0
  have h69 := dagNd_62_runs np 0 w 0 d h t pl
  rw [Nat.zero_add] at h53 h69
  exact subExecNat_nodeSeqNorm h53 h69

/-! ## 5. Single-Step Simulation (`cEnumStep` ↔ `recordTree.toRMProg id`) & Main Theorem -/

private def storeToRegs (st : CStore) : Fin recordNumRegs → ℕ :=
  mkRegsNat st.np st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 st.pl

private theorem cDecodeStep_shift {code : ℕ} (h : cFst code = 0) :
    cDecodeStep code = (.shift, cSnd code) := by
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_left h]

private theorem cDecodeStep_mp {code : ℕ} (h : cFst code = 1) :
    cDecodeStep code = (.mp (cFst (cSnd code)), cSnd (cSnd code)) := by
  have h0 : ¬ cFst code = 0 := by omega
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_right h0, ite_eq_left h]

private theorem cDecodeStep_ax {code a : ℕ} (h : cFst code = a + 1 + 1) :
    cDecodeStep code = (.ax a (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
      cSnd (cSnd (cSnd code))) := by
  have h0 : ¬ cFst code = 0 := by omega
  have h1 : ¬ cFst code = 1 := by omega
  have hs : a + 1 + 1 - 2 = a := by omega
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_right h0, ite_eq_right h1, h, hs]

private theorem cEnumStep_of_dec_nonAx (st : CStore) (cmd : CCmd) (rest : ℕ)
    (hdec : cDecodeStep (if st.pl = 0 then st.np else st.pl - 1) = (cmd, rest))
    (hnax : ∀ a x y, cmd ≠ .ax a x y) :
    cEnumStep st = Option.map (fun mem' =>
      (⟨if st.pl = 0 then st.np + 1 else st.np, rest, mem'⟩ : CStore)) (cStepCmd cmd st.mem) := by
  unfold cEnumStep cStepPl
  dsimp only
  rw [hdec]
  cases cmd with
  | ax a x y => exact absurd rfl (hnax a x y)
  | shift => dsimp only; cases cStepCmd .shift st.mem <;> rfl
  | mp x => dsimp only; cases cStepCmd (.mp x) st.mem <;> rfl

private theorem cEnumStep_of_dec_ax (st : CStore) (a x y rest : ℕ)
    (hdec : cDecodeStep (if st.pl = 0 then st.np else st.pl - 1) = (.ax a x y, rest)) :
    let mem' := (cStepCmd (.ax a x y) st.mem).getD ⟨0, 0, 0, 0⟩
    cEnumStep st = some (if a = st.mem.d + x then
        ⟨if st.pl = 0 then st.np + 1 else st.np, cSnd rest, ⟨0, mem'.w, cFst rest, 0⟩⟩
      else
        ⟨if st.pl = 0 then st.np + 1 else st.np, rest, mem'⟩) := by
  unfold cEnumStep cStepPl
  dsimp only
  rw [hdec]
  dsimp only [cStepCmd]
  by_cases had : a = st.mem.d + x <;> simp [had]

private theorem cStepCmd_mp_ne_none (x : ℕ) (m : CMem) : cStepCmd (.mp x) m ≠ none := by
  intro hc
  by_cases he : m.h = cI m.t (m.d + x)
  · rw [cStepCmd_mp_pos he] at hc; cases hc
  · rw [cStepCmd_mp_neg he] at hc; cases hc

private theorem cStepCmd_mp_eq (x : ℕ) (m dflt : CMem) :
    cStepCmd (.mp x) m = some ((cStepCmd (.mp x) m).getD dflt) := by
  cases hc : cStepCmd (.mp x) m with
  | none => exact absurd hc (cStepCmd_mp_ne_none x m)
  | some m' => rfl

private theorem cEnumStep_sim_recordProgNat (st : CStore) :
    match cEnumStep st with
    | none => RMHalts (recordTree.toRMProg id) ⟨⟨21, by decide⟩, storeToRegs st⟩
    | some st' =>
      RMReachesPos ⟨⟨21, by decide⟩, storeToRegs st⟩ ⟨⟨21, by decide⟩, storeToRegs st'⟩ := by
  have hsub_31 : dagSubTree recordTree [false] = some dagNd_30 := rfl
  have hloc_31 : recordTree.locate [false] 0 = some 0 := rfl
  have htgt_31 : dagExitTarget recordTree [false] .norm = some ⟨21, by decide⟩ := by decide +kernel
  have hsub_50 : dagSubTree recordTree [true, false, false] = some dagNd_49 := rfl
  have hloc_50 : recordTree.locate [true, false, false] 0 = some 21 := rfl
  have htgt_50 : dagExitTarget recordTree [true, false, false] .norm = some ⟨38, by decide⟩ := by
    decide +kernel
  have hsub_181 : dagSubTree recordTree [true, false, true, false] = some dagNd_172 := rfl
  have hloc_181 : recordTree.locate [true, false, true, false] 0 = some 38 := rfl
  have htgt_181_norm : dagExitTarget recordTree [true, false, true, false] .norm =
      some ⟨2618, by decide⟩ := by decide +kernel
  have htgt_181_cont : dagExitTarget recordTree [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide +kernel
  have hsub_182 : dagSubTree recordTree [true, false, true, true] = some dagNd_173 := rfl
  have hloc_182 : recordTree.locate [true, false, true, true] 0 = some 2618 := rfl
  have htgt_182_norm : dagExitTarget recordTree [true, false, true, true] .norm =
      some ⟨2625, by decide⟩ := by decide +kernel
  have hsub_36 : dagSubTree recordTree [true, true] = some dagNd_21 := rfl
  have hloc_36 : recordTree.locate [true, true] 0 = some 2625 := rfl
  have htgt_36_cont : dagExitTarget recordTree [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = 0 then st.np else st.pl - 1
  set np' := if st.pl = 0 then st.np + 1 else st.np
  have hr50 := dagNd_49_runs st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
    [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50
  cases htag : cFst code with
  | zero =>
    rw [htag] at hr50
    have h181 := subExecNat_nodeLeftBrk1 (r := dagNd_171) (n := 2580)
      (subExecNat_decZero (regs := mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0
        (cSnd code))
        ⟨3, by decide⟩ rfl)
      [true, false, true, false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨2618, by decide⟩ htgt_181_norm
    have h182 := dagNd_173_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (cSnd code)
      [true, false, true, true] ⟨2618, by decide⟩ hsub_182 hloc_182 ⟨2625, by decide⟩ htgt_182_norm
    have h36_sub : SubExecNat dagNd_21
        (mkRegsNat np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 0 0 (cSnd code)) (.cont 2)
        (mkRegsNat np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 0 (cSnd code)) := by
      exact subExecNat_incContinue_eq (d := 2) (updateReg_mkRegsNat_6 _ _ _ _ _ _ _ _ _ _)
    have h36 := h36_sub [true, true] ⟨2625, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont
    have hra3 := rmReachesPos_trans (rmReachesPos_trans (rmReachesPos_trans hr50 h181) h182) h36
    have h31 := dagNd_30_runs np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 (cSnd code)
    by_cases hsum : st.mem.t + st.mem.h = 1
    · have hc : cEnumStep st = none :=
        (cEnumStep_of_dec_nonAx st _ _ (cDecodeStep_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show cStepCmd .shift st.mem = none from ite_eq_left hsum))
      rw [hc]
      exact rmHalts_of_reachesPos hra3 (h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31)
    · have hc : cEnumStep st = some ⟨np', cSnd code, ⟨st.mem.h, cSnd st.mem.w, st.mem.d,
        cFst st.mem.w⟩⟩ :=
        (cEnumStep_of_dec_nonAx st _ _ (cDecodeStep_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show cStepCmd .shift st.mem =
            some ⟨st.mem.h, cSnd st.mem.w, st.mem.d, cFst st.mem.w⟩ from ite_eq_right hsum))
      rw [hc]
      exact rmReachesPos_trans hra3
        (h31.2 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 ⟨21, by decide⟩ htgt_31)
  | succ k =>
    cases k with
    | zero =>
      rw [htag] at hr50
      have hdec3a : SubExecNat dagNd_50
          (mkRegsNat np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_3 _ _ _ _ _ _ _ _ _ _)
      have h173 : SubExecNat dagNd_165
          (mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (cSnd code)) :=
        subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
      set mem_mp := (cStepCmd (.mp (cFst (cSnd code))) st.mem).getD ⟨0, 0, 0, 0⟩
      have h178 := dagNd_168_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (cSnd code)
      have h181 : SubExecNat dagNd_172
          (mkRegsNat np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (cSnd code)) (.cont 1)
          (mkRegsNat np' mem_mp.t mem_mp.w 0 mem_mp.d mem_mp.h 0 0 (cSnd (cSnd code))) :=
        subExecNat_nodeSeqContEsc hdec3a
          (subExecNat_nodeSeqContEsc (subExecNat_nodeSeqNorm h173 h178) (subExecNat_continueTo 3 _))
      have hr181 := h181 [true, false, true,
        false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
      have hmp : cEnumStep st = some ⟨np', cSnd (cSnd code), mem_mp⟩ :=
        (cEnumStep_of_dec_nonAx st _ _ (cDecodeStep_mp htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (cStepCmd_mp_eq (cFst (cSnd code)) st.mem ⟨0, 0, 0, 0⟩))
      rw [hmp]
      exact rmReachesPos_trans hr50 hr181
    | succ a =>
      rw [htag] at hr50
      have hdec3a : SubExecNat dagNd_50
          (mkRegsNat np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_3 _ _ _ _ _ _ _ _ _ _)
      have hdec3b : SubExecNat dagNd_50
          (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (updateReg_mkRegsNat_3 _ _ _ _ _ _ _ _ _ _)
      set mem_ax := (cStepCmd (.ax a (cFst (cSnd (cSnd code))) (cFst (cSnd code))) st.mem).getD ⟨0,
        0, 0, 0⟩
      set rest := cSnd (cSnd (cSnd code))
      have h174 := dagNd_164_runs np' st.mem.t st.mem.w a st.mem.d st.mem.h (cSnd code)
      have hax_gen :=
        cEnumStep_of_dec_ax st a (cFst (cSnd (cSnd code))) (cFst (cSnd code)) rest
        (cDecodeStep_ax htag)
      by_cases had : a = st.mem.d + cFst (cSnd (cSnd code))
      · have h174' : SubExecNat dagNd_164
            (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' (if a = st.mem.h + cFst (cSnd code) then 0
              else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code)))
              mem_ax.w 0 0 0 0 0 rest) := by
          have hex : (if a = st.mem.d + cFst (cSnd (cSnd code)) then (DAGExit.norm : DAGExit)
              else .brk 1) = .norm := ite_eq_left had
          rw [← hex]; exact h174
        have h165 : SubExecNat dagNd_165
            (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' (if a = st.mem.h + cFst (cSnd code) then 0
              else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code)))
              mem_ax.w 0 0 0 0 0 rest) :=
          subExecNat_nodeSeqNorm hdec3b h174'
        set t_mid := if a = st.mem.h + cFst (cSnd code) then 0
          else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code))
        have hmp_ne : ∀ v : ℕ, (0 : ℕ) ≠ cI t_mid v := by intro v; unfold cI; omega
        have h168_raw := dagNd_168_runs np' t_mid mem_ax.w 0 0 rest
        have h168 : SubExecNat dagNd_168
            (mkRegsNat np' t_mid mem_ax.w 0 0 0 0 0 rest) .norm
            (mkRegsNat np' 0 mem_ax.w 0 (cFst rest) 0 0 0 (cSnd rest)) := by
          simpa [cStepCmd, hmp_ne, cUnpair, cFst, cSnd] using h168_raw
        have h179 : SubExecNat dagNd_169
            (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' 0 mem_ax.w 0 (cFst rest) 0 0 0 (cSnd rest)) :=
          subExecNat_nodeSeqNorm h165 h168
        have h181 : SubExecNat dagNd_172
            (mkRegsNat np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (cSnd code)) (.cont 1)
            (mkRegsNat np' 0 mem_ax.w 0 (cFst rest) 0 0 0 (cSnd rest)) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : cEnumStep st = some ⟨np', cSnd rest, ⟨0, mem_ax.w, cFst rest, 0⟩⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181
      · have ht_eq : (if a = st.mem.h + cFst (cSnd code) then 0
            else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code))) =
              mem_ax.t := by
          dsimp only [mem_ax, cStepCmd, Option.getD_some]
          by_cases hah : a = st.mem.h + cFst (cSnd code) <;> simp [had, hah]
        have hmd : mem_ax.d = 0 := rfl
        have hmh : mem_ax.h = 0 := rfl
        have h174' : SubExecNat dagNd_164
            (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) (.brk 1)
            (mkRegsNat np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) := by
          have hex : (if a = st.mem.d + cFst (cSnd (cSnd code)) then (DAGExit.norm : DAGExit)
              else .brk 1) = .brk 1 := ite_eq_right had
          rw [← ht_eq, hmd, hmh, ← hex]; exact h174
        have h179 : SubExecNat dagNd_169
            (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec3b h174')
        have h181 : SubExecNat dagNd_172
            (mkRegsNat np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (cSnd code)) (.cont 1)
            (mkRegsNat np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : cEnumStep st = some ⟨np', rest, mem_ax⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181

private theorem exists_rmSteps_halt {R P : ℕ} {prog : RMProg R P} {s : RMState R P}
    (h : RMHalts prog s) : ∃ m s_h, rmSteps prog m s = some s_h ∧ rmStep prog s_h = none := by
  induction h with
  | @halt a hnone => exact ⟨0, a, rfl, hnone⟩
  | @step a a' hstep _ ih =>
    rcases ih with ⟨m, s_h, hm, hnone⟩
    exact ⟨m + 1, s_h, by simp [rmSteps, hstep, hm], hnone⟩

private theorem rmSteps_split_of_none {R P : ℕ} {prog : RMProg R P} {k m : ℕ}
    {s s' s_h : RMState R P}
    (hk : rmSteps prog k s = some s') (hm : rmSteps prog m s = some s_h)
    (hnone : rmStep prog s_h = none) :
    k ≤ m ∧ rmSteps prog (m - k) s' = some s_h := by
  induction k generalizing m s with
  | zero =>
    simp only [rmSteps, Option.some.injEq] at hk; subst hk
    exact ⟨Nat.zero_le m, by simpa using hm⟩
  | succ k ih =>
    simp only [rmSteps] at hk
    cases hs : rmStep prog s with
    | none => rw [hs] at hk; cases hk
    | some sm =>
      rw [hs] at hk
      cases m with
      | zero =>
        simp only [rmSteps, Option.some.injEq] at hm; subst hm
        rw [hnone] at hs; cases hs
      | succ m' =>
        simp only [rmSteps, hs] at hm
        rcases ih hk hm with ⟨hle, hrem⟩
        exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hrem⟩

private theorem rmHalts_tree_iff_terminates (st : CStore) :
    RMHalts (recordTree.toRMProg id) ⟨⟨21, by decide⟩, storeToRegs st⟩ ↔
      ZfcIndependentTm.TM.Terminates cEnumStep st := by
  constructor
  · intro hrm
    rcases exists_rmSteps_halt hrm with ⟨m, s_h, hm, hnone⟩
    clear hrm
    induction m using Nat.strongRecOn generalizing st with
    | ind m ih =>
      have hsim := cEnumStep_sim_recordProgNat st
      cases hc : cEnumStep st with
      | none => exact ZfcIndependentTm.TM.Terminates.halt hc
      | some st' =>
        rw [hc] at hsim
        rcases hsim with ⟨k, hkpos, hk⟩
        rcases rmSteps_split_of_none hk hm hnone with ⟨hle, hrem⟩
        exact ZfcIndependentTm.TM.Terminates.step hc (ih (m - k) (by omega) st' hrem)
  · intro hterm
    induction hterm with
    | @halt s hnone =>
      have hsim := cEnumStep_sim_recordProgNat s
      rw [hnone] at hsim; exact hsim
    | @step s s' hstep _ ih =>
      have hsim := cEnumStep_sim_recordProgNat s
      rw [hstep] at hsim
      exact rmHalts_of_reachesPos hsim ih

private theorem rmHalts_castProg_iff {R P Q : ℕ} (heq : P = Q)
    (p₁ : RMProg R P) (p₂ : RMProg R Q)
    (hcongr : ∀ pc : Fin P, p₂ (pc.cast heq) =
      match p₁ pc with
      | .halt => .halt
      | .jmp t => .jmp (t.cast heq)
      | .inc r nxt => .inc r (nxt.cast heq)
      | .decNZ r z nz => .decNZ r (z.cast heq) (nz.cast heq))
    (s₀ : RMState R P) :
    RMHalts p₁ s₀ ↔ RMHalts p₂ ⟨s₀.pc.cast heq, s₀.regs⟩ := by
  subst heq
  have hpeq : p₂ = p₁ := by
    funext pc
    have h1 := hcongr pc
    cases hp : p₁ pc <;> simpa [hp] using h1
  rw [hpeq]
  exact Iff.rfl

private theorem recordLogicalProg_cast_nat (pc : Fin recordTree.size) :
    recordLogicalProg (pc.cast recordTree_size) = recordTree.toRMProg id pc := by
  dsimp only [recordLogicalProg]
  have h : (pc.cast recordTree_size).cast recordTree_size.symm = pc := by ext; rfl
  rw [h]

private theorem recordCanonicalState_eq_storeToRegs :
    recordCanonicalState = ⟨(⟨21, by decide⟩ : Fin recordTree.size).cast recordTree_size,
      storeToRegs cInitStore⟩ := by
  cases h : recordCanonicalState with
  | mk pc regs =>
    have hpc : pc = (⟨21, by decide⟩ : Fin recordTree.size).cast recordTree_size := by
      have := congrArg RMState.pc h
      simpa [recordCanonicalState] using this.symm
    have hregs : regs = storeToRegs cInitStore := by
      have := congrArg RMState.regs h
      have h' : regs = fun r => [2, 0, 0, 0, 0, 0, 0, 0, 0].getD r.val 0 := by
        simpa [recordCanonicalState] using this.symm
      rw [h']
      funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
    rw [hpc, hregs]

theorem rmHalts_iff_cEnumHalts :
    RMHalts recordLogicalProg recordCanonicalState ↔ CEnumHalts := by
  rw [recordCanonicalState_eq_storeToRegs]
  have hcast := rmHalts_castProg_iff recordTree_size (recordTree.toRMProg id) recordLogicalProg
    (fun pc => by
      have h1 := recordLogicalProg_cast_nat pc
      rw [h1]
      cases recordTree.toRMProg id pc <;> rfl)
    ⟨⟨21, by decide⟩, storeToRegs cInitStore⟩
  exact hcast.symm.trans (rmHalts_tree_iff_terminates cInitStore)

/-- Main constructive enumerator equivalence (`["propext", "Quot.sound"]`, no `Classical.choice`)**:
the 173-state `zf_173` candidate machine (`third_party/jamesyc_busybeaver/machine.txt`) halts on the
all-blank tape
iff `C_NEQ + G_B2` is inconsistent (`CGB2Inconsistent`). -/
theorem halts_candidate_iff_cGB2Inconsistent :
    Halts candidate ↔ CGB2Inconsistent :=
  halts_candidate_iff_rmHalts.trans (rmHalts_iff_cEnumHalts.trans cEnumHalts_iff_cGB2Inconsistent)

/-- info: 'ConjectureMachines.Zf173.rmHalts_iff_cEnumHalts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rmHalts_iff_cEnumHalts

/-- info: 'ConjectureMachines.Zf173.halts_candidate_iff_cGB2Inconsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms halts_candidate_iff_cGB2Inconsistent

end ConjectureMachines.Zf173
