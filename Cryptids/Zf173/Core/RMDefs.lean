/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine

/-!
# Abstract Unary Minsky Register Machine Definitions (`Cryptids.Zf173.Core.RMDefs`)

Formalizes abstract `R`-register, `P`-instruction Minsky Register Machines (`RMInstr`,
`RMProg`, `RMState`, `rmStep`, `RMHalts`), bypass/permutation equivalences, and standard
unary register bank encoding and list-splitting helpers (`encodeReg`, `encodeRegs`,
`ofFn_split`, `ofFn_updateReg`).
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

/-! ## 1. Abstract Unary Register Machine -/

/-- Instruction of an `R`-register, `P`-instruction Minsky Register Machine. -/
inductive RMInstr (R P : ℕ) : Type
  | inc (k : Fin R) (next : Fin P) : RMInstr R P
  | decNZ (k : Fin R) (zeroNext nzNext : Fin P) : RMInstr R P
  | jmp (target : Fin P) : RMInstr R P
  | halt : RMInstr R P
  deriving DecidableEq, Repr

/-- Register machine program mapping each instruction index `pc : Fin P` to its instruction. -/
abbrev RMProg (R P : ℕ) : Type := Fin P → RMInstr R P

/-- Instantaneous configuration of an `R`-register, `P`-instruction Register Machine. -/
structure RMState (R P : ℕ) : Type where
  pc : Fin P
  regs : Fin R → ℕ

/-- Update register `k` to value `v`. -/
def updateReg {R : ℕ} (regs : Fin R → ℕ) (k : Fin R) (v : ℕ) : Fin R → ℕ :=
  fun i => if i = k then v else regs i

/-- Single deterministic step of `prog` (`none` = halted). -/
def rmStep {R P : ℕ} (prog : RMProg R P) (s : RMState R P) : Option (RMState R P) :=
  match prog s.pc with
  | .halt => none
  | .jmp tgt => some ⟨tgt, s.regs⟩
  | .inc k nxt => some ⟨nxt, updateReg s.regs k (s.regs k + 1)⟩
  | .decNZ k zNxt nzNxt =>
    match s.regs k with
    | 0 => some ⟨zNxt, s.regs⟩
    | r + 1 => some ⟨nzNxt, updateReg s.regs k r⟩

/-- Constructive halting predicate for a register machine starting from `s`. -/
abbrev RMHalts {R P : ℕ} (prog : RMProg R P) (s : RMState R P) : Prop :=
  TM.Terminates (rmStep prog) s

/-- Chunked decidable verifier over `[start, start + count) ⊆ Fin P`. -/
def checkFinRange {P : ℕ} (pred : Fin P → Bool) (start count : ℕ) : Bool :=
  (List.range count).all fun off =>
    if h : start + off < P then pred ⟨start + off, h⟩ else true

theorem checkFinRange_sound {P : ℕ} {pred : Fin P → Bool} {start count : ℕ}
    (h : checkFinRange pred start count = true)
    (i : Fin P) (h1 : start ≤ i.val) (h2 : i.val < start + count) :
    pred i = true := by
  unfold checkFinRange at h
  rw [List.all_eq_true] at h
  have hmem : i.val - start ∈ List.range count := by simp; omega
  have hi := h (i.val - start) hmem
  have heq : start + (i.val - start) = i.val := by omega
  have hlt : start + (i.val - start) < P := by omega
  simp only [hlt, ↓reduceDIte] at hi
  have hfin : (⟨start + (i.val - start), hlt⟩ : Fin P) = i := Fin.ext heq
  rwa [hfin] at hi

/-- Multi-step abstract Register Machine execution. -/
def rmSteps {R P : ℕ} (prog : RMProg R P) : ℕ → RMState R P → Option (RMState R P)
  | 0, s => some s
  | k + 1, s =>
    match rmStep prog s with
    | none => none
    | some s' => rmSteps prog k s'

/-- Decidable state equality for `RMState R P`. -/
def rmStateEq {R P : ℕ} (s₁ s₂ : RMState R P) : Bool :=
  decide (s₁.pc = s₂.pc) && (List.finRange R).all fun r => s₁.regs r == s₂.regs r

theorem eq_of_rmStateEq {R P : ℕ} {s₁ s₂ : RMState R P} (h : rmStateEq s₁ s₂ = true) :
    s₁ = s₂ := by
  rcases s₁ with ⟨pc₁, regs₁⟩
  rcases s₂ with ⟨pc₂, regs₂⟩
  simp only [rmStateEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨rfl, hregs⟩
  congr 1
  funext r
  exact hregs r (List.mem_finRange r)

theorem rmHalts_of_step {R P : ℕ} {prog : RMProg R P} {s₁ s₂ : RMState R P}
    (h : rmStep prog s₁ = some s₂) : RMHalts prog s₁ ↔ RMHalts prog s₂ := by
  constructor
  · intro ht
    cases ht with
    | halt hnone => rw [h] at hnone; cases hnone
    | step hs ht' =>
      rw [h] at hs
      injection hs with heq
      subst heq
      exact ht'
  · intro ht
    exact TM.Terminates.step h ht

theorem rmHalts_of_steps {R P : ℕ} {prog : RMProg R P} :
    ∀ {k : ℕ} {s₁ s₂ : RMState R P},
      rmSteps prog k s₁ = some s₂ → (RMHalts prog s₁ ↔ RMHalts prog s₂)
  | 0, _, _, h => by
    simp only [rmSteps, Option.some.injEq] at h
    subst h
    exact Iff.rfl
  | k + 1, s₁, s₂, h => by
    unfold rmSteps at h
    cases hs : rmStep prog s₁ with
    | none => simp [hs] at h
    | some sm =>
      simp only [hs] at h
      exact (rmHalts_of_step hs).trans (rmHalts_of_steps h)

theorem rmHalts_of_rmStepsEq {R P : ℕ} {prog : RMProg R P} {k : ℕ} {s₁ s₂ : RMState R P}
    (h : ((rmSteps prog k s₁).map (rmStateEq · s₂)).getD false = true) :
    RMHalts prog s₁ ↔ RMHalts prog s₂ := by
  cases hrs : rmSteps prog k s₁ with
  | none => simp [hrs] at h
  | some sm =>
    simp only [hrs, Option.map_some, Option.getD_some] at h
    rw [eq_of_rmStateEq h] at hrs
    exact rmHalts_of_steps hrs

/-- Decidable check that `prog' pc` either matches `prog pc` or shortcuts a `.jmp i` straight
into non-jump `prog i`. -/
def isBypassStep {R P : ℕ} (prog prog' : RMProg R P) (pc : Fin P) : Bool :=
  (prog' pc == prog pc) ||
    match prog pc with
    | .jmp i =>
      match prog i with
      | .jmp _ => false
      | ins => prog' pc == ins
    | _ => false

theorem rmHalts_bypass_iff {R P : ℕ} (prog prog' : RMProg R P)
    (hb : ∀ pc : Fin P, isBypassStep prog prog' pc = true) (s : RMState R P) :
    RMHalts prog s ↔ RMHalts prog' s := by
  have hb' : ∀ pc : Fin P, prog' pc = prog pc ∨
      ∃ i : Fin P, prog pc = .jmp i ∧ prog' pc = prog i ∧ (∀ tgt, prog i ≠ .jmp tgt) := by
    intro pc
    have hpc := hb pc
    unfold isBypassStep at hpc
    simp only [Bool.or_eq_true, beq_iff_eq] at hpc
    rcases hpc with hEq | hJmp
    · exact Or.inl hEq
    · right
      cases hp : prog pc with
      | jmp i =>
        simp only [hp] at hJmp
        cases hi : prog i with
        | jmp tgt => simp [hi] at hJmp
        | inc _ _ =>
          simp only [hi, beq_iff_eq] at hJmp
          exact ⟨i, rfl, hJmp.trans hi.symm, fun _ h => by rw [hi] at h; cases h⟩
        | decNZ _ _ _ =>
          simp only [hi, beq_iff_eq] at hJmp
          exact ⟨i, rfl, hJmp.trans hi.symm, fun _ h => by rw [hi] at h; cases h⟩
        | halt =>
          simp only [hi, beq_iff_eq] at hJmp
          exact ⟨i, rfl, hJmp.trans hi.symm, fun _ h => by rw [hi] at h; cases h⟩
      | inc _ _ => simp [hp] at hJmp
      | decNZ _ _ _ => simp [hp] at hJmp
      | halt => simp [hp] at hJmp
  constructor
  · intro ht
    induction ht with
    | @halt s hnone =>
      rcases hb' s.pc with hEq | ⟨i, hpi, _, _⟩
      · exact TM.Terminates.halt (by simpa [rmStep, hEq] using hnone)
      · simp [rmStep, hpi] at hnone
    | @step s s' hstep _ ih =>
      rcases hb' s.pc with hEq | ⟨i, hpi, hpi', hnj⟩
      · exact TM.Terminates.step (by simpa [rmStep, hEq] using hstep) ih
      · have hs' : s' = ⟨i, s.regs⟩ := by
          simp only [rmStep, hpi, Option.some.injEq] at hstep
          exact hstep.symm
        subst hs'
        have hstep_eq : rmStep prog' s = rmStep prog' ⟨i, s.regs⟩ := by
          rcases hb' i with hEqI | ⟨_, hji, _, _⟩
          · simp [rmStep, hpi', hEqI]
          · exfalso; exact hnj _ hji
        cases ih with
        | halt hnone => exact TM.Terminates.halt (by rw [hstep_eq]; exact hnone)
        | step hst ht' => exact TM.Terminates.step (by rw [hstep_eq]; exact hst) ht'
  · intro ht
    induction ht with
    | @halt s hnone =>
      rcases hb' s.pc with hEq | ⟨i, hpi, hpi', _⟩
      · exact TM.Terminates.halt (by simpa [rmStep, hEq] using hnone)
      · refine TM.Terminates.step (s' := ⟨i, s.regs⟩) (by simp [rmStep, hpi]) ?_
        exact TM.Terminates.halt (by simpa [rmStep, hpi'] using hnone)
    | @step s s' hstep _ ih =>
      rcases hb' s.pc with hEq | ⟨i, hpi, hpi', _⟩
      · exact TM.Terminates.step (by simpa [rmStep, hEq] using hstep) ih
      · refine TM.Terminates.step (s' := ⟨i, s.regs⟩) (by simp [rmStep, hpi]) ?_
        exact TM.Terminates.step (by simpa [rmStep, hpi'] using hstep) ih

/-- Remap register indices of an `RMInstr` under `p : Fin R → Fin R`. -/
def mapRMInstr {R P : ℕ} (p : Fin R → Fin R) : RMInstr R P → RMInstr R P
  | .inc k nxt => .inc (p k) nxt
  | .decNZ k z nz => .decNZ (p k) z nz
  | .jmp tgt => .jmp tgt
  | .halt => .halt

theorem rmHalts_perm_iff {R P : ℕ} (p inv : Fin R → Fin R)
    (hinv1 : (List.finRange R).all (fun r => decide (inv (p r) = r)) = true)
    (hinv2 : (List.finRange R).all (fun r => decide (p (inv r) = r)) = true)
    (prog : RMProg R P) (s : RMState R P) :
    RMHalts (fun pc => mapRMInstr p (prog pc)) ⟨s.pc, fun r => s.regs (inv r)⟩ ↔
      RMHalts prog s := by
  have hp1 : ∀ r, inv (p r) = r := fun r =>
    of_decide_eq_true (List.all_eq_true.mp hinv1 r (List.mem_finRange r))
  have hp2 : ∀ r, p (inv r) = r := fun r =>
    of_decide_eq_true (List.all_eq_true.mp hinv2 r (List.mem_finRange r))
  have hupd : ∀ (regs : Fin R → ℕ) (k : Fin R) (v : ℕ),
      updateReg (fun r => regs (inv r)) (p k) v = fun r => (updateReg regs k v) (inv r) := by
    intro regs k v
    funext r
    simp only [updateReg]
    by_cases hr : r = p k
    · subst hr; simp [hp1]
    · have hne : inv r ≠ k := fun h => hr ((hp2 r).symm.trans (congrArg p h))
      simp [hr, hne]
  have hstep : ∀ st : RMState R P,
      rmStep (fun pc => mapRMInstr p (prog pc)) ⟨st.pc, fun r => st.regs (inv r)⟩ =
        (rmStep prog st).map (fun st' => ⟨st'.pc, fun r => st'.regs (inv r)⟩) := by
    intro st
    unfold rmStep
    cases hpi : prog st.pc with
    | halt => simp [hpi, mapRMInstr]
    | jmp tgt => simp [hpi, mapRMInstr]
    | inc k nxt => simp [hpi, mapRMInstr, hp1, hupd]
    | decNZ k z nz =>
      simp only [hpi, mapRMInstr, hp1]
      cases hval : st.regs k with
      | zero => simp
      | succ r' => simp [hupd]
  constructor
  · intro ht
    have haux : ∀ st' : RMState R P,
        TM.Terminates (rmStep (fun pc => mapRMInstr p (prog pc))) st' →
        ∀ st : RMState R P, st' = ⟨st.pc, fun r => st.regs (inv r)⟩ → RMHalts prog st := by
      intro st' ht'
      induction ht' with
      | @halt st' hnone =>
        intro st hEq
        subst hEq
        rw [hstep] at hnone
        cases hrs : rmStep prog st with
        | none => exact TM.Terminates.halt hrs
        | some _ => simp [hrs] at hnone
      | @step st' s' hst _ ih =>
        intro st hEq
        subst hEq
        rw [hstep] at hst
        cases hrs : rmStep prog st with
        | none => simp [hrs] at hst
        | some stNext =>
          simp only [hrs, Option.map_some, Option.some.injEq] at hst
          exact TM.Terminates.step hrs (ih stNext hst.symm)
    exact haux _ ht s rfl
  · intro ht
    induction ht with
    | @halt st hnone =>
      exact TM.Terminates.halt (by rw [hstep, hnone]; rfl)
    | @step st stNext hrs _ ih =>
      exact TM.Terminates.step (by rw [hstep, hrs]; rfl) ih

theorem rmHalts_congr_prog {R P : ℕ} (prog₁ prog₂ : RMProg R P)
    (heq : ∀ pc : Fin P, prog₁ pc = prog₂ pc) (s : RMState R P) :
    RMHalts prog₁ s ↔ RMHalts prog₂ s := by
  have hfun : prog₁ = prog₂ := funext heq
  subst hfun
  exact Iff.rfl

/-! ## 2. Unary Register Bank Encoding & List Splitting Helpers -/

-- Unary register encoding convention (`encodeReg`, `encodeRegs`) shared with
-- `Cryptids/Semantics/Riemann/Gadgets.lean`.
/-- Unary encoding of a single register `r ↦ 1^{r+1} 0`. -/
def encodeReg (r : ℕ) : List Bool :=
  List.replicate (r + 1) true ++ [false]

/-- Unary encoding of a list of registers. -/
def encodeRegs (rs : List ℕ) : List Bool :=
  rs.flatMap encodeReg

@[simp] theorem encodeRegs_nil : encodeRegs [] = [] := rfl

@[simp] theorem encodeRegs_cons (r : ℕ) (rs : List ℕ) :
    encodeRegs (r :: rs) = encodeReg r ++ encodeRegs rs := rfl

theorem encodeRegs_append (rs₁ rs₂ : List ℕ) :
    encodeRegs (rs₁ ++ rs₂) = encodeRegs rs₁ ++ encodeRegs rs₂ := by
  simp [encodeRegs, List.flatMap_append]


/-- Split `List.ofFn regs` at index `k : Fin R` into `(pre, regs k, post)`. -/
def regPrefix {R : ℕ} (regs : Fin R → ℕ) (k : Fin R) : List ℕ :=
  (List.ofFn regs).take k.val

def regSuffix {R : ℕ} (regs : Fin R → ℕ) (k : Fin R) : List ℕ :=
  (List.ofFn regs).drop (k.val + 1)

theorem regPrefix_length {R : ℕ} (regs : Fin R → ℕ) (k : Fin R) :
    (regPrefix regs k).length = k.val := by
  simp [regPrefix, Nat.min_eq_left (Nat.le_of_lt k.isLt)]

theorem ofFn_split {R : ℕ} (regs : Fin R → ℕ) (k : Fin R) :
    List.ofFn regs = regPrefix regs k ++ regs k :: regSuffix regs k := by
  have hk : k.val < (List.ofFn regs).length := by simp [k.isLt]
  have hget : (List.ofFn regs)[k.val]'hk = regs k := by simp
  have htd := (List.take_append_drop k.val (List.ofFn regs)).symm
  rw [List.drop_eq_getElem_cons hk, hget] at htd
  exact htd

theorem ofFn_updateReg {R : ℕ} (regs : Fin R → ℕ) (k : Fin R) (v : ℕ) :
    List.ofFn (updateReg regs k v) = regPrefix regs k ++ v :: regSuffix regs k := by
  have hlen : (List.ofFn (updateReg regs k v)).length =
      (regPrefix regs k ++ v :: regSuffix regs k).length := by
    simp [regPrefix, regSuffix]
    omega
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hiR : i < R := by simpa using hi₁
  rw [List.getElem_ofFn]
  unfold updateReg
  have hpre : (regPrefix regs k).length = k.val := regPrefix_length regs k
  by_cases hlt : i < k.val
  · have hne : (⟨i, hiR⟩ : Fin R) ≠ k := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceIte]
    rw [List.getElem_append_left (by omega)]
    simp [regPrefix]
  · by_cases heq : i = k.val
    · have hfk : (⟨i, hiR⟩ : Fin R) = k := Fin.ext heq
      simp only [hfk, ↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      have h0 : i - (regPrefix regs k).length = 0 := by omega
      simp [h0]
    · have hne : (⟨i, hiR⟩ : Fin R) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      have hpos : i - (regPrefix regs k).length = (i - k.val - 1) + 1 := by omega
      simp only [hpos, List.getElem_cons_succ, regSuffix, List.getElem_drop, List.getElem_ofFn]
      congr 1
      exact Fin.ext (by dsimp; omega)

end ZfcIndependentTm.VMCorrectness
