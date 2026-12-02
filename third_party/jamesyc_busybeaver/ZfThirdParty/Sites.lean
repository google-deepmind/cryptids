/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/ProofSources/ZF192/Machine/Decoder/Sites.lean` in James Chang's
MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.google.md`.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.FrameLayout
public import ZfThirdParty.RegisterProtocol
public import ZfThirdParty.Window
public import ZfThirdParty.Traversal

/-!
# Parametric Site Verification & Constructive Simulation (`ZfThirdParty.Sites`)

Parametric generalization of James Chang's `ZF192` decoder site checkers (`atGate`,
`atRoot`, `resumeGate`, `runReturn`, `frameIs`, `backTo`, `checkTreeSite`,
`checkLiveSiteRange`) and constructive bidirectional simulation theorem
(`LeftShiftArithHW.haltsFrom_iff_terminates_live`).
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

namespace LeftShiftArithHW

/-- Stop predicate: left edge of window (`wl = []`). -/
def atGate {N : ℕ} (_ : Fin N) (wl : List Bool) : Bool := wl.isEmpty

/-- Stop predicate: root cell (`q = hw.root ∧ wl.length = hw.winWidth`). -/
def atRoot {N R : ℕ} (hw : LeftShiftArithHW N R) (q : Fin N) (wl : List Bool) : Bool :=
  decide (q = hw.root) && (wl.length == hw.winWidth)

/-- Fast gate-resumer (short-circuits padding `true`s when `M.trans q true = go true .L q`). -/
def resumeGate {N : ℕ} (M : TM N) :
    ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool)
  | f, q, left, true :: right =>
    if left.length < f && left.all id && (M.trans q true == Transition.go true .L q) then
      some (q, [], left ++ true :: right)
    else twRun M atGate f q left (true :: right)
  | f, q, left, right => twRun M atGate f q left right

private theorem all_id_eq_replicate {bs : List Bool} (h : bs.all id = true) :
    bs = List.replicate bs.length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at h
    rcases h with ⟨rfl, hbs⟩
    rw [List.length_cons, List.replicate_succ, ← ih hbs]

theorem resumeGate_eq {N : ℕ} (M : TM N) : resumeGate M = twRun M atGate := by
  funext f q left right
  cases right with
  | nil => rfl
  | cons bit right =>
    cases bit with
    | false => rfl
    | true =>
      unfold resumeGate
      dsimp only
      by_cases h : (left.length < f && left.all id && (M.trans q true == Transition.go true .L q)) =
        true
      · rw [ite_eq_left h]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with ⟨⟨hlen, hall⟩, hrow⟩
        have hf : left.length + (f - left.length - 1) + 1 = f := by omega
        have run := twRun_leftPadding M q hrow left.length (f - left.length - 1) right
        rw [hf, List.replicate_succ', List.append_assoc, ← all_id_eq_replicate hall] at run
        exact run.symm
      · rw [ite_eq_right h]

/-- Fast arithmetic return runner (short-circuits leading `true` padding via `twRun_rightPadding`).
Guard `q ≠ hw.root` guarantees soundness even under closed-partition state merging. -/
def runReturn {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (q : Fin N) (wl wr : List Bool) : Option (Fin N × List Bool × List Bool) :=
  let pad := wr.takeWhile id
  if !decide (q = hw.root) && (M.trans q true == Transition.go true .R q) && (pad.length ≤ f) then
    twRun M hw.atRoot (f - pad.length) q (pad ++ wl) (wr.dropWhile id)
  else twRun M hw.atRoot f q wl wr

private theorem all_takeWhile_id (xs : List Bool) : (xs.takeWhile id).all id = true := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true => simp [List.takeWhile, ih]

private theorem takeWhile_append_dropWhile_id (xs : List Bool) :
    xs.takeWhile id ++ xs.dropWhile id = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true => simp [List.takeWhile, List.dropWhile, ih]

theorem runReturn_eq {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (q : Fin N) (wl wr : List Bool) :
    hw.runReturn M f q wl wr = twRun M hw.atRoot f q wl wr := by
  unfold runReturn
  dsimp only
  by_cases h : (!decide (q = hw.root) && (M.trans q true == Transition.go true .R q) &&
      ((wr.takeWhile id).length ≤ f)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨hne, hrow⟩, hle⟩
    have hlive : ∀ l, hw.atRoot q l = false := by
      intro l
      simp [atRoot, hne]
    have run := twRun_rightPadding M q hrow hw.atRoot hlive
      (wr.takeWhile id).length (f - (wr.takeWhile id).length) wl (wr.dropWhile id)
    rw [Nat.add_sub_of_le hle, ← all_id_eq_replicate (all_takeWhile_id wr),
      takeWhile_append_dropWhile_id] at run
    exact run.symm
  · rw [ite_eq_right h]

/-- Decidable check that `(wl, wr)` matches the canonical root window for `tgt : Fin P`. -/
def frameIs {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (tgt : Fin P) (wl wr : List Bool) : Bool :=
  (wl == treeWinL hw.winWidth (sitePath tgt)) && (wr == treeWinR hw.homeGuard (sitePath tgt))

/-- Decidable check for the return corridor from window cell 1 (`[true]`, `rest`) back to `tgt`. -/
def backTo {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (sitePath : Fin P → List Bool) (q : Fin N) (wr : List Bool) (tgt : Fin P) : Bool :=
  match wr with
  | true :: rest =>
    match hw.runReturn M f q [true] rest with
    | some (_, wl', wr') => hw.frameIs sitePath tgt wl' wr'
    | none => false
  | _ => false

/-- Decidable check verifying one site `pc : Fin P` of `prog : RMProg R P`. -/
def checkTreeSite {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (prog : RMProg R P) (sitePath : Fin P → List Bool) (pc : Fin P) : Bool :=
  let p := sitePath pc
  match prog pc with
  | .inc r nxt =>
    match hw.runAddress M atGate (resumeGate M) f p with
    | some (q, _, wr) =>
      decide (q = hw.chainI (r.val + 2)) && hw.backTo M f sitePath hw.readSuccess wr nxt
    | none => false
  | .decNZ r zNxt nzNxt =>
    match hw.runAddress M atGate (resumeGate M) f p with
    | some (q, _, wr) =>
      decide (q = hw.chainD (r.val + 2)) &&
      hw.backTo M f sitePath hw.readZero wr zNxt &&
      hw.backTo M f sitePath hw.readSuccess wr nzNxt
    | none => false
  | .jmp tgt =>
    match hw.runAddress M hw.atRoot (twRun M hw.atRoot) f p with
    | some (_, wl', wr') => hw.frameIs sitePath tgt wl' wr'
    | none => false
  | .halt =>
    twRunHalt M f hw.root (treeWinL hw.winWidth p) (treeWinR hw.homeGuard p)

/-- Decidable check verifying a contiguous range `[start, start + count)` of sites (for fast
chunked pure-kernel `decide`!). -/
def checkSiteRange {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (prog : RMProg R P) (sitePath : Fin P → List Bool) (start count : ℕ) : Bool :=
  (List.range count).all fun off =>
    if h : start + off < P then hw.checkTreeSite M f prog sitePath ⟨start + off, h⟩ else true

theorem checkSiteRange_sound {N R P : ℕ} {M : TM N} {hw : LeftShiftArithHW N R} {f : ℕ}
    {prog : RMProg R P} {sitePath : Fin P → List Bool} {start count : ℕ}
    (h : hw.checkSiteRange M f prog sitePath start count = true)
    (i : Fin P) (h1 : start ≤ i.val) (h2 : i.val < start + count) :
    hw.checkTreeSite M f prog sitePath i = true := by
  unfold checkSiteRange at h
  rw [List.all_eq_true] at h
  have hmem : i.val - start ∈ List.range count := by simp; omega
  have hi := h (i.val - start) hmem
  have heq : start + (i.val - start) = i.val := by omega
  have hlt : start + (i.val - start) < P := by omega
  simp only [hlt, ↓reduceDIte] at hi
  have hfin : (⟨start + (i.val - start), hlt⟩ : Fin P) = i := Fin.ext heq
  rwa [hfin] at hi

/-- Decidable check that all successor PCs of `prog pc` stay inside the `live` set. -/
def liveSuccsOk {R P : ℕ} (prog : RMProg R P) (live : Fin P → Bool) (pc : Fin P) : Bool :=
  match prog pc with
  | .inc _ nxt => live nxt
  | .decNZ _ zNxt nzNxt => live zNxt && live nzNxt
  | .jmp tgt => live tgt
  | .halt => true

/-- Combined live-closure + window-decoder check for one site `pc : Fin P` (skips dead sites!). -/
def checkLiveSite {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool) (pc : Fin P) : Bool :=
  if live pc then liveSuccsOk prog live pc && hw.checkTreeSite M f prog sitePath pc else true

/-- Chunked decidable verifier for `checkLiveSite` over `[start, start + count)`. -/
def checkLiveSiteRange {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (start count : ℕ) : Bool :=
  (List.range count).all fun off =>
    if h : start + off < P then hw.checkLiveSite M f prog sitePath live ⟨start + off, h⟩ else true

theorem checkLiveSiteRange_sound {N R P : ℕ} {M : TM N} {hw : LeftShiftArithHW N R} {f : ℕ}
    {prog : RMProg R P} {sitePath : Fin P → List Bool} {live : Fin P → Bool} {start count : ℕ}
    (h : hw.checkLiveSiteRange M f prog sitePath live start count = true)
    (i : Fin P) (h1 : start ≤ i.val) (h2 : i.val < start + count) :
    hw.checkLiveSite M f prog sitePath live i = true := by
  unfold checkLiveSiteRange at h
  rw [List.all_eq_true] at h
  have hmem : i.val - start ∈ List.range count := by simp; omega
  have hi := h (i.val - start) hmem
  have heq : start + (i.val - start) = i.val := by omega
  have hlt : start + (i.val - start) < P := by omega
  simp only [hlt, ↓reduceDIte] at hi
  have hfin : (⟨start + (i.val - start), hlt⟩ : Fin P) = i := Fin.ext heq
  rwa [hfin] at hi

/-- Canonical Zipper frame configuration for `LeftShiftArithHW`. -/
def frameZConfig {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool) (pc : Fin P) (regs : Fin R → ℕ) (n : ℕ) : ZConfig N :=
  ⟨some hw.root, base,
    ⟨treeWinL hw.winWidth (sitePath pc) ++ List.replicate n true ++
        [false, false] ++ fileN (List.ofFn regs) [],
      !((sitePath pc).headD false),
      hw.homeGuard ++ ρ⟩⟩

/-- Canonical `Config N` representation relation (existentially quantifying padding `n`). -/
def Rep {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool) (s : RMState R P) (c : Config N) : Prop :=
  ∃ n : ℕ, c = (hw.frameZConfig sitePath base ρ s.pc s.regs n).toConfig

/-- Live-site-restricted representation relation (`live s.pc = true ∧ Rep`). -/
def RepLive {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (live : Fin P → Bool) (base : ℤ) (ρ : List Bool) (s : RMState R P) (c : Config N) : Prop :=
  live s.pc = true ∧ hw.Rep sitePath base ρ s c

/-- Live-site constructive contextual DAG VM simulation equivalence (no `Classical.choice`, no
`native_decide`, no `sorry`): checks only sites in a closed `live` set containing `s.pc`, so
unreachable DAG leaves whose decoder rows are don't-care (and merged under closed-partition / SAT
state merging) do not need to be verified. -/
theorem haltsFrom_iff_terminates_live {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (base : ℤ) (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s : RMState R P) (hstart : live s.pc = true) (n₀ : ℕ) :
    M.HaltsFrom (hw.frameZConfig sitePath base ρ s.pc s.regs n₀).toConfig ↔ RMHalts prog s := by
  -- 1. Extract chain & core transition equations from `hhw`
  have hparts : hw.checkChains M = true ∧ hw.checkCore M = true := by
    unfold checkArithHW at hhw
    simp only [Bool.and_eq_true] at hhw
    exact hhw
  rcases hparts with ⟨hCh, hCo⟩
  have hCh' :
      hw.chainI 0 = hw.copy0 ∧ hw.chainD 0 = hw.delBegin ∧
      (∀ j, 1 ≤ j → j ≤ R + 1 →
        M.trans (hw.chainI j) false = Transition.go false .L (hw.chainI (j - 1)) ∧
        M.trans (hw.chainI j) true = Transition.go true .L (hw.chainI j) ∧
        M.trans (hw.chainD j) false = Transition.go false .L (hw.chainD (j - 1)) ∧
        M.trans (hw.chainD j) true = Transition.go true .L (hw.chainD j)) := by
    unfold checkChains at hCh
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hCh
    refine ⟨hCh.1.1, hCh.1.2, fun j hj1 hj2 => ?_⟩
    have h := hCh.2 (j - 1) (by omega)
    have hj : j - 1 + 1 = j := by omega
    rw [hj] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  rcases hCh' with ⟨hchI0, hchD0, hchStep⟩
  unfold checkCore at hCo
  simp only [Bool.and_eq_true, beq_iff_eq] at hCo
  rcases hCo with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcopy0_0, hcopy0_1⟩, hcopy1_0⟩, hcopy1_1⟩,
    hdelB0⟩, hdelB1⟩, hdelT0⟩, hdelT1⟩, hgate0⟩, hgate1⟩,
    hretS0⟩, hretS1⟩, hretZ0⟩, hretZ1⟩, hreadS1⟩, hreadZ1⟩
  -- 2. Apply constructive `TM.haltsFrom_iff_terminates`!
  refine TM.haltsFrom_iff_terminates M (rmStep prog) (hw.RepLive sitePath live base ρ)
    ?_ ?_ ?_ ⟨hstart, n₀, rfl⟩
  · -- `hnohalt`
    rintro st c ⟨_, n, rfl⟩
    simp [frameZConfig, ZConfig.toConfig, Config.IsHalted]
  · -- `hhalt`
    rintro st c ⟨hlive, n, rfl⟩ hnone
    unfold rmStep at hnone
    cases hprog : prog st.pc with
    | inc _ _ => simp [hprog] at hnone
    | decNZ k _ _ =>
      simp only [hprog] at hnone
      cases hrk : st.regs k <;> simp [hrk] at hnone
    | jmp _ => simp [hprog] at hnone
    | halt =>
      have hls := hsites st.pc
      simp only [checkLiveSite, hlive, ↓reduceIte, Bool.and_eq_true] at hls
      have hsc := hls.2
      unfold checkTreeSite at hsc
      simp only [hprog] at hsc
      rw [TM.haltsFrom_toConfig_iff]
      have hH := twRunHalt_sound M hw.winWidth base
        (List.replicate n true ++ [false, false] ++ fileN (List.ofFn st.regs) []) ρ f hsc
      have hlenW : (treeWinL hw.winWidth (sitePath st.pc)).length = hw.winWidth :=
        treeWinL_length hw.winWidth (sitePath st.pc)
      simpa [frameZConfig, hlenW, List.append_assoc] using hH
  · -- `hsim`
    rintro st st' c ⟨hlive, n, rfl⟩ hstep
    unfold rmStep at hstep
    have hls := hsites st.pc
    simp only [checkLiveSite, hlive, ↓reduceIte, Bool.and_eq_true] at hls
    rcases hls with ⟨hsucc, hsc⟩
    unfold checkTreeSite at hsc
    let Lout := List.replicate n true ++ [false, false] ++ fileN (List.ofFn st.regs) []
    have hlenW : (treeWinL hw.winWidth (sitePath st.pc)).length = hw.winWidth :=
      treeWinL_length hw.winWidth (sitePath st.pc)
    cases hprog : prog st.pc with
    | halt => simp [hprog] at hstep
    | jmp tgt =>
      simp only [hprog, Option.some.injEq] at hstep
      subst hstep
      simp only [hprog] at hsc
      rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath st.pc)] at hsc
      cases hrun : twRun1 M hw.atRoot f hw.root
          (treeWinL hw.winWidth (sitePath st.pc)) (treeWinR hw.homeGuard (sitePath st.pc)) with
      | none => simp [hrun] at hsc
      | some res =>
        rcases res with ⟨qOut, wl', wr'⟩
        simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
        rcases hsc with ⟨hwl', hwr'⟩
        -- Notice `twRun1` stopped at `atRoot`, so `qOut = hw.root`!
        have hqOut : qOut = hw.root := by
          have hstop_at : ∀ f0 q0 wl0 wr0, twRun M hw.atRoot f0 q0 wl0 wr0 = some (qOut, wl', wr') →
              hw.atRoot qOut wl' = true := by
            intro f0
            induction f0 with
            | zero => intro _ _ _ h; simp [twRun] at h
            | succ f0 ih =>
              intro q0 wl0 wr0 h
              unfold twRun at h
              split at h
              · rename_i hs
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                exact hs
              · cases hst0 : twStep M q0 wl0 wr0 with
                | none => simp [hst0] at h
                | some res0 =>
                  rcases res0 with ⟨oq, w1, r1⟩
                  cases oq with
                  | none => simp [hst0] at h
                  | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
          unfold twRun1 at hrun
          cases hst0 : twStep M hw.root (treeWinL hw.winWidth (sitePath st.pc))
              (treeWinR hw.homeGuard (sitePath st.pc)) with
          | none => simp [hst0] at hrun
          | some res0 =>
            rcases res0 with ⟨oq, w1, r1⟩
            cases oq with
            | none => simp [hst0] at hrun
            | some q1 =>
              simp only [hst0] at hrun
              have hat := hstop_at f q1 w1 r1 hrun
              simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
              exact hat.1
        subst hqOut; subst hwl'; subst hwr'
        rcases twRun1_sound M hw.winWidth base Lout ρ hw.atRoot f hrun with ⟨k, hkpos, hzk⟩
        have hlenT : (treeWinL hw.winWidth (sitePath tgt)).length = hw.winWidth :=
          treeWinL_length hw.winWidth (sitePath tgt)
        refine ⟨k, hkpos, by simpa [liveSuccsOk, hprog] using hsucc, n, ?_⟩
        rw [← TM.zsteps_toConfig]
        congr 1
        simpa [frameZConfig, Lout, hlenW, hlenT, List.append_assoc] using hzk
    | inc kReg nxt =>
      simp only [hprog, Option.some.injEq] at hstep
      subst hstep
      simp only [hprog] at hsc
      rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath st.pc)] at hsc
      cases hrunG : twRun1 M atGate f hw.root
          (treeWinL hw.winWidth (sitePath st.pc)) (treeWinR hw.homeGuard (sitePath st.pc)) with
      | none => simp [hrunG] at hsc
      | some resG =>
        rcases resG with ⟨qG, wlG, wrG⟩
        simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
        rcases hsc with ⟨hqG, hback⟩
        subst hqG
        -- `atGate` implies `wlG = []`!
        have hwlG : wlG = [] := by
          have hstop_at : ∀ f0 q0 wl0 wr0,
            twRun M atGate f0 q0 wl0 wr0 = some (hw.chainI (kReg.val + 2), wlG, wrG) →
              atGate (hw.chainI (kReg.val + 2)) wlG = true := by
            intro f0
            induction f0 with
            | zero => intro _ _ _ h; simp [twRun] at h
            | succ f0 ih =>
              intro q0 wl0 wr0 h
              unfold twRun at h
              split at h
              · rename_i hs
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, _⟩
                exact hs
              · cases hst0 : twStep M q0 wl0 wr0 with
                | none => simp [hst0] at h
                | some res0 =>
                  rcases res0 with ⟨oq, w1, r1⟩
                  cases oq with
                  | none => simp [hst0] at h
                  | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
          unfold twRun1 at hrunG
          cases hst0 : twStep M hw.root (treeWinL hw.winWidth (sitePath st.pc))
              (treeWinR hw.homeGuard (sitePath st.pc)) with
          | none => simp [hst0] at hrunG
          | some res0 =>
            rcases res0 with ⟨oq, w1, r1⟩
            cases oq with
            | none => simp [hst0] at hrunG
            | some q1 =>
              simp only [hst0] at hrunG
              have hat := hstop_at f q1 w1 r1 hrunG
              simpa [atGate, List.isEmpty_iff] using hat
        subst hwlG
        -- Unpack `backTo`: `wrG = true :: rest` and `twRun M hw.atRoot f hw.readSuccess [true]
        -- rest` reaches `nxt`!
        unfold backTo at hback
        cases wrG with
        | nil => simp at hback
        | cons bG rest =>
          cases bG with
          | false => simp at hback
          | true =>
            dsimp only at hback
            rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hback
            cases hrunR : twRun M hw.atRoot f hw.readSuccess [true] rest with
            | none => simp [hrunR] at hback
            | some resR =>
              rcases resR with ⟨qR, wlR, wrR⟩
              simp only [hrunR, frameIs, Bool.and_eq_true, beq_iff_eq] at hback
              rcases hback with ⟨hwlR, hwrR⟩
              have hqR : qR = hw.root := by
                have hstop_at : ∀ f0 q0 wl0 wr0, twRun M hw.atRoot f0 q0 wl0 wr0 = some (qR, wlR,
                  wrR) →
                    hw.atRoot qR wlR = true := by
                  intro f0
                  induction f0 with
                  | zero => intro _ _ _ h; simp [twRun] at h
                  | succ f0 ih =>
                    intro q0 wl0 wr0 h
                    unfold twRun at h
                    split at h
                    · rename_i hs
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      exact hs
                    · cases hst0 : twStep M q0 wl0 wr0 with
                      | none => simp [hst0] at h
                      | some res0 =>
                        rcases res0 with ⟨oq, w1, r1⟩
                        cases oq with
                        | none => simp [hst0] at h
                        | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
                have hat := hstop_at f hw.readSuccess [true] rest hrunR
                simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
                exact hat.1
              subst hqR; subst hwlR; subst hwrR
              -- Notice `rest` must be non-empty (`rest = cRest :: rsRest`) because `wrR = treeWinR
              -- ...` is non-empty!
              cases hrest_eq : rest with
              | nil =>
                cases f with
                | zero => simp [twRun] at hrunR
                | succ f' =>
                  rw [hrest_eq] at hrunR
                  unfold twRun at hrunR
                  split at hrunR
                  · simp [treeWinR] at hrunR
                  · simp [twStep] at hrunR
              | cons cRest rsRest =>
                rw [hrest_eq] at hrunG hrunR
                -- Step A: window walk from root to left edge `wl = []` in `chainI (kReg + 2)`
                rcases twRun1_sound M hw.winWidth base Lout ρ atGate f hrunG with ⟨kG, hkGpos, hzG⟩
                -- Split registers at `kReg`
                let pre := regPrefix st.regs kReg
                let post := regSuffix st.regs kReg
                let v := st.regs kReg
                have hpre_len : pre.length = kReg.val := regPrefix_length st.regs kReg
                have hsplit := ofFn_split st.regs kReg
                have hupd := ofFn_updateReg st.regs kReg (v + 1)
                have hfile_split :
                    fileN (List.ofFn st.regs) [] =
                      fileN pre (true :: (List.replicate v true ++ false :: fileN post [])) := by
                  rw [hsplit, fileN_append, fileN_cons, List.replicate_succ, List.cons_append]
                -- Step B1: `chainI (kReg + 2)` scans left across `n + 1` `true`s (`cell 0` + `1^n`)
                -- onto `0_g1`
                have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
                have hchI_top1 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.1
                have hchI_top0 := (hchStep (kReg.val + 2) (by omega) hk_bound).1
                have hB1 :=
                  TM.zsteps_scanLeft_replicate M (hw.chainI (kReg.val + 2)) true true (n + 1)
                  (cRest :: rsRest ++ ρ) (false :: fileN (List.ofFn st.regs) []) false
                  (base - (hw.winWidth : ℤ)) hchI_top1
                -- Step B2: cross `0_g1` (`chainI (kReg + 2) -> chainI (kReg + 1)`)
                have hB2 :
                    M.zstep ⟨some (hw.chainI (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                      ⟨false :: fileN (List.ofFn st.regs) [], false,
                        List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                    ⟨some (hw.chainI (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                      ⟨fileN pre (true :: (List.replicate v true ++ false :: fileN post [])), false,
                        false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                  rw [hfile_split]
                  simp only [TM.zstep, hchI_top0, Zipper.step, Zipper.write, Zipper.move,
                    Zipper.moveLeft,
                    List.headD_cons, List.tail_cons, Dir.delta]
                  have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                  rw [hsub]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
                -- Step B3: `zsteps_chainScan` crosses `0_g2` and `pre` to land in `copy0` on first
                -- `1` of `v`!
                rcases zsteps_chainScan M hw.chainI (R + 1)
                    (fun j h1 h2 => (hchStep j h1 h2).1) (fun j h1 h2 => (hchStep j h1 h2).2.1)
                    pre (by omega) (List.replicate v true ++ false :: fileN post [])
                    (false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))) true
                    (base - hw.winWidth - (n + 1 : ℕ) - 1) with ⟨kCh, _, hB3⟩
                rw [hchI0] at hB3
                -- Step C1: `copy0` scans left `v + 1` `true`s and crosses separator `false` into
                -- `copy1`!
                have hC1a := TM.zsteps_scanLeft_replicate M hw.copy0 true true (v + 1)
                  ((fileN pre []).reverse ++ false :: false :: (List.replicate (n + 1) true ++
                    (cRest :: rsRest ++ ρ)))
                  (fileN post []) false
                  (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length) hcopy0_1
                have hC1b :
                    M.zstep ⟨some hw.copy0,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length -
                        (v + 1 : ℕ),
                      ⟨fileN post [], false,
                        List.replicate (v + 1) true ++
                          ((fileN pre []).reverse ++
                            false :: false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++
                            ρ)))⟩⟩ =
                    ⟨some hw.copy1,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length -
                        (v + 1 : ℕ) - 1,
                      ⟨(fileN post []).tail, (fileN post []).headD false,
                        true :: ((List.replicate (v + 1) true ++ (fileN pre []).reverse) ++
                          false :: false :: true :: (List.replicate n true ++ (cRest :: rsRest ++
                            ρ)))⟩⟩ := by
                  simp only [TM.zstep, hcopy0_0, Zipper.step, Zipper.write, Zipper.move,
                    Zipper.moveLeft,
                    Dir.delta, List.replicate_succ, List.cons_append, List.append_assoc]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
                -- Step C2: `zsteps_copyShiftAndReturn` shifts `post` left and bubbles back to
                -- `readSuccess`!
                have hsafe_inc : SafeRight (List.replicate (v + 1) true ++
                  (fileN pre []).reverse) :=
                  .prepend_replicate_true (v + 1) (.fileN_reverse pre)
                rcases zsteps_copyShiftAndReturn M hw.copy0 hw.copy1 hw.delTest hw.retS hw.gateArith
                  hw.readSuccess
                    hcopy0_0 hcopy0_1 hcopy1_0 hcopy1_1 hdelT1 hretS0 hretS1 hgate0 hgate1
                    post hsafe_inc (List.replicate n true ++ (cRest :: rsRest ++ ρ)) true
                    (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length -
                      (v + 1 : ℕ) - 1) with
                  ⟨kCS, _, hC2⟩
                -- Step D: `readSuccess` scans right across `n + 1` `true`s to cell 1 of window (`wl
                -- = [true]`)!
                have hnew_file :
                    (List.replicate (v + 1) true ++ (fileN pre []).reverse).reverse ++ [true,
                      false] ++ fileN post [] =
                      fileN (List.ofFn (updateReg st.regs kReg (v + 1))) [] := by
                  rw [hupd, fileN_append, fileN_cons,
                    fileN_eq_append (regPrefix st.regs kReg)
                      (List.replicate (v + 1 + 1) true ++
                        false :: fileN (regSuffix st.regs kReg) []),
                    List.replicate_succ' (n := v + 1)]
                  dsimp only [pre, post]
                  simp
                have hD := TM.zsteps_scanRight_replicate M hw.readSuccess true true (n + 1)
                  (true :: false :: false :: fileN (List.ofFn (updateReg st.regs kReg (v + 1))) [])
                  (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadS1
                -- Step E: window return from `[true]` to `nxt` root with new padding `n + 1`!
                let Lout' := List.replicate (n + 1) true ++ [false, false] ++
                  fileN (List.ofFn (updateReg st.regs kReg (v + 1))) []
                rcases twRun_sound M hw.winWidth base Lout' ρ hw.atRoot f hrunR with ⟨kR, hE⟩
                -- Chain A + B1 + B2 + B3 + C1a + C1b + C2 + D + E!
                refine ⟨kG + ((n + 1) + (1 + (kCh + ((v + 1) + (1 + (kCS + ((n + 1) + kR))))))),
                  by omega, by simpa [liveSuccsOk, hprog] using hsucc, n + 1, ?_⟩
                rw [TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add,
                  TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add]
                rw [← TM.zsteps_toConfig]
                have hzG' : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                    ⟨some (hw.chainI (kReg.val + 2)), base - (hw.winWidth : ℤ),
                      Zipper.withLeftPrefix (cRest :: rsRest ++
                        ρ) (List.replicate (n + 1) true) false
                        (false :: fileN (List.ofFn st.regs) [])⟩ := by
                  have hzG0 : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                      ⟨some (hw.chainI (kReg.val + 2)), base + (0 : ℤ) - (hw.winWidth : ℤ),
                        ⟨Lout, true, cRest :: (rsRest ++ ρ)⟩⟩ := by
                    simpa [frameZConfig, Lout, hlenW, List.append_assoc] using hzG
                  rw [hzG0]
                  exact ZConfig.ext rfl (by dsimp only; omega)
                    (by
                      simp [Lout, List.replicate_succ, Zipper.withLeftPrefix_cons,
                        List.append_assoc])
                rw [hzG', ← TM.zsteps_toConfig, hB1, ← TM.zsteps_toConfig, TM.zsteps_one, hB2,
                  ← TM.zsteps_toConfig, hB3]
                have hC1_rew :
                    (⟨some hw.copy0,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length,
                      ⟨List.replicate v true ++ false :: fileN post [], true,
                        (fileN pre []).reverse ++ false :: false :: (List.replicate (n + 1) true ++
                          (cRest :: rsRest ++ ρ))⟩⟩ : ZConfig N) =
                    ⟨some hw.copy0,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length,
                      Zipper.withLeftPrefix
                        ((fileN pre []).reverse ++ false :: false :: (List.replicate (n + 1) true ++
                          (cRest :: rsRest ++ ρ)))
                        (List.replicate (v + 1) true) false (fileN post [])⟩ := by
                  simp [List.replicate_succ, Zipper.withLeftPrefix_cons]
                rw [hC1_rew, ← TM.zsteps_toConfig, hC1a, ← TM.zsteps_toConfig, TM.zsteps_one, hC1b,
                  ← TM.zsteps_toConfig, hC2]
                have hC2_to_D :
                    (⟨some hw.readSuccess,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length -
                        (v + 1 : ℕ) - 1 +
                        ((List.replicate (v + 1) true ++ (fileN pre []).reverse).length : ℤ) + 4,
                      ⟨true :: false :: false ::
                        ((List.replicate (v + 1) true ++ (fileN pre []).reverse).reverse ++ [true,
                          false] ++ fileN post []),
                        true, List.replicate n true ++ (cRest :: rsRest ++ ρ)⟩⟩ : ZConfig N) =
                    ⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ),
                      Zipper.withRightPrefix
                        (true :: false :: false :: fileN (List.ofFn (updateReg st.regs kReg (v +
                          1))) [])
                        (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                  refine ZConfig.ext rfl ?_
                    (by rw [hnew_file]; simp [List.replicate_succ, Zipper.withRightPrefix_cons])
                  dsimp only
                  simp only [List.length_append, List.length_replicate, List.length_reverse]
                  omega
                rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
                have hD_to_E :
                    (⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                      ⟨List.replicate (n + 1) true ++ (true :: false :: false ::
                          fileN (List.ofFn (updateReg st.regs kReg (v + 1))) []),
                        cRest, rsRest ++ ρ⟩⟩ : ZConfig N) =
                    ⟨some hw.readSuccess,
                      base + (([true] : List Bool).length : ℤ) - (hw.winWidth : ℤ),
                      ⟨[true] ++ Lout', cRest, rsRest ++ ρ⟩⟩ := by
                  refine ZConfig.ext rfl (by dsimp only; simp; omega) (Zipper.ext ?_ rfl rfl)
                  dsimp only [Lout']
                  have h1 : List.replicate (n + 1) true ++
                    [true] = true :: List.replicate (n + 1) true := by
                    rw [← List.replicate_succ', List.replicate_succ]
                  calc List.replicate (n + 1) true ++
                    (true :: false :: false :: fileN (List.ofFn (updateReg st.regs kReg (v +
                    1))) [])
                      = (List.replicate (n + 1) true ++ [true]) ++ ([false,
                        false] ++ fileN (List.ofFn (updateReg st.regs kReg (v + 1))) []) := by
                          simp [List.append_assoc]
                    _ = [true] ++ (List.replicate (n + 1) true ++ [false,
                      false] ++ fileN (List.ofFn (updateReg st.regs kReg (v + 1))) []) := by
                          rw [h1]; simp [List.append_assoc]
                rw [hD_to_E, ← TM.zsteps_toConfig, hE]
                have hlenN : (treeWinL hw.winWidth (sitePath nxt)).length = hw.winWidth :=
                  treeWinL_length hw.winWidth (sitePath nxt)
                congr 1
                simp [frameZConfig, Lout', hlenN, v]
    | decNZ kReg zNxt nzNxt =>
      simp only [hprog] at hsc
      rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath st.pc)] at hsc
      cases hrunG : twRun1 M atGate f hw.root
          (treeWinL hw.winWidth (sitePath st.pc)) (treeWinR hw.homeGuard (sitePath st.pc)) with
      | none => simp [hrunG] at hsc
      | some resG =>
        rcases resG with ⟨qG, wlG, wrG⟩
        simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
        rcases hsc with ⟨⟨hqG, hbackZ⟩, hbackNZ⟩
        subst hqG
        have hwlG : wlG = [] := by
          have hstop_at : ∀ f0 q0 wl0 wr0,
            twRun M atGate f0 q0 wl0 wr0 = some (hw.chainD (kReg.val + 2), wlG, wrG) →
              atGate (hw.chainD (kReg.val + 2)) wlG = true := by
            intro f0
            induction f0 with
            | zero => intro _ _ _ h; simp [twRun] at h
            | succ f0 ih =>
              intro q0 wl0 wr0 h
              unfold twRun at h
              split at h
              · rename_i hs
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, _⟩
                exact hs
              · cases hst0 : twStep M q0 wl0 wr0 with
                | none => simp [hst0] at h
                | some res0 =>
                  rcases res0 with ⟨oq, w1, r1⟩
                  cases oq with
                  | none => simp [hst0] at h
                  | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
          unfold twRun1 at hrunG
          cases hst0 : twStep M hw.root (treeWinL hw.winWidth (sitePath st.pc))
              (treeWinR hw.homeGuard (sitePath st.pc)) with
          | none => simp [hst0] at hrunG
          | some res0 =>
            rcases res0 with ⟨oq, w1, r1⟩
            cases oq with
            | none => simp [hst0] at hrunG
            | some q1 =>
              simp only [hst0] at hrunG
              have hat := hstop_at f q1 w1 r1 hrunG
              simpa [atGate, List.isEmpty_iff] using hat
        subst hwlG
        unfold backTo at hbackZ hbackNZ
        cases wrG with
        | nil => simp at hbackZ
        | cons bG rest =>
          cases bG with
          | false => simp at hbackZ
          | true =>
            dsimp only at hbackZ hbackNZ
            rw [hw.runReturn_eq M f hw.readZero [true] rest] at hbackZ
            rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hbackNZ
            cases hrest_eq : rest with
            | nil =>
              cases f with
              | zero => simp [twRun] at hbackZ
              | succ f' =>
                rw [hrest_eq] at hbackZ
                unfold twRun at hbackZ
                by_cases hat : hw.atRoot hw.readZero [true] = true
                · simp [hat, frameIs, treeWinR] at hbackZ
                · simp [hat, twStep] at hbackZ
            | cons cRest rsRest =>
              rw [hrest_eq] at hrunG hbackZ hbackNZ
              rcases twRun1_sound M hw.winWidth base Lout ρ atGate f hrunG with ⟨kG, hkGpos, hzG⟩
              let pre := regPrefix st.regs kReg
              let post := regSuffix st.regs kReg
              have hpre_len : pre.length = kReg.val := regPrefix_length st.regs kReg
              have hsplit := ofFn_split st.regs kReg
              have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
              have hchD_top1 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.2.2
              have hchD_top0 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.2.1
              have hB1 :=
                TM.zsteps_scanLeft_replicate M (hw.chainD (kReg.val + 2)) true true (n + 1)
                (cRest :: rsRest ++ ρ) (false :: fileN (List.ofFn st.regs) []) false
                (base - (hw.winWidth : ℤ)) hchD_top1
              have hzG' : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                  ⟨some (hw.chainD (kReg.val + 2)), base - (hw.winWidth : ℤ),
                    Zipper.withLeftPrefix (cRest :: rsRest ++ ρ) (List.replicate (n + 1) true) false
                      (false :: fileN (List.ofFn st.regs) [])⟩ := by
                have hzG0 : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                    ⟨some (hw.chainD (kReg.val + 2)), base + (0 : ℤ) - (hw.winWidth : ℤ),
                      ⟨Lout, true, cRest :: (rsRest ++ ρ)⟩⟩ := by
                  simpa [frameZConfig, Lout, hlenW, List.append_assoc] using hzG
                rw [hzG0]
                exact ZConfig.ext rfl (by dsimp only; omega)
                  (by
                    simp [Lout, List.replicate_succ, Zipper.withLeftPrefix_cons, List.append_assoc])
              -- Helper to extract `q = hw.root` from `twRun M hw.atRoot`
              have hstop_root : ∀ (q0 : Fin N) (qR : Fin N) (wlR wrR : List Bool),
                  twRun M hw.atRoot f q0 [true] (cRest :: rsRest) = some (qR, wlR, wrR) →
                  qR = hw.root := by
                intro q0 qR wlR wrR hrun
                have haux : ∀ f0 q1 wl1 wr1, twRun M hw.atRoot f0 q1 wl1 wr1 = some (qR, wlR, wrR) →
                    hw.atRoot qR wlR = true := by
                  intro f0
                  induction f0 with
                  | zero => intro _ _ _ h; simp [twRun] at h
                  | succ f0 ih =>
                    intro q1 wl1 wr1 h
                    unfold twRun at h
                    split at h
                    · rename_i hs
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩; exact hs
                    · cases hst0 : twStep M q1 wl1 wr1 with
                      | none => simp [hst0] at h
                      | some res0 =>
                        rcases res0 with ⟨oq, w2, r2⟩
                        cases oq with
                        | none => simp [hst0] at h
                        | some q2 => simp only [hst0] at h; exact ih q2 w2 r2 h
                have hat := haux f q0 [true] (cRest :: rsRest) hrun
                simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
                exact hat.1
              -- Case split on `st.regs kReg` (`0` vs `r + 1`)!
              cases hrk : st.regs kReg with
              | zero =>
                simp only [hprog, hrk, Option.some.injEq] at hstep
                subst hstep
                cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
                | none => simp [hrunZ] at hbackZ
                | some resZ =>
                  rcases resZ with ⟨qZ, wlZ, wrZ⟩
                  have hqZ := hstop_root hw.readZero qZ wlZ wrZ hrunZ
                  simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                  rcases hbackZ with ⟨hwlZ, hwrZ⟩
                  subst hqZ; subst hwlZ; subst hwrZ
                  have hfile_split :
                      fileN (List.ofFn st.regs) [] =
                        fileN pre (true :: false :: fileN post []) := by
                    rw [hsplit, hrk, fileN_append, fileN_cons]
                    rfl
                  have hB2 :
                      M.zstep ⟨some (hw.chainD (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                        ⟨false :: fileN (List.ofFn st.regs) [], false,
                          List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                      ⟨some (hw.chainD (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                        ⟨fileN pre (true :: false :: fileN post []), false,
                          false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                    rw [hfile_split]
                    simp only [TM.zstep, hchD_top0, Zipper.step, Zipper.write, Zipper.move,
                      Zipper.moveLeft,
                      List.headD_cons, List.tail_cons, Dir.delta]
                    have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                    rw [hsub]
                    exact ZConfig.ext rfl (by dsimp only; omega) rfl
                  rcases zsteps_chainScan M hw.chainD (R + 1)
                      (fun j h1 h2 => (hchStep j h1 h2).2.2.1) (fun j h1 h2 =>
                        (hchStep j h1 h2).2.2.2)
                      pre (by omega) (false :: fileN post [])
                      (false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))) true
                      (base - hw.winWidth - (n + 1 : ℕ) - 1) with ⟨kCh, _, hB3⟩
                  rw [hchD0] at hB3
                  -- 2 steps: `delBegin(1->1,L,delTest)` -> `delTest(0->0,R,retZ)`!
                  have hC1 :
                      M.zsteps 2 ⟨some hw.delBegin,
                        base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length,
                        ⟨false :: fileN post [], true,
                          (fileN pre []).reverse ++
                            false :: false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++
                            ρ))⟩⟩ =
                      ⟨some hw.retZ,
                        base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length,
                        Zipper.withRightPrefix (false :: fileN post [])
                          (true :: (fileN pre []).reverse) false
                          (false :: true :: (List.replicate n true ++ (cRest :: rsRest ++ ρ)))⟩ :=
                            by
                    simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hdelB1, hdelT0,
                      Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
                      List.headD_cons, List.tail_cons, Dir.delta, Zipper.withRightPrefix_cons,
                      List.replicate_succ, List.cons_append]
                    exact ZConfig.ext rfl (by dsimp only; omega) rfl
                  -- `zsteps_decZeroReturn` returns right across `true :: (fileN pre []).reverse` to
                  -- `readZero`!
                  have hsafe_z : SafeRight (true :: (fileN pre []).reverse) :=
                    .cons_true (.fileN_reverse pre)
                  rcases zsteps_decZeroReturn M hw.retZ hw.delBegin hw.delTest hw.readZero
                      hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 hsafe_z (false :: fileN post [])
                      (List.replicate n true ++ (cRest :: rsRest ++ ρ)) true
                      (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length) with ⟨kRZ,
                        _, hC2⟩
                  have hD := TM.zsteps_scanRight_replicate M hw.readZero true true (n + 1)
                    (false :: false :: fileN (List.ofFn st.regs) [])
                    (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadZ1
                  rcases twRun_sound M hw.winWidth base Lout ρ hw.atRoot f hrunZ with ⟨kR, hE⟩
                  refine ⟨kG + ((n + 1) + (1 + (kCh + (2 + (kRZ + ((n + 1) + kR)))))), by omega,
                    by
                      simp only [liveSuccsOk, hprog, Bool.and_eq_true] at hsucc
                      exact hsucc.1,
                    n, ?_⟩
                  rw [TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add,
                    TM.steps_add, TM.steps_add, TM.steps_add]
                  rw [← TM.zsteps_toConfig, hzG', ← TM.zsteps_toConfig, hB1,
                    TM.steps_one, ← TM.zstep_toConfig, hB2, ← TM.zsteps_toConfig, hB3,
                    ← TM.zsteps_toConfig, hC1, ← TM.zsteps_toConfig, hC2]
                  have hC2_to_D :
                      (⟨some hw.readZero,
                        base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length +
                          ((true :: (fileN pre []).reverse).length : ℤ) + 2,
                        ⟨false :: false :: ((true :: (fileN pre []).reverse).reverse ++
                          false :: fileN post []),
                          true, List.replicate n true ++ (cRest :: rsRest ++ ρ)⟩⟩ : ZConfig N) =
                      ⟨some hw.readZero, base - hw.winWidth - (n : ℤ),
                        Zipper.withRightPrefix (false :: false :: fileN (List.ofFn st.regs) [])
                          (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                    refine ZConfig.ext rfl ?_ ?_
                    · dsimp only; simp only [List.length_cons, List.length_reverse]; omega
                    · rw [hfile_split, fileN_eq_append pre (true :: false :: fileN post [])]
                      simp [List.replicate_succ, Zipper.withRightPrefix_cons]
                  rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
                  have hD_to_E :
                      (⟨some hw.readZero, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                        ⟨List.replicate (n + 1) true ++
                          (false :: false :: fileN (List.ofFn st.regs) []),
                          cRest, rsRest ++ ρ⟩⟩ : ZConfig N) =
                      ⟨some hw.readZero,
                        base + (([true] : List Bool).length : ℤ) - (hw.winWidth : ℤ),
                        ⟨[true] ++ Lout, cRest, rsRest ++ ρ⟩⟩ := by
                    refine ZConfig.ext rfl (by dsimp only; simp; omega) (Zipper.ext ?_ rfl rfl)
                    simp [Lout, List.replicate_succ, List.append_assoc]
                  rw [hD_to_E, ← TM.zsteps_toConfig, hE]
                  have hlenZ : (treeWinL hw.winWidth (sitePath zNxt)).length = hw.winWidth :=
                    treeWinL_length hw.winWidth (sitePath zNxt)
                  congr 1
                  simp [frameZConfig, Lout, hlenZ]
              | succ r =>
                simp only [hprog, hrk, Option.some.injEq] at hstep
                subst hstep
                cases hrunNZ : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) with
                | none => simp [hrunNZ] at hbackNZ
                | some resNZ =>
                  rcases resNZ with ⟨qNZ, wlNZ, wrNZ⟩
                  have hqNZ := hstop_root hw.readSuccess qNZ wlNZ wrNZ hrunNZ
                  simp only [hrunNZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackNZ
                  rcases hbackNZ with ⟨hwlNZ, hwrNZ⟩
                  subst hqNZ; subst hwlNZ; subst hwrNZ
                  have hfile_split :
                      fileN (List.ofFn st.regs) [] =
                        fileN pre (true :: true :: (List.replicate r true ++
                          false :: fileN post [])) := by
                    rw [hsplit, hrk, fileN_append, fileN_cons, List.replicate_succ,
                      List.replicate_succ]
                    dsimp only [pre, post]
                    simp
                  have hB2 :
                      M.zstep ⟨some (hw.chainD (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                        ⟨false :: fileN (List.ofFn st.regs) [], false,
                          List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                      ⟨some (hw.chainD (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                        ⟨fileN pre (true :: true :: (List.replicate r true ++
                          false :: fileN post [])), false,
                          false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                    rw [hfile_split]
                    simp only [TM.zstep, hchD_top0, Zipper.step, Zipper.write, Zipper.move,
                      Zipper.moveLeft,
                      List.headD_cons, List.tail_cons, Dir.delta]
                    have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                    rw [hsub]
                    exact ZConfig.ext rfl (by dsimp only; omega) rfl
                  rcases zsteps_chainScan M hw.chainD (R + 1)
                      (fun j h1 h2 => (hchStep j h1 h2).2.2.1) (fun j h1 h2 =>
                        (hchStep j h1 h2).2.2.2)
                      pre (by omega) (true :: (List.replicate r true ++ false :: fileN post []))
                      (false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))) true
                      (base - hw.winWidth - (n + 1 : ℕ) - 1) with ⟨kCh, _, hB3⟩
                  rw [hchD0] at hB3
                  -- 2 steps: `delBegin(1->1,L,delTest)` -> `delTest(1->0,R,retS)`!
                  have hC1 :
                      M.zsteps 2 ⟨some hw.delBegin,
                        base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length,
                        ⟨true :: (List.replicate r true ++ false :: fileN post []), true,
                          (fileN pre []).reverse ++
                            false :: false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++
                            ρ))⟩⟩ =
                      ⟨some hw.retS,
                        base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length,
                        Zipper.withRightPrefix (false :: (List.replicate r true ++
                          false :: fileN post []))
                          (true :: (fileN pre []).reverse) false
                          (false :: true :: (List.replicate n true ++ (cRest :: rsRest ++ ρ)))⟩ :=
                            by
                    simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hdelB1, hdelT1,
                      Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
                      List.headD_cons, List.tail_cons, Dir.delta, Zipper.withRightPrefix_cons,
                      List.replicate_succ, List.cons_append]
                    exact ZConfig.ext rfl (by dsimp only; omega) rfl
                  -- `zsteps_bubbleZeroRight` bubbles the `0` hole across `true :: (fileN pre
                  -- []).reverse` to `readSuccess`!
                  have hsafe_nz : SafeRight (true :: (fileN pre []).reverse) :=
                    .cons_true (.fileN_reverse pre)
                  rcases zsteps_bubbleZeroRight M hw.retS hw.gateArith hw.copy1 hw.delTest
                    hw.readSuccess
                      hretS0 hretS1 hgate0 hgate1 hcopy1_0 hdelT1 hsafe_nz
                      (List.replicate r true ++ false :: fileN post [])
                      (List.replicate n true ++ (cRest :: rsRest ++ ρ)) true
                      (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length) with ⟨kB,
                        _, hC2⟩
                  have hupd := ofFn_updateReg st.regs kReg r
                  have hnew_file :
                      (true :: (fileN pre []).reverse).reverse ++ (List.replicate r true ++
                        false :: fileN post []) =
                        fileN (List.ofFn (updateReg st.regs kReg r)) [] := by
                    rw [hupd, fileN_append, fileN_cons, List.replicate_succ,
                      fileN_eq_append (regPrefix st.regs kReg)
                        ((true :: List.replicate r true) ++
                          false :: fileN (regSuffix st.regs kReg) [])]
                    dsimp only [pre, post]
                    simp
                  have hD := TM.zsteps_scanRight_replicate M hw.readSuccess true true (n + 1)
                    (true :: false :: false :: fileN (List.ofFn (updateReg st.regs kReg r)) [])
                    (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadS1
                  let Lout' := List.replicate (n + 1) true ++ [false, false] ++
                    fileN (List.ofFn (updateReg st.regs kReg r)) []
                  rcases twRun_sound M hw.winWidth base Lout' ρ hw.atRoot f hrunNZ with ⟨kR, hE⟩
                  refine ⟨kG + ((n + 1) + (1 + (kCh + (2 + (kB + ((n + 1) + kR)))))), by omega,
                    by
                      simp only [liveSuccsOk, hprog, Bool.and_eq_true] at hsucc
                      exact hsucc.2,
                    n + 1, ?_⟩
                  rw [TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add,
                    TM.steps_add, TM.steps_add, TM.steps_add]
                  rw [← TM.zsteps_toConfig, hzG', ← TM.zsteps_toConfig, hB1,
                    TM.steps_one, ← TM.zstep_toConfig, hB2, ← TM.zsteps_toConfig, hB3,
                    ← TM.zsteps_toConfig, hC1, ← TM.zsteps_toConfig, hC2]
                  have hC2_to_D :
                      (⟨some hw.readSuccess,
                        base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length +
                          ((true :: (fileN pre []).reverse).length : ℤ) + 2,
                        ⟨true :: false :: false :: ((true :: (fileN pre []).reverse).reverse ++
                            (List.replicate r true ++ false :: fileN post [])),
                          true, List.replicate n true ++ (cRest :: rsRest ++ ρ)⟩⟩ : ZConfig N) =
                      ⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ),
                        Zipper.withRightPrefix
                          (true :: false :: false :: fileN (List.ofFn (updateReg st.regs kReg r))
                            [])
                          (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                    refine ZConfig.ext rfl ?_ ?_
                    · dsimp only; simp only [List.length_cons, List.length_reverse]; omega
                    · rw [hnew_file]; simp [List.replicate_succ, Zipper.withRightPrefix_cons]
                  rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
                  have hD_to_E :
                      (⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                        ⟨List.replicate (n + 1) true ++ (true :: false :: false ::
                            fileN (List.ofFn (updateReg st.regs kReg r)) []),
                          cRest, rsRest ++ ρ⟩⟩ : ZConfig N) =
                      ⟨some hw.readSuccess,
                        base + (([true] : List Bool).length : ℤ) - (hw.winWidth : ℤ),
                        ⟨[true] ++ Lout', cRest, rsRest ++ ρ⟩⟩ := by
                    refine ZConfig.ext rfl (by dsimp only; simp; omega) (Zipper.ext ?_ rfl rfl)
                    dsimp only [Lout']
                    have h1 : List.replicate (n + 1) true ++
                      [true] = true :: List.replicate (n + 1) true := by
                      rw [← List.replicate_succ', List.replicate_succ]
                    calc List.replicate (n + 1) true ++
                      (true :: false :: false :: fileN (List.ofFn (updateReg st.regs kReg r)) [])
                        = (List.replicate (n + 1) true ++ [true]) ++ ([false,
                          false] ++ fileN (List.ofFn (updateReg st.regs kReg r)) []) := by
                            simp [List.append_assoc]
                      _ = [true] ++ (List.replicate (n + 1) true ++ [false,
                        false] ++ fileN (List.ofFn (updateReg st.regs kReg r)) []) := by
                            rw [h1]; simp [List.append_assoc]
                  rw [hD_to_E, ← TM.zsteps_toConfig, hE]
                  have hlenNZ : (treeWinL hw.winWidth (sitePath nzNxt)).length = hw.winWidth :=
                    treeWinL_length hw.winWidth (sitePath nzNxt)
                  congr 1
                  simp [frameZConfig, Lout', hlenNZ]

/-- All-sites constructive contextual DAG VM simulation equivalence (special case `live := fun _ =>
true`). -/
theorem haltsFrom_iff_terminates {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkTreeSite M f prog sitePath pc = true)
    (s : RMState R P) (n₀ : ℕ) :
    M.HaltsFrom (hw.frameZConfig sitePath base ρ s.pc s.regs n₀).toConfig ↔ RMHalts prog s :=
  hw.haltsFrom_iff_terminates_live M f prog sitePath (fun _ => true) base ρ hhw
    (fun pc => by
      simp only [checkLiveSite, ↓reduceIte, Bool.and_eq_true, hsites pc, and_true]
      unfold liveSuccsOk
      cases prog pc <;> rfl)
    s rfl n₀

end LeftShiftArithHW

end ZfcIndependentTm.VMCorrectness
