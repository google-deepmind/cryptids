/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZfThirdParty.Sites

/-!
# LeftShiftArithHW Simulation with Inert Extra Register Tail (`Cryptids.Riemann80.ExtraFrame`)

Generalizes `ZfThirdParty.Sites.LeftShiftArithHW.haltsFrom_iff_terminates` to canonical frames
carrying an arbitrary inert `extra : List ℕ` register tail to the left of the `R` active
registers (`fileN (List.ofFn regs ++ extra) []`). Because `zsteps_chainScan`,
`zsteps_copyShiftAndReturn`, `zsteps_bubbleZeroRight`, and `zsteps_decZeroReturn` already operate
parametrically over an arbitrary suffix list `post : List ℕ`, every arithmetic step shifts `extra`
intact without modifying its values.
-/

@[expose] public section

namespace ConjectureMachines.Riemann80.ExtraFrame

open ZfcIndependentTm
open ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.VMCorrectness.LeftShiftArithHW

/-- Canonical Zipper frame configuration with an inert `extra` register tail. -/
def frameZConfigExtra {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool) (extra : List ℕ) (pc : Fin P) (regs : Fin R → ℕ) (n : ℕ) :
    ZConfig N :=
  ⟨some hw.root, base,
    ⟨treeWinL hw.winWidth (sitePath pc) ++ List.replicate n true ++
        [false, false] ++ fileN (List.ofFn regs ++ extra) [],
      !((sitePath pc).headD false),
      hw.homeGuard ++ ρ⟩⟩

/-- Canonical `Config N` representation relation with inert `extra` tail (quantifying `n`). -/
def RepExtra {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool) (extra : List ℕ) (s : RMState R P) (c : Config N) : Prop :=
  ∃ n : ℕ, c = (frameZConfigExtra hw sitePath base ρ extra s.pc s.regs n).toConfig

private theorem twRun_stop_pred {N : ℕ} (M : TM N) (stop : Fin N → List Bool → Bool) :
    ∀ f0 q0 wl0 wr0 qOut wl' wr',
      twRun M stop f0 q0 wl0 wr0 = some (qOut, wl', wr') →
      stop qOut wl' = true := by
  intro f0
  induction f0 with
  | zero => intro _ _ _ _ _ _ h; simp [twRun] at h
  | succ f0 ih =>
    intro q0 wl0 wr0 qOut wl' wr' h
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
        | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 qOut wl' wr' h

private theorem twRun1_stop_pred {N : ℕ} (M : TM N) (stop : Fin N → List Bool → Bool)
    {f : ℕ} {q0 qOut : Fin N} {wl0 wr0 wl' wr' : List Bool}
    (h : twRun1 M stop f q0 wl0 wr0 = some (qOut, wl', wr')) :
    stop qOut wl' = true := by
  unfold twRun1 at h
  cases hst0 : twStep M q0 wl0 wr0 with
  | none => simp [hst0] at h
  | some res0 =>
    rcases res0 with ⟨oq, w1, r1⟩
    cases oq with
    | none => simp [hst0] at h
    | some q1 =>
      simp only [hst0] at h
      exact twRun_stop_pred M stop f q1 w1 r1 qOut wl' wr' h

/-- All-sites constructive contextual DAG VM simulation equivalence with arbitrary inert `extra`
register tail (zero `Classical.choice`, zero `sorry`). -/
theorem haltsFrom_iff_terminates_extra {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool) (extra : List ℕ)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkTreeSite M f prog sitePath pc = true)
    (s : RMState R P) (n₀ : ℕ) :
    M.HaltsFrom (frameZConfigExtra hw sitePath base ρ extra s.pc s.regs n₀).toConfig ↔
      RMHalts prog s := by
  have hparts : hw.checkChains M = true ∧ hw.checkCore M = true := by
    unfold LeftShiftArithHW.checkArithHW at hhw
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
    unfold LeftShiftArithHW.checkChains at hCh
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hCh
    refine ⟨hCh.1.1, hCh.1.2, fun j hj1 hj2 => ?_⟩
    have h := hCh.2 (j - 1) (by omega)
    have hj : j - 1 + 1 = j := by omega
    rw [hj] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  rcases hCh' with ⟨hchI0, hchD0, hchStep⟩
  unfold LeftShiftArithHW.checkCore at hCo
  simp only [Bool.and_eq_true, beq_iff_eq] at hCo
  rcases hCo with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcopy0_0, hcopy0_1⟩, hcopy1_0⟩, hcopy1_1⟩,
    hdelB0⟩, hdelB1⟩, hdelT0⟩, hdelT1⟩, hgate0⟩, hgate1⟩,
    hretS0⟩, hretS1⟩, hretZ0⟩, hretZ1⟩, hreadS1⟩, hreadZ1⟩
  refine TM.haltsFrom_iff_terminates M (rmStep prog) (RepExtra hw sitePath base ρ extra)
    ?_ ?_ ?_ ⟨n₀, rfl⟩
  · rintro st c ⟨n, rfl⟩
    simp [frameZConfigExtra, ZConfig.toConfig, Config.IsHalted]
  · rintro st c ⟨n, rfl⟩ hnone
    unfold rmStep at hnone
    cases hprog : prog st.pc with
    | inc _ _ => simp [hprog] at hnone
    | decNZ k _ _ =>
      simp only [hprog] at hnone
      cases hrk : st.regs k <;> simp [hrk] at hnone
    | jmp _ => simp [hprog] at hnone
    | halt =>
      have hsc := hsites st.pc
      unfold LeftShiftArithHW.checkTreeSite at hsc
      simp only [hprog] at hsc
      rw [TM.haltsFrom_toConfig_iff]
      have hH := twRunHalt_sound M hw.winWidth base
        (List.replicate n true ++ [false, false] ++ fileN (List.ofFn st.regs ++ extra) []) ρ f hsc
      have hlenW : (treeWinL hw.winWidth (sitePath st.pc)).length = hw.winWidth :=
        treeWinL_length hw.winWidth (sitePath st.pc)
      simpa [frameZConfigExtra, hlenW, List.append_assoc] using hH
  · rintro st st' c ⟨n, rfl⟩ hstep
    unfold rmStep at hstep
    have hsc := hsites st.pc
    unfold LeftShiftArithHW.checkTreeSite at hsc
    let Lout := List.replicate n true ++ [false, false] ++ fileN (List.ofFn st.regs ++ extra) []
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
        have hqOut : qOut = hw.root := by
          have hat := twRun1_stop_pred M hw.atRoot hrun
          simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
          exact hat.1
        subst hqOut; subst hwl'; subst hwr'
        rcases twRun1_sound M hw.winWidth base Lout ρ hw.atRoot f hrun with ⟨k, hkpos, hzk⟩
        have hlenT : (treeWinL hw.winWidth (sitePath tgt)).length = hw.winWidth :=
          treeWinL_length hw.winWidth (sitePath tgt)
        refine ⟨k, hkpos, n, ?_⟩
        rw [← TM.zsteps_toConfig]
        congr 1
        simpa [frameZConfigExtra, Lout, hlenW, hlenT, List.append_assoc] using hzk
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
        have hwlG : wlG = [] := by
          have hat := twRun1_stop_pred M atGate hrunG
          simpa [atGate, List.isEmpty_iff] using hat
        subst hwlG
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
                have hat := twRun_stop_pred M hw.atRoot f hw.readSuccess [true] rest
                  qR wlR wrR hrunR
                simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
                exact hat.1
              subst hqR; subst hwlR; subst hwrR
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
                rcases twRun1_sound M hw.winWidth base Lout ρ atGate f hrunG with ⟨kG, hkGpos, hzG⟩
                let pre := regPrefix st.regs kReg
                let post := regSuffix st.regs kReg ++ extra
                let v := st.regs kReg
                have hpre_len : pre.length = kReg.val := regPrefix_length st.regs kReg
                have hsplit := ofFn_split st.regs kReg
                have hupd := ofFn_updateReg st.regs kReg (v + 1)
                have hfile_split :
                    fileN (List.ofFn st.regs ++ extra) [] =
                      fileN pre (true :: (List.replicate v true ++ false :: fileN post [])) := by
                  rw [hsplit]
                  dsimp only [pre, post, v]
                  simp [List.append_assoc, fileN_append, fileN_cons, List.replicate_succ]
                have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
                have hchI_top1 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.1
                have hchI_top0 := (hchStep (kReg.val + 2) (by omega) hk_bound).1
                have hB1 :=
                  TM.zsteps_scanLeft_replicate M (hw.chainI (kReg.val + 2)) true true (n + 1)
                  (cRest :: rsRest ++ ρ) (false :: fileN (List.ofFn st.regs ++ extra) []) false
                  (base - (hw.winWidth : ℤ)) hchI_top1
                have hB2 :
                    M.zstep ⟨some (hw.chainI (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                      ⟨false :: fileN (List.ofFn st.regs ++ extra) [], false,
                        List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                    ⟨some (hw.chainI (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                      ⟨fileN pre (true :: (List.replicate v true ++ false :: fileN post [])), false,
                        false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                  rw [hfile_split]
                  simp only [TM.zstep, hchI_top0, Zipper.step, Zipper.write, Zipper.move,
                    Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta]
                  have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                  rw [hsub]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
                rcases zsteps_chainScan M hw.chainI (R + 1)
                    (fun j h1 h2 => (hchStep j h1 h2).1) (fun j h1 h2 => (hchStep j h1 h2).2.1)
                    pre (by omega) (List.replicate v true ++ false :: fileN post [])
                    (false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))) true
                    (base - hw.winWidth - (n + 1 : ℕ) - 1) with ⟨kCh, _, hB3⟩
                rw [hchI0] at hB3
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
                    Zipper.moveLeft, Dir.delta, List.replicate_succ, List.cons_append,
                    List.append_assoc]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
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
                have hnew_file :
                    (List.replicate (v + 1) true ++ (fileN pre []).reverse).reverse ++ [true,
                      false] ++ fileN post [] =
                      fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) [] := by
                  have hr : fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) [] =
                      fileN pre [] ++ (List.replicate (v + 1) true ++ [true, false]) ++
                        fileN post [] := by
                    rw [hupd, List.append_assoc, List.cons_append, fileN_append, fileN_cons,
                      fileN_eq_append (regPrefix st.regs kReg), List.replicate_succ' (n := v + 1)]
                    dsimp only [pre, post, v]
                    simp [List.append_assoc]
                  rw [hr]
                  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
                have hD := TM.zsteps_scanRight_replicate M hw.readSuccess true true (n + 1)
                  (true :: false :: false ::
                    fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) [])
                  (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadS1
                let Lout' := List.replicate (n + 1) true ++ [false, false] ++
                  fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) []
                rcases twRun_sound M hw.winWidth base Lout' ρ hw.atRoot f hrunR with ⟨kR, hE⟩
                refine ⟨kG + ((n + 1) + (1 + (kCh + ((v + 1) + (1 + (kCS + ((n + 1) + kR))))))),
                  by omega, n + 1, ?_⟩
                rw [TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add,
                  TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add]
                rw [← TM.zsteps_toConfig]
                have hzG' :
                    M.zsteps kG (frameZConfigExtra hw sitePath base ρ extra st.pc st.regs n) =
                    ⟨some (hw.chainI (kReg.val + 2)), base - (hw.winWidth : ℤ),
                      Zipper.withLeftPrefix (cRest :: rsRest ++
                        ρ) (List.replicate (n + 1) true) false
                        (false :: fileN (List.ofFn st.regs ++ extra) [])⟩ := by
                  have hzG0 : M.zsteps kG
                      (frameZConfigExtra hw sitePath base ρ extra st.pc st.regs n) =
                      ⟨some (hw.chainI (kReg.val + 2)), base + (0 : ℤ) - (hw.winWidth : ℤ),
                        ⟨Lout, true, cRest :: (rsRest ++ ρ)⟩⟩ := by
                    simpa [frameZConfigExtra, Lout, hlenW, List.append_assoc] using hzG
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
                        (true :: false :: false ::
                          fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) [])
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
                          fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) []),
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
                    (true :: false :: false ::
                      fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) [])
                      = (List.replicate (n + 1) true ++ [true]) ++ ([false,
                        false] ++
                          fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) []) := by
                          simp [List.append_assoc]
                    _ = [true] ++ (List.replicate (n + 1) true ++ [false,
                      false] ++
                        fileN (List.ofFn (updateReg st.regs kReg (v + 1)) ++ extra) []) := by
                          rw [h1]; simp [List.append_assoc]
                rw [hD_to_E, ← TM.zsteps_toConfig, hE]
                have hlenN : (treeWinL hw.winWidth (sitePath nxt)).length = hw.winWidth :=
                  treeWinL_length hw.winWidth (sitePath nxt)
                congr 1
                simp [frameZConfigExtra, Lout', hlenN, v]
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
          have hat := twRun1_stop_pred M atGate hrunG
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
              let post := regSuffix st.regs kReg ++ extra
              have hpre_len : pre.length = kReg.val := regPrefix_length st.regs kReg
              have hsplit := ofFn_split st.regs kReg
              have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
              have hchD_top1 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.2.2
              have hchD_top0 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.2.1
              have hB1 :=
                TM.zsteps_scanLeft_replicate M (hw.chainD (kReg.val + 2)) true true (n + 1)
                (cRest :: rsRest ++ ρ) (false :: fileN (List.ofFn st.regs ++ extra) []) false
                (base - (hw.winWidth : ℤ)) hchD_top1
              have hzG' : M.zsteps kG
                  (frameZConfigExtra hw sitePath base ρ extra st.pc st.regs n) =
                  ⟨some (hw.chainD (kReg.val + 2)), base - (hw.winWidth : ℤ),
                    Zipper.withLeftPrefix (cRest :: rsRest ++ ρ) (List.replicate (n + 1) true) false
                      (false :: fileN (List.ofFn st.regs ++ extra) [])⟩ := by
                have hzG0 : M.zsteps kG
                    (frameZConfigExtra hw sitePath base ρ extra st.pc st.regs n) =
                    ⟨some (hw.chainD (kReg.val + 2)), base + (0 : ℤ) - (hw.winWidth : ℤ),
                      ⟨Lout, true, cRest :: (rsRest ++ ρ)⟩⟩ := by
                  simpa [frameZConfigExtra, Lout, hlenW, List.append_assoc] using hzG
                rw [hzG0]
                exact ZConfig.ext rfl (by dsimp only; omega)
                  (by
                    simp [Lout, List.replicate_succ, Zipper.withLeftPrefix_cons, List.append_assoc])
              cases hrk : st.regs kReg with
              | zero =>
                simp only [hprog, hrk, Option.some.injEq] at hstep
                subst hstep
                cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
                | none => simp [hrunZ] at hbackZ
                | some resZ =>
                  rcases resZ with ⟨qZ, wlZ, wrZ⟩
                  have hqZ : qZ = hw.root := by
                    have hat := twRun_stop_pred M hw.atRoot f hw.readZero [true] (cRest :: rsRest)
                      qZ wlZ wrZ hrunZ
                    simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
                    exact hat.1
                  simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                  rcases hbackZ with ⟨hwlZ, hwrZ⟩
                  subst hqZ; subst hwlZ; subst hwrZ
                  have hfile_split :
                      fileN (List.ofFn st.regs ++ extra) [] =
                        fileN pre (true :: false :: fileN post []) := by
                    rw [hsplit, hrk]
                    dsimp only [pre, post]
                    simp [List.append_assoc, fileN_append, fileN_cons]
                  have hB2 :
                      M.zstep ⟨some (hw.chainD (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                        ⟨false :: fileN (List.ofFn st.regs ++ extra) [], false,
                          List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                      ⟨some (hw.chainD (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                        ⟨fileN pre (true :: false :: fileN post []), false,
                          false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                    rw [hfile_split]
                    simp only [TM.zstep, hchD_top0, Zipper.step, Zipper.write, Zipper.move,
                      Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta]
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
                          (false :: true ::
                            (List.replicate n true ++ (cRest :: rsRest ++ ρ)))⟩ := by
                    simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hdelB1, hdelT0,
                      Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
                      List.headD_cons, List.tail_cons, Dir.delta, Zipper.withRightPrefix_cons,
                      List.replicate_succ, List.cons_append]
                    exact ZConfig.ext rfl (by dsimp only; omega) rfl
                  have hsafe_z : SafeRight (true :: (fileN pre []).reverse) :=
                    .cons_true (.fileN_reverse pre)
                  rcases zsteps_decZeroReturn M hw.retZ hw.delBegin hw.delTest hw.readZero
                      hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 hsafe_z (false :: fileN post [])
                      (List.replicate n true ++ (cRest :: rsRest ++ ρ)) true
                      (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (fileN pre []).length) with ⟨kRZ,
                        _, hC2⟩
                  have hD := TM.zsteps_scanRight_replicate M hw.readZero true true (n + 1)
                    (false :: false :: fileN (List.ofFn st.regs ++ extra) [])
                    (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadZ1
                  rcases twRun_sound M hw.winWidth base Lout ρ hw.atRoot f hrunZ with ⟨kR, hE⟩
                  refine ⟨kG + ((n + 1) + (1 + (kCh + (2 + (kRZ + ((n + 1) + kR)))))), by omega,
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
                        Zipper.withRightPrefix
                          (false :: false :: fileN (List.ofFn st.regs ++ extra) [])
                          (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                    refine ZConfig.ext rfl ?_ ?_
                    · dsimp only; simp only [List.length_cons, List.length_reverse]; omega
                    · rw [hfile_split, fileN_eq_append pre (true :: false :: fileN post [])]
                      simp [List.replicate_succ, Zipper.withRightPrefix_cons]
                  rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
                  have hD_to_E :
                      (⟨some hw.readZero, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                        ⟨List.replicate (n + 1) true ++
                          (false :: false :: fileN (List.ofFn st.regs ++ extra) []),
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
                  simp [frameZConfigExtra, Lout, hlenZ]
              | succ r =>
                simp only [hprog, hrk, Option.some.injEq] at hstep
                subst hstep
                cases hrunNZ : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) with
                | none => simp [hrunNZ] at hbackNZ
                | some resNZ =>
                  rcases resNZ with ⟨qNZ, wlNZ, wrNZ⟩
                  have hqNZ : qNZ = hw.root := by
                    have hat := twRun_stop_pred M hw.atRoot f hw.readSuccess [true]
                      (cRest :: rsRest)
                      qNZ wlNZ wrNZ hrunNZ
                    simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
                    exact hat.1
                  simp only [hrunNZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackNZ
                  rcases hbackNZ with ⟨hwlNZ, hwrNZ⟩
                  subst hqNZ; subst hwlNZ; subst hwrNZ
                  have hfile_split :
                      fileN (List.ofFn st.regs ++ extra) [] =
                        fileN pre (true :: true :: (List.replicate r true ++
                          false :: fileN post [])) := by
                    rw [hsplit, hrk]
                    dsimp only [pre, post]
                    simp [List.append_assoc, fileN_append, fileN_cons, List.replicate_succ]
                  have hB2 :
                      M.zstep ⟨some (hw.chainD (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                        ⟨false :: fileN (List.ofFn st.regs ++ extra) [], false,
                          List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                      ⟨some (hw.chainD (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                        ⟨fileN pre (true :: true :: (List.replicate r true ++
                          false :: fileN post [])), false,
                          false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                    rw [hfile_split]
                    simp only [TM.zstep, hchD_top0, Zipper.step, Zipper.write, Zipper.move,
                      Zipper.moveLeft, List.headD_cons, List.tail_cons, Dir.delta]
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
                          (false :: true ::
                            (List.replicate n true ++ (cRest :: rsRest ++ ρ)))⟩ := by
                    simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hdelB1, hdelT1,
                      Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
                      List.headD_cons, List.tail_cons, Dir.delta, Zipper.withRightPrefix_cons,
                      List.replicate_succ, List.cons_append]
                    exact ZConfig.ext rfl (by dsimp only; omega) rfl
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
                        fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) [] := by
                    have hr : fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) [] =
                        fileN pre [] ++
                          (true :: List.replicate r true ++ false :: fileN post []) := by
                      rw [hupd, List.append_assoc, List.cons_append, fileN_append, fileN_cons,
                        List.replicate_succ, fileN_eq_append (regPrefix st.regs kReg)]
                    rw [hr]
                    simp [List.append_assoc]
                  have hD := TM.zsteps_scanRight_replicate M hw.readSuccess true true (n + 1)
                    (true :: false :: false ::
                      fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) [])
                    (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadS1
                  let Lout' := List.replicate (n + 1) true ++ [false, false] ++
                    fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) []
                  rcases twRun_sound M hw.winWidth base Lout' ρ hw.atRoot f hrunNZ with ⟨kR, hE⟩
                  refine ⟨kG + ((n + 1) + (1 + (kCh + (2 + (kB + ((n + 1) + kR)))))), by omega,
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
                          (true :: false :: false ::
                            fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) [])
                          (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                    refine ZConfig.ext rfl ?_ ?_
                    · dsimp only; simp only [List.length_cons, List.length_reverse]; omega
                    · rw [hnew_file]; simp [List.replicate_succ, Zipper.withRightPrefix_cons]
                  rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
                  have hD_to_E :
                      (⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                        ⟨List.replicate (n + 1) true ++ (true :: false :: false ::
                            fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) []),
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
                      (true :: false :: false ::
                        fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) [])
                        = (List.replicate (n + 1) true ++ [true]) ++ ([false,
                          false] ++
                            fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) []) := by
                            simp [List.append_assoc]
                      _ = [true] ++ (List.replicate (n + 1) true ++ [false,
                        false] ++
                          fileN (List.ofFn (updateReg st.regs kReg r) ++ extra) []) := by
                            rw [h1]; simp [List.append_assoc]
                  rw [hD_to_E, ← TM.zsteps_toConfig, hE]
                  have hlenNZ : (treeWinL hw.winWidth (sitePath nzNxt)).length = hw.winWidth :=
                    treeWinL_length hw.winWidth (sitePath nzNxt)
                  congr 1
                  simp [frameZConfigExtra, Lout', hlenNZ]

end ConjectureMachines.Riemann80.ExtraFrame
