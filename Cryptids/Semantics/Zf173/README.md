# Zf173 proof guide

Start with [`../../Zf173.lean`](../../Zf173.lean) and
[`../PA/Zf173.lean`](../PA/Zf173.lean). The main theorems match the challenge
signatures in [`../../../Challenge.lean`](../../../Challenge.lean):

```lean
-- Zero axioms: []
theorem candidate_fewer_states : candidate.states < reference.states

-- Constructive: [propext, Quot.sound]
theorem candidate_equivalent : Halts candidate ↔ Halts reference
theorem halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent

-- Standard axioms: [propext, Classical.choice, Quot.sound]
theorem not_halts_candidate : ¬ Halts candidate
theorem paProvable_halts_zf173_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf173).iff paZFInconsistent)
theorem paProvable_halts_zf173_iff_zf380 :
    PAProvable ((paHalts Machines.zf173).iff (paHalts Machines.zf380))
```

For machine construction, lineage from `ZF192`, and references, see
[`artifacts/zf_173/README.md`](../../../artifacts/zf_173/README.md). For the MIT
third-party boundary, see
[`third_party/jamesyc_busybeaver/README.google.md`](../../../third_party/jamesyc_busybeaver/README.google.md).

Read the proof layers in this order:

| Layer | Entry points | Purpose |
| :--- | :--- | :--- |
| Machine & VM base (MIT) | [`third_party/jamesyc_busybeaver/ZfThirdParty/`](../../../third_party/jamesyc_busybeaver/README.google.md) | Parametric `ZfThirdParty` contextual DAG VM decoder, `recordHW`, and `zf_173` program tree data (`7` files modified in place from `ZF192`). |
| Boot & site checks | [`../../Zf173/Core/MachineDef.lean`](../../Zf173/Core/MachineDef.lean), [`Bootloader.lean`](../../Zf173/Core/Bootloader.lean), [`VMCorrectness.lean`](../../Zf173/Core/VMCorrectness.lean), [`Bridge.lean`](../../Zf173/Bridge.lean) | Loads `machine.txt`, checks the 7,334-step blank initializer, verifies all 2,626 live program sites, and bridges `Halts candidate ↔ RMHalts`. |
| Proof enumerator | [`../../Zf173/CGB2Calc.lean`](../../Zf173/CGB2Calc.lean), [`CGB2Iso.lean`](../../Zf173/CGB2Iso.lean), [`ConstructiveEnum.lean`](../../Zf173/ConstructiveEnum.lean) | Compiles the 3-command enumerator for the 5-axiom calculus `C_NEQ + G_B2` onto `recordLogicalProg` (`Halts candidate ↔ CGB2Inconsistent`). |
| `ZF → C_NEQ + G_B2` | [`CGB2Core.lean`](./CGB2Core.lean), [`CGB2SOps.lean`](./CGB2SOps.lean), [`CGB2BisimKit.lean`](./CGB2BisimKit.lean), [`ZFToCGB2Final.lean`](./ZFToCGB2Final.lean) | Constructive interpretation of O'Rear's `ZFProvable` inside `C_NEQ + G_B2` via Scott-free set ops and Aczel bisimulation. |
| `C_NEQ + G_B2 → ZF` | [`ZFStages.lean`](./ZFStages.lean), [`ZFHull.lean`](./ZFHull.lean), [`CGB2ToZFFinal.lean`](./CGB2ToZFFinal.lean) | Constructive Foundation-free cumulative hierarchy and `G_B2` closure hull inside `ZFProvable`, yielding `CGB2Inconsistent ↔ ZFInconsistent`. |
| `PA` internalization | [`../PA/Zf173/Link123.lean`](../PA/Zf173/Link123.lean), [`../PA/Zf173/Link4.lean`](../PA/Zf173/Link4.lean), [`../PA/Zf173.lean`](../PA/Zf173.lean) | Internalizes both VM halting and syntactic equiconsistency across all `PAModel`s and lifts via Gödel–Henkin completeness to `PAProvable`. |

All public theorems are independently checked against `Challenge.lean` via
`comparator/zero_axioms.json`, `comparator/zf_173_constructive.json`,
`comparator/zf_173.json`, and `comparator/pa_semantics.json`.
