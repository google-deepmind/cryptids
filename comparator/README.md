# Verification with `leanprover/comparator`

This directory contains configuration files for verifying the proofs in [`Cryptids/`](../Cryptids/)
and [`BusyBeaver/`](../BusyBeaver/) against the self-contained challenge specifications in
[`Challenge.lean`](../Challenge.lean) and [`BusyBeaverChallenge.lean`](../BusyBeaverChallenge.lean)
using [`leanprover/comparator`](https://github.com/leanprover/comparator).

## Overview

- [`Challenge.lean`](../Challenge.lean) imports **only** Mathlib and Lean core (`Lean.Elab.Term`),
  defines all conjecture-checking baseline and candidate machines (`reference` and `candidate`),
  states the target mathematical propositions (`GoldbachConjecture`,
  `MatiyasevichRiemannCounterexample`, `ZFProvable`, `WadeZFProvable`, `PAProvable`, `paHalts`,
  `paZFInconsistent`, `ErdosTernaryConjecture`, `CatalanMersenneConjecture`, `OddPerfectConjecture`, etc.), and states all 127 target
  state-reduction, equivalence, `PA` metatheory & internalized `ZF` provability, and semantics
  theorems with `sorry`.
- [`BusyBeaverChallenge.lean`](../BusyBeaverChallenge.lean) imports **only** Mathlib and Lean core
  (`Lean.Elab.Term`), defines the shared `BusyBeaver` Post-Turing execution model, accelerated
  `TapePatternSet`, `StackPatternSet`, stack/odometer/transducer reductions, and Collatz-like
  acceleration semantics (`HasFixedArityReduction`, `IsClosedStackPatternSet`,
  `HasStackedCollatzReduction`, `HasStackReduction`, `HasOdometerReduction`,
  `HasTransducerReduction`, `IsValidAcceleration`, `CollatzHalts`, `IsHalt`, `IsNotHalt`), and
  `load_rle_machine%` once, and states all 1,049 `BB(6)`, `BB(3, 3)`, and `BB(2, 5)` holdout theorems
  (`is_closed_stack_pattern_set`, `has_fixed_arity_reduction` /
  `has_stacked_collatz_reduction`, `has_stack_reduction`, `has_odometer_reduction`,
  `has_transducer_reduction`, `is_valid_acceleration`,
  `isHalt_iff_acceleration`, `is_valid_highLevel_acceleration`, `isHalt_iff_highLevel_acceleration`,
  `acceleration_iff_highLevel_acceleration`, A6 `is_not_halt`, resolved `BB(6)` `is_halt` /
  `is_not_halt`, the 63 `HardnessEvidence` live-hazard witness and halting residue-class theorems
  across 22 holdouts, and the Hard holdout theorems) with `sorry`.

Comparator exports both the challenge module (`Challenge` or `BusyBeaverChallenge`) and the
solution module (`Cryptids` or `BusyBeaver`) via `leanexport`, verifying in a Bubblewrap sandbox
that:
1. Every target theorem and all of its transitive definition dependencies match identically between
   the challenge module and the solution module.
2. Only the permitted axioms for that configuration are used:
   - **`[]` (strictly zero axioms — pure CIC kernel terms):** enforced on
     [`zero_axioms.json`](./zero_axioms.json), covering all twenty-one `candidate_fewer_states` theorems
     (`Goldbach21`, `Goldbach19`, `Zf380`, `Zf173`, `Riemann104`, `Riemann95`, `Riemann80`, `ErdosTernary14`, `Brocard26`, `Brocard23`, `Brocard22`, `Brocard21`,
     `Kurepa18`, `WeakCollatz41`, `WeakCollatz27`, `WeakCollatz17`, `WeakCollatz16`, `WeakCollatz15`, `Lemoine24`, `CatalanMersenne16`, `Zf157`) and syntactic first-order
     `PA` consistency (`Semantics.PA.not_paProvable_false`). Specification definitions (`ListBlank`,
     `Tape`, `Halts`, `Machine`, `BundledMachine`, `candidate`, `reference`, `PAProvable`) represent
     half-tapes as canonical blank-trimmed lists rather than quotients so they depend on zero
     axioms.
   - **`["propext", "Quot.sound"]` (strictly constructive — no `Classical.choice`):** enforced on
     [`constructive.json`](./constructive.json), [`goldbach_21.json`](./goldbach_21.json),
     [`goldbach_19_reduction.json`](./goldbach_19_reduction.json),
     [`zf_380.json`](./zf_380.json), [`zf_173_constructive.json`](./zf_173_constructive.json),
     [`riemann_104.json`](./riemann_104.json),
     [`riemann_95_reduction.json`](./riemann_95_reduction.json),
     [`riemann_80_reduction.json`](./riemann_80_reduction.json),
     [`brocard_26_reduction.json`](./brocard_26_reduction.json),
     [`brocard_23_reduction.json`](./brocard_23_reduction.json),
     [`brocard_22_reduction.json`](./brocard_22_reduction.json),
     [`brocard_21_reduction.json`](./brocard_21_reduction.json),
     [`kurepa_18_reduction.json`](./kurepa_18_reduction.json),
     [`weak_collatz_41_reduction.json`](./weak_collatz_41_reduction.json),
     [`weak_collatz_27_reduction.json`](./weak_collatz_27_reduction.json),
     [`weak_collatz_17_reduction.json`](./weak_collatz_17_reduction.json),
     [`weak_collatz_16_reduction.json`](./weak_collatz_16_reduction.json), and
     [`weak_collatz_15_reduction.json`](./weak_collatz_15_reduction.json),
     [`lemoine_24_reduction.json`](./lemoine_24_reduction.json), and
     [`catalan_mersenne_16_reduction.json`](./catalan_mersenne_16_reduction.json), covering **twenty**
     state reductions (`Goldbach21`, `Goldbach19`, `Zf380`, `Zf173`, `Riemann104`, `Riemann95`, `Riemann80`, `ErdosTernary14`, `Brocard26`, `Brocard23`, `Brocard22`, `Brocard21`,
     `Kurepa18`, `WeakCollatz41`, `WeakCollatz27`, `WeakCollatz17`, `WeakCollatz16`, `WeakCollatz15`, `Lemoine24`, `CatalanMersenne16`), all
     four ZF machine-to-proof-search equivalences (`halts_zf393_iff_zfInconsistent`,
     `Zf380.Semantics.halts_candidate_iff_zfInconsistent`,
     `Zf173.Semantics.halts_candidate_iff_zfInconsistent`,
     `halts_zf432_iff_wadeZFInconsistent`), first-order `PA` consistency and $\Sigma_1^0$
     adequacy (`not_paProvable_false`, `paHalts_holds_iff_halts`,
     `paZFInconsistent_holds_iff_zfInconsistent`), the `brocard_27`, `brocard_26`, `brocard_23`, `brocard_22`, and `brocard_21`
     equivalences `Brocard27.halts_brocard27_iff_exists_square`,
     `Brocard26.Semantics.halts_candidate_iff_exists_square`,
     `Brocard23.Semantics.halts_candidate_iff_exists_square`,
     `Brocard22.Semantics.halts_candidate_iff_exists_square`, and
     `Brocard21.Semantics.halts_candidate_iff_exists_square`, the Weak Collatz nontrivial-cycle and
     Böhm–Sontacchi Diophantine equivalences, the `legendre_21` equivalence
     `Legendre21.halts_legendre21_iff_exists_gap`, the `kurepa_19` and `kurepa_18` equivalences
     `Kurepa19.halts_kurepa19_iff_exists_dvd` and `Kurepa18.Semantics.halts_candidate_iff_exists_dvd`,
     the `oppermann_22` equivalence
     `Oppermann22.halts_oppermann22_iff_exists_gap`, the `legendre_20` and `oppermann_21`
     equivalences `Legendre20.halts_legendre20_iff_exists_gap` and
     `Oppermann21.halts_oppermann21_iff_exists_gap`, the `lemoine_25` and `lemoine_24` equivalences
     `Lemoine25.halts_lemoine25_iff_exists_counterexample` and
     `Lemoine24.Semantics.halts_candidate_iff_exists_counterexample`, the `catalan_mersenne_18`
     and `catalan_mersenne_16` equivalences `CatalanMersenne18.halts_catalanMersenne18_iff_exists_composite` and
     `CatalanMersenne16.Semantics.halts_candidate_iff_exists_composite`, and the
     `odd_perfect_24` equivalence `OddPerfect24.halts_oddPerfect24_iff_exists_divisorSum` (75 theorems total). Disallowing
     `Classical.choice` blocks classical `Con(ZF)` shortcuts (`not_zfInconsistent` in `ZFSet.{0}` or
     `Classical.em` + `digama0/ConZF`) for `Halts M ↔ ZFInconsistent`, while deeply embedded
     `PAProvable` provides a weak first-order metatheory strictly below `ZF` (see
     [`Cryptids/Semantics/README.md`](../Cryptids/Semantics/README.md#foundational-note-conzf-in-lean-and-constructive-equivalence)).
   - **`["propext", "Quot.sound", "Classical.choice"]`:** allowed in [`all.json`](./all.json),
     [`busy_beaver.json`](./busy_beaver.json), and the classical model-theoretic /
     analytic configs (`pa_semantics.json`, `zf_173.json`, `zf_157.json`, `zf_393.json`, `zf_semantics.json`,
     `goldbach_semantics.json`, `riemann_80.json`, `riemann_95.json`, `riemann_120.json`, `riemann_semantics.json`,
     `erdos_ternary_15.json`, `erdos_ternary_14.json`, `brocard_27.json`, `brocard_26.json`,
     `brocard_23.json`, `brocard_22.json`, `brocard_21.json`, `weak_collatz_75.json`,
     `weak_collatz_41.json`, `weak_collatz_27.json`, `weak_collatz_17.json`,
     `weak_collatz_16.json`, `weak_collatz_15.json`, `legendre_21.json`, `kurepa_19.json`, `kurepa_18.json`,
     `oppermann_22.json`, `legendre_20.json`, `oppermann_21.json`, `lemoine_25.json`, `lemoine_24.json`,
     `catalan_mersenne_18.json`, `catalan_mersenne_16.json`, `odd_perfect_24.json`).
3. The exported proof terms are accepted by the Lean default kernel.

## Configurations

| Config File | Challenge Module | Solution Module | Permitted Axioms | Verified Theorems |
| :--- | :--- | :--- | :--- | :--- |
| [`zero_axioms.json`](./zero_axioms.json) | `Challenge` | `Cryptids` | *(none)* (`[]`) | All 22 zero-axiom theorems: all 21 `candidate_fewer_states` theorems (`Goldbach21`, `Goldbach19`, `Zf380`, `Zf173`, `Riemann104`, `Riemann95`, `Riemann80`, `ErdosTernary14`, `Brocard26`, `Brocard23`, `Brocard22`, `Brocard21`, `Kurepa18`, `WeakCollatz41`, `WeakCollatz27`, `WeakCollatz17`, `WeakCollatz16`, `WeakCollatz15`, `Lemoine24`, `CatalanMersenne16`, `Zf157`) and syntactic `PA` consistency (`not_paProvable_false`) |
| [`constructive.json`](./constructive.json) | `Challenge` | `Cryptids` | `propext`, `Quot.sound` | All 75 constructive theorems: 20 state reductions (`Goldbach21`, `Goldbach19`, `Zf380`, `Zf173`, `Riemann104`, `Riemann95`, `Riemann80`, `ErdosTernary14`, `Brocard26`, `Brocard23`, `Brocard22`, `Brocard21`, `Kurepa18`, `WeakCollatz41`, `WeakCollatz27`, `WeakCollatz17`, `WeakCollatz16`, `WeakCollatz15`, `Lemoine24`, `CatalanMersenne16`), all 4 ZF proof-search equivalences (`zf_393`, `zf_380`, `zf_173`, `zf_432`), first-order `PA` consistency & $\Sigma_1^0$ adequacy (`not_paProvable_false`, `paHalts_holds_iff_halts`, `paZFInconsistent_holds_iff_zfInconsistent`), `Brocard27.halts_brocard27_iff_exists_square`, `Brocard26.Semantics.halts_candidate_iff_exists_square`, `Brocard23.Semantics.halts_candidate_iff_exists_square`, `Brocard22.Semantics.halts_candidate_iff_exists_square`, `Brocard21.Semantics.halts_candidate_iff_exists_square`, the `WeakCollatz75`, `WeakCollatz41`, `WeakCollatz27`, `WeakCollatz17`, `WeakCollatz16`, and `WeakCollatz15` nontrivial-cycle and Böhm–Sontacchi Diophantine equivalences, `Legendre21.halts_legendre21_iff_exists_gap`, `Kurepa19.halts_kurepa19_iff_exists_dvd`, `Kurepa18.Semantics.halts_candidate_iff_exists_dvd`, `Oppermann22.halts_oppermann22_iff_exists_gap`, `Legendre20.halts_legendre20_iff_exists_gap`, `Oppermann21.halts_oppermann21_iff_exists_gap`, `Lemoine25.halts_lemoine25_iff_exists_counterexample`, `Lemoine24.Semantics.halts_candidate_iff_exists_counterexample`, `CatalanMersenne18.halts_catalanMersenne18_iff_exists_composite`, `CatalanMersenne16.Semantics.halts_candidate_iff_exists_composite`, and `OddPerfect24.halts_oddPerfect24_iff_exists_divisorSum` |
| [`all.json`](./all.json) | `Challenge` | `Cryptids` | `propext`, `Quot.sound`, `Classical.choice` | All 127 conjecture-checking state-reduction, equivalence, `PA` metatheory & internalized `ZF` provability, and semantics theorems |
| [`pa_semantics.json`](./pa_semantics.json) | `Challenge` | `Cryptids.Semantics.PA` | `propext`, `Quot.sound`, `Classical.choice` | `not_paProvable_false`, `paHalts_holds_iff_halts`, `paZFInconsistent_holds_iff_zfInconsistent`, `paProvable_sound_nat`, `paProvable_halts_zf380_iff_zf393`, `paProvable_halts_zf393_iff_zfInconsistent`, `paProvable_halts_zf173_iff_zf380`, `paProvable_halts_zf173_iff_zfInconsistent`, `paProvable_halts_zf157_iff_zf173`, `paProvable_halts_zf157_iff_zfInconsistent`, `paProvable_halts_zf380_iff_zfInconsistent` |
| [`busy_beaver.json`](./busy_beaver.json) | `BusyBeaverChallenge` | `BusyBeaver` | `propext`, `Quot.sound`, `Classical.choice` | All 1,049 `BB(6)`, `BB(3, 3)`, and `BB(2, 5)` holdout Level A, Level B, resolved `IsHalt` / `IsNotHalt`, and hardness-evidence theorems (`has_fixed_arity_reduction`, `is_closed_stack_pattern_set`, `has_stacked_collatz_reduction`, `has_stack_reduction`, `has_transducer_reduction`, `is_valid_acceleration`, `isHalt_iff_acceleration`, `is_valid_highLevel_acceleration`, `isHalt_iff_highLevel_acceleration`, `acceleration_iff_highLevel_acceleration`, `is_halt`, `is_not_halt`, `HardnessEvidence.*`, `has_one_sided_word_stack_reduction`, `has_word_run_reduction`, `has_segmented_reduction`, `has_odometer_reduction`, `drain_mersenne_into_blank`, `halting_dbl_cone`) |
| [`a6.json`](./a6.json) | `BusyBeaverChallenge` | `BusyBeaver.BB6.NonHalt.M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH` | `propext`, `Quot.sound`, `Classical.choice` | A6 `is_not_halt` |
| [`mixed_radix_bistack.json`](./mixed_radix_bistack.json) | `BusyBeaverChallenge` | `BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD` | `propext`, `Quot.sound`, `Classical.choice` | `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`: `is_valid_acceleration`, `isHalt_iff_acceleration`, `drain_mersenne_into_blank`, `halting_dbl_cone` |
| [`goldbach_21.json`](./goldbach_21.json) | `Challenge` | `Cryptids.Goldbach21` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`goldbach_19_reduction.json`](./goldbach_19_reduction.json) | `Challenge` | `Cryptids.Goldbach19` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`goldbach_19.json`](./goldbach_19.json) | `Challenge` | `Cryptids.Semantics.Goldbach19` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_not_goldbach` |
| [`goldbach_semantics.json`](./goldbach_semantics.json) | `Challenge` | `Cryptids.Semantics.Goldbach` | `propext`, `Quot.sound`, `Classical.choice` | `halts_reference_iff_not_goldbach`, `halts_candidate_iff_not_goldbach` |
| [`zf_380.json`](./zf_380.json) | `Challenge` | `Cryptids.Zf380` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`zf_173_constructive.json`](./zf_173_constructive.json) | `Challenge` | `Cryptids.Zf173` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_zfInconsistent` |
| [`zf_173.json`](./zf_173.json) | `Challenge` | `Cryptids.Zf173` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_zfInconsistent`, `not_halts_candidate` |
| [`zf_157.json`](./zf_157.json) | `Challenge` | `Cryptids.Zf157` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_zfInconsistent`, `not_halts_candidate` |
| [`zf_393.json`](./zf_393.json) | `Challenge` | `Cryptids.Semantics.Zf393` | `propext`, `Quot.sound`, `Classical.choice` | `halts_zf393_iff_zfInconsistent`, `not_halts_zf393`, `halts_candidate_iff_zfInconsistent`, `not_halts_candidate` |
| [`zf_semantics.json`](./zf_semantics.json) | `Challenge` | `Cryptids.Semantics.Zf` | `propext`, `Quot.sound`, `Classical.choice` | `zfProvable_sound_zfSet`, `not_zfInconsistent`, `halts_zf432_iff_wadeZFInconsistent` |
| [`riemann_104.json`](./riemann_104.json) | `Challenge` | `Cryptids.Riemann104` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`riemann_95_reduction.json`](./riemann_95_reduction.json) | `Challenge` | `Cryptids.Riemann95` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`riemann_95.json`](./riemann_95.json) | `Challenge` | `Cryptids.Semantics.Riemann95` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_not_riemannHypothesis` |
| [`riemann_80_reduction.json`](./riemann_80_reduction.json) | `Challenge` | `Cryptids.Riemann80` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`riemann_80.json`](./riemann_80.json) | `Challenge` | `Cryptids.Semantics.Riemann80` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_not_riemannHypothesis` |
| [`riemann_120.json`](./riemann_120.json) | `Challenge` | `Cryptids.Semantics.Riemann120` | `propext`, `Quot.sound`, `Classical.choice` | `halts_riemann120_iff_not_riemannHypothesis`, `halts_candidate_iff_not_riemannHypothesis` |
| [`riemann_semantics.json`](./riemann_semantics.json) | `Challenge` | `Cryptids.Semantics.Riemann` | `propext`, `Quot.sound`, `Classical.choice` | `halts_riemann744_iff_exists_counterexample`, `halts_riemann744_iff_not_riemannHypothesis` |
| [`erdos_ternary_15.json`](./erdos_ternary_15.json) | `Challenge` | `Cryptids.Semantics.ErdosTernary15` | `propext`, `Quot.sound`, `Classical.choice` | `halts_erdosTernary15_iff_exists_counterexample`, `halts_erdosTernary15_iff_not_erdosTernary` |
| [`erdos_ternary_14.json`](./erdos_ternary_14.json) | `Challenge` | `Cryptids.Semantics.ErdosTernary14` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_not_erdosTernary` |
| [`brocard_27.json`](./brocard_27.json) | `Challenge` | `Cryptids.Semantics.Brocard27` | `propext`, `Quot.sound`, `Classical.choice` | `halts_brocard27_iff_exists_square`, `halts_brocard27_iff_not_brocard` |
| [`brocard_26_reduction.json`](./brocard_26_reduction.json) | `Challenge` | `Cryptids.Brocard26` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`brocard_26.json`](./brocard_26.json) | `Challenge` | `Cryptids.Semantics.Brocard26` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_square`, `halts_candidate_iff_not_brocard` |
| [`brocard_23.json`](./brocard_23.json) | `Challenge` | `Cryptids.Semantics.Brocard23` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_square`, `halts_candidate_iff_not_brocard` |
| [`brocard_23_reduction.json`](./brocard_23_reduction.json) | `Challenge` | `Cryptids.Brocard23` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`brocard_22.json`](./brocard_22.json) | `Challenge` | `Cryptids.Semantics.Brocard22` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_square`, `halts_candidate_iff_not_brocard` |
| [`brocard_22_reduction.json`](./brocard_22_reduction.json) | `Challenge` | `Cryptids.Brocard22` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`brocard_21.json`](./brocard_21.json) | `Challenge` | `Cryptids.Semantics.Brocard21` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_square`, `halts_candidate_iff_not_brocard` |
| [`brocard_21_reduction.json`](./brocard_21_reduction.json) | `Challenge` | `Cryptids.Brocard21` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`weak_collatz_75.json`](./weak_collatz_75.json) | `Challenge` | `Cryptids.Semantics.WeakCollatz75` | `propext`, `Quot.sound`, `Classical.choice` | `halts_weakCollatz75_iff_exists_cycle`, `halts_weakCollatz75_iff_bohmSontacchi`, `halts_weakCollatz75_iff_not_weakCollatz` |
| [`weak_collatz_41_reduction.json`](./weak_collatz_41_reduction.json) | `Challenge` | `Cryptids.WeakCollatz41` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`weak_collatz_41.json`](./weak_collatz_41.json) | `Challenge` | `Cryptids.Semantics.WeakCollatz41` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_cycle`, `halts_candidate_iff_bohmSontacchi`, `halts_candidate_iff_not_weakCollatz` |
| [`weak_collatz_27_reduction.json`](./weak_collatz_27_reduction.json) | `Challenge` | `Cryptids.WeakCollatz27` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`weak_collatz_27.json`](./weak_collatz_27.json) | `Challenge` | `Cryptids.Semantics.WeakCollatz27` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_cycle`, `halts_candidate_iff_bohmSontacchi`, `halts_candidate_iff_not_weakCollatz` |
| [`weak_collatz_17_reduction.json`](./weak_collatz_17_reduction.json) | `Challenge` | `Cryptids.WeakCollatz17` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`weak_collatz_17.json`](./weak_collatz_17.json) | `Challenge` | `Cryptids.Semantics.WeakCollatz17` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_cycle`, `halts_candidate_iff_bohmSontacchi`, `halts_candidate_iff_not_weakCollatz` |
| [`weak_collatz_16_reduction.json`](./weak_collatz_16_reduction.json) | `Challenge` | `Cryptids.WeakCollatz16` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`weak_collatz_16.json`](./weak_collatz_16.json) | `Challenge` | `Cryptids.Semantics.WeakCollatz16` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_cycle`, `halts_candidate_iff_bohmSontacchi`, `halts_candidate_iff_not_weakCollatz` |
| [`weak_collatz_15_reduction.json`](./weak_collatz_15_reduction.json) | `Challenge` | `Cryptids.WeakCollatz15` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`weak_collatz_15.json`](./weak_collatz_15.json) | `Challenge` | `Cryptids.Semantics.WeakCollatz15` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_cycle`, `halts_candidate_iff_bohmSontacchi`, `halts_candidate_iff_not_weakCollatz` |
| [`legendre_21.json`](./legendre_21.json) | `Challenge` | `Cryptids.Semantics.Legendre21` | `propext`, `Quot.sound`, `Classical.choice` | `halts_legendre21_iff_exists_gap`, `halts_legendre21_iff_not_legendre` |
| [`kurepa_19.json`](./kurepa_19.json) | `Challenge` | `Cryptids.Semantics.Kurepa19` | `propext`, `Quot.sound`, `Classical.choice` | `halts_kurepa19_iff_exists_dvd`, `halts_kurepa19_iff_not_kurepa` |
| [`kurepa_18.json`](./kurepa_18.json) | `Challenge` | `Cryptids.Semantics.Kurepa18` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_dvd`, `halts_candidate_iff_not_kurepa` |
| [`kurepa_18_reduction.json`](./kurepa_18_reduction.json) | `Challenge` | `Cryptids.Kurepa18` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`oppermann_22.json`](./oppermann_22.json) | `Challenge` | `Cryptids.Semantics.Oppermann22` | `propext`, `Quot.sound`, `Classical.choice` | `halts_oppermann22_iff_exists_gap`, `halts_oppermann22_iff_not_oppermann` |
| [`legendre_20.json`](./legendre_20.json) | `Challenge` | `Cryptids.Semantics.Legendre20` | `propext`, `Quot.sound`, `Classical.choice` | `halts_legendre20_iff_exists_gap`, `halts_legendre20_iff_not_legendre` |
| [`oppermann_21.json`](./oppermann_21.json) | `Challenge` | `Cryptids.Semantics.Oppermann21` | `propext`, `Quot.sound`, `Classical.choice` | `halts_oppermann21_iff_exists_gap`, `halts_oppermann21_iff_not_oppermann` |
| [`lemoine_25.json`](./lemoine_25.json) | `Challenge` | `Cryptids.Semantics.Lemoine25` | `propext`, `Quot.sound`, `Classical.choice` | `halts_lemoine25_iff_exists_counterexample`, `halts_lemoine25_iff_not_lemoine` |
| [`lemoine_24.json`](./lemoine_24.json) | `Challenge` | `Cryptids.Semantics.Lemoine24` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_counterexample`, `halts_candidate_iff_not_lemoine` |
| [`lemoine_24_reduction.json`](./lemoine_24_reduction.json) | `Challenge` | `Cryptids.Lemoine24` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`catalan_mersenne_18.json`](./catalan_mersenne_18.json) | `Challenge` | `Cryptids.Semantics.CatalanMersenne18` | `propext`, `Quot.sound`, `Classical.choice` | `halts_catalanMersenne18_iff_exists_composite`, `halts_catalanMersenne18_iff_not_catalanMersenne` |
| [`catalan_mersenne_16.json`](./catalan_mersenne_16.json) | `Challenge` | `Cryptids.Semantics.CatalanMersenne16` | `propext`, `Quot.sound`, `Classical.choice` | `candidate_fewer_states`, `candidate_equivalent`, `halts_candidate_iff_exists_composite`, `halts_candidate_iff_not_catalanMersenne` |
| [`catalan_mersenne_16_reduction.json`](./catalan_mersenne_16_reduction.json) | `Challenge` | `Cryptids.CatalanMersenne16` | `propext`, `Quot.sound` | `candidate_fewer_states`, `candidate_equivalent` |
| [`odd_perfect_24.json`](./odd_perfect_24.json) | `Challenge` | `Cryptids.Semantics.OddPerfect24` | `propext`, `Quot.sound`, `Classical.choice` | `halts_oddPerfect24_iff_exists_divisorSum`, `halts_oddPerfect24_iff_exists_odd_perfect`, `halts_oddPerfect24_iff_not_oddPerfect` |

The focused [`a6.json`](a6.json) configuration checks the A6 `IsNotHalt`
theorem against `BusyBeaverChallenge`, using only its machine module as the
solution import. It uses the same three-axiom policy as the full Busy Beaver
configuration.

## Usage

From the repository root (with `bwrap` installed):

```bash
lake exe cache get
lake comparator --config comparator/zero_axioms.json
lake comparator --config comparator/constructive.json
lake comparator --config comparator/all.json
lake comparator --config comparator/busy_beaver.json
```
