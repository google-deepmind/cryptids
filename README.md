# Cryptids: Formally Verified Conjecture-Checking & Busy Beaver Turing Machines

This repository contains two Lean 4 (`v4.35.0-rc4`) formalization libraries for small Turing machines whose halting behavior encodes deep mathematical problems or complex dynamical invariants:

1. **[Conjecture-Checking Turing Machines (`Cryptids/`)](Cryptids/README.md)** — Certified state reductions (`goldbach_21`, `goldbach_19`, `zf_380`, `zf_173`, `riemann_95`, `erdos_ternary_14`, `brocard_26`, `brocard_23`, `weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`, `weak_collatz_15`) and end-to-end Lean 4 mathematical semantics proofs (`Halts M ↔ ...`) for **Goldbach's Conjecture**, **ZF Set Theory Consistency**, the **Riemann Hypothesis**, **Erdős's ternary conjecture**, **Brocard's problem** (`brocard_27`, `brocard_26`, and `brocard_23`, `27 → 26 → 23` states), **Tao's Weak Collatz Conjecture** (`weak_collatz_75`, `weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`, and `weak_collatz_15`), **Legendre's conjecture** (`legendre_21` and `legendre_20`, new 21- and 20-state machines), **Kurepa's left factorial conjecture** (`kurepa_19`, a new 19-state machine), **Oppermann's conjecture** (`oppermann_22` and `oppermann_21`, new 22- and 21-state machines), and **Lemoine's conjecture** (`lemoine_25`, a 25-state machine).
2. **[Busy Beaver Holdouts (`BusyBeaver/`)](BusyBeaver/README.md)** — Kernel-verified behavioral proofs (`IsHalt`, `IsNotHalt`, `HasCollatzReduction`, `HasStackedCollatzReduction`, `IsValidAcceleration`) for **Busy Beaver 6 (`BB(6)`)** and **Busy Beaver (3, 3) (`BB(3, 3)`)** holdouts—covering both community-documented machines and novel Collatz-like accelerations discovered via the autonomous agentic pipeline of [*At the Limits of Computability: Steps Towards Autonomous AI Discovery on the Busy Beaver Frontier*](https://arxiv.org/abs/2610.22603) (some are potential Cryptids, subject to community acceptance)—connected to `ConjectureMachines.Machine` via [`BusyBeaver/Bridge.lean`](BusyBeaver/Bridge.lean).

## Overview

| Library | Scope | Key Results | Documentation |
| :--- | :--- | :--- | :--- |
| [`Cryptids/`](Cryptids/) | `(Q, 2)` Turing machines for Goldbach, ZF consistency, the Riemann Hypothesis, Erdős's ternary conjecture, Brocard's problem, Tao's Weak Collatz Conjecture, Legendre's conjecture, Kurepa's left factorial conjecture, Oppermann's conjecture, and Lemoine's conjecture | Certified state reductions (`25 → 21 → 19`, `393 → 380`, plus `zf_173` reduced from James Chang's `ZF192` (`192 → 173`) and proved halting-equivalent to `zf_380` (`380 → 173`), `120 → 104 → 95`, `15 → 14`, `27 → 26 → 23`, `75 → 41 → 27 → 17 → 16 → 15`), a 27-state Brocard reference machine (`brocard_27`) reduced to 26 (`brocard_26`) and 23 (`brocard_23`) states, a 75-state Weak Collatz reference machine, 21- and 20-state Legendre machines, a 19-state Kurepa machine, 22- and 21-state Oppermann machines, a 25-state Lemoine machine, and end-to-end halting equivalences (`Halts M ↔ ¬ GoldbachConjecture`, `ZFInconsistent`, `¬ RiemannHypothesis`, `¬ ErdosTernaryConjecture`, `¬ BrocardConjecture`, `¬ WeakCollatzConjecture`, `¬ LegendreConjecture`, `¬ KurepaConjecture`, `¬ OppermannConjecture`, `¬ LemoineConjecture`) | [`Cryptids/README.md`](Cryptids/README.md), [`Cryptids/Semantics/README.md`](Cryptids/Semantics/README.md) |
| [`BusyBeaver/`](BusyBeaver/) | `BB(6)` `(6, 2)` and `BB(3, 3)` `(3, 3)` holdout Turing machines (some are potential Cryptids, subject to community acceptance) | Shared execution semantics (`BusyBeaver/Defs.lean`), foundational lemmas (`BusyBeaver/Basic.lean`), RLE loader and `ConjectureMachines` bridge (`BusyBeaver/Bridge.lean`), and certified behavioral proofs in [`BusyBeaver/BB6/`](BusyBeaver/BB6/README.md) (464 reductions & potential cryptids across 7 [`Accelerations/`](BusyBeaver/BB6/Accelerations/README.md) subdirectories + 228 resolved [`Halt/`](BusyBeaver/BB6/Halt/) and [`NonHalt/`](BusyBeaver/BB6/NonHalt/) proofs, plus hardness evidence) and [`BusyBeaver/BB33/`](BusyBeaver/BB33/README.md) (6 machines) | [`BusyBeaver/README.md`](BusyBeaver/README.md), [`BusyBeaver/BB6/README.md`](BusyBeaver/BB6/README.md), [`BusyBeaver/BB6/Accelerations/README.md`](BusyBeaver/BB6/Accelerations/README.md), [`BusyBeaver/BB33/README.md`](BusyBeaver/BB33/README.md) |

All Lean 4 proofs are checked by the kernel without `sorry` and audited in CI across three axiom tiers:
- **Zero-Axiom (`[]` — pure `CIC`, no axioms whatsoever):** Specification definitions (`ListBlank`, `Tape`, `Halts`, `Machine`, `BundledMachine`, `candidate`, `reference`, `PAProvable`) represent half-tapes concretely as canonical blank-trimmed lists rather than quotients, and all fourteen `candidate_fewer_states` theorems together with syntactic first-order `PA` consistency (`not_paProvable_false`) depend on **zero axioms (`[]`)**, audited in CI via [`comparator/zero_axioms.json`](comparator/zero_axioms.json).
- **Constructive (`["propext", "Quot.sound"]`, no `Classical.choice`):** **All fourteen** state reductions ([`Goldbach21.lean`](Cryptids/Goldbach21.lean), [`Goldbach19.lean`](Cryptids/Goldbach19.lean), [`Zf380.lean`](Cryptids/Zf380.lean), [`Zf173.lean`](Cryptids/Zf173.lean), [`Riemann104.lean`](Cryptids/Riemann104.lean), [`Riemann95.lean`](Cryptids/Riemann95.lean), [`ErdosTernary14.lean`](Cryptids/ErdosTernary14.lean), [`Brocard26.lean`](Cryptids/Brocard26.lean), [`Brocard23.lean`](Cryptids/Brocard23.lean), [`WeakCollatz41.lean`](Cryptids/WeakCollatz41.lean), [`WeakCollatz27.lean`](Cryptids/WeakCollatz27.lean), [`WeakCollatz17.lean`](Cryptids/WeakCollatz17.lean), [`WeakCollatz16.lean`](Cryptids/WeakCollatz16.lean), [`WeakCollatz15.lean`](Cryptids/WeakCollatz15.lean)), all ZF machine-to-proof-search equivalences (`halts_zf393_iff_zfInconsistent`, `Zf380.Semantics.halts_candidate_iff_zfInconsistent`, `Zf173.Semantics.halts_candidate_iff_zfInconsistent`, `halts_zf432_iff_wadeZFInconsistent`), first-order Peano Arithmetic (`PAProvable`) consistency and $\Sigma_1^0$ standard-model adequacy (`not_paProvable_false`, `paHalts_holds_iff_halts`, `paZFInconsistent_holds_iff_zfInconsistent` in [`Cryptids/Semantics/PA/`](Cryptids/Semantics/PA/)), the `brocard_27`, `brocard_26`, and `brocard_23` equivalences `Halts M ↔ ∃ n, 7 < n ∧ IsSquare (n! + 1)` ([`Brocard27.lean`](Cryptids/Brocard27.lean), [`Semantics/Brocard27.lean`](Cryptids/Semantics/Brocard27.lean), [`Brocard26.lean`](Cryptids/Brocard26.lean), [`Semantics/Brocard26.lean`](Cryptids/Semantics/Brocard26.lean), [`Brocard23.lean`](Cryptids/Brocard23.lean), [`Semantics/Brocard23.lean`](Cryptids/Semantics/Brocard23.lean)), the `weak_collatz_75`, `weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`, and `weak_collatz_15` nontrivial-cycle and Böhm–Sontacchi Diophantine equivalences, the `legendre_21` equivalence `Halts legendre21 ↔ ∃ n, 1 ≤ n ∧ ∀ p, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2)` ([`Legendre21.lean`](Cryptids/Legendre21.lean), [`Semantics/Legendre21.lean`](Cryptids/Semantics/Legendre21.lean)), the `kurepa_19` equivalence `Halts kurepa19 ↔ ∃ n, 2 < n ∧ n ∣ leftFactorial n` ([`Kurepa19.lean`](Cryptids/Kurepa19.lean), [`Semantics/Kurepa19.lean`](Cryptids/Semantics/Kurepa19.lean)), the `oppermann_22` equivalence `Halts oppermann22 ↔ ∃ n, 2 ≤ n ∧ ((∀ p, p.Prime → ¬ (n ^ 2 - n < p ∧ p < n ^ 2)) ∨ (∀ p, p.Prime → ¬ (n ^ 2 < p ∧ p < n ^ 2 + n)))` ([`Oppermann22.lean`](Cryptids/Oppermann22.lean), [`Semantics/Oppermann22.lean`](Cryptids/Semantics/Oppermann22.lean)), the same equivalences for `legendre_20` and `oppermann_21` ([`Legendre20.lean`](Cryptids/Legendre20.lean), [`Semantics/Legendre20.lean`](Cryptids/Semantics/Legendre20.lean), [`Oppermann21.lean`](Cryptids/Oppermann21.lean), [`Semantics/Oppermann21.lean`](Cryptids/Semantics/Oppermann21.lean); their primality core is [`Core12.lean`](Cryptids/Core12.lean), a variant of the primality kernel of Teruhashisama's `goldbach_19`), and the `lemoine_25` equivalence `Halts lemoine25 ↔ ∃ n, 7 ≤ n ∧ Odd n ∧ ∀ p q, p.Prime → q.Prime → n ≠ p + 2 * q` ([`Lemoine25.lean`](Cryptids/Lemoine25.lean), [`Semantics/Lemoine25.lean`](Cryptids/Semantics/Lemoine25.lean)), audited in CI via [`comparator/constructive.json`](comparator/constructive.json). Because classical Lean (`ZFSet.{0}` in [`Soundness.lean`](Cryptids/Semantics/Zf/Soundness.lean)) proves `¬ ZFInconsistent`—so any non-halting machine would vacuously satisfy `Halts M ↔ ZFInconsistent` under `Classical.choice`—excluding `Classical.choice` blocks classical `Con(ZF)` shortcuts, while deeply embedded `PAProvable` provides a weak first-order metatheory strictly below `ZF` (see [Foundational Note on `Con(ZF)` and Constructive Equivalence](Cryptids/Semantics/README.md#foundational-note-conzf-in-lean-and-constructive-equivalence)).
- **Classical (`["propext", "Classical.choice", "Quot.sound"]`):** First-order `PA` standard-model soundness and object-level `PAProvable` proofs that `zf_173`, `zf_380`, and `zf_393` halt iff `ZF` is inconsistent (`paProvable_sound_nat`, `paProvable_halts_zf380_iff_zf393`, `paProvable_halts_zf393_iff_zfInconsistent`, `paProvable_halts_zf380_iff_zfInconsistent`, `paProvable_halts_zf173_iff_zf380`, `paProvable_halts_zf173_iff_zfInconsistent`; proved semantically in arbitrary `PAModel`s via first-order induction and reflected to `PAProvable` via internal Gödel–Henkin completeness `paProvable_iff_holdsIn_all_models`, which uses `Classical.choice`), set-theoretic soundness and non-halting in `ZFSet.{0}` (`zfProvable_sound_zfSet`, `not_zfInconsistent`, `not_halts_zf393`, `not_halts_candidate`), negated-$\Pi_1^0$ Goldbach equivalence (`¬ GoldbachConjecture`, which uses Markov's Principle), complex-analytic `RiemannHypothesis` equivalences, the `erdos_ternary_15` and `erdos_ternary_14` equivalences with `ErdosTernaryConjecture` (`Nat.digits`, and Markov's Principle for `¬ ErdosTernaryConjecture`), the `brocard_27`, `brocard_26`, and `brocard_23` equivalences with `¬ BrocardConjecture` (Markov's Principle), the `weak_collatz_75`, `weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`, and `weak_collatz_15` equivalences with `¬ WeakCollatzConjecture` (Markov's Principle), the `legendre_21` and `legendre_20` equivalences with `¬ LegendreConjecture` (Markov's Principle), the `kurepa_19` equivalence with `¬ KurepaConjecture` (Markov's Principle), the `oppermann_22` and `oppermann_21` equivalences with `¬ OppermannConjecture` (Markov's Principle), the `lemoine_25` equivalence with `¬ LemoineConjecture` (Markov's Principle), and the `BB(6)` and `BB(3, 3)` holdout proofs, audited via [`comparator/all.json`](comparator/all.json), [`comparator/pa_semantics.json`](comparator/pa_semantics.json), [`comparator/busy_beaver.json`](comparator/busy_beaver.json), and [`comparator/a6.json`](comparator/a6.json).

The [95-state Riemann machine](artifacts/riemann_95/README.md) has a kernel-checked
blank-tape halting equivalence to the 104-state machine and to `¬ RiemannHypothesis`.
Its transition table, complete 3,634-step initializer, and proof guide are included.

## Building and Verifying

Fetch the precompiled Mathlib cache:

```bash
lake exe cache get
```

Build the conjecture-checking library (`Cryptids` and `Challenge`, default targets) and audit with [`leanprover/comparator`](comparator/README.md):

```bash
lake build
lake comparator --config comparator/zero_axioms.json
lake comparator --config comparator/constructive.json
lake comparator --config comparator/all.json
python3 verify.py
```

Build the Busy Beaver library (`BusyBeaver` and `BusyBeaverChallenge`) and audit with [`leanprover/comparator`](comparator/README.md):

```bash
lake build BusyBeaver BusyBeaverChallenge
lake comparator --config comparator/busy_beaver.json
```

## Repository Structure

- [`Cryptids/`](Cryptids/README.md) — Conjecture-checking Turing machines ([`Machines.lean`](Cryptids/Machines.lean), [`Propositions.lean`](Cryptids/Propositions.lean)), state-reduction proofs ([`Goldbach21.lean`](Cryptids/Goldbach21.lean), [`Zf380.lean`](Cryptids/Zf380.lean), [`Zf173.lean`](Cryptids/Zf173.lean), [`Riemann95.lean`](Cryptids/Riemann95.lean)), and end-to-end mathematical semantics ([`Cryptids/Semantics/`](Cryptids/Semantics/README.md)).
- [`BusyBeaver/`](BusyBeaver/README.md) — Busy Beaver holdout specifications ([`Defs.lean`](BusyBeaver/Defs.lean)), foundational lemmas ([`Basic.lean`](BusyBeaver/Basic.lean)), RLE loader and bridge to `ConjectureMachines` ([`Bridge.lean`](BusyBeaver/Bridge.lean)), and machine behavioral proofs.
- [`Challenge.lean`](Challenge.lean), [`BusyBeaverChallenge.lean`](BusyBeaverChallenge.lean) & [`comparator/`](comparator/) — Self-contained target theorem specifications and configuration files for [`leanprover/comparator`](comparator/README.md).
- [`artifacts/`](artifacts/) — Canonical `machine.txt` transition tables and reduction write-ups (except `zf_173`, whose MIT-derived `machine.txt` lives at [`third_party/jamesyc_busybeaver/machine.txt`](third_party/jamesyc_busybeaver/machine.txt)) for [`goldbach_21`](artifacts/goldbach_21/README.md), [`goldbach_19`](artifacts/goldbach_19/README.md), [`zf_380`](artifacts/zf_380/README.md), [`zf_173`](artifacts/zf_173/README.md), [`riemann_104`](artifacts/riemann_104/README.md), [`riemann_95`](artifacts/riemann_95/README.md), [`erdos_ternary_14`](artifacts/erdos_ternary_14/README.md), [`brocard_27`](artifacts/brocard_27/README.md), [`brocard_26`](artifacts/brocard_26/README.md), [`brocard_23`](artifacts/brocard_23/README.md), [`weak_collatz_75`](artifacts/weak_collatz_75/README.md), [`weak_collatz_41`](artifacts/weak_collatz_41/README.md), [`weak_collatz_27`](artifacts/weak_collatz_27/README.md), [`weak_collatz_17`](artifacts/weak_collatz_17/README.md), [`weak_collatz_16`](artifacts/weak_collatz_16/README.md), [`weak_collatz_15`](artifacts/weak_collatz_15/README.md), [`legendre_21`](artifacts/legendre_21/README.md), [`kurepa_19`](artifacts/kurepa_19/README.md), [`oppermann_22`](artifacts/oppermann_22/README.md), [`legendre_20`](artifacts/legendre_20/README.md), [`oppermann_21`](artifacts/oppermann_21/README.md), and [`lemoine_25`](artifacts/lemoine_25/README.md).
- [`baselines/`](baselines/) — Verbatim upstream source files, canonical 5-tuple tables, and [`PROVENANCE.md`](baselines/PROVENANCE.md).
- [`third_party/jamesyc_busybeaver/`](third_party/jamesyc_busybeaver/README.md) — MIT-licensed upstream [`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver) (`ZF192`) machine table and VM verification base, generalized in place for `zf_173`.
- [`RELATED_WORK.md`](RELATED_WORK.md) — Literature lineage and `(Q, 2)` Turing machine conventions.
- [`verify.py`](verify.py) — Standalone Python 3 verification script for the conjecture-checking machines.

## Contributing

Pull requests and issues are welcome, especially for smaller Turing machines for these problems, machines for other conjectures, Busy Beaver holdout proofs, or streamlined Lean proofs. Please also open an issue if you notice anything amiss, such as a missing reference or provenance detail. See [`CONTRIBUTING.md`](CONTRIBUTING.md) for general guidelines.

## Acknowledgements

We thank Eric Wieser for careful review, as well as the Busy Beaver Challenge community, `int-y1` (whose `BusyLean` project pioneered Lean 4 Busy Beaver formalizations and directed-head configuration representations), James Chang (whose MIT-licensed [`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver) `ZF192` machine and VM formalization `zf_173` builds upon directly), Jeff Ketchersid, Mira (`Mira-Cult`), Vladimir Reshetnikov, Elliot Glazer, Shivam Patel, Johannes Riebel, Rohan Ridenour, Christoph Wernhard, Wolfgang Bibel, Yijun Leng, Stefan O'Rear, Yuri Matiyasevich, Scott Aaronson, Adam Yedidia, Andrew Wade, Joseph Shunia, Tristan Stérin, and Damien Woods for the baseline Turing machines, compilers, and ZF constructions, and the Mathlib community.

## License and disclaimer

Copyright 2026 Google LLC

All software is licensed under the Apache License, Version 2.0 (Apache 2.0), except for third-party files under `third_party/`, which retain their upstream licenses (e.g., MIT in [`third_party/jamesyc_busybeaver/LICENSE`](third_party/jamesyc_busybeaver/LICENSE));
you may not use this file except in compliance with the Apache 2.0 license.
You may obtain a copy of the Apache 2.0 license at:
https://www.apache.org/licenses/LICENSE-2.0

All other materials are licensed under the Creative Commons Attribution 4.0
International License (CC-BY). You may obtain a copy of the CC-BY license at:
https://creativecommons.org/licenses/by/4.0/legalcode

Unless required by applicable law or agreed to in writing, all software and
materials distributed here under the Apache 2.0 or CC-BY licenses are
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the licenses for the specific language governing
permissions and limitations under those licenses.

This is not an official Google product.
