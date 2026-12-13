/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines
public import Cryptids.Propositions
public import Cryptids.Goldbach21
public import Cryptids.Goldbach19
public import Cryptids.Riemann104
public import Cryptids.Riemann95
public import Cryptids.Riemann80
public import Cryptids.Riemann120
public import Cryptids.Zf380
public import Cryptids.Zf173
public import Cryptids.Zf157
public import Cryptids.Zf393
public import Cryptids.Semantics.Goldbach
public import Cryptids.Semantics.Goldbach19
public import Cryptids.Semantics.PA
public import Cryptids.Semantics.Riemann
public import Cryptids.Semantics.Riemann120
public import Cryptids.Semantics.Riemann95
public import Cryptids.Semantics.Riemann80
public import Cryptids.Semantics.Zf
public import Cryptids.Semantics.Zf393
public import Cryptids.ErdosTernary15
public import Cryptids.Semantics.ErdosTernary15
public import Cryptids.ErdosTernary14
public import Cryptids.Semantics.ErdosTernary14
public import Cryptids.Brocard27
public import Cryptids.Semantics.Brocard27
public import Cryptids.Brocard26
public import Cryptids.Semantics.Brocard26
public import Cryptids.Brocard23
public import Cryptids.Semantics.Brocard23
public import Cryptids.Brocard22
public import Cryptids.Semantics.Brocard22
public import Cryptids.WeakCollatz75
public import Cryptids.Semantics.WeakCollatz75
public import Cryptids.WeakCollatz41
public import Cryptids.Semantics.WeakCollatz41
public import Cryptids.WeakCollatz27
public import Cryptids.Semantics.WeakCollatz27
public import Cryptids.WeakCollatz17
public import Cryptids.Semantics.WeakCollatz17
public import Cryptids.WeakCollatz16
public import Cryptids.Semantics.WeakCollatz16
public import Cryptids.WeakCollatz15
public import Cryptids.Semantics.WeakCollatz15
public import Cryptids.Legendre21
public import Cryptids.Semantics.Legendre21
public import Cryptids.Kurepa19
public import Cryptids.Semantics.Kurepa19
public import Cryptids.Kurepa18
public import Cryptids.Semantics.Kurepa18
public import Cryptids.Oppermann22
public import Cryptids.Semantics.Oppermann22
public import Cryptids.Core12
public import Cryptids.Legendre20
public import Cryptids.Semantics.Legendre20
public import Cryptids.Oppermann21
public import Cryptids.Semantics.Oppermann21
public import Cryptids.Lemoine25
public import Cryptids.Semantics.Lemoine25
public import Cryptids.Lemoine24
public import Cryptids.Semantics.Lemoine24
public import Cryptids.CatalanMersenne18
public import Cryptids.Semantics.CatalanMersenne18
public import Cryptids.CatalanMersenne16
public import Cryptids.Semantics.CatalanMersenne16
public import Cryptids.OddPerfect24
public import Cryptids.Semantics.OddPerfect24
public import Cryptids.Beal102
public import Cryptids.Semantics.Beal102

/-!
# Certified State Reductions & Formalized Conjecture-Checking Turing Machines

This library formalizes record smaller 2-symbol Turing machines for **Goldbach's Conjecture**
(`25 → 21 → 19` states), **ZF Set Theory Consistency** (`393 → 380 → 173 → 157` states), the **Riemann
Hypothesis** (`120 → 104 → 95 → 80` states), **Erdős's ternary conjecture** (`15 → 14` states),
**Brocard's problem** (`27 → 26 → 23 → 22` states, with machines `brocard_27`, `brocard_26`,
`brocard_23`, and `brocard_22`),
and **Tao's Weak Collatz Conjecture** (`124 → 75 → 41 → 27 → 17 → 16 → 15` states), 21- and
20-state machines for **Legendre's conjecture** (`legendre_21`, `legendre_20`), 19- and 18-state
machines for **Kurepa's left factorial conjecture** (`kurepa_19`, `kurepa_18`), 22- and 21-state
machines for **Oppermann's conjecture** (`oppermann_22`, `oppermann_21`), 25- and 24-state
machines for **Lemoine's conjecture** (`lemoine_25`, `lemoine_24`), an 18-state machine for the
**Catalan–Mersenne conjecture** (`catalan_mersenne_18`), Pascal Ochem's 24-state machine for
the **odd perfect number conjecture** (`odd_perfect_24`), as well as complete Lean 4
formalizations of all publicly known baseline machines
(`goldbach_25`, `zf_432`, `zf_393`, `riemann_744`, `riemann_120`, `erdos_ternary_15`),
linking every machine's blank-tape halting problem to Mathlib's statements:

- `Cryptids.Propositions` — Shared definitions of `GoldbachConjecture`,
  `MatiyasevichRiemannCounterexample`, `ZFInconsistent`, `WadeZFInconsistent`,
  `ErdosTernaryConjecture`, and deeply embedded first-order Peano Arithmetic (`PATerm`,
  `PAFormula`, `PAProvable`, `paHalts`, `paZFInconsistent`).
- `Cryptids.Machines` — Turing machine execution model, bundled machines (`BundledMachine`), and
  machine table definitions (`ConjectureMachines.Machines.*`).
- `Cryptids.Goldbach21`, `Cryptids.Zf380`, `Cryptids.Riemann104` — Proofs of
  `candidate.states < reference.states` and `Halts candidate ↔ Halts reference`.
- `Cryptids.Zf393`, `Cryptids.Semantics.Zf393` — Wade's 393-state ZF machine (`zf393`), our
  380-state reduction (`zf380`), and end-to-end proofs of
  `ConjectureMachines.Zf393.halts_zf393_iff_zfInconsistent`,
  `ConjectureMachines.Zf393.not_halts_zf393`,
  `ConjectureMachines.Zf380.Semantics.halts_candidate_iff_zfInconsistent`, and
  `ConjectureMachines.Zf380.Semantics.not_halts_candidate`.
- `Cryptids.Riemann120`, `Cryptids.Semantics.Riemann120` — Shunia's 120-state Riemann Hypothesis
  machine (`riemann120`), our 104-state reduction (`riemann104`), and end-to-end proofs of
  `ConjectureMachines.Riemann120.halts_riemann120_iff_not_riemannHypothesis` and
  `ConjectureMachines.Riemann104.Semantics.halts_candidate_iff_not_riemannHypothesis`.
- `Cryptids.Riemann95`, `Cryptids.Semantics.Riemann95` — A 95-state machine with an exact
  3,634-step blank initializer, unconditional equivalence to the 104-state machine, and
  `Halts candidate ↔ ¬ RiemannHypothesis`.
- `Cryptids.Riemann80`, `Cryptids.Semantics.Riemann80` — An 80-state machine (`95 → 80`, `-15`
  states) compiling Shunia's 5-register `ShuniaCounterexample` criterion onto `ZfThirdParty`'s
  `LeftShiftArithHW` + `DAGTree 5` VM with a 3-state blank-tape bootloader (`1,769` steps to
  canonical site `47`), constructive `candidate_equivalent` relative to `Riemann95`, and
  unconditional `Halts candidate ↔ ¬ RiemannHypothesis`.
- `Cryptids.Semantics.PA` — First-order Peano Arithmetic metatheory and internalized `ZF`
  reductions: arbitrary `[PAModel M]` soundness (`paProvable_sound`, `paProvable_sound_nat`),
  constructive consistency (`not_paProvable_false`), constructive $\Sigma_1^0$ standard-model
  adequacy (`paHalts_holds_iff_halts`, `paZFInconsistent_holds_iff_zfInconsistent`), Gödel–Henkin
  completeness (`paProvable_iff_holdsIn_all_models`), and object-level `PAProvable` proofs that
  `zf_380` and `zf_393` halt iff `ZF` is inconsistent (`paProvable_halts_zf380_iff_zf393`,
  `paProvable_halts_zf393_iff_zfInconsistent`, `paProvable_halts_zf380_iff_zfInconsistent`).
- `Cryptids.Zf157`, `Cryptids.Semantics.PA.Zf157` — A 157-state ZF consistency machine (`zf157`,
  `173 → 157` states): `paProvable_halts_zf157_iff_zfInconsistent` and
  `paProvable_halts_zf157_iff_zf173` inside `PAProvable`, and through the standard model
  `ConjectureMachines.Zf157.Semantics.halts_candidate_iff_zfInconsistent`,
  `ConjectureMachines.Zf157.Semantics.not_halts_candidate` and `candidate_equivalent`
  (`Halts candidate ↔ Halts reference`) relative to `zf_173`.
- `Cryptids.ErdosTernary15`, `Cryptids.Semantics.ErdosTernary15` — Stérin and Woods's 15-state
  machine for Erdős's ternary conjecture (`erdosTernary15`), with a constructive proof of
  `Halts erdosTernary15 ↔ ∃ n, 8 < n ∧ 2 ∉ pw n` and end-to-end proofs of
  `ConjectureMachines.ErdosTernary15.halts_erdosTernary15_iff_exists_counterexample` and
  `ConjectureMachines.ErdosTernary15.halts_erdosTernary15_iff_not_erdosTernary`.
- `Cryptids.ErdosTernary14`, `Cryptids.Semantics.ErdosTernary14` — Stérin's 14-state machine for
  the same conjecture (`erdosTernary14`), with constructive proofs of
  `Halts erdosTernary14 ↔ ∃ n, 8 < n ∧ 2 ∉ pw n` and `Halts candidate ↔ Halts reference` relative to
  `erdosTernary15`, and
  `ConjectureMachines.ErdosTernary14.Semantics.halts_candidate_iff_not_erdosTernary`.
- `Cryptids.Brocard27`, `Cryptids.Semantics.Brocard27` — A 27-state machine for Brocard's problem
  (`brocard27`), with constructive proofs of `Halts brocard27 ↔ ∃ n, 8 ≤ n ∧ IsTri (V n)`
  (`V n = n! / 8`) and `ConjectureMachines.Brocard27.halts_brocard27_iff_exists_square`
  (`Halts brocard27 ↔ ∃ n, 7 < n ∧ IsSquare (n! + 1)`), and
  `ConjectureMachines.Brocard27.halts_brocard27_iff_not_brocard`.
- `Cryptids.Brocard26`, `Cryptids.Semantics.Brocard26` — A 26-state compression (`brocard26`,
  `27 → 26` states) merging `X` into `Bs` via `M1` → `M2`, using a self-terminating suppressed-
  success re-test and a 70-step zero-extra-state blank-tape bootstrap (`51/51` active cells
  visited by step `1,460`), with constructive proofs of `candidate_equivalent`
  (`Halts candidate ↔ Halts reference`) and `Semantics.halts_candidate_iff_exists_square`, and
  `Semantics.halts_candidate_iff_not_brocard`.
- `Cryptids.Brocard23`, `Cryptids.Semantics.Brocard23` — A 23-state Brocard machine (`brocard23`,
  `27 → 23` states) whose triangular counter is pushed by every appended cell, so the test of
  `n! / 8` runs inside the multiplication; constructive proofs of `candidate_equivalent`
  (`Halts candidate ↔ Halts reference`) and `Semantics.halts_candidate_iff_exists_square`, and
  `Semantics.halts_candidate_iff_not_brocard`.
- `Cryptids.Brocard22`, `Cryptids.Semantics.Brocard22` prove the 23 → 22 state reduction.
  Two rightward sweeps share states. The cell beyond the second boundary determines which
  return to take. The blank-tape square-witness theorem is constructive.
- `Cryptids.WeakCollatz75`, `Cryptids.Semantics.WeakCollatz75` — A 75-state reference machine for
  Tao's Weak Collatz Conjecture (`weakCollatz75`), with constructive proofs of halting equivalence
  to nontrivial `terras` cycles (`halts_weakCollatz75_iff_exists_cycle`) and the Böhm–Sontacchi
  (1978) Diophantine cycle equation (`halts_weakCollatz75_iff_bohmSontacchi`), plus
  `halts_weakCollatz75_iff_not_weakCollatz`.
- `Cryptids.WeakCollatz41`, `Cryptids.Semantics.WeakCollatz41` — A 41-state compression
  (`weakCollatz41`, `75 → 41` states) eliminating unbounded blank gaps via single-zero markers,
  in-place `terras` hole-shifting, local `2p` comparison/restoration, and 1-pass triple-building,
  with constructive `Halts candidate ↔ Halts reference` (`candidate_equivalent`), cycle and
  Böhm–Sontacchi equivalences, and `halts_candidate_iff_not_weakCollatz`.
- `Cryptids.WeakCollatz27`, `Cryptids.Semantics.WeakCollatz27` — A 27-state compression
  (`weakCollatz27`, `41 → 27` states; `75 → 41 → 27` overall) eliminating the per-stage step
  counter via zero-counter cycle-maximum dovetailing (`y = 1` and `z > x` stage aborts), shared
  `restCfg` stage-advance splitting, and a zero-state blank-tape warm-up (`53/53` active cells
  visited), with constructive `Halts candidate ↔ Halts reference` (`candidate_equivalent`), cycle
  and Böhm–Sontacchi equivalences, and `halts_candidate_iff_not_weakCollatz`.
- `Cryptids.WeakCollatz17`, `Cryptids.Semantics.WeakCollatz17` — A 17-state compression
  (`weakCollatz17`, `27 → 17` states; `75 → 41 → 27 → 17` overall) maintaining the single-separator
  popcount conservation law `d + y = x` (`0^∞ 1^d [0] 1^y 0^∞`) to eliminate comparison,
  restoration, and stage-doubling loops (`33/33` active cells visited), with constructive
  `Halts candidate ↔ Halts reference` (`candidate_equivalent`), cycle and Böhm–Sontacchi
  equivalences, and `halts_candidate_iff_not_weakCollatz`.
- `Cryptids.WeakCollatz16`, `Cryptids.Semantics.WeakCollatz16` — A 16-state compression
  (`weakCollatz16`, `17 → 16` states; `75 → 41 → 27 → 17 → 16` overall) exploiting constructive
  evenness of nontrivial cycle maxima (`even_of_stageHalts`, `x = 2, 4, 6, ...`) to advance stages
  by `+2` without a trim state (`31/31` active cells visited), with constructive
  `Halts candidate ↔ Halts reference` (`candidate_equivalent`), cycle and Böhm–Sontacchi
  equivalences, and `halts_candidate_iff_not_weakCollatz`.
- `Cryptids.WeakCollatz15`, `Cryptids.Semantics.WeakCollatz15` — A 15-state compression
  (`weakCollatz15`, `16 → 15` states; `75 → 41 → 27 → 17 → 16 → 15` overall) replacing inward
  parity-squeezing with a Parity-Back + Left-to-Right Pair-Eater architecture under the shifted
  conservation law `d + n = x - 1` (`n = y - 1`, zero-state `y = 2` abort, 1-step odd decrement,
  6-step boot, `29/29` active cells visited by step `93`), with constructive
  `Halts candidate ↔ Halts reference` (`candidate_equivalent`), cycle and Böhm–Sontacchi
  equivalences, and `halts_candidate_iff_not_weakCollatz`.
- `Cryptids.Legendre21`, `Cryptids.Semantics.Legendre21` — A 21-state machine for Legendre's
  conjecture (`legendre21`), built on the primality test of `goldbach_21`, with constructive
  proofs of `Halts legendre21 ↔ ∃ n, 1 ≤ n ∧ EmptyInterval n` and
  `ConjectureMachines.Legendre21.halts_legendre21_iff_exists_gap`
  (`Halts legendre21 ↔ ∃ n, 1 ≤ n ∧ ∀ p, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2)`), and
  `ConjectureMachines.Legendre21.halts_legendre21_iff_not_legendre`.
- `Cryptids.Kurepa19`, `Cryptids.Semantics.Kurepa19` — A 19-state machine for Kurepa's left
  factorial conjecture (`kurepa19`), with constructive proofs of
  `Halts kurepa19 ↔ ∃ S, 2 ≤ S ∧ 2 * S ∣ leftFact S` and
  `ConjectureMachines.Kurepa19.halts_kurepa19_iff_exists_dvd`
  (`Halts kurepa19 ↔ ∃ n, 2 < n ∧ n ∣ leftFactorial n`), and
  `ConjectureMachines.Kurepa19.halts_kurepa19_iff_not_kurepa`.
- `Cryptids.Kurepa18`, `Cryptids.Semantics.Kurepa18` — An 18-state Kurepa machine (`kurepa18`,
  `19 → 18` states) in which the multiplication and the wrap of the test share one walk back to
  the start of `N`; constructive proofs of `candidate_equivalent`
  (`Halts candidate ↔ Halts reference`) and `Semantics.halts_candidate_iff_exists_dvd`, and
  `Semantics.halts_candidate_iff_not_kurepa`.
- `Cryptids.Oppermann22`, `Cryptids.Semantics.Oppermann22` — A 22-state machine for Oppermann's
  conjecture (`oppermann22`), built on the primality test of `goldbach_21`, with constructive
  proofs of `Halts oppermann22 ↔ ∃ n, 2 ≤ n ∧ (EmptyLeft n ∨ EmptyRight n)` and
  `ConjectureMachines.Oppermann22.halts_oppermann22_iff_exists_gap` (the same with
  `Nat.Prime`), and `ConjectureMachines.Oppermann22.halts_oppermann22_iff_not_oppermann`.
- `Cryptids.Core12` — A 12-state unary primality core (a variant of the primality kernel of
  `goldbach_19` by Teruhashisama, with the divisors running downward), proved once for every
  machine that contains its 21 cells (`Core.test_prime`, `Core.test_composite`).
- `Cryptids.Legendre20`, `Cryptids.Semantics.Legendre20` — A 20-state machine for Legendre's
  conjecture (`legendre20`), the interval logic of `legendre_21` around `Core12`, with
  constructive proofs of `Halts legendre20 ↔ ∃ w, ¬ HasPrime (w + 2)` and
  `ConjectureMachines.Legendre20.halts_legendre20_iff_exists_gap` (the same statement as for
  `legendre21`), and `ConjectureMachines.Legendre20.halts_legendre20_iff_not_legendre`.
- `Cryptids.Oppermann21`, `Cryptids.Semantics.Oppermann21` — A 21-state machine for Oppermann's
  conjecture (`oppermann21`), the block logic of `oppermann_22` around `Core12`, with
  constructive proofs of `Halts oppermann21 ↔ ∃ n, 2 ≤ n ∧ (EmptyLeft n ∨ EmptyRight n)` and
  `ConjectureMachines.Oppermann21.halts_oppermann21_iff_exists_gap` (the same statement as for
  `oppermann22`), and `ConjectureMachines.Oppermann21.halts_oppermann21_iff_not_oppermann`.
- `Cryptids.Lemoine25`, `Cryptids.Semantics.Lemoine25`: A 25-state machine for Lemoine's
  conjecture (`lemoine25`), built on the 14-state single-zero-safe primality kernel of
  `goldbach_19`, with constructive proofs of `Halts lemoine25 ↔ ∃ w, ¬ HasLemoinePair (2 * w + 7)`
  and `ConjectureMachines.Lemoine25.halts_lemoine25_iff_exists_counterexample`, and
  `ConjectureMachines.Lemoine25.halts_lemoine25_iff_not_lemoine`.
- `Cryptids.Lemoine24`, `Cryptids.Semantics.Lemoine24` — A 24-state Lemoine machine
  (`lemoine24`, `25 → 24` states) on `0 1^a 0 1^b 0` with `a + b = n`: the counter-tape kernel
  of `goldbach_21` steps its divisor by `2`, trying `3, 5, 7, …` on the left block (odd primes
  pass) and `4, 6, 8, …` on the right block (twice a prime passes), and the separator moves one
  cell per pair; constructive proofs of `Halts lemoine24 ↔ ∃ w, ¬ HasLemoinePair (2 * w + 7)`,
  `candidate_equivalent` (`Halts candidate ↔ Halts reference`) and
  `Semantics.halts_candidate_iff_exists_counterexample`, and
  `Semantics.halts_candidate_iff_not_lemoine`.
- `Cryptids.CatalanMersenne18`, `Cryptids.Semantics.CatalanMersenne18` — An 18-state machine for
  the Catalan–Mersenne conjecture (`catalanMersenne18`), pairing a 13-state single-zero-safe
  primality kernel with a 5-state `p ↦ 2 ^ p - 1` outer engine and 3-step blank-tape self-boot,
  with constructive proofs of `Halts catalanMersenne18 ↔ ∃ n, ¬ IsPrime (catalanMersenne n)` and
  `ConjectureMachines.CatalanMersenne18.halts_catalanMersenne18_iff_exists_composite` (the same
  with `Nat.Prime`), and
  `ConjectureMachines.CatalanMersenne18.halts_catalanMersenne18_iff_not_catalanMersenne`.
- `Cryptids.OddPerfect24`, `Cryptids.Semantics.OddPerfect24` — Pascal Ochem's 24-state machine
  for odd perfect numbers (`oddPerfect24`), with constructive proofs of
  `Halts oddPerfect24 ↔ ∃ n, Odd n ∧ sig n n = n` and
  `ConjectureMachines.OddPerfect24.halts_oddPerfect24_iff_exists_divisorSum`
  (`Halts oddPerfect24 ↔ ∃ n, Odd n ∧ divisorSumBelow n n = n`), and with classical proofs
  (`Classical.choice`) of
  `ConjectureMachines.OddPerfect24.halts_oddPerfect24_iff_exists_odd_perfect` (with Mathlib's
  `Nat.Perfect`) and `ConjectureMachines.OddPerfect24.halts_oddPerfect24_iff_not_oddPerfect`.
- `Cryptids.Beal102`, `Cryptids.Semantics.Beal102` — A 102-state machine for Beal's conjecture
  (`beal102`), searching value-ordered splits `S = U + V` (`S = 2, 3, …`) with a conserved-budget
  `IsPow3` test (`1` or `b ^ e` with `b ≥ 2, e ≥ 3`), polymorphic `CopyPrev`, and symmetric
  Euclidean subtraction `GCD`, with a constructive (`[propext, Quot.sound]` only) proof of
  `ConjectureMachines.Beal102.halts_beal102_iff_exists_counterexample` and a proof of
  `ConjectureMachines.Beal102.halts_beal102_iff_not_beal`.
- `Cryptids.Semantics.Goldbach`, `Cryptids.Semantics.Zf`, `Cryptids.Semantics.Riemann` —
  End-to-end proofs linking halting from the blank tape to the corresponding mathematical
  conjectures across all baseline machines (`goldbach25`, `zf432`, `riemann744`).
-/

