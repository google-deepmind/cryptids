/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Goldbach19
public import Cryptids.Semantics.Goldbach

/-!
# Semantics of `goldbach_19` (`Goldbach19.Semantics`)

Composes the constructive state-reduction equivalence `Goldbach19.candidate_equivalent`
(`19 < 21` states; `25 → 21 → 19` overall) with the end-to-end mathematical semantics of
`goldbach_21` (`Goldbach21.Semantics.halts_candidate_iff_not_goldbach`), proving that
`goldbach_19` halts on the all-blank tape if and only if Goldbach's conjecture is false.

## Provenance and Attribution

* **19-state blank-tape Goldbach machine (`goldbach_19`) and Lean 4 proof (2026)**:
  Contributed by `Teruhashisama` with assistance from **Gemini-neon**, reducing Google DeepMind's
  21-state machine `goldbach_21` (`21 → 19` states) and Andrew Yao and Yijun Leng's 25-state
  baseline `goldbach_25` (`25 → 19` states).
-/

@[expose] public section

namespace ConjectureMachines.Goldbach19.Semantics

/-- The 19-state candidate machine (`goldbach_19`) halts on the blank tape if and only if
Goldbach's conjecture is false. -/
theorem halts_candidate_iff_not_goldbach :
    Halts ConjectureMachines.Goldbach19.candidate ↔ ¬ GoldbachConjecture :=
  ConjectureMachines.Goldbach19.candidate_equivalent.trans
    ConjectureMachines.Goldbach21.Semantics.halts_candidate_iff_not_goldbach

end ConjectureMachines.Goldbach19.Semantics
