/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann78
public import Cryptids.Semantics.Riemann80

/-!
# Unconditional Riemann Hypothesis Semantics for `riemann_78` (`Cryptids.Semantics.Riemann78`)
-/

@[expose] public section

namespace ConjectureMachines.Riemann78.Semantics

/-- Unconditional blank-tape correctness for Mathlib's Riemann Hypothesis. -/
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts ConjectureMachines.Riemann78.candidate ↔ ¬ RiemannHypothesis :=
  ConjectureMachines.Riemann78.candidate_equivalent.trans
    ConjectureMachines.Riemann80.Semantics.halts_candidate_iff_not_riemannHypothesis

end ConjectureMachines.Riemann78.Semantics
