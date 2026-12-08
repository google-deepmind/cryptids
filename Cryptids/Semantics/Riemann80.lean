/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann80
public import Cryptids.Semantics.Riemann95

/-!
# Unconditional Riemann Hypothesis Semantics for `riemann_80` (`Cryptids.Semantics.Riemann80`)
-/

@[expose] public section

namespace ConjectureMachines.Riemann80.Semantics

/-- Unconditional blank-tape correctness for Mathlib's Riemann Hypothesis. -/
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts ConjectureMachines.Riemann80.candidate ↔ ¬ RiemannHypothesis :=
  ConjectureMachines.Riemann80.candidate_equivalent.trans
    ConjectureMachines.Riemann95.Semantics.halts_candidate_iff_not_riemannHypothesis

end ConjectureMachines.Riemann80.Semantics
