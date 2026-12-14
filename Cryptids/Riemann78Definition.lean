/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann80Definition

/-!
# 78-State Riemann Hypothesis Machine Aliases (`Cryptids.Riemann78Definition`)

Defines the 78-state Riemann Hypothesis candidate machine (`riemann78`) relative to the
80-state reference machine (`riemann80`).
-/

@[expose] public section

namespace ConjectureMachines.Riemann78

open ConjectureMachines

/-- 80-state Riemann Hypothesis reference machine. -/
abbrev reference : BundledMachine 2 := Machines.riemann80.bundle

/-- The 78-state machine loaded from `artifacts/riemann_78/machine.txt`. -/
abbrev machine : Machine 78 2 := Machines.riemann78

/-- Bundled 78-state Riemann Hypothesis candidate machine. -/
abbrev candidate : BundledMachine 2 := Machines.riemann78.bundle

end ConjectureMachines.Riemann78
