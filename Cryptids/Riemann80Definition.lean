/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann95

/-!
# 80-State Riemann Hypothesis Machine Aliases (`Cryptids.Riemann80Definition`)

Defines the 80-state Riemann Hypothesis candidate machine (`riemann80`) relative to the
95-state reference machine (`riemann95`).
-/

@[expose] public section

namespace ConjectureMachines.Riemann80

open ConjectureMachines

/-- 95-state Riemann Hypothesis reference machine. -/
abbrev reference : BundledMachine 2 := Machines.riemann95.bundle

/-- The 80-state machine loaded from `artifacts/riemann_80/machine.txt`. -/
abbrev machine : Machine 80 2 := Machines.riemann80

/-- Bundled 80-state Riemann Hypothesis candidate machine. -/
abbrev candidate : BundledMachine 2 := Machines.riemann80.bundle

end ConjectureMachines.Riemann80
