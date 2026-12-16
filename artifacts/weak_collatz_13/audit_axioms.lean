/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Cryptids.Semantics.WeakCollatz13

/-!
Run with `lake env lean artifacts/weak_collatz_13/audit_axioms.lean` after
building `Cryptids.Semantics.WeakCollatz13`. These guards check transitive
axiom dependencies of the native proofs. The comparator separately checks
agreement with the independent statements in `Challenge.lean`.
-/

/-- info: 'ConjectureMachines.WeakCollatz13.candidate_fewer_states' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConjectureMachines.WeakCollatz13.candidate_fewer_states

/-- info: 'ConjectureMachines.WeakCollatz13.candidate_equivalent'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConjectureMachines.WeakCollatz13.candidate_equivalent

/-- info: 'ConjectureMachines.WeakCollatz13.Semantics.halts_candidate_iff_exists_cycle'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConjectureMachines.WeakCollatz13.Semantics.halts_candidate_iff_exists_cycle

/-- info: 'ConjectureMachines.WeakCollatz13.Semantics.halts_candidate_iff_bohmSontacchi'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConjectureMachines.WeakCollatz13.Semantics.halts_candidate_iff_bohmSontacchi

/-- info: 'ConjectureMachines.WeakCollatz13.Semantics.halts_candidate_iff_not_weakCollatz'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConjectureMachines.WeakCollatz13.Semantics.halts_candidate_iff_not_weakCollatz

/-- info: 'ConjectureMachines.WeakCollatz13.blank_boot_nineteen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConjectureMachines.WeakCollatz13.blank_boot_nineteen

/-- info: 'ConjectureMachines.WeakCollatz13.halts_iff_counter'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConjectureMachines.WeakCollatz13.halts_iff_counter
