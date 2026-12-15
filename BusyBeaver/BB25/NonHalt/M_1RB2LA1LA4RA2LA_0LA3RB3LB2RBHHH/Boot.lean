/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.RightCert
import all BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.LeftCert
public import BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.Balance
public import BusyBeaver.BB25.NonHalt.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.Raw

/-!
# `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` (`BB(2,5)` `#36`) — zipper non-halting (`Boot`)

`entry_account` funds the time-43,002 configuration, and `blank_nonhalt` / `total_run` state that
every finite run of the zipper model from blank is defined.
-/

@[expose] public section

namespace BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix

/-- At step 43,002 the tape has 272 cells in the representation used by `Account`:
    the 59-cell head block, an 80-cell segment with two shortened tiles and a 133-cell suffix. -/
private theorem entry_account : Account leftBook rightTree 0 41 2 54 initU initW 4 0 := by
  constructor
  · exact ⟨initW.take 111,initW.drop 111,(List.take_append_drop ..).symm,by decide +kernel⟩
  · exact (al0 _).mpr (by decide +kernel)
  · unfold room; decide +kernel
  · decide +kernel
  · unfold funded; decide +kernel

private theorem initial : Live leftBook rightTree (atEnd 0 (initU ++ initW)) :=
  ⟨_,_,_,_,_,_,_,rfl,readyMed,entry_account⟩

/-- BB(2,5) #36: 1RB2LA1LA4RA2LA_0LA3RB3LB2RB--- never halts. -/
private theorem blank_nonhalt : IsNotHalt :=
  sufficient leftCert.1 leftCert.2 rightCert entry initial

theorem total_run (n : Nat) : ∃ y, run blank n = some y := blank_nonhalt n
end BusyBeaver.M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.ThirtySix
