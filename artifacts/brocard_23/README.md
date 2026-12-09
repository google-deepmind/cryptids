# 23-state Brocard machine

This binary Turing machine has **23 states** and 45 defined transitions. It halts only in state
`5` (`E3`) reading `0`, its one undefined cell. It starts in state `0` (`Eb`) on the blank tape.
Lean proves that it halts if and only if Brocard's problem `n! + 1 = m^2` has a solution with
`n > 7`, i.e. beyond the three known solutions `n = 4, 5, 7` (Brocard 1876, Ramanujan 1913).
Proofs: [`Cryptids/Brocard23.lean`](../../Cryptids/Brocard23.lean) and
[`Cryptids/Semantics/Brocard23.lean`](../../Cryptids/Semantics/Brocard23.lean).

The machine and its Lean proofs were obtained by Alex Gu with an internal agent harness using
Claude Opus 5.5.

Earlier machines for the same problem: [`brocard_27`](../brocard_27/README.md) (Daniel
Veljjanoski, 27 states, Lean proof in this repository), the 51-state machine of Joseph Jabbour and
Ralph Razzouk, Charlie Reams's 61-state machine, and the 43-state table of Tandi,
Gonzalez-Hendrix and Brown. Improving that count is Open Problem 6.2 of William Gasarch's
SIGACT News Open Problems Column (September 2026).

## How it works

Everything is in unary. As in `brocard_27`, `n! + 1` is a square if and only if `n!/8` is a
triangular number, and a round multiplies the block by the next factor. The difference is where
the triangular test happens. The tape holds, left to right, a block `N`, a separator, the
template `B`, a marker, the copies `C`, a separator, and a counter `S = 1^u 0 1^v`:

* **Push.** Every cell appended to `C` takes the separator in front of `S` and moves `S` one cell
  to the right. This changes the counter state `(u, v)` to `(u - 1, v + 1)` if `u ≥ 1` and to
  `(v, 1)` if `u = 0`. After `c` pushes from `(0, 0)` the state has `u = 0` exactly when `c` is
  triangular (`sOf` and `sOf_fst_eq_zero_iff` in the proof). The block only ever grows by
  appended cells and the merge at the end of a round keeps its size, so the counter always
  describes the whole block: the test runs inside the multiplication and `S` is never erased.
* **Multiply** (`Bp`, `T`, `Cs`, the push `Q`/`P1`/`P2`, the return `R1`/`R2`/`R3`/`A`; the hole
  of `N` is moved by `L2`/`L3`/`L4`/`L5`): a cursor walks the template from right to left and
  copies it `|N| + 1` times; `N` grows by one cell at the end of the first copy.
* **End of a round** (`Ea`, `Eb`, `Ec`, `Ed`, `E2`, `E3`, `E4`, `E5`): `Ea`–`Ed` cross the template
  counting it modulo `4` and fill the marker; `E4`, `E5` erase the last copied cell, which keeps
  the size of the merged block. At the end of round `m + 1` the template is `m!/8`, which is
  `0 (mod 4)` exactly for `m ≥ 8`. Only residue `0` goes through the test `E2`, `E3`, and `E3`
  reading `0` (an empty first counter block, i.e. a triangular block) is the halting cell. So
  rounds `5` to `8` are never tested (`8!/8 = 5040` is not triangular), and every round from `9`
  on is.
* **Start**: the template residue `1` never occurs from round `5` on, so its cell (`Eb` reading
  `0`), one extra state `Z1` and `E5` reading `0` build the start: after 50 steps the tape is the
  end of round `4` with `N = 3`, template `2`, copies `1` and counter `(0, 2)`.

In the bbchallenge standard text format (states `0`–`22` written `A`–`W`, in the order
`Eb Ec Ed Ea E2 E3 E4 E5 Bp T Cs Q P1 P2 R1 R2 R3 A L2 L3 L4 L5 Z1`):

```
1LW1RB_1RG1RC_1RG1RD_1RE1RA_0RF1RE_---1LG_0LH1RG_0LN0LI_0LS0RJ_0RK1RJ_1RL1RK_0RM0RM_0RN1RM_1LO1RN_0LP1LO_0LQ1LP_0LR1LQ_1LI1LR_1RT1LS_0RD0RU_0RV1RU_0LI1RV_0LG0RI
```

## Review entry points

- [`Brocard23.lean`](../../Cryptids/Brocard23.lean): the counter (`push`, `sOf`,
  `sOf_fst_eq_zero_iff`), one copy step (`copy_step`), a round (`round`), the end of a round
  (`gate_two`, `gate_three`, `gate_zero_pass`, `gate_zero_halt`), the start (`start`),
  `halts_brocard23_iff_exists_tri`, `candidate_equivalent` and `candidate_fewer_states`.
- [`Semantics/Brocard23.lean`](../../Cryptids/Semantics/Brocard23.lean):
  `halts_candidate_iff_exists_square` and `halts_candidate_iff_not_brocard`.

`halts_brocard23_iff_exists_tri`, `candidate_equivalent` and
`Semantics.halts_candidate_iff_exists_square` use only `propext` and `Quot.sound`;
`candidate_fewer_states` uses no axioms.

## Verification

`python3 verify.py` simulates the machine on the blank tape and checks the whole tape at every end
of a round (`Ea` entered from `L3`) against the layout of the proof: the first at step 50, the
next at step 456 (`N = 4`, template `3`, copies `12`, counter `sOf 15 = (0, 5)`). It also checks
that from prepared round ends a triangular block with a template of `4` cells halts in state
`5`, while a non-triangular one, and triangular ones with templates `2` or `3` mod `4`, go on to
the next round end with the expected tape.
