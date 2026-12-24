# 52-state Brocard's conjecture (primes between squares) machine

This binary Turing machine has **52 states** and 103 defined transitions. It starts
in state `0` (`A`) on the blank tape. Undefined (`---`) cells, when reached, halt the machine:
the unique reachable undefined slot is `(40, 1)`. The machine halts on the blank tape exactly when
it reaches that slot, which (by the proved equivalence below) happens iff Brocard's conjecture fails.

The transition table is [`machine.txt`](./machine.txt) (SHA-256 `122b7ea413db7d738e2466ea412f2aaab8c7965295ab368cef98afba10e8b96c`).

## How it works

The machine enumerates consecutive primes and counts the primes in the open interval
`(p ^ 2, q ^ 2)`.

## Halting equivalence (proved)

`Cryptids/Semantics/BrocardPrimes52.lean` contains the formally proved theorem
`ConjectureMachines.BrocardPrimes52.halts_brocardPrimes52_iff_not_brocard_primes`
(mirrored as a `sorry` statement in `Cryptids/Challenge/BrocardPrimes52.lean` for `comparator`).
The proof is developed in `Cryptids/BrocardPrimes52Machinery.lean`, `Composite`, `Square`,
`SquareMacros`, `Stage`, `Walk`, `Boot`, and `Final`; see `PROOF_BLUEPRINT.md` for the architecture.
The theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

`python verify.py` checks the transition table and the Lean registration. The Lean target is checked by
`lake build Cryptids.Semantics.BrocardPrimes52` and `#print axioms` (see `PROOF_BLUEPRINT.md`).

In the bbchallenge standard text format (states `0`–`51` written
`A`–`Z`):

```
1LZ431RZ51_0LB0LL_0RD1LI_1RD0RE_1RF1RE_0LZ490LG_1LH1LG_1RC0LH_0RC0LI_1LM1RB_0LI0LK_1LZ491LK_0RN0RX_0RO1RN_0RP1RO_0RQ1RP_0LR1RQ_1LT0LS_0RR1LT_0LU1LT_1LV1LU_1RZ340LW_0LB1LW_0RY1RX_1RZ301RZ_1LZ261RZ_0RZ360LZ27_0LZ281LZ27_1RZ291LZ28_0LB1RZ29_1RZ450LZ31_0LZ321LZ31_0LZ331LZ32_0RZ260RV_0RZ351RZ34_1RZ301RZ35_0RZ371RZ36_1RZ381RZ37_1RZ391RZ38_0LZ270RZ40_0RZ41---_1RZ421LZ42_1RZ431LA_1RZ441RZ44_1RZ451RZ50_1LZ480RZ46_0RZ450RZ47_1RZ451RZ47_0LZ391LZ48_1LJ1LZ49_1LP0RA_0RX1RZ51
```
