# 13-state Weak Collatz machine (`weak_collatz_13`)

This binary, single-tape machine halts from blank tape exactly when a nontrivial
positive Collatz cycle exists. The [transition table](machine.txt) has 25 defined
rules. The only undefined entry, L reading 0, halts before any write or move.

```text
1RB1LA_0RI0RC_1LD1RC_1LM0LA_1LK0LF_1LG1LF_0RB0RH_1RI1RH_1LK1RE_0RB1LJ_1LL1LK_---1LA_1LA0LJ
```

## Encoding and rounds

The machine stores `v = n − 2` for the current value `n` and tests a candidate
maximum `M + 2`. At checkpoint `C(M,v)`, state B scans the first of `M − 1` cells.
All are ones except for a zero at offset `v − 1`. The rest of the tape is blank.
Here `M` is a positive multiple of six and `1 ≤ v < M`.

The shift lets state B double as the entry to the odd operation. The shortcut
Collatz step becomes `f(v) = v/2 − 1` for even `v` and `f(v) = (3v+3)/2` for odd
`v`. State L checks the cell to the left of the marker to distinguish equality
from overflow. The even operation restarts at `v = 2` because the original
value 4 leads directly to the trivial cycle.

| Condition | Next checkpoint | Change in origin |
| --- | --- | ---: |
| `v ≠ 2` and `f(v) < M` | `C(M,f(v))` | 0 |
| `f(v) = M` | Halt at L/0 | — |
| `f(v) > M` | `C(M+6,(M+6)/2−1)` | −2 |
| `v = 2` | `C(M+6,(M+6)/2−1)` | −3 |

After 19 steps from blank tape the machine reaches `C(6,2)`. It tests original
maxima `8, 14, 20, …`, covering every possible nontrivial cycle maximum.

## Correctness

The [arithmetic proof](../../Cryptids/ReductionSupport/WeakCollatz13/Spec.lean)
tests whether `m` is a cycle maximum by checking periods up to `m`. Given any
cycle, we search up to its maximum to find the least cycle maximum. Each
earlier round must advance. Otherwise, the pigeonhole principle would give
a repeated value below the bound and hence a smaller cycle. At the least
maximum, the orbit returns to its starting value and the machine halts.

Conversely, a trace halting after `k` steps gives a
[finite search bound](../../Cryptids/ReductionSupport/WeakCollatz13/Main.lean). If
there were no cycle maximum below `8 + 6 * (k + 1)`, the machine could advance
`k + 1` rounds, each taking at least one step.

The [reduction to `weak_collatz_15`](../../Cryptids/WeakCollatz13.lean) and the
[cycle and Böhm–Sontacchi equivalences](../../Cryptids/Semantics/WeakCollatz13.lean)
are constructive. Only the equivalence with `¬ WeakCollatzConjecture` uses
Markov's principle.

## Verification

```sh
lake build Cryptids.Semantics.WeakCollatz13 Challenge
lake env lean artifacts/weak_collatz_13/audit_axioms.lean
lake comparator --config comparator/weak_collatz_13_reduction.json
lake comparator --config comparator/weak_collatz_13.json
python3 verify.py
```

[`verify.py`](../../verify.py) checks 158 checkpoints in a 250,000-step blank
run and 2,835 prepared inputs. All 35 equality halts occur on prepared tapes.

## Provenance

Tomasz Polaczyk developed the machine and its Lean proofs with GPT-6.3-Astra
in December 2026. The construction builds on Charlie Reams's
[14-state binary design](https://github.com/calr3/tinycryptids/tree/3450861bde630a0be941a7f2789e78f0d58f6c82/weakcollatz).
