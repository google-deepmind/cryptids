# 21-state Brocard machine

This binary Turing machine starts in state 0 on the blank tape. It halts exactly when there are natural numbers `n > 7` and `m` with `n! + 1 = m²`. The transition table has 21 states and 41 defined entries. The only halting entry is state 1 reading 0. [Transition table](machine.txt).

The machine and its Lean proofs are by Daniel Veljjanoski, with Claude (Anthropic) as assistant. The machine was first published in [`veljjanoski/cryptid-machines`](https://github.com/veljjanoski/cryptid-machines/tree/main/Brocard21). It is [the 22-state machine](../brocard_22/README.md) of Alex Gu with two states removed, one state added, and five entries changed. The changed entries and the new state were found by a computer search.

## Reduction from 22 states

The machine retains the multiplication and the triangular counter of the 22-state machine: fifteen states are unchanged, in other positions of the table. The change is in the walk from the end of a round to the counter.

In the 22-state machine four states cross the template and count it modulo `4`, and a fifth state crosses the copies. Here the four states, 16, 17, 0, and 18, cross both blocks. What the walk does depends on the two lengths.

| Template | Copies | What the walk does |
| --- | --- | --- |
| `0` mod `4` | `0` mod `4` | State 16 reads the gap between the blocks, fills it, and continues in state 18. State 18 reads the separator after the copies and enters state 1 on the first counter cell. State 1 halts on 0. On 1, states 19 and 2 step back and merge the two blocks. |
| `2` mod `4` | any | State 0 reads the gap, fills it, and enters the new state 20. States 20 and 1 step back, and states 19 and 2 merge the two blocks. The counter is not read. |

From `n = 8` on, the template `n!/8` and the copies `n · n!/8` are multiples of `4`, so every later round takes the first row. The earlier templates 6, 18, 90, and 630 take the second row. The other combinations of lengths do not occur.

The fifth state (state 4 of the 22-state machine) and the state that machine uses only in its start (its state 21) are not needed. With the new state 20 this gives 21 states in total. State 20 also serves the start: states 0 and 2 enter it on 0. Only the start reads 0 in states 2, 17, and 20.

## Halting condition

For `n ≥ 8`, `n! + 1` is a square exactly when `n!/8` is triangular. Each copied cell advances the triangular counter once. From `n = 9` onward the machine tests `n!/8` in every round. The omitted value `8!/8 = 5040` lies strictly between the consecutive triangular numbers 4950 and 5050.

The start does not follow the rounds of the 22-state machine. It reaches a round end with factor block, template, and copy lengths `(5, 18, 72)` and the counter after 90 advances at step 9,250. The next round end, at step 383,130, has lengths `(6, 90, 540)` and the counter after 630 advances. This is the configuration of the 22-state machine at the end of its round 7, with other state numbers. From there the two machines do the same rounds. The repository verifier checks the full tape at these two checkpoints. It also runs three prepared round ends: 4 template cells and 24 copies, which halts, and two that go on to the next round end.

Lean proves `21 < 22` with no axioms. The blank-tape halting equivalence with the 22-state machine and the equivalence with the existence of a square use only `propext` and `Quot.sound`. [Reduction proof](../../Cryptids/Brocard21.lean), [square theorem](../../Cryptids/Semantics/Brocard21.lean).

From the repository root, run `lake build Cryptids.Semantics.Brocard21` for these proofs and `python3 verify.py` for the transition tables and simulations.
