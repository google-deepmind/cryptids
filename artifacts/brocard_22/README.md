# 22-state Brocard machine

This binary Turing machine starts in state 0 on the blank tape. It halts exactly when there are natural numbers `n > 7` and `m` with `n! + 1 = m²`. The transition table has 22 states and 43 defined entries. The only halting entry is state 5 reading 0. [Transition table](machine.txt).

The machine and its Lean proofs were obtained by Alex Gu with an internal agent harness using GPT-6.2-Astra.

## Reduction from 23 states

The machine retains the factorial and triangular counter of [the 23-state machine](../brocard_23/README.md). Restarting a copy pass and extending the counter both require a walk to the right across two unary blocks. Both walks now use states 12 and 13. At the second boundary, state 13 temporarily writes a one and state 20 reads the next cell.

| Next cell | Why it occurs | Return |
| --- | --- | --- |
| 0 | The counter has ended. | Keep the new one and enter state 14 to return across the counter. |
| 1 | A completed copy pass has left a nonempty block of copies. | Enter state 7, erase the temporary one, and resume at the last template cell in state 8. |

Sharing the two pairs of sweep states costs one lookahead state, giving 22 states in total.

## Halting condition

For `n ≥ 8`, `n! + 1` is a square exactly when `n!/8` is triangular. Indeed, an odd square `(2k + 1)²` is one more than eight times `k(k + 1)/2`. Each copied cell advances the triangular counter once. At the end of round `n` the counter has advanced `n!/8` times. From `n = 9` onward the machine tests it in every round. The omitted value `8!/8 = 5040` lies strictly between the consecutive triangular numbers 4950 and 5050.

The first complete round ends after 56 steps with factor block, template, and copy lengths `(3, 2, 1)` and counter `(0, 2)`. The next two round ends occur at steps 492 and 9,544. The repository verifier checks the full tape at these checkpoints and also runs a prepared halting example with 4 template cells and 6 copies.

Lean proves `22 < 23` with no axioms. The blank-tape halting equivalence with the 23-state machine and the equivalence with the existence of a square use only `propext` and `Quot.sound`. [Reduction proof](../../Cryptids/Brocard22.lean), [square theorem](../../Cryptids/Semantics/Brocard22.lean).

From the repository root, run `lake build Cryptids.Semantics.Brocard22` for these proofs and `python3 verify.py` for the transition tables and simulations.
