# The 769,344-state chess machine

`ConjectureMachines.Machines.chess_table_seed` is a two-symbol machine that starts
in state zero on a blank tape. `ConjectureMachines.Semantics.ChessTableSeed.halts_iff_not_draw`
proves that it halts exactly when
`Chess.WhiteCanAvoidLoss ∧ Chess.BlackCanAvoidLoss` is false. Chess's actual value
under perfect play remains open.

The exact rule definitions in `Cryptids/Chess/Spec.lean` and their provenance
are frozen at `chess-reference-v1`. The [pinned source](../../docs/chess/m1/source/Chess.lean.txt)
and [manifest](../../docs/chess/m1/reference-v1.json) are retained verbatim.
[FormalConjectures PR #5216](https://github.com/google-deepmind/formal-conjectures/pull/5216)
contains the original formalization. [Cryptids #11](https://github.com/google-deepmind/cryptids/issues/11)
gives the contribution context.

The proof starts with the finite chess evaluator and its strategy correspondence.
It proceeds through the certified source program, the interpreter and the
binary compiler, and ends with the two input decoders and the blank-tape writer.
`Cryptids/Chess/MachineBridge.lean` identifies the halting semantics of the tape
model used by these proofs with those of the current Cryptids machine model.
The bridge uses the same states and transition function.

| Component | States |
| --- | ---: |
| Packet writer, including its final turn | 173,642 |
| Structured decoder and bridge | 21,683 |
| Seed expander and bridge | 217 |
| Interpreter | 533,341 |
| Interpreter returns | 40,461 |
| Total | 769,344 |

The public machine uses the verified executable transition function.
The following checks are intended for a remote runner. Build the project and
check the public equivalence using the upstream comparator.

```sh
lake --wfail build Cryptids.Semantics.ChessTableSeed chess_table_export
lake build ChessChallenge
lake comparator --config comparator/chess_769344.json
```

`ChessChallenge` states the target against the public generated machine and the
frozen chess rules. It shares the machine and halting definitions with the solution.
The public solution theorem and the tape bridge are outside the challenge imports.
The independent identity check is the full transition-stream digest from the
[sealed fork result](https://github.com/bocowgill/cryptids/actions/runs/39830779431).

```sh
mkdir -p .lake/chess-769344
prlimit --stack=67108864 -- env CHESS_REMOTE=1 GITHUB_ACTIONS=true \
  lake env .lake/build/bin/chess_table_export .lake/chess-769344/machine-export.json
python3 scripts/chess_table_full_20261022/check_export.py .lake/chess-769344
lake env lean -DwarningAsError=true --run scripts/RunChessM2.lean --rules
```

The export checks the public machine's transition function against the proved row
function at every state and symbol. The canonical stream contains 1,538,688
six-byte records in state order, symbol zero before one. Each record contains a
write byte, a direction byte (0 left, 1 right), and a little-endian uint32
destination. The halt record is `(2, 0, 0)`. Its SHA-256 is

```text
29989c45b9281c91f33349b23610a7e335a9e352f6647f10fedd61cb4497d086
```

The native check runs the entire writer on the real packet and 14 bounded cases
through both decoders. The Lean proof covers the full initialization. The check
does not run the full chess search or the entire quadratic startup.
