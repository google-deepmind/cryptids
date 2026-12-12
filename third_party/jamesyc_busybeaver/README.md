# `jamesyc/BusyBeaver` (`ZF192`) third-party code

- **Upstream:** https://github.com/jamesyc/BusyBeaver (`ZF192/`)
- **Author:** James Chang
- **Commit:** `bd3f7575b2277addb6c043201b0404d6016564be` (2026-11-22)
- **License:** MIT (see [`LICENSE`](LICENSE))

## Files and local modifications

| Local path | Upstream path (`bd3f7575`) | Local change |
| :--- | :--- | :--- |
| `LICENSE` | `LICENSE` | Unmodified |
| `machine.txt` | `ZF192/data/zf192.tm` | Reduced in place from 192 to 173 states (`zf_173`) |
| `zf_157/machine.txt` | `ZF192/data/zf192.tm` | 157-state table of `zf_157` (see [`artifacts/zf_157/README.md`](../../artifacts/zf_157/README.md)) |
| `ZfThirdParty/FrameLayout.lean` | `ZF192/ProofSources/ZF192/Machine/FrameLayout.lean` | Generalized for the contextual DAG VM (`fileN`, `SafeRight`) |
| `ZfThirdParty/RegisterProtocol.lean` | `ZF192/ProofSources/ZF192/Machine/RegisterProtocol.lean` | Generalized `LeftShiftArithHW` + `zf_173` state map `recordHW` |
| `ZfThirdParty/Window.lean` | `ZF192/ProofSources/ZF192/Machine/Decoder/Window.lean` | Generalized program-window zipper (`treeWinL`/`R`, `twRun*`) |
| `ZfThirdParty/Traversal.lean` | `ZF192/ProofSources/ZF192/Machine/Decoder/Traversal.lean` | Generalized address traversal and padding accelerators |
| `ZfThirdParty/Sites.lean` | `ZF192/ProofSources/ZF192/Machine/Decoder/Sites.lean` | Generalized site checking and constructive simulation |
| `ZfThirdParty/Tree.lean` | `ZF192/Support/ZF192Support/Machine/RegisterProgram/Tree.lean` | Generalized `DAGPrim`/`DAGTree` resolver |
| `ZfThirdParty/TreeData.lean` | `ZF192/Support/ZF192Support/Machine/RegisterProgram/TreeData.lean` | Replaced with `zf_173` DAG tree (`dagNd_0..177`, retaining `SHIFT`/`EQ7`) |

`zf_173` retains `ZF192`'s 7-state leftward-shifting arithmetic core, 20-state
register selectors, mod-3 `GO_HOME` protocol, 9-register `SHIFT`/`MP`/`AX`
skeleton, and contextual DAG VM paradigm, while replacing the proof calculus
with a 5-axiom `{→, ∀, ∉, ≠}` system (`−19` states total; see
[`artifacts/zf_173/README.md`](../../artifacts/zf_173/README.md)).

Only files in this directory are under the upstream MIT license (with Google
modifications). All 117 `zf_173` Lean modules under `Cryptids/`
(`Cryptids/Zf173*`, `Cryptids/Semantics/Zf173*`,
`Cryptids/Semantics/PA/Zf173*`) are authored from scratch by Google LLC under
the repository's Apache-2.0 license. The `zf_157` Lean modules under `Cryptids/`
(`Cryptids/Zf157*`, `Cryptids/Semantics/PA/Zf157*`) are likewise under the
repository's Apache-2.0 license.
