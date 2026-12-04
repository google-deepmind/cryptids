# `BB(6)` Accelerations & Behavioral Reductions (`BusyBeaver/BB6/Accelerations/`)

This directory organizes all **`248` unresolved and acceleration-based `BB(6)` holdout machines** (including potential cryptids and Collatz-like reductions) into six dynamical subdirectories, alongside shared stack helpers in [`Stack.lean`](./Stack.lean). Resolved `IsHalt` and `IsNotHalt` proofs live in [`../Halt/`](../Halt/) and [`../NonHalt/`](../NonHalt/).

| Subdirectory | Dynamical Family & Goal Definitions | Machines | Wiki / Community | Ours (Novel) | Lifts | Details & Examples |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| [`FixedArityReduction/`](./FixedArityReduction/README.md) | Fixed-arity `TapePatternSet` / counter accelerations (`IsClosedPatternSet`, `HasCollatzReduction`, `IsValidAcceleration`, `IsCryptid`) | `48` | `29` | `19` | `3`&nbsp;(`0H`,&nbsp;`3NH`) | [`FixedArityReduction/README.md`](./FixedArityReduction/README.md) |
| [`StackReduction/`](./StackReduction/README.md) | Unbounded two-sided digit-stack systems (`HasStackReduction`, `IsStackCryptid`, stacked `IsValidAcceleration`) | `144` | `17` | `127` | `39`&nbsp;(`23H`,&nbsp;`16NH`) | [`StackReduction/README.md`](./StackReduction/README.md) |
| [`OdometerReduction/`](./OdometerReduction/README.md) | Mixed-radix odometer stack & bitstream systems (`HasOdometerReduction`, `IsOdometerCryptid`, odometer `IsValidAcceleration`) | `14` | `1` | `13` | `11`&nbsp;(`9H`,&nbsp;`2NH`) | [`OdometerReduction/README.md`](./OdometerReduction/README.md) |
| [`TransducerReduction/`](./TransducerReduction/README.md) | Bidirectional finite-mode word-stack transducers (`IsValidAcceleration`, cf. `HasTransducerReduction`) | `4` | `0` (`1` BMO11 class) | `4` | `3`&nbsp;(`0H`,&nbsp;`3NH`) | [`TransducerReduction/README.md`](./TransducerReduction/README.md) |
| [`WordRunReduction/`](./WordRunReduction/README.md) | Word-run stack reductions with accumulator registers (`IsWordRunCryptid`) | `23` | `0` | `23` | `1`&nbsp;(`0H`,&nbsp;`1NH`) | [`WordRunReduction/README.md`](./WordRunReduction/README.md) |
| [`SegmentedReduction/`](./SegmentedReduction/README.md) | Partitioned `≤ 3`-region segmented half-tape schemas (`IsClosedSegmentedSystem`, `IsSegmentedCryptid`) | `15` | `0` | `15` | `23`&nbsp;(`6H`,&nbsp;`17NH`) | [`SegmentedReduction/README.md`](./SegmentedReduction/README.md) |
| **Total** | | **`248`** | **`47`** | **`201`** | **`80`**&nbsp;(**`38H`**,&nbsp;**`42NH`**) | |

**Lifts** are resolved machines from each reduction class (`80` total: `47` direct lifts importing the prior reduction, acceleration, guarded reduction, or shared bridge in our internal proof pipeline; `33` standalone/co-occurring proofs). Of these, `35` (`9` `IsHalt`, `26` `IsNotHalt`) are upstreamed as self-contained Lean 4 files in [`../Halt/`](../Halt/) and [`../NonHalt/`](../NonHalt/), and `45` multi-shard pure-kernel proofs are omitted for repository size and CI limits; see the `## Lifts` table in each subdirectory README. *(Separately, `49` resolved machines — `11` `IsHalt`, `38` `IsNotHalt`; `30` direct — lift general accelerations outside these six classes.)*

## Sequence and Stack Notation

Throughout the subdirectory tables and problem statements, $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$ denotes the non-negative integers, and we use standard sequence (free-monoid) notation for stacks and words:

- **Finite sequences ($\Sigma^{\ast}$):** For any alphabet or entry set $\Sigma$ (such as $\mathbb{N}$, $\lbrace 0, 1 \rbrace$, or $\mathbb{N} \times \lbrace 0, 1 \rbrace$), $\Sigma^{\ast}$ denotes the set of finite sequences $[x_1, x_2, \dots, x_m]$ of length $m \ge 0$ with $x_i \in \Sigma$, ordered from the active top/front entry ($x_1$) to the bottom/back entry ($x_m$).
- **Empty sequence ($\varepsilon$):** We write $\varepsilon \in \Sigma^{\ast}$ for the empty sequence of length $0$ (written `[]` in Lean). Note that $[0]$ has length $1$ (sole entry $0$), whereas $\varepsilon$ has length $0$.
- **Concatenation, push, and pop ($X \cdot Y$):** For $X, Y \in \Sigma^{\ast}$, $X \cdot Y$ denotes sequence concatenation (written `X ++ Y` in Lean), with $\varepsilon \cdot X = X \cdot \varepsilon = X$. In particular:
  - $[x] \cdot X$ pushes/prepends a single entry $x \in \Sigma$ onto the front of $X$ (written `x :: X` in Lean), and $[x, y] \cdot X$ pushes $x$ followed by $y$ (`x :: y :: X` in Lean).
  - Writing $X = [x] \cdot X'$ in a branch condition matches a non-empty sequence $X$ with top entry $x$ and remaining tail $X'$.
- **Repetition and reversal ($[x]^k$, $X^{\mathrm{rev}}$):** For $k \in \mathbb{N}$, $[x]^k$ denotes the sequence $[x, \dots, x]$ of $k$ copies of $x$ (with $[x]^0 = \varepsilon$), and $[x_1, \dots, x_m]^{\mathrm{rev}} = [x_m, \dots, x_1]$.
- **Head-increment operators ($\beta_k$, $\iota$):** On integer stacks $X \in \mathbb{N}^{\ast}$, we define:

$$
\beta_k(\varepsilon) = [k - 1] \quad (k \ge 1), \qquad \beta_k([x] \cdot X) = [x + k] \cdot X, \qquad \iota(\varepsilon) = \varepsilon, \qquad \iota([x] \cdot X) = [x + 1] \cdot X,
$$

and write $\beta_1^m$ for the $m$-fold iterate of $\beta_1$ (`bumpHead` in Lean).
