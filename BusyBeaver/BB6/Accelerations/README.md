# `BB(6)` Accelerations & Behavioral Reductions (`BusyBeaver/BB6/Accelerations/`)

Understanding the long-term behavior of a Busy Beaver holdout (and proving whether it halts or runs forever) directly from its raw 6-state transition table is often hard, because the machine spends most of its time making repetitive sweeps across the tape. A **behavioral reduction** (or **acceleration**) replaces the raw Turing machine with a simpler, higher-level mathematical or computational problem whose halting behavior is strictly equivalent to the original machine's.

Rather than tracking every single Turing machine step, a reduction watches the machine only at a chosen family of recurring **checkpoint configurations**, such as moments when the head finishes crossing a block or reaches the edge of the tape.

Each reduction establishes three things:

1. **Entry:** starting from the blank tape, the machine reaches a configuration in the family.
2. **Closure:** from any configuration in the family, the machine either reaches another configuration in the family (after one or more steps) or halts.
3. **Macro-transitions:** there exist macro-rules that jump directly from one checkpoint to the next, compressing many raw steps into a single transition.

These macro-rules are not always packaged as explicit transition maps in our Lean files and may instead be implicit in the proofs of closure.

Once these facts are proved in Lean, we can forget the Turing machine and study the reduced system instead, either to prove halting/non-halting directly or to build even faster higher-level accelerations on top of it.

Formally defining classes of reductions involves a key tradeoff: a class must be **expressive enough** to capture the behavior of hard BB(6) holdouts, yet **restrictive enough** that a proof cannot trivially treat every single step of the Turing machine as a "reduction" without simplifying anything. Depending on the class, our Lean definitions enforce this by requiring macro-steps to genuinely compress arbitrarily many raw steps into one transition and/or by restricting the shape of the tape so that it cannot simply encode every arbitrary binary word (for instance, by bounding separator lengths or forbidding certain bit patterns on at least one side).

The resulting reductions lead to problems of very different kinds:

- **Arithmetic, Collatz-like problems** on a fixed number of integers (`FixedArityReduction/`).
- **Dynamic stack and countdown problems**, such as Collatz-like rules on growing lists of integer counters (`StackReduction/`) or mixed-radix odometers whose countdown ticks down until the list empties onto the other side (`OdometerReduction/`).
- **Computational string- and block-rewriting problems**, where each step scans and rewrites a word with a small finite-state transducer (`TransducerReduction/`), converts repeated runs of short words into one another (`WordRunReduction/` and `OneSidedWordStackReduction/`, where a bounded DFA guards one nowhere-dense half-tape), or updates asymmetric half-tapes that can be split into several regions (`SegmentedReduction/`).

Each subdirectory below corresponds to one of these seven classes, and its README introduces it through a concrete guiding example.

## Contents

This directory organizes all **`457` unresolved and acceleration-based `BB(6)` holdout machines** (including potential cryptids and Collatz-like reductions) into seven dynamical subdirectories, alongside shared stack helpers in [`Stack.lean`](./Stack.lean). Resolved `IsHalt` and `IsNotHalt` proofs live in [`../Halt/`](../Halt/) and [`../NonHalt/`](../NonHalt/).

| Subdirectory | Dynamical Family & Goal Definitions | Machines | Wiki / Community | Ours (Novel) | Lifts | Details & Examples |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| [`FixedArityReduction/`](./FixedArityReduction/README.md) | Fixed-arity `TapePatternSet` / counter accelerations (`IsClosedPatternSet`, `HasCollatzReduction`, `IsValidAcceleration`, `IsCryptid`) | `48` | `29` | `19` | `3`&nbsp;(`0H`,&nbsp;`3NH`) | [`FixedArityReduction/README.md`](./FixedArityReduction/README.md) |
| [`StackReduction/`](./StackReduction/README.md) | Unbounded two-sided digit-stack systems (`HasStackReduction`, `IsStackCryptid`, stacked `IsValidAcceleration`) | `144` | `17` | `127` | `39`&nbsp;(`23H`,&nbsp;`16NH`) | [`StackReduction/README.md`](./StackReduction/README.md) |
| [`OdometerReduction/`](./OdometerReduction/README.md) | Mixed-radix odometer stack & bitstream systems (`HasOdometerReduction`, `IsOdometerCryptid`, odometer `IsValidAcceleration`) | `14` | `1` | `13` | `11`&nbsp;(`9H`,&nbsp;`2NH`) | [`OdometerReduction/README.md`](./OdometerReduction/README.md) |
| [`TransducerReduction/`](./TransducerReduction/README.md) | Bidirectional finite-mode word-stack transducers (`IsValidAcceleration`, cf. `HasTransducerReduction`) | `4` | `0` (`1` BMO11 class) | `4` | `3`&nbsp;(`0H`,&nbsp;`3NH`) | [`TransducerReduction/README.md`](./TransducerReduction/README.md) |
| [`WordRunReduction/`](./WordRunReduction/README.md) | Word-run stack reductions with accumulator registers (`IsWordRunCryptid`) | `23` | `0` | `23` | `1`&nbsp;(`0H`,&nbsp;`1NH`) | [`WordRunReduction/README.md`](./WordRunReduction/README.md) |
| [`OneSidedWordStackReduction/`](./OneSidedWordStackReduction/README.md) | One-sided word-stack reductions with bounded DFA guards (`HasOneSidedWordStackReduction`) | `29` | `0` | `29` | `0`&nbsp;(`0H`,&nbsp;`0NH`) | [`OneSidedWordStackReduction/README.md`](./OneSidedWordStackReduction/README.md) |
| [`SegmentedReduction/`](./SegmentedReduction/README.md) | Partitioned `≤ 3`-region segmented half-tape schemas (`IsClosedSegmentedSystem`, `IsSegmentedCryptid`) | `195` | `4` | `191` | `23`&nbsp;(`6H`,&nbsp;`17NH`) | [`SegmentedReduction/README.md`](./SegmentedReduction/README.md) |
| **Total** | | **`457`** | **`51`** | **`406`** | **`80`**&nbsp;(**`38H`**,&nbsp;**`42NH`**) | |

**Lifts** are resolved machines from each reduction class (`80` total: `47` direct lifts importing the prior reduction, acceleration, guarded reduction, or shared bridge in our internal proof pipeline; `33` standalone/co-occurring proofs). Of these, `35` (`9` `IsHalt`, `26` `IsNotHalt`) are upstreamed as self-contained Lean 4 files in [`../Halt/`](../Halt/) and [`../NonHalt/`](../NonHalt/), and `45` multi-shard pure-kernel proofs are omitted for repository size and CI limits; see the `## Lifts` table in each subdirectory README. *(Separately, `49` resolved machines — `11` `IsHalt`, `38` `IsNotHalt`; `30` direct — lift general accelerations outside these seven classes.)*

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
