# One-Sided Word-Stack Reductions (`OneSidedWordStackReduction/`)

In a one-sided word-stack reduction, only one side of the tape needs to obey a strict pattern that cannot encode every arbitrary tape, while the other side can hold an arbitrary binary word. Both sides are stored as stacks of repeated short words (such as `(10)^k` or `(01)^k`), and the machine sweeps across runs of multi-bit words on both sides in a single macro-step. To keep the set of valid tape shapes concrete and checkable, validity is pinned down by fixed local rules (plus, optionally, a single small finite automaton scanning the structured side).

A clean example is [`1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`](./M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.lean), which we will use as a guiding example to explain what a one-sided word-stack reduction is and how it can be found.

If we run `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` from a blank tape, we observe the following configurations:

```
step      258:   0^inf 10 0^2 A> (01)^2 1^2 (01)^4 1^6 0^inf
step      364:   0^inf 10 0 (10)^3 A> 1^4 (01)^6 1^6 0^inf
step      451:   0^inf 10 0 10 0 10 0 (10)^3 <B 1^6 (01)^2 1^8 0^inf
step      843:   0^inf (10)^2 0 10 0 10 0^2 (10)^2 1^2 <B 1 (01)^3 1^2 (01)^2 1^4 (01)^5 1^6 0^inf
```

The left side of the tape can be any binary word, grouped into runs of `10`, `0`, and `1` (notice `00` and `000` appear freely on the left). The right side is always made of alternating runs of `01` and `1`, so `00` never appears there. We keep seeing this tape shape in two head states, `A` and `B`, so we denote these configurations by:

```
A(L, R) = 0^inf L A> R 0^inf
B(L, R) = 0^inf L <B R 0^inf
```

where `L` is a list of runs of `10`, `0`, and `1` (empty or ending in `0` in `A(L, R)`), and `R` is a list of alternating runs of `01` and `1`. Tracking both `A` and `B` is natural because each sweeps across a multi-bit word run on its own side: `A` converts runs of `01` into `10` blocks moving right (`A> (01)^k -> (10)^k A>`), while `B` converts runs of `10` into pairs of `1`s moving left (`(10)^k <B -> <B 1^(2k)`).

If we watch closely from the beginning, we find more and more instances of `A(L, R)` and `B(L, R)` (writing `_` for the empty side):

```
step        3:   0^inf <B 1^2 0^inf = B(_, 1^2)
step        8:   0^inf 10 A> 01 1^2 0^inf = A(10, 01 1^2)
step       10:   0^inf (10)^2 A> 1^2 0^inf = A((10)^2, 1^2)
step       15:   0^inf (10)^2 0 10 A> 0^inf = A((10)^2 0 10, _)
step       18:   0^inf (10)^2 0 10 <B 1^2 0^inf = B((10)^2 0 10, 1^2)
step       20:   0^inf (10)^2 0 <B 1^4 0^inf = B((10)^2 0, 1^4)
step       24:   0^inf 1 <B (01)^2 1^4 0^inf = B(1, (01)^2 1^4)
step       25:   0^inf A> (01)^2 1^4 0^inf = A(_, (01)^2 1^4)
step       29:   0^inf (10)^2 A> 1^4 0^inf = A((10)^2, 1^4)
step       33:   0^inf (10)^2 0 <B 01 1 0^inf = B((10)^2 0, 01 1)
```

From this representation, we can show three things:

1. The machine reaches an instance of the family: here, it reaches `B(_, 1^2)` in 3 steps.
2. Once the machine reaches an instance of `A(L, R)` or `B(L, R)`, it will necessarily either reach a new instance of the family or halt: in other words, the family of configurations is closed.
3. To determine the next instance from the current one, there exist simple rules acting directly on the word runs next to the head:

```
Start: B(_, 1^2)

A(L, _       ) -> B(L,        11  )
A(L, (01)^k R) -> A(L (10)^k, R   )         (k >= 1)
A(L, 10     R) -> B(L 0,      0 R )
A(L, 110    R) -> A(L 010,    R   )
A(L, 111    R) -> B(L 0,      01 R)

B(L 1,      R) -> A(L 0,      R   )
B(L (10)^k, R) -> B(L,        1^(2k) R)     (k >= 1)
B(L 0100,   R) -> B(L,        0101 R)
B(L 1000,   R) -> A(L 010,    1 R )
B(L 0000,   R) -> A(L 10,     01 R)
B(L 1100,   R) -> halt
```

Here blank cells outside `L` and `R` read as `0`s (so `A((10)^2, 1^2)` matches `A(L, 110 R)` with `R = _` and gives `A((10)^2 0 10, _)`, while `B(_, 1^2)` matches `B(L 0000, R)` with `L = _` and gives `A(10, 01 1^2)`). Whenever `(01)^k` or `(10)^k` appears on the left-hand side, `k` is the length of the full run next to the head.

Once these three facts are proved, we can forget the machine entirely! Its halting problem is strictly equivalent to the halting problem of the `B(_, 1^2)` trajectory in this system of rules.

`1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` is just one example: this directory contains 32 BB(6) machines with one-sided word-stack reductions. In the formal Lean definition (`HasOneSidedWordStackReduction`), both sides use a small vocabulary of short words with multi-bit word sweeps, and only one side must obey a pattern that cannot encode every arbitrary tape (here, `00` never appears on the right). Valid configurations are restricted to a simple check made of local rules on neighboring blocks, plus at most one small finite automaton on the structured side (not needed in our example, though used by machines such as [`1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`](./M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.lean)).

One-sided word-stack reductions have also enabled much faster higher-level accelerations. For [`1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`](./M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.lean), combining closed-form tower jumps with chain-transfer sweeps gives a simulator that runs more than 10^32× faster than an optimized C raw simulator over 1.25 seconds of CPU time (and the speedup keeps growing the longer it runs). On other machines in this class, such as [`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`](./M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.lean), higher-level exponential contraction rules reach speedups of more than 10^5,600×.

## Contents

This directory holds **`32` potential cryptids** (`BB(6)` hard holdouts, all novel reductions) whose blank-tape trajectories enter data-driven one-sided word-stack systems (`HasOneSidedWordStackReduction`) with multi-cell word frames on both half-tapes and a bounded (`≤ 48`-state) DFA + cylinder-exclusion nowhere-density guard on one active side defined in [`BusyBeaver/Defs/OneSidedWordStack.lean`](../../../Defs/OneSidedWordStack.lean).

## Machines (32 Total: 0 Wiki, 32 Ours)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH.lean`](./M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH.lean) |
| `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA.lean`](./M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA.lean) |
| `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA.lean`](./M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA.lean) |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH.lean`](./M_1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RAHHH.lean) |
| `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC.lean`](./M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC.lean) |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH.lean`](./M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH.lean) |
| `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.lean`](./M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.lean) |
| `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD.lean`](./M_1RB0LF_0RC0LC_1LA1LD_1RE1LC_HHH1RA_0LC0RD.lean) |
| `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.lean`](./M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.lean) |
| `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD.lean`](./M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD.lean) |
| `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH.lean`](./M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH.lean) |
| `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.lean`](./M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.lean) |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RA1LB.lean`](./M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RA1LB.lean) |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB.lean`](./M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB.lean) |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA.lean`](./M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA.lean) |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.lean`](./M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.lean) |
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.lean`](./M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.lean) |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1LB_1LC0LD_HHH1LD_1RE0LA_0RF1RD_1RA1RE.lean`](./M_1RB1LB_1LC0LD_HHH1LD_1RE0LA_0RF1RD_1RA1RE.lean) |
| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC.lean`](./M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC.lean) |
| `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB.lean`](./M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB.lean) |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1LD_0LC1RC_1RA1RD_1LE0RB_HHH1LF_0LC0LA.lean`](./M_1RB1LD_0LC1RC_1RA1RD_1LE0RB_HHH1LF_0LC0LA.lean) |
| `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA.lean`](./M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA.lean) |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE.lean`](./M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE.lean) |
| `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.lean`](./M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.lean) |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.lean`](./M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.lean) |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB.lean`](./M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB.lean) |
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA.lean`](./M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA.lean) |
| `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE.lean`](./M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE.lean) |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | Ours (Novel) | `HasOneSidedWordStackReduction` | Potential cryptid (one-sided word-stack + bounded DFA guard) | [`M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.lean`](./M_1RBHHH_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.lean) |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | Ours (Novel) | `HasOneSidedWordStackReduction` | Guarded one-sided word-stack system | [`M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC.lean`](./M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC.lean) |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | Ours (Novel) | `HasOneSidedWordStackReduction` | Guarded one-sided word-stack system | [`M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA.lean`](./M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA.lean) |
| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` | Ours (Novel) | `HasOneSidedWordStackReduction` | Guarded one-sided word-stack system | [`M_1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_HHH0LD.lean`](./M_1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_HHH0LD.lean) |

## Lifts (0 Total: 0 `IsHalt`, 0 `IsNotHalt`)

No machines in this reduction class currently have resolved `IsHalt` or `IsNotHalt` proofs.
