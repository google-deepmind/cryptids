# Fixed-Arity Counter Reductions (`BB(2, 5)` `FixedArityReduction/`)

Fixed-arity reductions compress a machine's blank-tape trajectory to a closed finite family of
configurations parameterized by a fixed number of natural-number counters (`TapePatternSet` /
`IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid`), optionally packaged with an explicit
accelerated transition function (`IsValidAcceleration`, `IsHalt ↔ CollatzHalts next start`).

The canonical `BB(2, 5)` example is
[*Hydra*](./M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB0LA.lean) (`1RB3RB---3LA1RA_2LA3RA4LB0LB0LA`, Holdout `#30`,
discovered by Daniel Yuan in April 2024; see [Wiki: `Hydra`](https://wiki.bbchallenge.org/wiki/Hydra)).
Starting from the blank tape, the machine reaches:

```
C(a, b) = 0^∞ A> 0 2 0^a 3^b 2 0^∞
```

at `C(3, 0)` in 20 steps, and every macro-step follows the 2-counter Collatz-like map:

```
Start: C(3, 0)
C(2k,     0)     -> Halt
C(2k,     b + 1) -> C(3k + 3, b)
C(2k + 1, b)     -> C(3k + 3, b + 2)
```

## Machines (3 Total: 2 Wiki, 1 Ours)

| Machine (`bbchallenge` RLE) | Holdout | Origin | Proved Properties | Wiki / Notes | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `1RB3LA1LA1RA3RA_2LB2RA---4RB1LB` | `#04` | Ours (Novel) | `IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid` | *Suspect 52 Near-Twin* (differs at `A4`: `3RA` vs `1RA`); 5-pattern closure | [`M_1RB3LA1LA1RA3RA_2LB2RAHHH4RB1LB.lean`](./M_1RB3LA1LA1RA3RA_2LB2RAHHH4RB1LB.lean) |
| `1RB3LA1LA1RA1RA_2LB2RA---4RB1LB` | `#05` | Wiki | `IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid`, `IsValidAcceleration` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB3LA1LA1RA1RA_2LB2RA---4RB1LB) (*Suspect 52*; exponential thresholds $B_k, S_k$) | [`M_1RB3LA1LA1RA1RA_2LB2RAHHH4RB1LB.lean`](./M_1RB3LA1LA1RA1RA_2LB2RAHHH4RB1LB.lean) |
| `1RB3RB---3LA1RA_2LA3RA4LB0LB0LA` | `#30` | Wiki | `IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid`, `IsValidAcceleration` | [Wiki (`Hydra`)](https://wiki.bbchallenge.org/wiki/Hydra) (*Hydra*; D. Yuan, Apr 2024) | [`M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB0LA.lean`](./M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB0LA.lean) |
