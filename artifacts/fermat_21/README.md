# `fermat_21`

A **21-state, 2-symbol** single-tape Turing machine that starts on the blank tape and halts if and
only if there exists a Fermat prime $F_n = 2^{2^n} + 1$ with $n \ge 5$ (equivalently, a Fermat
prime greater than $65537$).

- **Standard bbchallenge 5-tuple** (`start = A`, unique halt slot `N(0) = ---`, 21/21 reachable):
  `1RB1LC_1RC1LD_1LA0LB_1RE0LF_1RG0LH_1LE1LF_1LI1LG_0LJ0LH_1RI1RK_0RE1RI_0RL0RM_0RL0RN_0LD0LO_---1LP_0LQ1LO_0LP1LG_1RR1LQ_0LS0RT_0RR1LS_0RU1RT_1RM1RU`
- **SHA-256** (`machine.txt`): `6180f78d88b1189ab7d12f9bc1c5c17ddb36c86e1543f482541b6036ce3009ca`
- **SHA-256** (canonical 5-tuple): `6d11a9b046204231193d54212132ed69d722886bfb002edcc5d7cf1374dd592b`
- **State reduction**: 25 → **21** states (−4 states over Charlie Reams's 25-state `fermat_25`).
- **Attribution**: `375612+Gemini`.

## How it works

1. **3-state blank-tape boot (`0..2`)**: in 16 steps reaches `G(0)` (`q6`) on the invariant tape
   `0^∞ [0] 1^2 0^1 1^5 0^∞` (`m = 2`, `g = 1`, `r = 5`, already past $F_0 = 3$).
2. **18-state steady-state engine (`3..20`)**: for each even $n = m + 2 \ge 4$, tests every odd
   $d \in \{3, 5, \dots, n - 1\}$ using a single unary trial-division loop (`12, 14, 16..20`) to
   check whether $d \mid n$ or $d \mid (n + 1)$:
   - If some odd $d \in [3, n-1]$ divides $n$ (so $n$ is not a power of 2), a 6-step two-cell
     filler loop (`E -> G -> H -> J -> ...` via `D(0) = 1R4`) repairs the even zero gap of length
     $d + 1$ and advances to $n + 2$.
   - If some odd $d \in [3, n-1]$ divides $n + 1$ (so $n + 1$ is composite), the machine returns
     directly to `G(0)` and advances to $n + 2$.
   - If no odd $d \in [3, n-1]$ divides $n$ or $n + 1$ (equivalently, $n = 2^k$ and $n + 1 = F_t$
     is a Fermat prime), `K(0)` scans right across `0^g` (`11`), decrements the unary skip counter
     `1^r` (`13`), halts at `N(0)` (`13, 0`) if `r = 1`, and otherwise rewinds (`15, 6`) to $n + 2$
     with `r - 1`.

## Formal Proofs

- [`Cryptids/Fermat21.lean`](../../Cryptids/Fermat21.lean) — Constructive (`["propext", "Quot.sound"]`)
  proof of `Halts fermat21 ↔ ∃ m, 65538 ≤ m ∧ Even m ∧ NoOddFactorBelow m m ∧ NoOddFactorBelow m (m + 1)`.
- [`Cryptids/Semantics/Fermat21.lean`](../../Cryptids/Semantics/Fermat21.lean) — Constructive
  `Halts fermat21 ↔ ∃ n, 5 ≤ n ∧ (2 ^ 2 ^ n + 1).Prime` and classical
  `Halts fermat21 ↔ ¬ FermatConjecture`.
