# 31-State Andrica's Conjecture Machine (`andrica_31`)

- **Conjecture**: Andrica's Conjecture — for all consecutive primes $p < q$, $\sqrt{q} - \sqrt{p} < 1$ (equivalently, $4p > (q - p - 1)^2$, or for every prime $p \ge 2$, there is at least one prime in $\{p+1, \dots, p + g(p)\}$ where $g(p) = \lfloor 2\sqrt{p} \rfloor + 1$).
- **Record Reduction**: `51 -> 31` states (`-20` states / `-39.2%` vs. `calr3/tinycryptids` `BB(51)`).
- **Architecture**: Reuses the **exact unmodified 12-state primality core `Core12`** (`A..L`, identical to `Cryptids/Core12.lean` / `legendre_20`) + `19` outer states (`M..e`), with **0 dedicated boot states** (24-step blank-tape self-boot from state `A`).
- **Unique HALT Slot**: `Q(0) = ---` (state index `16`, symbol `0`).
- **SHA-256 (`machine.txt`)**: `ff597111ca5322b7e21de1cd56b05c44e49e175cdd391940e1e19a7298f725fd`

## Mathematical Invariant

For every prime $p \ge 2$, $4p$ is never a perfect square (since $v_p(4p) = 1$ for odd $p$ and $v_2(8) = 3$). Therefore:
$$\sqrt{q} - \sqrt{p} \ge 1 \iff q - p - 1 \ge 2\sqrt{p} \iff q - p > \lfloor 2\sqrt{p} \rfloor + 1 = g(p),$$
and $g(p)$ satisfies the exact cumulative identity:
$$g(p) = \min\left\{k \ge 1 : \left\lfloor \frac{k^2}{4} \right\rfloor \ge p\right\} = \min\left\{k \ge 1 : \sum_{j=1}^{k} \left\lfloor \frac{j}{2} \right\rfloor \ge p\right\}.$$

## Tape Layout & Execution Phases

Steady-state configuration `cfg n c` (head in state `B` at the rightmost `1` of `1^n`):
$$0^\infty\ 1^n\ 0\ 1^c\ 0^\infty \quad (n \ge 2,\; c \ge 1).$$

1. **Blank-Tape Self-Boot (24 steps)**: Starting in `A` on `0^\infty`, reaches `cfg 2 2` at step 24.
2. **Primality Test (`Core12`, states `A..L`)**: Increments `1^n -> 1^{n+1}` without touching `0 1^c` and exits in `M` reading `0` (immediately left of `1^{n+1}`) iff $n$ is prime, or reading `1` (inside `1^{n+1}`) iff $n$ is composite.
3. **Composite Branch (`M(1) -> N -> O -> P -> Q -> R`)**: Decrements `1^c -> 1^{c-1}`. If $c = 1$, `Q(0)` **HALTS**; otherwise `R` returns to `cfg (n+1) (c-1)`.
4. **Prime Branch (`M(0) -> S -> T -> U -> V -> d/X/W/Y/Z/a/b/c/e`)**:
   - Marks `0 1^n` by clearing the leftmost `1` of `1^{n+1}` (`S`), erases `1^c` right-to-left (`T, U, V`), and runs the merged `d/X/W` pair-subtraction loop (`k = 1, 2, 3, ...`).
   - For each $k$, `d/X/W` executes exactly $\lfloor k/2 \rfloor$ shifts of the zero marker inside `1^n` (for even $k=2m$, `W(0)=0RW` bounces at the separator to perform the $m$-th shift at position 1; for odd $k=2m+1$, `X(0)=0Rd` terminates cleanly after $m$ shifts).
   - The first shift that reaches the separator (`b(0)`) occurs at $k = g(n)$, at which point `P(0) -> S(0) -> e -> R` restores both `1^{n+1}` and `1^{g(n)}` and returns to `cfg (n+1) (g n)`.

## Verification (`verify_andrica_31.py`)

- Unique HALT slot `Q(0) = ---` confirmed.
- Blank-tape boot from `A(0)`: step 24 -> `cfg 2 2`.
- Exhaustive single-step test across all `n = 2..150` (all primes with multiple `c` values; all composites with `c=1 -> HALT` and `c>=2 -> decrement`): **100% PASS**.
- Planted counterexample `(n=24, c=5)` halts at step 25,248.
- Blank-tape 2,000,000-step run: 70 exact `(n, c)` checkpoints verified up to `n = 71`, 0 halts.
