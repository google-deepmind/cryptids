# 102-state Beal's conjecture machine (`beal_102`)

This binary Turing machine has **102 states** and 203 defined transitions (`SHA-256`:
`ccc0ac862a64716a6e6d2f9d14276834dd5a1c35b799f9d36a6ae778aadbf4f4`). It halts only in state `71`
(`q_G_halt_chk`) reading `0`, its single undefined transition (`---`). Starting in state `0` on
the all-blank tape, Lean proves constructively (`[propext, Quot.sound]` only) that it halts if
and only if there exist positive integers `A, B, C` and exponents `x, y, z ≥ 3` such that
`A ^ x + B ^ y = C ^ z` and `gcd(A, B, C) = 1` (i.e., if and only if Beal's conjecture is false).

## Mathematical Reduction (`Pow3Split`)

Searching 6-tuples `(A, B, C, x, y, z)` directly risks two traps:
1. **`A = 1` or `B = 1` termination trap:** `1 ^ x = 1` for every `x ≥ 3`, so an unbounded inner
   exponent loop `while A ^ x < C ^ z` diverges on `A = 1`.
2. **3-way `gcd(A, B, C) = 1` vs. 2-way `gcd(A ^ x, B ^ y) = 1`:** Any counterexample
   `A ^ x + B ^ y = C ^ z` with `x, y, z ≥ 3` and `gcd(A, B, C) = 1` can be divided through by
   `g = gcd(A ^ x, B ^ y)` via radical scaling `(g * ∏_{p | g} p) ^ (x * y * z)` (proved
   constructively without prime factorization in `Cryptids/Beal102/Arith.lean`,
   `gcd_pow_eq_one_of_beal`) to yield a counterexample with `gcd(A ^ x, B ^ y) = 1`. Conversely,
   `gcd(A ^ x, B ^ y) = 1` immediately forces `gcd(A, B) = 1` and `gcd(A, B, C) = 1`.

Accordingly, `beal_102` searches value-ordered sums `S = 2, 3, 4, …` and all splits
`S = U + V` (`V = 1, …, S - 1`, `U = S - V`) for:

$$\mathrm{IsPow3}(S) \;\wedge\; \mathrm{IsPow3}(V) \;\wedge\; \mathrm{IsPow3}(U) \;\wedge\; \gcd(U, V) = 1,$$

where $\mathrm{IsPow3}(n) \iff n = 1 \;\vee\; (\exists b \ge 2,\; \exists e \ge 3,\; b^e = n)$
(since $1 = 1^3$).

## How It Works

Everything is represented as `0`-separated unary blocks of `1`s:

* **2-step blank-tape boot (`boot_two`):** From `init` (state `0` on `0^∞`), two steps write
  `1 1` (`S = 2`) and enter `q_P_n1` (state `2`).
* **Polymorphic `IsPow3` (`Cryptids/Beal102/IsPow3.lean`):** On `[L] 0 1^n 0^∞` (`n ≥ 1`), `n = 1`
  immediately returns `True` (`q_PT_p0`, state `3`). For `n ≥ 2`, the gadget maintains a conserved
  budget `s + r = n` (`1^s 0 1^r 0 1^u 0 1^v 0 1^e 0 1^p` with `u + v = b`, `p = b^(e-1)`) across
  bases `b = 2, 3, …`:
  * If `b^2 > n` (`r = 0` during `e = 2`), no larger base can reach `e ≥ 3`, so `IsPow3` cleans up
    and returns `False` (`q_PF_ln`, state `87`).
  * If `b^e = n` (`r = 0` at round end), `IsPow3` returns `True` when `e ≥ 3` and `False` when
    `e < 3` (since `(b + 1)^2 > b^2 = n`).
  * If `b^e > n` with `e ≥ 3`, `IsPow3` increments `b ↦ b + 1` and restarts at `e = 1, p = 1`.
* **Phase 0 (`S`):** Tests `IsPow3(S)` on `0^∞ 1^S 0^∞`. On `False`, appends one `1` (`S ↦ S + 1`).
  On `True`, splits `1^S` into `1^(S-1) 0 1^1` (`U = S - 1, V = 1`).
* **Phase 1 (`V`) & `CopyPrev`:** Tests `IsPow3(V)` on `0^∞ 1^U 0 1^V 0^∞`. On `False`, shifts one
  unit `(U, V) ↦ (U - 1, V + 1)` (or merges into `S + 1` when `U = 1`). On `True`, non-destructively
  copies `1^U` to `0^∞ 1^U 0 1^V 0 1^U 0^∞`.
* **Phase 2 (`U`) & Euclidean `GCD`:** Tests `IsPow3(U)` on the right copy of `1^U`. On `False`,
  erases the right copy and advances the split. On `True`, `CopyPrev` produces
  `0^∞ 1^U 0 1^V 0 1^U 0 1^V 0^∞` and runs destructive symmetric Euclidean subtraction on the
  rightmost pair `(U, V)`:
  * If `gcd(U, V) = 1`, `q_G_halt_chk` (state `71`) reads `0` and **halts**.
  * If `gcd(U, V) > 1`, erases the remaining `1^g` and advances `(U, V) ↦ (U - 1, V + 1)`.

## Review Entry Points

* [`Cryptids/Beal102/Step.lean`](../../Cryptids/Beal102/Step.lean): tape combinators, sweeps, and
  atomic step lemmas for `beal102`.
* [`Cryptids/Beal102/Arith.lean`](../../Cryptids/Beal102/Arith.lean): computable `isPow3` and
  `hasBealSplitBool`, constructive radical-scaling reduction `gcd_pow_eq_one_of_beal`, and
  `exists_hasBealSplit_iff_exists_counterexample` (`[propext, Quot.sound]` only).
* [`Cryptids/Beal102/Subroutines.lean`](../../Cryptids/Beal102/Subroutines.lean): `boot_two`,
  Phase 0/1/2 routing, `AdvanceSplit`, `CopyPrev`, and Euclidean subtraction `GCD`.
* [`Cryptids/Beal102/IsPow3.lean`](../../Cryptids/Beal102/IsPow3.lean): polymorphic verification of
  `isPow3_run_true` and `isPow3_run_false` (`[propext, Quot.sound]` only).
* [`Cryptids/Beal102.lean`](../../Cryptids/Beal102.lean): stage loop, least-witness extraction, and
  `halts_beal102_iff_exists_counterexample` (`[propext, Quot.sound]` only).
* [`Cryptids/Semantics/Beal102.lean`](../../Cryptids/Semantics/Beal102.lean):
  `halts_beal102_iff_not_beal : Halts beal102 ↔ ¬ BealConjecture`.
