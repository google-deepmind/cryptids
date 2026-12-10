# 18-state Kurepa machine

This binary Turing machine has **18 states** and 35 defined transitions. It halts only in state
`15` (`K`) reading `0`, its one undefined cell. It starts in state `0` (`S1`) on the blank tape.
Lean proves that it halts if and only if the 19-state machine [`kurepa_19`](../kurepa_19/README.md)
does, hence if and only if Kurepa's left factorial conjecture is false, i.e. if some `n > 2`
divides the left factorial `!n = 0! + 1! + ... + (n - 1)!` (Đuro Kurepa, *On the left factorial
function !n*, Math. Balkanica 1, 1971; problem B44 in Guy's *Unsolved Problems in Number Theory*).
Equivalently: if some odd prime `p` divides `!p`.

The machine and its Lean proofs were obtained by Alex Gu with an internal agent harness using
Claude Opus 5.5. It is a modification of `kurepa_19` (Daniel Veljjanoski, with Claude
(Anthropic) as assistant).

## How it works

The tape layout, the rounds, the multiplication and the test are those of `kurepa_19`: at the
start of round `S >= 2` the tape holds a block `N` of `S` ones, a separator, a block `A` of
`!S/2 + S - 1` ones, a marker and a block `T` of `S!/2` ones; the round multiplies `T` by
`S + 1` into a new block, and the test, whose hole of `A` starts on the marker and merges `T`
into `A`, halts if `S` divides `|A| + 1`, i.e. if `2S | !S`. States `0`–`17` are `S1, S2, EC,
R1, L0, L1, LNa, LN0, X, EN, TRa, TRb, BE, TLa, TLb, K, LNf, G`. What is different:

- **One walk back to `N`.** In `kurepa_19` the multiplication ends with `R1`, `LNa`, `LN0`
  walking to the blank left of `N`, then `W`, `W2` skip the first cell of `N`; when the hole
  of `N` has passed its last cell, the test wraps around with its own left sweep `W`. Here
  `EN` reading the separator goes to `R1` instead, so both walks are `R1`, `LNa`, `LN0`, and
  one state `X` (`0R X`, `1R G`) skips the blank and the first cell of `N`. This removes
  `W`.
- **`G`.** `X` hands over to `G` on the second cell of `N`, where `G` reads `1` and acts as
  `EN` (`0R TRa`). `G` reading `0` (`1R LN0`) is used only by the start.
- **`LN0` reading `1`** (`0R EN`): at the end of each pass `LN0` reads the last cell of `A`;
  it erases it, `EN` reads the marker (`0L R1`) and `R1` writes the cell back (`1L L0`). This
  is two steps longer than `kurepa_19`'s `1L L0`, with the same tape and state afterwards, and
  together with `G` reading `0` it builds the first tape.
- **Start**: `S1` on the blank tape. The multiply states, `X`, `LN0` and `G` reading `0`
  (twice) write `11 0 11` in 28 steps, with `EN` on its fourth cell; this is the configuration
  after step 8 of `kurepa_19`, and the next 7 steps are those of `kurepa_19`: after 35 steps
  the tape is `11 0 11 0 1` with `S1` on the separator, the start of round `2`.

In the bbchallenge standard text format (states `0`–`17` written `A`–`R`):

```
0RB1RA_0RC1RB_0LD0RA_1LE1LG_0LF1LE_1RC1LF_0LH1LG_0RI0RJ_0RI1RR_0LD0RK_0RL1RK_1LM1RL_0LP0LN_0LO1LN_1RJ1LO_---1LQ_1LA1LQ_1RH0RK
```

## Review entry points

- [`Kurepa18.lean`](../../Cryptids/Kurepa18.lean): the machine (loaded from `machine.txt`), the
  multiply and test lemmas, the round lemmas `round_halt` and `round_next`,
  `halts_kurepa18_iff` (`Halts kurepa18 ↔ ∃ S, 2 ≤ S ∧ 2 * S ∣ leftFact S`, with `leftFact` of
  `Kurepa19.lean`), `candidate_equivalent` (`Halts kurepa18 ↔ Halts kurepa19`, constructive) and
  `candidate_fewer_states` (`18 < 19`).
- [`Semantics/Kurepa18.lean`](../../Cryptids/Semantics/Kurepa18.lean):
  `halts_candidate_iff_exists_dvd`, `halts_candidate_iff_exists_prime` and
  `halts_candidate_iff_not_kurepa`, by `candidate_equivalent` and the semantics of `kurepa_19`.
