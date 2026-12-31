# Ordered Laver stacks on 7×4 and 10×3 machines

maxilism

The 7×4 machine halts exactly when row 1 of an ordinary finite Laver table attains period 32. If the 10×3 machine halts, the 7×4 machine also halts, at a strictly earlier table order. Lean proves both statements from the blank tape. The running-time bounds below are conditional.

## Halting criteria

At order $m$, the table has width $N=2^m$. Use representatives $1,\ldots,N$ with $N$ representing zero. Start the product at $N$ and multiply the stack entries from left to right. Both machines start at order 3, increase the order by one after each zero product and halt on the first nonzero product.

For positive integers $r,p$, let $Q(r,p)$ be the first order $m\ge p$ where row $r$ has zeros exactly in the columns divisible by $2^p$, if such an order exists. Reduce the row number modulo $2^m$ using the same representatives. The Lean predicate [`RowThreshold r p m`](lean/LaverPeriod.lean) means $Q(r,p)=m$.

| Machine | Initial stack | Halts if and only if |
|---|---|---|
| 7×4 | `[6,6,6,6,5,4]` | $a=Q(1,5)$ exists. The first success is at order $a$. |
| 10×3 | `[5,5,5,5,5,4]` | $(4\star 5)\star 4$ is nonzero at some order $m\ge 3$. |

Here $\star$ is multiplication in the table of the current order. [Results.lean](lean/Results.lean) proves the halting criteria as `detects74` and `detects103`. For 10×3 the witness may be any successful order. [`first_win`](lean/StackBase.lean) gives a first success at or below it. [`ten_row`](lean/LaverEnd.lean) identifies its test with the single entry in column 4 of row $4\star 5$.

## Conditional bounds

Write $k$ for the halting time in transitions and $BB(s,c)$ for the maximum halting time of a machine with $s$ working states and $c$ symbols. Define $C(m)=2^{2^{m-1}-1}$ for $m\ge 4$.

| Machine | Sufficient hypothesis | First successful order | Halting time |
|---|---|---|---|
| 7×4 | $a=Q(1,5)$ exists | $a$ | $C(a) < k\le BB(7,4)$ |
| 10×3 | $q=Q(5,3)$ and $u=Q(4,q)$ exist | $v+3\le n < u$, where $v=Q(5,q)$ | $C(n) < k\le BB(10,3)$ |

The two bounds are `bound74` and `bound103`. For **any 10×3 halt**, `halt103_forces` proves that $q,a,v$ exist and that the first successful order $n$ satisfies

$$
8\le q < a,\qquad a+(q-4)\le v,\qquad v+3\le n,\qquad
C(v+3)\le C(n) < k\le BB(10,3).
$$

The proof does not establish that a halt forces $u$ to exist. Another sufficient hypothesis is that $a$ and $b=Q(1,a)$ exist. Then `first_row_suffices` gives $q,u$ with $q < a$ and $u+(a-q)\le b$. The [proof guide](PROOF.md) derives these implications from finite tables. Existence of the required periods remains a hypothesis.

## Machine tables

Start in state `A` at position 0 on a two-way infinite tape of zeros. Rows are in alphabetical state order, separated by `_`. The entries in a row read symbols in order from `0`. A triple gives the symbol to write, the direction to move and the next state. Each table is total and has a single halting entry, `B0 = 1RZ`. The transition to `Z` counts once. `Z` is outside the state count. These tables retain the controller state names. Neither uses first-visit `1RB` numbering.

**7 states, 4 symbols.** In [hzyhhzy’s triple-7x4](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/triple-7x4/machine.txt), set `A0 = 1LC`, `B3 = 1RF`, `C3 = 0RE` and `D0 = 1RG`. Leave the other 24 entries unchanged. The verifier prints the complete table.

[10 states, 3 symbols](10x3.tm)

~~~text
2RF2LA1LA_1RZ2RB0LA_0LD0LA1RC_0RJ2LD1LD_1RD2RH0RE_2RI2RF2LG_2RC2RG1RG_0LJ2RH1RB_1LG2LB1RE_2RI0RE1LJ
~~~

The verifier fills in [SevenHead.lean](lean/SevenHead.lean.in) and [Main.lean](lean/Main.lean.in) from the 7×4 table. Lean proves that the two machines print as the checked strings (`literal74`, `literal103`).

## Verify

The quick check uses Python 3.10 or later and its standard library. Run the following command from this directory.

```sh
sh verify.sh
```

[verify.py](verify.py) fetches the [91-byte source table](https://raw.githubusercontent.com/hzyhhzy/busy-beaver-results/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/triple-7x4/machine.txt) and checks its SHA-256 before applying the edits. For offline use, append `--source /path/to/machine.txt` to either command. To save both `.tm` files and `champions.json`, append `--export ../laver-tables` with a new directory name.

The verifier checks the [source hashes](lean.sha256) of all 39 completed modules, their [order](modules.txt), the [catalog](champions.json.in), the edits and 10×3 table above, and both literal equations. It checks that a changed write in the halting entry fails the literal comparison.

A separate simulation compares the state and the entire tape relative to the head at each stack boundary through the first retry. Each time below counts transitions from blank. The stack move count covers only the reduction from the width 8 initial stack to the empty stack.

| Machine | Initial stack at width 8 | Empty stack | Stack moves | Initial stack at width 16 |
|---|---:|---:|---:|---:|
| 7×4 | 95 | 2427 | 101 | 2644 |
| 10×3 | 141 | 3849 | 125 | 4188 |

The quick check stops before running Lean. To check the proofs, give a new output directory with an existing parent.

```sh
sh verify.sh ../laver-build
```

This command also compiles all 39 [modules](lean/) with stock Lean 4.36.0 and replays each with `leanchecker`. It looks in the standard Elan toolchain directory. For another installation, append `--lean /absolute/path/to/bin/lean` using the installed executable. The compiler uses one thread, a 3072 MB limit and warnings as errors. The build uses the completed sources and Lean's `Init`. It writes `report`, `axioms.tsv` and per-module logs under the output directory. The verifier requires axiom-free proofs of both literal equations and permits only `propext`, `Classical.choice` and `Quot.sound` in the other reports. It checks 314 theorem reports in all.

## Sources

Both machines use [hzyhhzy's ordered stack algorithm](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/proof.zh-CN.md) and [period notation](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/endpoints.zh-CN.md), written here as $Q(r,p)$. The proofs use the finite recurrence throughout.

- The 7×4 table retains 24 of the 28 instructions of [triple-7x4](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/triple-7x4/machine.txt). The four changes are `A0 = 1LC`, `B3 = 1RF`, `C3 = 0RE` and `D0 = 1RG`. The [original controller](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/triple.zh-CN.md) starts at width 12 and doubles it on each retry. This one starts at width 8 and uses hzyhhzy's [endpoint identity for four 6s followed by 5 and 4](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/endpoints.zh-CN.md). See also the [mixed stacks](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/mixed.zh-CN.md).
- The 10×3 controller adapts the ternary encoding and insertion method of [cursor-9x3](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/cursor.zh-CN.md), [four-10x3](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/four.zh-CN.md) and [eight-11x3](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/eight.zh-CN.md). It writes five 5s followed by a 4. With the state names as printed, 5 slots match cursor-9x3, 11 match eight-11x3 and 3 match the [four-10x3 table](https://github.com/hzyhhzy/busy-beaver-results/blob/444038aace8ad50e75fd4ed40e65d110322aedd8/multicolor-laver/ordered/four-10x3/machine.txt) at `B0`, `C0` and `E2`.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies only to maxilism's original contributions.
