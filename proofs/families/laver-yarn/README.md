# Four Turing machines for the first Laver Table Yarn function

Under ZFC + I2 the four machines halt from a blank two-way tape. Write $`F=F_1(2)`$ and $`G=F_1(13)`$ in Renrui Qi’s notation. The table gives the exact number of physical ones at halt and a lower bound on single-transition runtime. [Qi, Definition 4.13](https://arxiv.org/html/2501.06733v5#S4.Thmlemma13) · [Finite-table operation and termination](arithmetic.md)

| Working states | Symbols | Input | Final ones | Runtime at least |
|---:|---:|---:|---:|---:|
| [88](88.txt) | 2 | 2 | $`F+2`$ | $`F+1{,}317{,}707{,}968`$ |
| [48](48.txt) | 3 | 2 | $`F+2`$ | $`1{,}237{,}472{,}545+F(F-1)(F+1)/3`$ |
| [38](38.txt) | 4 | 2 | $`F`$ | $`1{,}239{,}332{,}932+F(F-1)(F-2)/3`$ |
| [149](149.txt) | 2 | 13 | $`G+4`$ | $`G+4{,}608{,}953{,}271`$ |

At halt the 88-state tape contains two separated runs of lengths 2 and $`F`$. The ternary tape contains $`1^F\,0\,11`$, the four-symbol tape a single run $`1^F`$, and the 149-state tape two separated runs of lengths 4 and $`G`$. Every other cell is blank. For comparison, $`F`$ itself exceeds the complete running times of hzyhhzy’s 15-state ternary and 10-state four-symbol first-row period-32 detectors. [Period-detector comparison](detector-comparison.md)

## Why the 88-state width test works

In round $`i`$ the column $`b`$ is fixed. The omitted width $`b`$ is known to return zero because it tests the last column. The first actual width is $`2b`$, and the controller doubles the width only after a zero. At the first positive width $`W`$, the result in width $`W/2`$ was therefore zero in the same round. Reduction to that preceding table commutes with the product and preserves the initial row 1, so it also preserves all $`i-1`$ row updates. The positive complement $`x=W-(a_i(W)\star_W b)`$ satisfies $`0 < x < W`$ and is zero modulo $`W/2`$. Hence $`x=W/2\ge2`$. The second-bit control always reads one, and its third-bit test recognizes $`x=2`$ exactly at the terminal width $`W=4`$. Otherwise the value $`x`$ is the next register length $`2(W'-b')`$ with $`W'=W/2`$, $`b'=W/4`$, and the new round starts at $`W'=2b'`$. The cold seed establishes this history at $`W=8,b=4,i=1`$. The same conclusion can fail on a prepared master that skips an earlier successful width. [Binary controller and counterexample](binary.md)

## Verification

With Python 3.10 or later, run `./verify.sh`. The offline checker verifies the frozen source and target digests, derives the legal source reads, and checks the packed transition for each required state and read color. It exercises certificate substitutions and prepared halts. The ternary check also verifies the projection of the 82-state direction-recording table to the 81-state native table. The four-symbol check starts from the 87-state native source. The proofs give the all-round tape invariants used to exclude unreachable source reads. [Binary verifier](binary.py) · [Color and direction verifier](colors.py) · [Ternary and four-symbol proof](multicolor.md)

For the longer blank-start replays run `./verify.sh --full` with a C99 compiler. The simulator executes 8,403,549,004 individual instructions across the four blank starts and compares 37 complete physical tapes, states and head positions. For the 16 short checkpoints run `python3 -IB replay.py --quick`. [Replay driver](replay.py) · [Checkpoint data](checkpoints.json)

| States | Last blank-start checkpoint | Moves | State | Head | Physical ones |
|---:|---|---:|---:|---:|---:|
| 88 | Round two, width 64 | 1,317,708,330 | 62 | −490 | 364 |
| 48 | Round two, width 64 | 1,237,472,553 | 34 | −183 | 6 |
| 38 | Round two, width 64 | 1,239,332,934 | 5 | −126 | 50 |
| 149 | Round one, width 16,384 | 4,609,035,187 | 106 | −24,577 | 81,920 |

At most one additional one can be written per transition after these checkpoints. This gives the two binary runtime bounds above. The colored bounds add the cost of the first mirror copy in each subsequent round. From prepared input-one registers the first three packed machines reach their literal halts in 10,904, 6,675 and 7,272 moves respectively. Qi’s termination argument applies to the full input-two and input-thirteen runs.

## Table identities and attribution

State 1 starts on symbol 0. Each line lists the working state followed by one instruction per symbol in increasing order. For example, `2L8` writes 2, moves left and enters state 8. State 0 is the external halt. The move into it counts as one transition. The SHA-256 digests cover the exact bytes of the tables, including their final newlines.

| File | SHA-256 |
|---|---|
| [88.txt](88.txt) | `a5b752637e37b4217a1437012ebbcbd1c75a6e0c98c3b10aa3fb77661599531e` |
| [48.txt](48.txt) | `b456ff5a3a8e715a3fb8cb3750e28a89fbd38b4ad9c5296288b2bc0e2e3ad516` |
| [38.txt](38.txt) | `d67c11e27b461ddbe004afc2c9e0af8b143fa2215759caab4d753b26e379d439` |
| [149.txt](149.txt) | `fd6e365ad50f17f52acaecab8d4c66e2d16143b5a16499bf060a33aba01de907` |

Renrui Qi defined the outer function. The two binary machines adapt the reverse-product instructions of hzyhhzy’s 27-state program. The ternary and four-symbol machines adapt the arithmetic of hzyhhzy’s 15-state and 10-state programs respectively. The new controllers supply the trial registers, width search, input initializers and physical packings. The upstream revision for all three arithmetic programs is `99963e702ed4b898f28d936dbc9dcb78439af918`. [Binary arithmetic](https://github.com/hzyhhzy/laver-table-results/tree/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-27) · [Ternary arithmetic](https://github.com/hzyhhzy/laver-table-results/tree/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-15x3) · [Four-symbol arithmetic](https://github.com/hzyhhzy/laver-table-results/tree/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-10x4)

© 2026 maxilism. The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license covers maxilism’s original proofs, controllers, contributions to the packed tables, and verification code. The inherited arithmetic instructions retain their upstream attribution.
