# An eight-state return in the G12 family

maxilism

On a two-way tape of zeros, this binary machine starts in A and halts with $S$ ones after $T$ steps. The [Rocq theorem](rocq/Physical/Score.v) gives

```math
T>S>48\,f_{\omega+1}(29m),\qquad m=f_\omega^{39}(5).
```

Use $`f_0(n)=n+1`$, $`f_{i+1}(n)=f_i^n(n)`$, $`f_\omega(n)=f_n(n)`$ and $`f_{\omega+1}(n)=f_\omega^n(n)`$. A superscript counts iterations. The [paper proof](PROOF.md) gives the simpler bound $`T>S>f_{\omega+1}(f_{\omega+1}(38))`$.

```text
1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ
```

Rows run from A through H. Each row gives the instructions on 0 and 1 in that order. The only halt is `H1`. Count its write of 1 and move right into Z.

The machine repeatedly returns to the same word with larger block counts. One linear combination of the counters controls when this pattern breaks. Each ordinary return removes 36 factors of five from its leading error. On the first exceptional pass, a height changes from 16 to 12 modulo 20 at a decision that diverts the run to the halt.

## Verify

Run both commands from this directory with Python 3.10 or later and an internet connection.

```sh
sh verify.sh
sh verify.sh --coq
```

The first command checks the finite calculations in the paper. The second also checks the full proof with Coq 8.20.1. It needs `coqc`, `coqdep` and `coqchk` on the path. Use `--coq -j 1` for one job at a time.

[The verifier](kernel.py) builds in a temporary directory. It checks every local module separately with `coqchk -norec`, including the downloaded dependencies. The final theorem `score_bound` prints the machine table and should report `Closed under the global context`.

## Proof

* [Tape.v](Tape.v) proves the blank start through the G12 cut and the terminal calculation.
* [Halt.v](rocq/Physical/Halt.v) proves `middle1RB`, the intervening run required by [Bound.v](Bound.v). The [first exceptional return](rocq/Residue/FirstExit.v) sends the machine to the final sweep.
* [SeedCount.v](rocq/Physical/SeedCount.v) proves that the number of ordinary returns exceeds $m$. [Score.v](rocq/Physical/Score.v) uses 29 iterations of the growth function per return for the level. The extra return transfers this lower bound to the leading block count.

## Sources

The machine uses [Jeff Ketchersid's G12 construction and proof](https://github.com/jeff8765/busy-beaver/tree/8061fb9ca7c7ac5968e122c34b5eebc597d36f0b/BB7/verify_g12). It changes `E0` from `1LD` to `1RB` in ctpoyo's eight-state extension. [G12-8S](https://github.com/jeff8765/busy-beaver/blob/087078c4b0e844aae5abb97d4272c2e5ae9a6252/BB8/verify_split/Split/GNorm.v#L8-L12) has `0LC` in the same slot.

[verify.py](verify.py) checks SHA-256 digests before using downloaded inputs. The first command needs one [route file](https://github.com/jeff8765/busy-beaver/blob/8061fb9ca7c7ac5968e122c34b5eebc597d36f0b/BB7/verify_g12/G12/GRouteData.v). The second uses the [earlier source recipe](https://github.com/maxilism/busy-beaver-research/blob/0f60de57bc420694ba8298fca1fd091290aa82d7/support/verification/bb-x-2/g12-8/Proof.v.in) through `Driver0LC` and 75 pinned upstream files. In the [proof templates](rocq/Physical/), `@use` selects lines from these prepared modules and can rename identifiers. The repository license covers original contributions. See the [BusyCoq](https://github.com/meithecatte/busycoq/blob/bd2e36f6aa204eb011742d2ca6c8741102b2e59e/LICENSE) and [LibTactics](https://github.com/meithecatte/busycoq/blob/bd2e36f6aa204eb011742d2ca6c8741102b2e59e/LICENSE-LibTactics) notices.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
