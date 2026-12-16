# An eight-state machine above G₁₇₂

maxilism

This binary machine halts on the blank tape with more than $G_{172}$ ones. It takes more steps than the number of ones it leaves.

```text
1RB1RG_1RC0LB_1LD1LB_1RE0RH_0LC0RF_0RG1RD_1RA1RF_1RZ1LE
```

Start in A on a two-way tape of zeros. Read each pair of instructions in the order 0, 1. Count the write and move into Z on `H0`.

The theorem `bb8_bound` in [BB8.v](BB8.v) gives the following bounds on the final population $M$ and first halting time $T$.

$$G_{172} < D^{172}(172) \le 64 \cdot D^{172}(2 \uparrow\uparrow (2 \uparrow\uparrow 5)) < M < T.$$

Here $f_0(x)=x+1$, $`f_{i+1}(x)=f_i^x(x)`$ and $D(x)=f_x(x)$ on the natural numbers. Superscripts on functions count iterations. Graham's sequence starts at $G_0=4$ and uses $`G_{n+1}=3\uparrow^{G_n}3`$, so $G_{64}$ is Graham's number.

## Verify

Use Python 3.10 or later and Coq 8.20.1 with `coqc` and `coqchk` on your path. From this directory run

```sh
sh verify.sh
```

Allow about 15 minutes on one CPU. [verify.py](verify.py) needs internet access to fetch 75 source files from two pinned GitHub revisions. It checks each SHA-256 digest before building 96 modules in a fresh temporary directory. The tape check, counter check and final theorem should each print `Closed under the global context`. The last line should read `Verified bb8_bound with coqchk.`

To inspect the sources without compiling them, run `sh verify.sh --prepare sources` with a new directory name.

## Comparison with G12-8S

This machine takes **at least 449 more steps** than [Jeff Ketchersid's G12-8S](https://github.com/jeff8765/busy-beaver/blob/087078c4b0e844aae5abb97d4272c2e5ae9a6252/BB8/verify_split/Split/GNorm.v#L8-L12) and leaves **exactly the same number of ones**. Both clocks include the transition into Z. The four changed instructions are

| Slot | G12-8S | This machine |
| --- | --- | --- |
| `D1` | `0LC` | `0RH` |
| `F1` | `1RH` | `1RD` |
| `H0` | `1RE` | `1RZ` |
| `H1` | `1RZ` | `1LE` |

In [BB8.v](BB8.v), the proof term `large_if allPlans8 allVia8 tape_check counter_check` gives both halts with the same population $M$. If G12-8S takes $t$ steps, the displayed machine takes $T=t+2N+1$ steps with $N\ge224$ and $2N+2\le t$. Thus $t+449\le T<2t$. The comparison follows from the two runs themselves.

## Proof

G12-8S reaches a tape pattern where F scans the first bit of 110. The proof tracks its run from blank through a shared opening and then 2,701 plans including 1,346 loops. Both checks use the same plans. Each read of one in state D on the reference run adds two steps to the displayed machine's run. The final exit adds one more step and leaves the same number of ones.

[Proof.v.in](Proof.v.in) lists the modules in build order. Each `@@` line starts a file. A hash pins an upstream input. An empty body takes the whole input. Each `@use` takes an inclusive range of lines from a pinned file, followed by any identifier substitutions. The `@route` line inserts [Route.v](Route.v), the plan and tape data checked by Coq.

## Credit

This builds on [Jeff Ketchersid's G12 construction and Rocq proof](https://github.com/jeff8765/busy-beaver/tree/8061fb9ca7c7ac5968e122c34b5eebc597d36f0b/BB7/verify_g12). The search used ctpoyo's eight-state extension for comparison. Changing its `E0` instruction from `1LD` to `0LC` gives the reference machine. The displayed table takes another branch from G12, entering H through `D1` and halting on `H0`.

The repository license covers original contributions. The checker fetches the upstream sources separately. See the [BusyCoq](https://github.com/meithecatte/busycoq/blob/bd2e36f6aa204eb011742d2ca6c8741102b2e59e/LICENSE) and [LibTactics](https://github.com/meithecatte/busycoq/blob/bd2e36f6aa204eb011742d2ca6c8741102b2e59e/LICENSE-LibTactics) notices.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
