# A 155-state machine above Loader's number

maxilism

The [binary machine](free-return-155.tm) halts on a blank two-way tape after at least $D^5(99) + 1{,}309{,}088$ transitions, where $D^5(99)$ is Loader's number. The transition into halt counts. The machine crosses the same threshold as the [186-state construction](../free-return-186/) with 31 fewer states.

## Construction

The writer installs the [397-bit term](../../lambda/loader-397/loader-397.blc) with an empty environment. The term starts with an application. While processing it, the evaluator creates the two markers for successor and zero. The writer can omit both.

The writer uses `11100` for application and `1100` for abstraction. For zero-based de Bruijn index $j$, it writes $j$ copies of `10` followed by `100`. A final `0` encodes the empty environment. Each letter occupies two cells, `10` for one and `11` for zero. After 1,309,085 transitions the head scans cell 7 in state 104. The 794 letters occupy cells 7 through 1594. All other cells are zero.

States 81 through 154 use hzyhhzy's [208-state table](../free-return-186/bb208-machine.txt) with one state removed. In the original numbering, omit state 141 and change the action of state 192 on one from `0L141` to `1L156`. States 133 through 140 move down by 52 and states 142 through 207 move down by 53. An action that targeted 132 now targets 80.

## Proof

1. [Startup155](lean/Startup155.lean) proves the exact entry by computing the writer's local moves and proving each sweep for arbitrary output length. [Transfer155](lean/Transfer155.lean) identifies the packed table and tape with the evaluator's [310 actions](lean/Tape155.lean) and two streams of cells.
2. The [term proof](../../lambda/loader-397/lean/Result397.lean) gives a Church numeral $d > D^5(99)$. [Evaluator155](lean/Evaluator155.lean) proves the tape operations for arbitrary trees. [Execution155](lean/Execution155.lean) simulates the head evaluation. The first application costs at least one transition and the remaining run at least $d+1$.
3. [Physical155](lean/Physical155.lean) transfers the run to an integer-indexed tape. The total is at least $1{,}309{,}085+d+2$. Since $d$ is an integer, this gives the stated margin of 1,309,088. [Bound155](lean/Bound155.lean) proves the unique halting time satisfies this bound and gives the lower bound on the [finite maximum](../../families/laver-stacks/lean/BusyBeaver.lean).

`Binary155.loader155` uses the [contest semantics](../../lambda/loader-397/lean/Contest.lean) with unbounded integers and floor division. It covers each of the two uniform orders of operand and argument evaluation. Mixed orders are outside the theorem.

## Verification

From this directory in the repository, run `sh verify.sh` with Python 3.10 or later. It compares the table with both Lean encodings and replays the startup offline. Pass `--contest FILE` to compare the syntax tree with [Loader's contest entry](https://djm.cc/bignum-results.txt).

For the full proof, use Lean 4.36.0 and two new directories. The first command downloads 19 pinned source files. The second runs offline.

```sh
sh verify.sh --restore ../sources155 --github
python3 -IBS ../sources155/build.py ../objects155
```

For offline use, replace `--github` with `--upstream DIR` where DIR contains `bb208/lean` from the [pinned revision](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/lean). The verifier checks the [source hashes](lean.sha256). The build uses the stock elan installation or accepts `--lean` followed by the absolute path to the installed Lean binary. It compiles the [modules](modules.txt) and replays each with `leanchecker`.

The table starts in `A` at cell 0. Each row gives the write, move and next state on zero and one. Underscores separate rows. States 0 through 24 use `A` through `Y`, states 25 through 50 use `a` through `z`, and larger states use `[n]`. State 104 on zero takes the sole halting action `1RZ`.

## Sources

John Tromp defined binary lambda calculus. The Free Return evaluator, local windows and calculus are due to hzyhhzy. See the [machine proof](https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/machine.md) and [attribution](https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/ATTRIBUTION.md).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to original contributions. Third-party sources retain their own terms.
