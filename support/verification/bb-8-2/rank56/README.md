# Busy Beaver lower bounds for Σ(8) and S(8)

Start in A at 0 on the two-way blank binary tape. Count the final `1RZ` move. The final number of ones satisfies $W^{[3]}(56)<\sigma\le\Sigma(8)\le S(8)$. [Paper](../../../../results/bb-8-2/rank56.pdf) · [Published M8 score theorem](https://github.com/jeff87654/busy-beaver/blob/b272f40957556e4f201038e18ba1aa89650bc447/BB8/verify_m8/Statement.v#L111-L120)

```text
1LH1RZ_1LC1RF_1RE0LD_0RB0LG_1RA0RC_1RB0LC_0LC1RB_0LE0LB
```

## Check the final number of ones

From this directory, with Python 3.10 or later and Lean 4.36.0 on your path, run

```sh
python3 -B verify.py
```

The last line should read `Verified Main from 26 source modules.` The script regenerates `Seed56.lean`, compares it byte for byte, and builds `Main` in a fresh directory. `Rank56Main.halts` proves the physical halt and strict score bounds. `Record.exact_score` gives the exact final count. [Halting theorem](lean/Main.lean) · [Exact score](lean/Record.lean)

In a separate simulator, after 35,243 moves the head should scan 0 in A at +227. The tape from cell −22 through +226 reads `11 (01)^9 1^226 011`, with 239 ones and zeros outside that interval. The first rewrite takes 8,976 M3 moves, including 396 F0 detours that each add four printed moves. At printed move 45,803 the machine is in A at +235 with 243 ones. To check the seven families of tape operations used in the paper, run `python3 -B certificate.py`. [Literal simulator](lean/literal.py) · [Tape certificate](certificate.py)

The seven-state evaluator is the third of Pavel Kropitz’s machines in the wiki’s Top Halters table at revision 11820. The eight-state construction reaches 56 separators from blank. AI assisted the search, proof development and internal review. [BB(7) wiki](https://wiki.bbchallenge.org/wiki/BB%287%29?oldid=11820#Top_Halters)

## Check the running time

The rank-56 machine takes more than $\sigma^2/2$ moves to reach Z, where $\sigma$ is its final number of ones. From this directory, use Python 3.10 or later and Lean 4.36.0 to check the move count from blank. [Follow-up note](../../../../results/bb-8-2/rank56-time.pdf)

```sh
python3 -B verify.py Clock
```

The last line should read `Verified Clock from 35 source modules.` The theorem `PublishedClock.rank56_time` gives the exact first halting time `totalClock 27 2` and proves the inequality for the population at that time. The recurrence counts the final move into Z. [Main theorem](lean/Clock.lean) · [Exact recurrence](lean/FullClock.lean) · [Durations of the last rewrites](lean/ExactSuffix.lean)

## Check the M8 running-time bound in Coq

The Coq theorem concerns the earlier M8 machine. If its halt tape has $N$ ones, its running time, counting one final move at H1, is at most $16N\,2^{2N}$ and strictly below $W^{[3]}(13)$. The proof uses Ketchersid’s M8 simulation and BusyCoq’s tape semantics. For each of Ketchersid’s five C04 transitions, `C04Density.v` proves that the word on the far side of the head stays at least half ones. [Coq theorem](coq/M8ReachedTime.v) · [C04 transitions](https://github.com/jeff87654/busy-beaver/blob/b272f40957556e4f201038e18ba1aa89650bc447/BB9/verify_c04/fgh/Exact.v#L104-L161)

With Git, Coq 8.20.1 and `coqdep` on your path, run from this directory

```sh
git clone https://github.com/jeff87654/busy-beaver.git m8-source
git -C m8-source checkout --detach b272f40957556e4f201038e18ba1aa89650bc447
git clone https://github.com/meithecatte/busycoq.git busycoq-source
git -C busycoq-source checkout --detach bd2e36f6aa204eb011742d2ca6c8741102b2e59e
python3 -B coq/replay.py interfaces --ketchersid m8-source --busycoq busycoq-source
```

A successful run ends with `PASS: all kit proof bodies checked against upstream .vos interfaces.` This checks five proof bodies against 67 upstream signatures. To check those upstream proof bodies too, run

```sh
python3 -B coq/replay.py full --ketchersid m8-source --busycoq busycoq-source
```

The full check can take hours. The release replay compiled all 67 upstream modules from their pinned sources, then compiled the five files here. Coq reported `Closed under the global context` for both running-time theorems. [Replay driver](coq/replay.py)

© 2026 maxilism. The paper and original verification sources are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
