# Thirteen, a 32-state binary machine

maxilism

[Thirteen](Thirteen.tm) halts with more ones than ctpoyo’s 33-state B33b takes steps. If $T$ is B33b’s running time, Thirteen leaves more than $(T+1)^{10^{14}}$ ones. Both machines start in `A` at cell 0 of a blank two-way tape. The final write and move count.

[Thirteen.comparison](source/Comparison.lean) proves both first halts using the same [step rule](source/Entry.lean). Let $S$ count B33b’s final ones and let $s,t$ be Thirteen’s final ones and running time. For every natural number $d$ with $1 \le d \le 10^{14}$,

$$
S \le T < (T+1)^d < s \le t.
$$

## Construction

Thirteen starts inside the [renumbered B33b core](source/ThirteenCore.lean) and returns to four startup states to write the input. After [2,448 steps](source/ThirteenCold.lean), state `W` scans cell 118. The first thirteen fields each have width 1. The last two have widths 5 and 1. The tape contains 67 ones.

In the auxiliary parent sequence, the [first deletion](source/ThirteenFirst.lean) removes a zero. After the cuts, a [scan](source/ThirteenHot.lean) reduces the last field’s width from $K$ to zero, where $K$ counts the preceding fields. The [final sweep](source/ThirteenSweep.lean) reaches the halt with a [score](source/ThirteenJoin.lean) of $3K+16$ ones.

Let $E$ count deletion events in the height-ten staircase for B33b. The [clock estimate](source/Clock.lean) bounds $(T+1)^d$ by $2^{E-1}$. Thirteen includes the [height-eleven staircase](source/OddPrice.lean), which has at least $2^{E-2}$ events. The prefix has at least twice that many fields.

## Verification

Run `sh verify.sh` with Python 3.11 or later to check all 64 [actions](source/ThirteenPhysical.lean) and replay the full tape through step 2,448. Rows run from `A` through `Y`, then `a` through `g`. Each row gives the actions on zero and one. The first action is `1RR`, so state labels do not follow first visits. Only `D` reading one enters `Z`, by `1RZ`.

For the comparison, use Lean 4.11.0 (`ec3042d94bd1`) on Linux and ctpoyo’s [December 31 archive](https://discord.com/channels/960643023006490684/1573798756229316681/1588211907402407936).

```sh
sh verify.sh --upstream /path/to/busy-beaver-20261231.zip --lean /path/to/lean -j 4
```

The [build](compile.py) checks the archive and source hashes, compiles 106 modules in a temporary directory and checks the axiom reports. Lean checks the two tables against `Thirteen.tm` and the archive’s `Machines/B33b-compact.tm`. B33b’s `S0` action writes one, moves right and halts.

The [reconstruction](restore.py) uses ctpoyo’s B33b table, tape semantics, cut calculus and proof library. It retains the height-ten trace and the lemmas needed for the comparison.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to original contributions. Third-party sources retain their own terms.
