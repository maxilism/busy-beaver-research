# One extra tape word in BB(6) machine 66813

maxilism · 29 November 2026

Start bbchallenge machine 66813 at its level-1 entry with 53 copies of the word `1110` in its tail. The machine halts. Inserting one more copy makes it run forever. The run from blank enters level 1 with 6,805 copies, and its eventual outcome remains open. Busy Beaver Explorer proved the machine's digit map and reset rules in Lean. We use those rules to find this pair of inputs. [Machine and blank run][machine]

The two starting tapes are $0^\infty\,B{>}\,001\,(1100)^{17}\,10\,(1110)^T\,1\,0^\infty$, with $T=53$ or $54$. The head in state $B$ scans the first zero of `001`. Each level spends four words to initialize its digit register at $x=22$, leaving first-level budgets of 49 and 50. Write $x=10a+d$, where $d$ is the last decimal digit. The pair of digits containing $d$ selects the next register and the cost in tail words. [Digit map][digits] · [Funded updates][funded] · [Level initialization][initial]

| Last digit | 0, 1 | 2, 3 | 4, 5 | 6, 7 | 8, 9 |
|---|---:|---:|---:|---:|---:|
| Row | 0 | 1 | 2 | 3 | 4 |
| Next register | $31a+15$ | $31a+27$ | $31a+47$ | $31a+35$ | $31a+36$ |
| Words spent | 4 | 5 | 8 | 3 | 2 |

**The reset between levels.** Eleven updates spend 45 words and reach $x=7{,}908{,}415$. The machine is on row 2 with $n=10+31a=24{,}516{,}081$ copies of `1100` and a balance of four or five words. The first half of the row spends four, adds 32 to $n$, and enters row 0. Put $N=n+32$. With zero words left the level-1 reset supplies $N-2$ words to level 2. With one word left it supplies $N$. After the four-word initialization the new budgets are **24,516,107** and **24,516,109**. Both registers start again at 22. [Row 2 reset][reset] · [Level-1 exit rules][exits]

**The two outcomes.** From 22 the next 5,570,999 digit updates spend 24,516,105 words. The register now ends in 85, selecting row 2. The shorter tape has two words left, which is a proved halting case on the level-2 suffix. The longer tape has four words left. It takes the first half of row 2 and reaches row 0 with zero words. From there the machine enters a loop that adds five copies of `1100` per round, forever. The companion Python checker reproduces the cumulative costs and the terminal digits. [Halting rule][halt] · [Nonhalting rule][loop] · [Loop growth][growth] · [Arithmetic checker](../verification/bb-6-2/66813/budget_pair.py)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[machine]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/README.md#every-level-runs-one-orbit-of-one-digit-map-22-nov
[digits]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/DigitMap.lean#L31-L52
[initial]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/DigitMap.lean#L210-L219
[reset]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/Resets.lean#L63-L69
[exits]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/NearEmpty.lean#L97-L111
[halt]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/NearEmpty.lean#L308-L312
[loop]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/NearEmpty.lean#L234-L244
[funded]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/DigitMap.lean#L172-L179
[growth]: https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/db008f3026fb56dd17ca54e1bd37fef65599505d/holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/NearEmpty.lean#L49-L59
