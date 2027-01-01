# BudPlus, a 31-state binary machine

maxilism

[BudPlus](BudPlus.tm) halts on the blank two-way tape. It adapts ctpoyo’s B33b construction to a shorter starting word. The final write and move count.

The machine starts in `A` at cell 0. Rows run from `A` through `Y`, then `a` through `f`. Each row gives the actions on zero and one. Only `B` reading zero enters `Z`, by `1RZ`.

## Proof

After [465 steps](source/BudCold.lean), state `W` scans cell 29. The fields have widths $1,1,1,1,3,1,1$. Each field starts with `010` followed by one `11` pair per unit of width.

[Bud.drain](source/BudDrain.lean) gives a sequence of cuts ending at a list $u$ followed by the single width $K+1$, where $K$ is the length of $u$. Let $A$ be the sum of $u$ and $H$ the number of steps from the end of startup to the [final sweeps](source/NewEnd.lean).

[Bud.complete](source/NewJoin.lean) proves that the first halt occurs after $465 + H + 6A + 27K + 2770$ steps, with $A + 3K + 41$ ones. The theorem leaves $u$ and the cost of the cuts symbolic.

## Verification

Run `sh verify.sh` with Python 3.11 or later. It checks the [62 actions](source/BudPhysical.lean) against the [Lean encoding](source/BudLiteral.lean) and replays the full tape through step 465.

For the halting proof, use Lean 4.11.0 (`ec3042d94bd1`) on Linux and the original [B33b archive](https://discord.com/channels/960643023006490684/1573798756229316681/1588211907402407936) from ctpoyo.

```sh
sh verify.sh --upstream /path/to/busy-beaver-20261231.zip --lean /path/to/lean -j 4
```

The [build](compile.py) checks the archive and reconstructed source hashes, compiles 96 modules in a temporary directory and checks the axiom reports. The [reconstruction](restore.py) uses ctpoyo’s tape and score lemmas, the cut sequence and the [changes](changes) to the B33b proofs. The archive stays local.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to original contributions. Third-party sources retain their own terms.
