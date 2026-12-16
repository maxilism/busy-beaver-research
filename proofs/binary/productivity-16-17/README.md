# Exact productivity of two G45 machines with 16 and 17 states

maxilism · [Note](../../../papers/binary/g45.pdf)

Both tables halt from state A on the two-way blank binary tape. Write `s(M)` for the number of ones **after** the physical halt instruction. The joint theorem proves

```text
s(G6)  = s(G6_S)  < s(G45Q16)
s(G12) = s(G12_S) < s(G45Q16)
s(G45Q16) + 1 < s(G45Q17)
s(G45Q17) + 1 < s(R4_5D)
```

Each slower `_S` twin leaves the same number of ones as its base machine. The last inequality uses an upper bound for G45Q17 and a lower bound for the canonical 18-state `1RB` table.

## Machine tables

Rows are in state order starting at A. Within each row the first instruction is for read-0 and the second for read-1. `Z` halts.

**G45Q16** changes only `O0: 0LC → 1RB` in the base G6 table.

```text
0LI1RC_1LG1LB_0LD1LG_0RE1LD_0RP1RL_1RA1RF_1LH0LB_1RF0RN_1LJ1LI_0LK1LI_1RL1RE_0RL0RF_0LG0RN_1RZ1RO_1RB1RM_0LB0RO
```

**G45Q17** is the recovered W10 table, with A and B interchanged for the blank-A convention.

```text
0LI1RC_1LG1LB_0LD1LG_0RE1LD_0RP1RL_1RA1RF_1LH0LB_1RF0RN_1LJ1LI_0LK1LI_1RL1RE_0RL0RF_0LG0RN_1RZ1RO_0LQ1RM_0LQ0RO_0LC1LQ
```

## What to check in the proof

- [G45Q16](machines/G45Q16.v.in) and [G45Q17](machines/G45Q17.v.in), `boot45` and `conditional_score`: after 1,087 and 1,214 moves the respective configurations are `CO(5,[46,1,1])` and `CO(5,[46,1,1,1,1])`. Reducing the leading digit gives the common `X = iter 45 G 5`.
- [`cert/Residue.v`](cert/Residue.v), `Cert.Residue.residue45`: `X mod 9 = 2`. Coefficient checks on all 54 classes ([`disk/Checker.v`](disk/Checker.v), [`disk/Tables.v`](disk/Tables.v), [`disk/Sound.v`](disk/Sound.v)) certify the low-rank recurrences modulo `2*3^47`. The [G12 proof](historical/BB17_G12.v.in) uses a three-phase residue calculation for twelve iterations. [`high/Higher.v`](high/Higher.v) proves the three-phase tail. [`finish/Final.v`](finish/Final.v) proves that each division by three costs one ternary digit on the ladder from `G(5) = 44`.
- **Exact counts.** Put `U(k) = hoc 0 k 5` in the machines' common hierarchy. The first exits give `X+8 = 3*k16+1` and `X+12 = 3*k17+2`, so `k17 = k16+1`. For `X=9*q+2` these lengths are `3*q+3` and `3*q+4`. The invariant `U(k) ≡ 2 (mod 3)` gives the two halting branches. The second exit equations are `3*(j16+1) = U(k16)+2*k16+4` and `3*(j17+1) = U(k17)+2*k17+2`. At each size BusyCoq stops in N on 0 with `2*j+2` ones. [`cert/Physical.v`](cert/Physical.v) executes the literal `N0=1RZ` (write 1, move right, halt) and counts the resulting tape: **`2*j+3`**, with that size's own `j`. For 5D the final write and right move occur at `K0=1RZ`.
- [`cert/Champions.v`](cert/Champions.v), `Cert.Champions.blank_productivity_order`: the unconditional ordering above. [`historical/History.v`](historical/History.v) joins the actual blank runs of both earlier bases and their twins. [`machines/Compare45.v`](machines/Compare45.v) compares the scores using their exact equations. [`machines/Ceiling45.v`](machines/Ceiling45.v) uses the shared [5D proof source](../four-rounds-18/).

**Published predecessors.** [`Published.PredecessorOrder.named_predecessors`](comparisons/PredecessorOrder.v) imports the exact blank runs of Argon's `J16_w2` and `J17_champ`. It counts the tape after their `O0=1RZ` instructions and bounds both scores above by a threshold strictly below G6's pre-write count. In particular, the new **16** leaves more ones than either published predecessor, and the new **17** exceeds new 16 plus one mark.

## Reproduce

[Source provenance and template format](../../shared/SOURCES.md). Files ending in `.v.in` refer to pinned upstream passages by path and line range. To keep the reconstructed `.v` files locally, run `sh verify.sh --export-sources NEW_DIRECTORY`.

From **this directory in a repository checkout**, with **Coq 8.20.1** (`coqc` and `coqchk`), **Python 3** and **Git**, run:

```sh
sh verify.sh
```

Keep the checkout layout: [the build plan](build.txt) references the sibling 5D package. The [driver](../../shared/check_coq.py) builds from source in a temporary directory, checks `Print Assumptions` on the three named theorems, and runs `coqchk` recursively. Look for `KERNEL VERIFIED: Cert.Residue.residue45, Cert.Champions.blank_productivity_order, Published.PredecessorOrder.named_predecessors`.

For an **offline replay**, set both variables to local Git repositories containing the indicated commits. The driver reads the pinned Git objects.

| Variable | Pinned source and credit |
| --- | --- |
| `BUSYCOQ_REPO` | [meithecatte/busycoq, `bd2e36f6aa204eb011742d2ca6c8741102b2e59e`](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e): BusyCoq machine semantics and proof library. |
| `BB_REPO` | [jeff87654/busy-beaver, `830ef24141c48b7e779e4d8a024440ea6e36c26f`](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f): state interfaces and `JZ_UB` hierarchy bounds. The shared core follows Jacobzheng's two-list engine as used in [Argon's J16_w2](https://github.com/jeff87654/busy-beaver/blob/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB16/verify_j16/multifile/BB16_J16_w2.v). |

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to original material only. Upstream material retains its attribution and terms.
