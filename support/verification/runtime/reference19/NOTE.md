# Blank halting for the 19-state right-tag machine

Original proof framing (`Halt.v`, `Algebra.v`, `windows.py`, and this note) by **maxilism** ([CC BY 4.0](../../../../LICENSE)). Mixed-source modules (`Core.v.in`, `New18/BB182.v.in`) adapt work from pinned `jeff87654/busy-beaver@830ef24141c48b7e779e4d8a024440ea6e36c26f` and use pinned `meithecatte/busycoq@bd2e36f6aa204eb011742d2ca6c8741102b2e59e`; see [`../SOURCES.md`](../SOURCES.md).

**Theorem (`Halt.reference19_blank_halts`).** From state A on the all-zero two-way binary tape, the following machine eventually executes J0, writes **1**, moves right and enters Z. This is the BB(19) table attributed to roromachine14 and Gemini in [Champions, revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384), in its original orientation:

```text
1LB0LM_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1LE_1RH1RI_0RH0RC_0RJ1RH_1RZ0RK_1LS1RL_1RK1RJ_1LA1LM_0LA0RO_0LC1RP_0LA1RN_0LR1LA_0RI1LR_0LS0LA
```

## Core, with its entry and exit cells

Write a state immediately before the scanned cell and omit the infinite blank left background. Write `rl(L)` for the concatenation of `1^e 0` over the entries of a finite positive list `L`. Let `W` be a right tail.

| Boundary | Tape in physical order |
|---|---|
| `CO(a,L;W)` | `1 N 1^a 0 rl(L) 0 W` |
| `G0(b,L;W)` | `G 00 1^b 0 rl(L) 0 W` |
| `G1(N;W)` | `G 10 1^N 0 W` |
| `EX(N;W)` | `1 I 0 1^N 0 W` |

The Coq kernel theorem `Algebra.phi` proves that for every natural `a`, finite positive list `L`, and arbitrary right tail `W`, `CO` reaches `EX` with `N + |L| ≡ a + Σ_{e∈L} (e−1) (mod 3)`.

## Right-tag segment families and stage induction

Set `N = 3j + b` with `j ≥ 0` and `b = 10` or `11`. From `G1`, `G` then `I` enter `J`, converting `j` triples `111` to `011`. At the bounded right end:

| `b` | `W` | steps | `L₀` | `V` |
|---:|---|---:|---|---|
| 10 | `1` | 20 | `2,1` | `011` |
| 11 | `011` | 24 | `2,2,1` | `111` |
| 11 | `111` | 30 | `2,2,3` | `01` |
| 10 | `01` | 20 | `2,1` | `0101` |
| 11 | `0101` | 24 | `2,2,1` | `1101` |
| 11 | `1101` | 15 | terminal (J0=`1RZ`) | — |

The executable blank prefix reaches `G0(11, [2,2,2,3]; 1)` in 270 steps (`boot`). Each core pass satisfies `N ≥ 14` and `N ≡ 2 + d (mod 3)`, routing deterministically through all six rows `edge1`–`edge6` to the physical halt at J0.

## Checking

```sh
python3 -IB support/verification/runtime/verify.py check 19 --cache <DIR>
```

Reconstructs `Core.v`, `New18/BB182.v`, and `New18/Individual182.v` from pinned sources, checks all 38 slots and local windows via [`windows.py`](windows.py), freshly builds `BusyCoq`, `New18`, `Core`, `Halt`, and `Algebra` with Coq 8.20.1, verifies `Halt.reference19_blank_halts` and `Algebra.phi` both print `Closed under the global context`, and runs recursive `coqchk`.
