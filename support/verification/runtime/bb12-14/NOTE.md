# Counting detours without timing the long run (12–14 states)

Original note and verification code: **maxilism** ([CC BY 4.0](../../../../LICENSE)). Upstream proofs and machines credited below; license applies only to original contributions.

**Scope.** These are comparisons of *individual machines*. `T` counts writes/moves from a two-way all-zero tape, head initially at 0, **including** the transition into `Z`. `s` counts final ones. In a row, the first triple is for read-0. Coordinates are not pinned after a change of start: equality up to translation is sufficient. A state permutation, or permutation plus a global reflection, preserves time and ones.

## Which tables?

[Champions, revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384) lists these A-starts:

```text
12 P: 1RB1RA_1RI1RC_0LD1LG_0RE1LD_1RZ1RF_0LL0RA_1RA0LH_1LG1LH_1RK0LJ_1LH1LI_0LL0RD_0LH1LK
13:   1RB1RA_1RI1RC_0LD1LG_0RE1LD_0LM1RF_1RG0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LM1LK_0LG1LL
14 W: 1RB0LK_1RC1RB_1RD1RM_1RE0LH_1LF1RI_0LA1LG_1RL0LF_1LK1LD_1RJ0RB_1RG0LK_1LA1LK_1RZ0LF_0LN1LA_0RE1LN
```

**12 is P12**: all 24 slots agree with `BB12_P12.tm` (in pinned `jeff87654/busy-beaver@830ef24141c48b7e779e4d8a024440ea6e36c26f`) after replacing its unique `None` (E0) by `1RZ`. For 14 use this **CORE** order:

```text
14 R: 1RB1RA_1RI1RC_0LD1LG_0RE1LD_1LL1RF_1RM0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LG1LN_1RN0LH_1RK0LL
```

Start R at G. Naming its first visits `GABIELNJFMHKCD` as `ABCDEFGHIJKLMN` gives W, with all 28 instructions mapped (`M14_fw3x4`). `audit.py` checks both Coq definitions against the literals, replacing `None` at CORE K0 (wiki L0) by `1RZ`. In both sizes, any path to the formal stopping configuration gets exactly one more move and one more one under the physical convention.

First-visit forms (start A, first move right):

```text
P@A                 1RB1RA_1RC1RL_1RD0LK_0LE0RF_0LI1LD_0RG1LF_1RZ1RH_0LE0RA_1LJ1LI_1RA0LI_1LI1LC_0LF1LJ
P[J0=1RL]@G         1RB0LJ_1RC1RB_1RD1RL_1RE0LK_0LF0RG_0LJ1LE_0RH1LG_1RZ1RI_0LF0RB_1LA1LJ_1RF1LD_0LG1LA
R@L                 0RB1RG_1LC0RK_1LD1LC_1LE1LM_1LF0RH_1RA1LI_1LL0RA_1RK1RE_1LJ0LC_1LG0RK_1RB1RK_1LZ0RA_0RN1RB_0LF1RN
R[K1=1LM,N0=0RK]@L  0RB1RG_1LC0RK_1LD1LC_1LE1LM_1LF0RH_1RA1LI_0LL0RA_1RK1RE_1LJ0LC_1LG0RK_1RB1RK_1LZ1RJ_0RN1RB_0LF1RN
```

## Twelve: a translated join, then a variable charge

Let `K` be the count of J0 in **P@A**. On P, `(start, moves, state, head, support)` is `(A,12,L,0,{0,2})` or `(G,19,L,1,{1,3})`. Neither prefix reads J0. This is a join displaced by +1, **not** seven blank-preserving moves: G0 writes a one immediately. On either table the only entrance into J is I1, which writes zero just to the right of the new head. Consequently an original J0, at position i, writes one and goes to H at i−1. The edited J0 writes one and goes to L at i+1; L0 and H1 go twice left, preserving first the zero at i+1 and then the one at i. This three-move block ends in precisely the original configuration.

Induction over the joined run gives `T(edited@G) = T(P@A) + 7 + 2K`, with translated final tape (same ones). The first 248 original steps already give `K ≥ 3`. This needs only the original blank halt (`BB12_P12.halt`).

**A separate lower bound on K, using the actual round decomposition.** Using the functions of `BB12_P12.v` and `BB12_P12_bound.v`, put `y = iter 7 f_omega2 (f 3 6)`, `B = f_omega2 y`. `W41_ge`, `D0_ge_gen`, `chain_dom` give `D7 ≥ 4y+8` (`y ≥ 3`). The eighth big round has odd base `D7` and `r = (D7−3)/2` full rounds starting from `(7, W(4,1)+2)`. Before the last round there are `r−1 ≥ 2y+2` rounds, yielding `p ≥ 4+8B` and even `u ≥ 4`, hence more than `B` calls to `R_Be` in that round. Each `R_Be_aux` pass forces a disjoint J0 visit, so `K > B`.

## Fourteen: a fixed charge on a four-stage run

L0=`0LG` on R prepends exactly one blank-preserving move, starting R@G shifted left by one. This proves **+1** at unchanged score from `BB14_M14_fw3x4.halt`.

For `V = R[K1=1LM, N0=0RK]` (`M14_S15`) started in L: in both tables **only N0 enters K**. Pairing N0 with the next move splits on the bit at `i+1`:

| bit | original pair | replacement | effect |
|---|---|---|---|
| 1 | N0,K1 | N0,K1,M0,N1 | both leave `10` at i,i+1, head at i, state L; +2 moves |
| 0 | N0,K0 | N0,K0 | both halt in two moves, head at i+2; original leaves `11`, replacement `01` |

If `C` is the original K1 count, `T(V@L) − T(W@A) = 1 + 2C` and **`s(V@L) = s(W@A) − 1`** (the +15 variant loses one final mark).

**Why C = 7.** Weight primitive moves in `BB14_M14_fw3x4.run_to_end` by 1 on CORE K→L (necessarily K1), 0 otherwise:

| Portion | Nonzero pieces | Weight |
|---|---|---:|
| `Boot_to_Loop1` | literal `Boot_240`; then `Boot_0011_to_Loop1` | 1 + 1 |
| four calls of `Outer_loop` | none, for any iteration count | 0 |
| `Trans1_exec` | `Trans1_empty_even` | 1 |
| `Trans2_exec` | `Trans2_011_reload` | 2 |
| `Trans3_exec` | `Trans3_0100011_reload` | 2 |
| `Trans4_HALT_exec` | none (ends before K0) | 0 |

[`weights.py`](weights.py) freshly compiles `BB14_M14_fw3x4.v` from pinned sources with Coq 8.20.1 (re-checked with `coqchk`), reads the compiled proof terms of all 49 symbolic path lemmas plus `run_to_end`, verifies every direct primitive `K→L` count and every colored subpath reference, and confirms `C = 2 + 1 + 2 + 2 = 7` (giving **+15** moves and **−1** final mark). This is an audit of the named derivation, not a new Coq kernel theorem of weighted time.

## Thirteen: no strict gain established

On the 13-state wiki row, the 12 other unedited blank starts halt in 1–112 counted moves while A runs past 112. No strict runtime improvement at 13 is established here.

## Reproduction

```sh
python3 -IB support/verification/runtime/verify.py check 12-14 --cache <DIR>
```

Checks `audit.py`, `Detours.lean`, kernel-checked `Explicit.lean` (via `explicit.py` using `decide +kernel`), fresh Coq 8.20.1 compilation and `coqchk` of `BB14_M14_fw3x4.v`, and `weights.py`.
