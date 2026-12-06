# A longer-running eight-state blank-tape halter

Original exposition and verification code by **maxilism** ([CC BY 4.0](../../../../LICENSE)).

**Theorem.** Start in **A** on the all-zero, two-way infinite binary tape. Count each write/move instruction once, including the final move into Z. Let \(T_R\) be the first-halt time of the [published rank-56 machine](../../bb-8-2/rank56/README.md). The following eight-working-state machine first halts after \(T_S\) moves, with **\(1.30 T_R < T_S < \tfrac{4}{3} T_R\)**.

```text
0RF0RC_1LC1RE_1RA0LD_0RB0LG_1LH0LH_1LE1RZ_0LC1RB_0LB1RG
```

This raises the activity lower bound supplied by rank56. It does **not** raise its productivity: the last tape has exactly **\(8c+4b-25\)** ones, one fewer than rank56. The variables are \(a=H_{56}(4), b=H_{2a-8}(32), c=H_{2b-8}(a)\), where \(H_r(n)=2\uparrow^r n\). The machine computes the *same* program more slowly, not a higher-rank program. No claim of optimality or of comparison to any independent, unexamined machine.

**Proof status.** The literal blank-start table, first halt, strict activity gain (`Activity.strict_first_halt`, `Activity.exact_gain`, `Activity.score_linear_gain`), and exact loss of one mark are Lean 4.36.0 kernel-checked ([`lean/StrictActivity.lean`](lean/StrictActivity.lean), [`lean/ScoreGain.lean`](lean/ScoreGain.lean)). The 30%–33⅓% bracket is a separate mathematical consequence proved below using [`lean/QuadraticUpper.lean`](lean/QuadraticUpper.lean) and the unbounded window cost certificates in [`cost.py`](cost.py); it is not itself a single Lean theorem statement. Prepared-tape alternatives are excluded.

Replay with `python3 -IB support/verification/runtime/verify.py check 8 --cache <DIR>` (Lean 4.36.0, Python 3.10+).

## How the two algorithms synchronize

Use native Kropitz M3 labels throughout this section. In both literals the eight ordered pairs of instructions are A through H and the entries in each pair read 0,1. The public A-start above exchanges A,E in S; the published A-start exchanges A,F in R.

```text
R (blank F): 1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LH1RZ_0LC1RB_0LE0LB
S (blank E): 1LH0LH_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA1RZ_0LC1RB_0LB1RG
M3:          1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB
```

**Paid initialization.** R takes `F0,H0,E0,F0,H1` to B at −3 with just the marks {−1,0}. S takes `E0,F0,A0,H0` to B at −2 with just {0,1}. In both cases the entire tape, relative to B, is exactly `{+2,+3}`. No tape is supplied from outside the machine.

**Simulation.** At native synchronization points R stores the native tape exactly. S does too, up to that fixed translation, except in F: there S stores **0 instead of the left-adjacent 1**. From B, every native E entry comes from C0, every F entry from E0, and both transitions write 1 and move right. Thus at a native F head \(h\), both \(h-2,h-1\) are marked. Every native A entry comes from B1 or F0, each writing 1 immediately to its left.

| Logical step | R's actual instructions | S's actual instructions | Cost R → S |
|---|---|---|---:|
| A0 | A0 | A0,H1,G1 | 1 → 3 |
| A1 | A1 | A1,H1,G0 | 1 → 3 |
| E0 | E0 | E0, writing 0 at \(h-1\) of the new F instead of 1 | 1 → 1 |
| F0 | F0,H1,B1,A0,B1 | F0,A0,H1,G1,B1 | 5 → 5 |
| F1 | F1, entering Z | F1, entering Z | 1 → 1 |
| Other logical steps | native instruction | same native instruction | 1 → 1 |

Let \(N_A\) count actual native A operations from this B configuration to the first halt (not the occurrences of A inside either detour). Then **\(T_S = T_R + 2N_A - 1\)**. The exact halt tape is the translated terminal of R, minus the single marked cell just left of the former F head.

| Whole checkpoint | R time, native-label head, ones | S time, native-label head, ones |
|---|---|---|
| Boot complete | 5, B@−3, 2 | 4, B@−2, 2 |
| \(VU D^2 T^{56} VK\mid\) | 35,243, F@227, 239 | 44,478, F@228, 238 |
| First complete Rewrite | 45,803, F@235, 243 | 55,870, F@236, 242 |

## How large is the increase?

Put \(r=2b-8\) and \(z=(c-4)/2\). For a window ending and starting in F, clear the cell on the immediate left at **both** ends for S. [`cost.py`](cost.py) derives the coefficients and runs the [published rank56 crossing-sequence cut-and-paste certificate](../../bb-8-2/rank56/certificate.py) on both machine tables.

| Window | R moves | S moves |
|---|---:|---:|
| Shift | 22 | 24 |
| Reflect(\(b',j\)) | \(24+6b'+6j\) | \(26+6b'+8j\) |
| Turn(\(j\)) | \(21+6j\) | \(23+8j\) |
| Skip(\(m\)) | \(24+4m\) | \(26+4m\) |
| Spill(\(m\)) | \(33+4m\) | \(35+4m\) |
| Close(\(m\)) | \(22+8m\) | \(24+10m\) |
| Reset(\(m\)) | \(144+4m\) | \(170+4m\) |

**Upper ratio.** S costs less than 4/3 of R on every window, \(3\cdot 44478 < 4\cdot 35243\) on the prefix, and the final instruction costs 1 on both tables, giving \(3T_S < 4T_R\).

**Lower ratio.** Peeling \(4x\) blocks uses Reflect(1,\(2i\)) for \(0 \le i < 4x\), gaining \(32x^2\) moves. Taking the two disjoint peels (terminal \(D^z\) and the last Rewrite of the final normalization ending in \(T^r D^z\) with \(x=(z-2)/2\)) yields
\[
 T_S - T_R \ge 32z^2 + 8(z-2)^2 - 1 = 40z^2 - 32z + 31 > 39z^2.
\]
From [`lean/QuadraticUpper.lean`](lean/QuadraticUpper.lean) (`PublishedClock.quadratic_bracket`),
\[
 T_R \le 128z^2 + (416r+1040)z + 1504r^2 + 4404r + 37621 < 130z^2.
\]
Since \(39/130 = 0.30\), this proves \(1.30 T_R < T_S < \tfrac{4}{3} T_R\).
