# Conditional ZFC diagonals in 661 and 663 states

maxilism

Two blank-tape binary machines implement the cumulative ZF-4 diagonal $D$ for swap two-counter programs. The 661-state machine computes $N=D^{2^{65536}}(0)$. The 663-state machine implements a larger iteration count $B'$, with $B'\ge2^{2\uparrow\uparrow\uparrow5}$, and computes $N'=D^{B'}(0)$. Superscripts on functions denote iteration.

Assume arithmetic 1-consistency of ZFC and the ZF-4 interpretation of the generated axioms and the closed halting formula. Under these hypotheses the first machine halts after at least $17{,}528{,}123{,}216+547(N+1)$ moves. The second halts after at least $4{,}571{,}503{,}354+7(419{,}140)+547(N'+1)+3$ moves. The first milestone gives the smaller implementation of the original driver. The second gives the stronger numerical lower bound. [Conditional argument](proof.md)

| States | Writer + evaluator | Source bits | Blank-start moves to evaluator | Entry state | Head | Moves at evaluator return 132 |
|---|---:|---:|---:|---:|---:|---:|
| 661 | 610 + 51 | 5,004 | 4,523,119,546 | 616 | +8,880 | 17,525,208,588 |
| 663 | 612 + 51 | 5,042 | 4,571,503,354 | 618 | +8,962 | 17,653,558,764 |

The [two transition tables](champions.json) use zero-based state numbers, start in state 0 on the all-zero two-way tape and each have one halting arm. A transition writes its bit, moves one cell and enters its target. These are ordinary binary tables with the archived numbering. Their blank-start arms are respectively `1R[303]` and `0R[541]`. The SHA-256 identifiers below hash compact ASCII JSON serialization of each `full_table`, without a trailing newline.

| States | Table SHA-256 |
|---:|---|
| 661 | `e70f595dc82530b296828eef16b260c66553f48e556be76c8aa53fc036a8a554` |
| 663 | `614b16f5dee81508bf88130f8a5c9c22e0a13e5fbfda022b71af8b2957ceff0a` |

## Reproduction

Run `sh verify.sh` with Python 3.10 or later and a C99 compiler. The verifier reconstructs each numerical operand from the [named source](worker.lam), builds the exact [reader](reader.py) and encodes both complete programs. It checks every evaluator transition, 70 two-cell windows, ordered use of the complete source packet, and the open Scott-walk recursion certificate. From blank it compares the entire tape at first evaluator entry and at each of the following 132 returns. Subsequent halting and the lower bounds use the induction in the proof. [Verification entry point](verify.sh) · [Source and tape checks](verify.py) · [Observer certificate](observer.py)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
