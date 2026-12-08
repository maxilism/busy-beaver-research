# Instruction-limited BM4 machines at 95 and 96 instructions

From a blank two-way tape each machine makes more than the stated number of moves before its first positive-time blank. At that moment the next instruction is undefined. Both the halting-time and blanking-time bounds therefore hold. Instruction count means the number of defined state and symbol pairs. An undefined pair makes no move.

| Defined instructions | States × symbols | Bound on halting time and first blank | Moves to field launch | First verified cover |
|---:|---:|---|---:|---:|
| 95 | 28 × 16 | $`BB_i(95),\ BLB_i(95)>F_{B_7}(6)`$ | 4,643 | Cut 10, 17 ancestor edges |
| 96 | 29 × 16 | $`BB_i(96),\ BLB_i(96)>F_{B_9}(8)`$ | 7,827 | Cut 12, 21 ancestor edges |

Here $B_h$ consists of the columns $0^h$ and $1^h$ in hzyhhzy’s short BM4 fundamental-sequence convention. In that convention the diagonal at input $x$ is $`F_{B_{x+1}}(x)`$. The machines implement the field rule that includes the first retained field when copying. The [native transition proof](PROOF.md) derives this rule, follows every subsequent cut, and identifies the final blank and undefined arm. It uses [hzyhhzy’s BM4 construction](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/README.md), its [fixed-index counting argument](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/lemmas/fixed-index.md), and [Rachel Hunter’s well-ordering theorem](https://arxiv.org/abs/2307.04606v3).

## Verification

Run `./verify.sh` with Python 3.10 or later. The script checks the digests in [SHA256SUMS](SHA256SUMS) before running the transition replay. The [verifier](verify.py) checks each [instruction table](champions.json) against its string serialization, SHA-256 and Lean definition. It checks every shared core and margin-printer transition, replays both blank launches, exercises threshold equality and neighboring cases, and verifies the complete finite ancestor maps. It computes the covers by the field rule proved in the paper argument.

With Lean 4.36.0 installed, `sh verify.sh --lean` additionally compiles the [95-instruction certificate](BBi95_BM4_x6.lean) and the [96-instruction certificate](BBi96_BM4_x8.lean), one at a time. The certificates cover the instruction counts, table partitions, blank launches, selected finite cuts, and blank halting from a remaining tape of any positive number of field separators. The universal positive-cut argument and hierarchy bounds are given in the proof.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers maxilism’s original field controllers, transition tables, proofs and verification code.
