# CCω at 432 states

Original material by maxilism · CC BY 4.0

ZFC proves that this blank-start binary machine halts after at least $24{,}666{,}266{,}408+4W^{16}(2)+3$ transitions. Here $W(n)$ sums the leaf counts of the subjects emitted at depth $n$ by the strict CCω generator, retaining every occurrence. The exponent denotes iteration. The proof gives $W^{16}(2)>C^{16}(2)>\mathrm{Loader}$, where $C$ is the strict CoC diagonal and Loader denotes the original five-call output with its global accumulator. [Mathematical argument](PROOF.md)

Run the verifier from this directory with Python 3.10 or later. It uses the standard library and bundled data.

```sh
./verify.sh
```

The verifier checks the named worker against its compact encoding, constructs the exact closed numeral, compiles it to SK, and derives both forms of the evaluator input. It rebuilds the writer from 345 grammar rules and appends a 51-state evaluator. It compares all 864 arms with the archived table and replays the blank start to its first evaluator entry, comparing the entire tape including its blank exterior. In a separate check, two presentations of the CCω recurrence agree on the multiplicities for four contexts, including dependent bindings. The argument for the subsequent halt and numerical lower bound is a paper proof. [Verifier](verify.py) · [Embedding check](embedding.py) · [Normalization and observer argument](PROOF.md)

| Exact object | Size or coordinate | SHA-256 |
|---|---:|---|
| [Compact worker](worker.v01a0) | 1,684 bits, v01a0 | `264bc259dbce8ddba7c2d89811e50a67071df0148408fd44ee9ef09c4c63b127` |
| [Closed sixteenfold numeral](sixteen.blc) | 1,720 bits, standard BLC | `3003dc8ca5a9c1741a1bbf997023af483076088f98614b7c2ae8e7eb91d183d1` |
| Stripped Polish word | 110,986 symbols | `b9ac0e616e44ff5eef07de4d848d4c25b7e225f8a575c5340469ebc95ac2e8d5` |
| Physical tape, two cells per symbol | 221,972 bits | `335351db57db52eeff1bae5ab9b2714034fec322ca5d675832c3bbd3bd937a97` |
| [Complete binary table](table.json) | 381 writer + 51 evaluator states | `018df148af77cd13354495a8e6e4b71aaa027ba832fa6d6fb990730c6a488290` |
| [Evaluator](receiver.json) | 51 states, 70 specified windows | `480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a` |

Bit-string hashes use ASCII digits without whitespace. Table hashes use ASCII JSON transition rows with separators `,` and `:` and no whitespace. State numbers start at zero. Each arm gives the written symbol, move, and destination. `Z` is the halting destination. State 0 reads 0, writes 1, moves right and enters state 1. The first evaluator entry occurs after 24,666,266,408 transitions in state 387 (local state 6) with the head at −221,982 on the first physical bit. To export the regenerated logical word, run `python3 -IB verify.py --emit-word word.txt`. [Word compiler](program.py) · [Grammar and writer](writer.py) · [Replay](machine.py)

The archived table starts with `1RB` and visits states 0, 1, 2, 3 and 349 first. The writer follows construction order. Four unused writer arms contain `0RZ`. The blank-tape replay reaches the evaluator without taking any of those arms. All evaluator transitions stay inside its 51 states or halt. The reachable halt is `0LZ` in state 415 on symbol 0. [Complete table](table.json) · [Writer construction](writer.py)

The fixed verification reference is commit `bcaf09872b207363f5705fe0d26b59c8dc350ff0`. Its two-argument SK observer, raw window rules, and strict-CoC-to-Loader proof supply the three inherited components. The source-derived expected word, grammar, all transition rows, embedding checks, and replay here can be reproduced offline. [Pinned verification package](https://github.com/maxilism/busy-beaver-research/tree/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/diagonal-milestones)

## Sources and attribution

The 51-state binary evaluator compiled by maxilism uses an in-place Dyck subtree parser adapted from hzyhhzy’s 20-state machine. Eight internal parser instructions correspond under reflection and a change of tape encoding. The local states `E`, `F` and `B` correspond to the upstream states `S`, `P` and `B`. The local symbols `0, 1, #, .` have upstream codes `3, 1, 2, 0` on the left stack and `1, 3, 2, 0` on the right stack. Local `E` and `B` read the right encoding, and `F` reads the left encoding. A local right move writes in the left encoding, a local left move writes in the right encoding, and both moves reverse direction in the upstream table. This maps the rules on `E 1`, `E 0`, `F 0`, `F 1`, `F #`, `B 0`, `B 1` and `B #` to their eight upstream counterparts. The two local blank exits connect the parser to the SK evaluator. [hzyhhzy’s BB20 parser table and tape codes](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb20/verify.py#L8-L22) · [Receiver rules and physical table](receiver.json)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the original CCω proof and controller, the binary compilation, the project’s contributions to the packed table, and the verifier. The upstream parser retains its own rights status. The BB20 source is hzyhhzy’s commit `d1ef5dd0e17511c39a0509f4379deb69af901632`. [Upstream BB20 construction](https://github.com/hzyhhzy/busy-beaver-results/tree/d1ef5dd0e17511c39a0509f4379deb69af901632/bb20)
