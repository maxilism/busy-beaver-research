# Adaptive 1-Y, fixed BM4 and ternary ULPrSS compositions

The three adaptive machines start on a blank, two-way infinite tape, halt, and take strictly more than both $F_{\Lambda+\omega}(1)$ and $F_\Lambda(13)$ moves under the short-BM4 convention. The 182-state machine encodes the number of null deletions in a growing gap on the tape. The 92-state machine uses a four-symbol tally and opens the next forest at twice its value. The 144-state ternary machine uses the growing gap with a four-bit return queue. All three adapt hzyhhzy’s BM4 field cutter. [Proof](PROOF.md) · [Sources and credit](SOURCES.md)

Put $f(x)=F_\Lambda(x)$ in the short-BM4 convention, and let $U$ be the runtime of the 24-state ternary ULPrSS table. The 78- and 79-state machines each execute that table before their respective BM4 suffixes. The bounds below concern steps counted through the external halt on the all-zero tape. [Proof of the five ternary results](TERNARY.md)

| States × symbols | Bound or runtime comparison | Frozen table |
|---|---|---|
| 182 × 2 | Greater than both $F_{\Lambda+\omega}(1)$ and $f(13)$ | [Binary adaptive machine](trimmed-binary.bin.gz) |
| 92 × 4 | Greater than both $F_{\Lambda+\omega}(1)$ and $f(13)$ | [Four-symbol adaptive machine](west4-sat.json.gz) |
| 144 × 3 | Greater than both $F_{\Lambda+\omega}(1)$ and $f(13)$ | [Ternary adaptive machine](ternary/adaptive144.txt) |
| 52 × 3 | $T_{52}>f(7)$ | [Fixed input 7](ternary/fixed7-52.txt) |
| 53 × 3 | $T_{53}>f(13)$ | [Fixed input 13](ternary/fixed13-53.txt) |
| 78 × 3 | $`T_{78}>\max(U,T_{52})`$ | [ULPrSS followed by input 7](ternary/ulprss-bm4-x7-78.txt) |
| 79 × 3 | $`T_{79}>\max(U,T_{53})`$ | [ULPrSS followed by input 13](ternary/ulprss-bm4-x13-79.txt) |

## Offline verification

Run `./verify.sh` with Python 3.10 or later, Node.js 18 or later and either `sha256sum` or `shasum`. The script checks every packaged file against [SHA256SUMS](SHA256SUMS), including the five exact ternary text tables. It checks the packing certificates and blank prefixes, exercises the terminal gate of the adaptive ternary machine, and compares every prefix, cleanup and suffix instruction of both compositions. [Ternary packing checks](ternary/verify_ternary.py) · [Composition checks](ternary/verify_composition.py)

The ternary text files have one line per working state. Its one-based label is followed by the three instructions for reads 0, 1 and 2. An instruction gives the written digit, a direction and the next label. State 1 starts at the origin. Destination 0 is the external halt. The 52-, 53- and 144-state tables open with `2L2`, `1L2` and `2L54` and contain 23, 15 and 36 halting arms. In each table one of these arms implements the reachable named halt. The 78- and 79-state tables retain the physical numbering and halting arms of their relocated suffixes. The file hashes identify these exact encodings. [Ternary invariants and checkpoints](TERNARY.md)

## Binary and four-symbol encodings

| Working states | Alphabet | Transition table | Expanded source | Packing certificate |
|---:|---:|---|---|---|
| 182 | 2 | [Binary stream](trimmed-binary.bin.gz) | [435 named arms](binary.rules) | [State map and tape complements](trimmed-binary.cert.json.gz) |
| 92 | 4 | [Four-symbol rows](west4-sat.json.gz) | [397 named arms](four.rules) | [State map and writer colors](west4-sat.cert.json.gz) |

State zero is the start state, tape symbol zero is blank, and target −1 denotes the external halt. A move into halt counts as one transition. The binary table opens with `1LB` and the four-symbol table with `2RB`. Numbering starts at zero, so B denotes state one.

Each binary arm is a little-endian unsigned 32-bit integer $4(t+1)+2w+r$ for destination $t$, written bit $w$ and direction bit $r$ (one for right). Each four-symbol arm is a JSON triple of written digit, direction (−1 or +1), and destination. Rows are ordered by physical state and then by increasing read digit.

| Canonical SHA-256 input | Digest |
|---|---|
| Decompressed binary stream | `a21073df30561057b3977fc9c866faa9cff774785111b18b86bb5552e66277cc` |
| Compact JSON serialization of the four-symbol `rows` array | `82429a55453240b424b0dff66e41e08da7f3be8abfc998bc4f11538c048aee08` |

### Rebuild the binary and four-symbol machines

Run these commands from this directory with Python 3.10 or later. The five fields on a line of a named source are control, read digit, write digit, direction, and destination.

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py
```

The verifier rebuilds every transition from the expanded source and certificate. It checks read and write consistency for 9,280 binary and 2,780 four-symbol combinations of a control, a read digit, and a possible previous writer or first visit. It also checks each unused physical arm’s halt instruction and the regenerated table’s SHA-256. Add `--emit DIR` to write the canonical binary stream and compact four-symbol rows into a directory. The supplied sources and certificates suffice for this rebuild. [Verifier](verify.py)

### Binary and four-symbol blank-tape replay

| Tape and control reached | Binary moves | Four-symbol moves |
|---|---:|---:|
| Initial height-two triangle | 8,496 | 2,439 |
| End of the first phase or entry to the next constructor | 185,683 | 25,735 |
| Complete next triangle | 15,050,240,919 ($T_{200}$) | 20,136,983,869 ($T_{56}$) |
| First positive cut on the new triangle completed | 36,390,421,382 | 20,281,186,344 |

Independent literal replays matched the entire physical tape, state, and head at the last two checkpoints. Separate tests from a prepared terminal $T_2$ halted in 176,771 binary moves and 23,308 four-symbol moves. The proof supplies the all-phase halting argument and numerical bounds.

The standalone interpreter uses Node.js 18 or later. The short run checks the full tapes at the first two checkpoints. The long run checks all four, executing more than 56 billion transitions across the two machines. Binary checks compare every visited cell to the field layout. Four-symbol checks hash the sorted pairs of nonzero cell coordinates and physical digit values. [Literal replay](replay.mjs)

```sh
node replay.mjs
node replay.mjs --long
```

© 2026 maxilism. Original proofs, controllers, packed tables and verifiers are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The inherited BM4 transitions have separate provenance. [Attribution and scope](SOURCES.md)
