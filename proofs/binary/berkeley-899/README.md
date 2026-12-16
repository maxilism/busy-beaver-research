# An 899-state ZF + Berkeley binary Busy Beaver machine

This packet contains a complete binary Turing machine starting on a blank, two-way infinite tape. It has 899 working states and a separate halt destination. Its first 848 states write the input. Its final 51 states parse and evaluate that input. The table starts in state 0 by writing 1, moving right and entering state 845. State numbers follow the archived writer construction. The 38 padding halt instructions are unused by the blank run. Its unique reachable halt instruction is state 882 on symbol 0. The SHA-256 of the compact ASCII JSON transition rows is `0b3940b6d6d25b1afc6cd99465de107d1470ebc642c92784059c01bee992e8b9`. [Transition table](data/table.json.gz)

Let $`A`$ be the membership-language Berkeley sentence in the packet and $`N_A=D_A^{2^{65536}}(0)`$, where the superscript denotes iteration of the cumulative ZF-4/two-counter diagonal with $`A`$ as an extra axiom. Under arithmetic 1-consistency of ZF plus a Berkeley cardinal, using the specified interpretation of the ZF-4 schemata and two-counter halting formula, the machine halts and

```math
\operatorname{BB}(899)\ \ge\ 30{,}016{,}209{,}649+547(N_A+1).
```

The finite execution evidence below is unconditional. The eventual halt and the numerical lower bound use the stated hypotheses. The machine-specific arithmetic, including the charge after the finite replay, is recorded with its proof. [Bound and assumptions](evidence/BOUND.md) · [Arithmetic receipt](evidence/bound.json) · [Encoded axiom](source/axiom/axiom.ast)

## Run offline

Quick verification requires Python 3.10 or newer and uses its standard library. Full verification also requires a C++17 compiler available as `c++`. Set `CXX` to a compiler executable if it has a different name. The verifier compiles in the system temporary directory and can run from a read-only extraction. Run either command from the package directory, or invoke `verify.sh` by its path from another directory.

```sh
./verify.sh
./verify.sh --full
```

Both modes first check every file in the SHA-256 manifest. They rebuild the table from the radix grammar, writer and receiver, check the finite proof and compare the two earlier machines. Quick verification checks the exact axiom at the worker insertion site, β-equivalence of the numerical operand in both supplied BLC sources, the ordered reader trace, the walker cost, all 70 receiver windows, the conditional arithmetic, and all 133 stored checkpoint hashes against independent reductions. Full verification also runs the literal 899-state table from a blank tape through the actual handoff and 132 complete dispatcher returns. No original repository, network access or installed Python packages are required. [Verification script](verify.sh) · [Source and table checker](verify.py)

## Execution evidence

Coordinates are relative to the initial head at cell 0. Each checkpoint contains the complete physical extent beginning at the head. At every comparison the simulator checks the rest of the tape is blank. The recorded physical-word hash covers one ASCII digit per physical cell.

| Checkpoint | Moves from blank | Absolute head | State | Physical cells |
|---|---:|---:|---:|---:|
| First evaluator entry | 11,489,221,436 | +13,634 | 854 | 77,962 |
| First dispatcher return | 11,489,657,870 | +13,592 | 854 | 78,000 |
| Return 132 | 30,010,165,846 | −187,322 | 854 | 82,922 |

A literal transition writes one bit, moves left or right one cell, and enters its destination. Rows are in state order, arms in read-symbol order 0 then 1, and `Z` denotes halt. The sole boundary crossing from the writer is state 824 reading 1. The receiver signals a complete reduction on its rewind transition from state 889 back to 854. The full verifier follows the same table and tape across both boundaries. It memoizes executions on finite tape blocks, stopping at the first boundary crossing or monitored transition. Each cached execution records its exact move count, block contents, head and state. A separate Polish-word reduction supplies the entire expected tape for comparison, including the untouched suffix. [All 133 checkpoints](evidence/returns.json) · [Physical execution](checks/replay.cpp) · [Expected word derivation](checks/physical.py)

## Rebuild and inspect

* The radix grammar stores a four-bit prefix, 619 full 11-bit payload chunks, the remaining payload bits and 95 reader chunks. The assembler constructs 718 radix-position controls from these chunks, adds 161 named controller states, validates every defined arm against the supplied state quotient, and appends the 51-state receiver. It regenerates the complete archived rows byte for byte. [Finite grammar](data/grammar.json.gz) · [Named controls and state map](data/writer.json.gz) · [Assembler](checks/assembler.py)
* The reference BLC is the 13,089-bit Berkeley walker used in the earlier 1,301-state table. The optimized BLC is 8,341 bits. The axiom checker also reconstructs the numerical source independently from the named worker and the declared 1,328-node axiom. It checks the emitted formula by decoding the actual source operands. [Named worker](source/worker.lam) · [Reference BLC](source/reference.blc) · [Optimized BLC](source/optimized.blc) · [Axiom check](source/axiom/check.py)
* The reader is rebuilt from its combinator source, then combined with the 6,816-bit packet derived from the optimized BLC. The resulting logical word is 38,981 symbols. Each symbol $`b`$ occupies the two physical cells $`1b`$. Its physical SHA-256 at handoff is `6e197edb5f3882c104a4568820848f25dea1331e562b158c6aa10643ea48b2d3`. The observer accounts for 863,532 complete returns before the first walker demand. [Reader source](checks/reader.py) · [Observer](checks/observer.py) · [Receiver specification](data/receiver.json)

The 51-state evaluator adapts the BB20 parser by hzyhhzy at commit `d1ef5dd0e17511c39a0509f4379deb69af901632`. The Berkeley formula adapts James Chang’s templates at commit `88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc`. [BB20 parser](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb20/verify.py#L8-L22) · [Chang’s formulas](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/SetSentences.lean#L27-L108) · [Component provenance](evidence/PROVENANCE.md)

## Finite comparisons and theorem provenance

The [finite witness](evidence/finite-witness/README.md) supplies the derivation behind the stage-154 and stage-156 claims. With $`t=2^{65536}`$, the Berkeley worker’s output exceeds the same base worker’s output by at least $`2^{t-155}-1`$. The [runtime comparison](evidence/historical/COMPARISON.md) covers the earlier 1,301- and 1,170-state machines and the published 1,216-state benchmark. The [pinned theorem audit](evidence/chang-source-audit/README.md) records Chang’s two derivability directions and the assumptions checked upstream. Its optional provenance download can be run separately from the offline verification above.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers maxilism’s original contributions to the proofs, controllers, packed tables and verifiers. [Component credits and licenses](LICENSE).
