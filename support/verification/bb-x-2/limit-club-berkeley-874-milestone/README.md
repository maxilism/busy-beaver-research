# An 874-state ZF + LCB binary Busy Beaver machine

maxilism

This packet contains a complete binary Turing machine starting on a blank, two-way infinite tape. It has 874 working states and a separate halt destination. Its first 823 states write the input. Its final 51 states parse and evaluate that input. The table starts in state 0 by writing 1, moving right and entering state 820. The 34 padding halt instructions in the writer are unused by the blank run. Its unique blank-run-reachable halt instruction is state 857 on symbol 0. The SHA-256 of the compact ASCII JSON transition rows is `773a97554c03de157c19afd1603b0f45e329eb64854e280bf092e46b1decb23f`. [Transition table](data/table.json.gz)

Let $`A`$ be the membership-language limit club Berkeley sentence in the packet and $`N_A=D_A^{2^{65536}}(0)`$, where the superscript denotes iteration of the cumulative ZF-4 and two-counter diagonal with $`A`$ as an extra axiom. Under arithmetic 1-consistency of ZF plus a limit club Berkeley cardinal, using the specified choice-free interpretation of the four ZF-4 components (extensionality congruence, Foundation, Separation, and Glazer's closure/collection schema) and two-counter halting formula, the machine halts and

```math
\operatorname{BB}(874)\ \ge\ 28{,}477{,}578{,}353 + 547(N_A+1).
```

The finite execution evidence below is unconditional. The eventual halt and the numerical lower bound use the stated hypotheses. The machine-specific arithmetic, including the charge after the finite replay, is recorded with its proof. [Bound and assumptions](evidence/BOUND.md) · [Arithmetic receipt](evidence/bound.json) · [Encoded axiom](source/axiom/axiom.ast)

## Run offline

Quick verification requires Python 3.10 or newer and uses only its standard library. Full verification also requires a C++17 compiler available as `c++`. Set `CXX` to a compiler executable if it has a different name. The verifier compiles in the system temporary directory and can run from a read-only extraction. Run either command from the package directory, or invoke `verify.sh` by its path from another directory.

```sh
./verify.sh
./verify.sh --full
```

Both modes first check every file in the SHA-256 manifest. They rebuild the table from the radix grammar, writer and receiver, check the finite Hilbert witness, verify pure-beta equivalence (`eta=False`) of the numerical operand in both supplied BLC sources, extract the quoted 1552-node axiom directly from the normal form, run finite-model checks on `Elem` and stages $`V_3, V_4`$, verify the ordered reader trace, walker cost, all 102 receiver arms and 70 receiver windows, the conditional arithmetic, and all 133 stored checkpoint hashes against independent reductions. Full verification also runs the literal 874-state table from a blank tape through the actual handoff and 132 complete dispatcher returns. No original repository, network access or installed Python packages are required. [Verification script](verify.sh) · [Source and table checker](verify.py)

## Execution evidence

Coordinates are relative to the initial head at cell 0. Each checkpoint contains the complete physical extent beginning at the head. At every comparison the simulator checks that the rest of the tape is blank. The recorded physical-word hash covers one ASCII digit per physical cell.

| Checkpoint | Moves from blank | Absolute head | State | Physical cells |
|---|---:|---:|---:|---:|
| First evaluator entry | 10,694,627,792 | +13,170 | 829 | 74,170 |
| First dispatcher return | 10,695,049,058 | +13,128 | 829 | 74,208 |
| Return 132 | 28,472,355,370 | -187,786 | 829 | 79,130 |

A literal transition writes one bit, moves left or right one cell, and enters its destination. Rows are in state order, arms in read-symbol order 0 then 1, and `Z` denotes halt. The sole boundary crossing from the writer is state 799 reading 1. The receiver signals a complete reduction on its rewind transition from state 864 back to 829. The full verifier follows the same table and tape across both boundaries. It memoizes executions on finite tape blocks, stopping at the first boundary crossing or monitored transition. Each cached execution records its exact move count, block contents, head and state. A separate Polish-word reduction supplies the entire expected tape for comparison, including the untouched suffix. [All 133 checkpoints](evidence/returns.json) · [Physical execution](checks/replay.cpp) · [Expected word derivation](checks/physical.py)

## Rebuild and inspect

* The radix grammar stores a four-bit prefix `1110`, 598 full 11-bit payload chunks, the remaining payload bits `00` and 95 reader chunks. The assembler constructs 697 radix-position controls from these chunks, adds 159 named controller states, validates every defined arm against the supplied syntactic state quotient, and appends the 51-state receiver. It regenerates the complete archived rows byte for byte. [Finite grammar](data/grammar.json.gz) · [Named controls and state map](data/writer.json.gz) · [Assembler](checks/assembler.py)
* The reference BLC is the 15,248-bit limit club Berkeley walker. The optimized BLC is 7,759 bits. The axiom checker also reconstructs the numerical source independently from the named worker and the declared 1,552-node axiom, verifies pure-beta conversion with `Y` and `count661` held opaque, and decodes the emitted formula at its exact stage-zero position. [Named worker](source/worker.lam) · [Reference BLC](source/reference.blc) · [Optimized BLC](source/optimized.blc) · [Axiom check](source/axiom/check.py)
* The reader is rebuilt from its combinator source, then combined with the 6,584-bit packet derived from the optimized BLC. The resulting logical word is 37,085 symbols. Each symbol $`b`$ occupies the two physical cells $`1b`$. Its physical SHA-256 at handoff is `c374228cf6e9fe1187cc8d60837403a883e1e964b48cb26009350d7d63d98990`. The observer accounts for 746,272 complete returns before the first walker demand. [Reader source](checks/reader.py) · [Observer](checks/observer.py) · [Receiver specification](data/receiver.json)

The 51-state evaluator adapts the BB20 parser by hzyhhzy at commit `d1ef5dd0e17511c39a0509f4379deb69af901632`. The elementarity formulas adapt James Chang's templates at commit `88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc`. [BB20 parser](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb20/verify.py#L8-L22) · [Chang's formulas](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/SetSentences.lean#L27-L108) · [Component provenance](evidence/PROVENANCE.md) · [Axiom semantics](source/axiom/README.md) · [Finite witness](evidence/finite-witness/README.md)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
