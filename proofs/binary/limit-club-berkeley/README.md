# A conditional limit club Berkeley diagonal in 1,371 states

maxilism

This binary Turing machine starts from a blank two-way tape. Let $A$ be the limit club Berkeley sentence in the language of membership below, and let $D_A$ be the cumulative ZF-4 diagonal for swap two-counter programs with $A$ added as a base axiom. Put $`N_A=D_A^{2^{65536}}(0)`$, where the superscript counts iterations. Assuming arithmetic $\Sigma^0_1$-soundness of ZF with a limit club Berkeley cardinal, the machine halts after at least

$$
8{,}622{,}475{,}194 + 547(N_A+1)
$$

binary moves. The identification with this named theory uses the choice-free interpretation of the axiom and of the ZF-4 halting predicate. The [machine record](champions.json) contains the complete table and its 15,248-bit closed BLC source. Its table SHA-256 is `329af94555b38cf90012481f973b316e3ca49dadc25f000f3aafa1ffb1e403e1` over compact ASCII JSON serialization of the rows.

## Axiom and soundness

In the terminology of Bagaria, Koellner and Woodin, a limit club Berkeley cardinal is a regular club Berkeley cardinal that is a limit of Berkeley cardinals. The [named formula](axiom.py) asserts the existence of an ordinal $\delta$ with the following property. For every $U\subseteq\delta$ there is a $k<\delta$, or $k=\delta$ with $U$ having no greatest member, such that every transitive $d$ with $k\in d$ admits an elementary self-map of $d$ with critical point $c<k$. For every $i<c$, an element of $U$ above $i$ implies an element of $U$ strictly between $i$ and $c$. Both the order of quantification and the strict inequalities are part of the formula. The code expresses the critical point by a moved $c$ whose members are all fixed. Glazer uses this criterion in the inconsistency target of his 516-state machine. Here it supplies the extra axiom in the cumulative diagonal. [Cardinal definitions 3.8 and 3.9](https://par.nsf.gov/servlets/purl/10149501#page=18) · [Glazer's accumulation criterion and its proof over ZF](https://github.com/elliotglazer/busy-beaver/blob/1f79078e1e890d8072734e33f897ab394998711f/research-notes/numerical-records-20261206/berkeley516/proto516-proof.md#proof-over-zf)

The elementarity test uses Chang's coded assignment maps and generated truth sets. The pair guard in the named formula ensures both coordinates of every represented map entry belong to $d$, which justifies the bounded coordinate tests. Extensionality identifies mutual inclusion with equality. The existential set of assignment codes allows several codes for the same function. Glazer's equivalence and Chang's comparison of truth sets supply the semantic interpretation of the 1,552-node formula. [Comparison and elementarity](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/TruthRepresentation.lean#L200-L208)

The worker inserts the limit club Berkeley axiom immediately after extensional congruence and Foundation at theorem stage zero. It uses the stage rules, closed halting targets and two-counter evaluator from the cumulative ZF-4 diagonal. For each standard program $P$, ZF proves that the halting target entails a finite arithmetic halting trace. Soundness therefore makes each executed target match a genuinely halting program. Induction over the finite stage and iteration count yields the ground Scott numeral $N_A$. [Cumulative diagonal and operational interpretation](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/proof.md)

## Physical lower bound

The 1,320-state writer first enters the 51-state evaluator in state 1,326, at head position −130,746, after 8,609,691,098 binary moves. Its entire 130,736-cell input is the canonical reader followed by the Church-bit encoding of the BLC source, with blank exterior. The reader consumes all 10,957 argument bits before the first forced walk, after 1,826,299 complete dispatcher returns. Each such return costs at least seven moves. Each of the $N_A+1$ forced Scott demands costs at least 547 moves, and the final halt takes three more. Adding $8{,}609{,}691{,}098+7\cdot1{,}826{,}299+3$ gives the constant above. [Observer induction](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/proof.md)

## Sources and licensing

The 51-state evaluator inherits eight parser transitions from hzyhhzy’s BB20 construction. Its parser states `E`, `F` and `B` correspond to hzyhhzy’s `S`, `P` and `B`, with scan directions reversed and symbol codes chosen separately for the two sides of the head. These parser transitions occur in the evaluator compiled into the table. The BB20 source is hzyhhzy’s commit `d1ef5dd0e17511c39a0509f4379deb69af901632`. [hzyhhzy’s parser transitions](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb20/verify.py#L8-L22) · [Shared evaluator](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/receiver.json)

The map and truth-set formulas in `axiom.py` adapt James Chang’s Lean templates. Their compiled forms occur in the BLC source and its tape writer. Chang’s MIT notice accompanies these formulas. The worker encodes Glazer’s mathematical accumulation criterion in its own membership formula. The formula source is James Chang’s commit `88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc`. [Chang’s formula templates](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/SetSentences.lean#L43-L76) · [James Chang’s MIT notice](#james-changs-mit-notice)

## Verification

Run `sh verify.sh` with Python 3.10 or later when this package is next to `diagonal` and `zfc-diagonal` under `proofs/binary`. Use `sh verify.sh --shared DIR` for a separate checkout. Set `DIR` to `proofs/binary` or to `support/verification/bb-x-2` at the pinned revision. The verifier checks the hashes of the seven shared files from commit `bcaf09872b207363f5705fe0d26b59c8dc350ff0`. [Pinned shared packages](https://github.com/maxilism/busy-beaver-research/tree/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2)

The [verifier](verify.py) expands the named formula to pure de Bruijn membership syntax, checks its hash, inserts it in the reference worker, and establishes beta-conversion of the entire numerical operand with the source in the machine record. It then checks the full table, all 102 evaluator arms, all 70 windows, the reader, the Scott observer, and the exact tape at first entry. These checks run offline. The mathematical interpretation of the formula and the soundness hypothesis enter through the arguments above.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the original proofs, controller and writer, the project’s contributions to the packed table, and the verifier. The adapted parser and Chang’s formula templates retain their respective source terms.

## James Chang’s MIT notice

The following notice accompanies the translated map and truth-set formulas. [Pinned upstream license](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/LICENSE)

```text
MIT License

Copyright (c) 2026 James Chang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
