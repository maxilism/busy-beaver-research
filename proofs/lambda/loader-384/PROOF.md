# How the 384-bit term works

maxilism

The 36-bit outer term applies a 348-bit driver 16 times, starting at Church 2. After [source restoration](README.md#verification), [ColdReader](lean/ColdReader.lean.in) identifies the [384 bits](loader-384.blc) with a closed term and proves that decoding consumes the entire input.

## One round

At radix $O$ the driver starts at height $O$ with an empty table and counter $O$. At height zero it returns $n^O$ on input $n$. At positive height it sweeps the table in order. The entry counter $n$ stays fixed during the sweep. The accumulator $m$ starts at $n$.

Each row stores a function, its label and a map of names. If the current name equals the label, the sweep invokes the saved function on a restored table. When the name is at least twice the label, the sweep replaces $m$ by $m^n$. The proof justifies these two cases on every row the calculation uses. After the sweep the driver saves a new row and descends one height with the resulting counter.

The label for height $k$ comes from applying the height $k$ function to the empty table at counter $O$. In the [first round](lean/ColdCheck.lean), $O=2$ and the height-one label is 4. The row is open. Its invocation copies it with name 8, exactly twice the label. The copied row therefore squares 2 to give 4. The two height-zero calls square 4 to 16 and then 16 to 256.

## Keeping names distinct

Write $t(s)=O^{O^s}$ for $O$ at least 4. The first two positive labels are $t(1)$ and $t(3)$. The first descent can enter a call at counter $t(1)$. Its entry counters skip $t(2)$, even though a call can return that value.

[AuxLabel](lean/AuxLabel.lean) temporarily gives height one the label $t(2)$. A height-one call on a nonempty table reaches this bound when its entry counter $n$ is at least $O$. Its sweep raises the counter to at least $n^n$ before the height-zero call. Every restored table contains the copied row that caused the invocation.

[AuxState](lean/AuxState.lean) tracks the names of current and saved rows. [AuxRun](lean/AuxRun.lean) reduces a possible collision to a later visit to a label. In the critical case, [Band](lean/Band.lean) would give equal products with powers of a common factor $c$ at least 2. One exponent is a multiple of $O$ and the other leaves remainder one. This excludes the collision.

[Relabel](lean/Relabel.lean) pairs runs on the two label systems. Corresponding height-one rows are open on both sides or closed on both sides. Higher names agree through each save and restore. [Finish384](lean/Finish384.lean) transfers the completed runs back to the actual label $t(1)$. The unused height-zero label in the numerical proof never enters a positive-height sweep.

## Comparing the outputs

After the first round every required radix has the form $256^{256^j}$ for a natural number $j$. These numbers are closed under raising one to the power of another. [Sparse384](lean/Sparse384.lean) uses this closure to carry the argument through all 16 rounds.

The [shared comparison](../loader-397/lean/End397.lean) starts at 99 after round one and iterates a function called `Schedule.V` another 15 times. It proves that the final bound exceeds Loader's number. The first driver result, 256, exceeds twice 99 plus 2. At any later round, if the previous bound is $a$ and $O$ is at least $2a+2$, [the next result](lean/AxTransport.lean) is at least twice `Schedule.V a` plus 2.

[Contest](lean/Contest.lean) connects the comparison to the [syntax tree of loader.c](../loader-397/lean/CSource.lean). The model uses unbounded signed integers, two's complement bit operations and floor division under [contest rule 7](https://djm.cc/bignum-rules-posted.txt). Both uniform orders for evaluating operands and arguments, left first and right first, give the same return value. Mixed orders are outside the theorem.

[Main384](lean/Main384.lean) proves reachability and uniqueness of the full β-normal form. It makes no assertion about every reduction strategy. In the Church numeral for $d$, the two binders and final variable use six bits. Each of the $d$ applications adds two bits for application and three for the bound function. The score is therefore $5d+6$.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to original contributions only.
