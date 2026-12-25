# Proof outline for the 473-bit term

maxilism

The [Lean theorem](lean/Main.lean) is the proof. This page explains its five parts and names the files. Free Return, the calculus and the witness method are [hzyhhzy's](https://github.com/hzyhhzy/busy-beaver-results/blob/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/theory.md).

Write $`f_0(n)=n+1`$ and $`f_{j+1}(n)=f_j^n(n)`$, where the superscript counts iterations.

## 1. The counter

A table is a finite list of rows. A row $(k,P,p)$ has a level $k$, an earlier table $P$ and a map $p$ from the positions of $P$ to positions of the current table. A call has a height $h$, a table $A$ and a counter $m$. Its value $F_{h,A}(m)$ is defined as follows.

* At height 0 the value is $m$.
* At height $h+1$ the call starts with $2^m$. It runs through the return calls of $A$ in order and replaces the counter by the value of each. Then it makes one growth call at height $h$ on $A$ with the new row $(h,A,\mathrm{id})$.

A return call picks a row $(k,P,p)$ of $A$ and a position $i$ of $P$ that $p$ fixes and whose own row saved exactly the first $i$ rows. It continues at height $k$ on $P$ followed by a copy of $A$ with renamed positions. The height $k$ can exceed the height of the current call.

hzyhhzy's rule makes many growth calls where this one makes a single call. Every call here is therefore a call of their tree, and their proof that the tree is well founded applies. Put $B(h)=F_{h,[]}(2)$.

Files: [FCount](lean/FCount.lean.in) and hzyhhzy's modules Rows, Return, Values, Prescription, Access and Counting.

## 2. What the term computes

The term works with numerical labels for positions. A row stores its map on labels, its level, a birth label, its saved table and an extender, which runs the row's own call on the saved table followed by another table. A call with counter $n$ runs its returns on an accumulator that starts at $n^n$, and the value of each return replaces it. A return made at accumulator $m$ calls the extender of the acting row with counter $m$ on a copy of the current table. In the copy a label $y$ stays $y$ below the cut of the return and becomes $ny$ otherwise, unless the scan described below finds a saved row for $y$.

The guard of a return adds the tag of the saved row and the image of its birth label $i$ under the map, and asks that the sum be below $3i$. If it is not, the accumulator $m$ becomes $m^n$. Every label of the current table is below the counter $n$, and birth labels are counters. When a copy renames the tag $x$ of a row with birth label $b$, the new tag is $nx$ with $2\le b\le x<n$, so $nx\ge 3b$. Hence on every table that occurs, a tag is the birth label or at least three times that label. The image of the tag of the saved row is the tag of a row of the current table with birth label $i$. So the guard holds only when the tag and its image are $i$, and then the sum is $2i$. The guard then hands the return a tower $P$ of height $i-1$ over $`\lambda Q.\,n`$, and the start value $`x\,(\lambda a.\lambda b.\,b)\,P\,x`$ of the renaming is $x$ for $x<i$ and $nx$ for $x\ge i$. A fresh label satisfies $n\le nx<n^n\le m$, so it lies above every label of the current table and below every label that the return creates.

A row does not store its height. It stores the Church numeral of $\mathrm{val}(o,h)$, the value of the program at height $h$ with counter $o$ on the empty table, where $o$ is the argument of the current round. This keeps the order of the heights because

```math
\mathrm{val}(o,h)<\mathrm{val}(o,h+1)\qquad(o\ge 2).
```

For the proof, raise the height and the level of every row by one. All comparisons keep their outcome, so both runs make the same calls in the same order until the lower run stops at height 0. There the raised run has height 1. With its counter $`m'\ge m\ge 2`$ it starts its returns at $`m'^{m'}>m`$, and no later step lowers an accumulator.

The renaming of a label $y$ scans the saved rows. Take a row with birth label $d$, let $x$ be the image of its tag under the map, and let $a$ and $b$ be the level values of the row at the cut and of the scanned row. The scan finds the row when $x=y$ and $b<a$, and then $y$ becomes the tag of the row. A label $n$ wraps its argument in $n$ copies of one constructor, and two such constructors applied to each other cancel. The test applies the tower of height $ad$ over $d$ to the label $x$ applied to the numeral of $b$ and the label $y$ applied to $d$, so the common layers cancel.

* If $x=y$, the test compares the tower of height $ad$ over $d$ with a tower of height $bd$. It finds the row exactly when $b<a$, since $d\ge1$.
* If $x>y$, the label $d$ receives the remaining layers of $x$, and the row is skipped.
* If $x<y$, the numeral of $b$ iterates a tower over $d$, and two towers over $d$ make a tower over $d$. The row is skipped.

The proof uses only $d\ge 1$, $b\ge 1$ and $ad\ge 2$, which hold because birth labels are counters and level values are at least $o\ge 2$. So the map of a row is right on all labels.

Let $V(x)$ be the value of this rule on labels at height $x$ with counter $x$ on the empty table. Then $V(x)\ge B(x)$ for $x\ge2$, and $V(2)=256$. The driver of the term computes $V$, and the outer numerals apply it 16 times to 2. Set $`x_0=2`$ and $`x_{j+1}=V(x_j)`$. The normal form of the term is the Church numeral of $`d=x_{16}`$. Uniqueness follows from the Church-Rosser theorem.

Files: [FRule](lean/FRule.lean.in), [FRuleN](lean/FRuleN.lean.in), [FValue](lean/FValue.lean) and [FValueN](lean/FValueN.lean) for the rule on labels, [FMono](lean/FMono.lean) and [FMonoN](lean/FMonoN.lean) for the inequality, [IfaceN](lean/IfaceN.lean) for the induction over the rule, [FTerm](lean/FTerm.lean), [FData](lean/FData.lean), [FCode](lean/FCode.lean.in) and [FLoops](lean/FLoops.lean.in) for the term, [FAll](lean/FAll.lean) for its value, [NBeta](lean/NBeta.lean), [NRun](lean/NRun.lean) and [Normal](lean/Normal.lean) for its normal form.

## 3. Bounds from proofs

The calculus is a tableau calculus for classical arithmetic of all finite types with extensionality, comprehension and induction. Numerical relations are arbitrary, and every true numerical clause may be used. For a refutation tree let $\delta$ be the height, $K$ the width and $P$ the nesting depth of its numerical bounds. Suppose the tree refutes the negation of the statement that every $i$ has a $w$ with $`R(i,w)`$. Then

```math
\text{for every } i\ge(4P+14)\delta+2K+91\text{ there is } w\le B(i)\text{ with }R(i,w).
```

The proof interprets formulas at the calls of the counter. A negation holds at a call when the formula fails at every call that extends it. A return call restores a saved table when the argument needs an earlier call. Induction is available for numbers that lie in every progressive set, and the bounds of the calculus keep numbers inside this class.

A sharper count for the calculus without extensionality, applied to the totality of $f_j$, gives $`f_j(i)\le B(i)`$ for $i\ge 2j+73$.

Files: [FWorld](lean/FWorld.lean.in), [FProof](lean/FProof.lean.in), [FNat](lean/FNat.lean), [FClosed](lean/FClosed.lean) and [FFull](lean/FFull.lean) without explicit constants, [KWorld](lean/KWorld.lean), [KNat](lean/KNat.lean), [KRel](lean/KRel.lean), [KExt](lean/KExt.lean.in), [KSize](lean/KSize.lean.in) and [KHier](lean/KHier.lean) with them.

## 4. Loader's program

Loader's function $D$, called `derive` in Loader.lean, lists judgements of a variant of the Calculus of Constructions and packs them into one number. A call with argument $n$ appends at most $3^n$ judgements, each derivable with at most $3^{n+1}$ rules. The sizes of the listed terms depend on how long their reductions can be.

For a judgement derivable with $c$ rules, keep its terms before normalization. They have types in a system $J$ whose types are type constructors, with a measure at most $`k=f_{2^{c+100}}(c+100)`$. The constructors are interpreted inside the calculus as reducibility candidates in the sense of Girard and Tait. This gives a refutation tree for each such term $r$, and part 3 applies for all $`i\ge 2^{4k+40}`$. The witness gives a bound $m$ for the lengths of all reductions of $r$, and $`f_7(\max(m,i))\le B(i)`$.

Hence one call of $D$ costs two steps of the chain. Suppose $`f_6(N)\le x_j`$ for a bound $N\ge99$ on the argument and on the packed list. Then $`x_{j+1}`$ passes the threshold, and $`x_{j+2}\ge f_6(N')`$ for a bound $`N'`$ on the new list. The program makes five nested calls and starts with the argument 99. Since $`x_1=256\ge 99`$ and $`f_6(99)\le f_6(x_1)\le B(x_1)\le x_2`$, its value is below $`x_{12}`$, and $`x_{12}\le x_{16}=d`$.

Files: [Loader](lean/Loader.lean) and [LTree](lean/LTree.lean) for the program on numbers and on terms, LPa, LPb and LPc for its correctness, [Raw](lean/Raw.lean), Erase, ConA, ConB, ErA, ErB, Typ, JRule, Rec, RecB and [RecC](lean/RecC.lean) for the types in $J$, Kit, Code, Pair, Kinds, Compr, TCon, TSub, Elem, Cand, CandC, [Judg](lean/Judg.lean), AdqA to AdqD and [Bound](lean/Bound.lean) for the interpretation, Arith and [Chain](lean/Chain.lean) for the count of steps, [Beats](lean/Beats.lean) for the comparison.

## 5. The C text

[CSource.lean](lean/CSource.lean) contains the syntax tree of `loader.c` and an evaluator with explicit rules for its operators, assignments, calls, globals, uninitialized variables and the `while` loop. Integers are unbounded, `/` rounds down, and the bit operations use two's complement. An operation outside these rules, such as reading an uninitialized variable or dividing by a number that is zero or negative, has no value.

[SimA](lean/SimA.lean), SimB, SimC and [SimD](lean/SimD.lean) show that this evaluator follows the arithmetic model in Loader.lean step by step. [Contest.lean](lean/Contest.lean) concludes that the program returns Loader's number and no other value, for evaluation from left to right and from right to left. [Textbook.lean](lean/Textbook.lean) compares substitution, β-steps and normal forms with their textbook definitions. [Bits.lean](lean/Bits.lean) contains the 473 bits and restates the result for them. [Main.lean](lean/Main.lean) combines the parts.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
