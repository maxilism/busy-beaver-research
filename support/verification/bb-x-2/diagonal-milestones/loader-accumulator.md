# Loader’s five calls and the CoC diagonal

The original program’s numerical output is strictly below $\delta^{15}(2)$. The proof includes all five calls and the accumulator carried between them. [Quantitative syntax bound](loader-translation.md)

Let δ be the released leaf-count diagonal. Write T(0)=1 and T(h+1)=2^T(h). A numeral or syntax code below uses unbounded natural arithmetic as in the competition.

## Loader’s state

Loader pairs a left field u and a right field v by p(u,v)=(2u+1)·2^v. For one return from the recursive parser, the most recent judgment gives the integer J=p(t,p(B,p(r,G))), where t is the normalized term, B the normalized type, r the residual input and G the context. Each return updates the global variable a by a←p(J,a). A caller which needs its subparser’s term reads the newest record, so the judgment and residual of a particular stream depend only on that stream. The numerical return value depends on the prior accumulator. Write D(n,a) for the accumulator after parsing n from starting value a. The five values in main are x₁=D(99,0), then xᵢ₊₁=D(xᵢ,xᵢ) for i=1,…,4. [Pair and global initialization](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/pair.c) · [Parser and main](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/pure.c#L48-L125)

Define H(n) as the largest joint size of t, B and all entries of G in an individual return for a stream y≤n. Each syntax node counts once, with an additional i for each occurrence of de Bruijn variable i. The residual is accounted for separately. This definition also bounds every individual variable index. Subparse independence and the downward search imply that using all y≤n covers nested returns.

The number C(n) of records added by one outer call is at most 3ⁿ. In each loop at current y, the discarded downward search has argument y−1 when y>0. A successful continuation bit invokes the subparser at ⌊y/2⌋. The subparser's residual is at most ⌊⌊y/2⌋/2⌋ since its own exit consumes a bit. The remaining choices can only divide further. Thus each family of direct child arguments is strictly decreasing, all arguments are smaller than n, and each i<n occurs at most twice in total. Induction gives C(0)=1 and C(n)≤1+2(1+3+…+3ⁿ⁻¹)=3ⁿ. [Control flow](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/pure.c#L61-L114)

The following bound holds for every starting accumulator 0≤a≤n.

> D(n,a) ≤ T(2·3ⁿ+5H(n)+n+16).

Indeed, p(u,v)≤2^(2^b) for 0≤u,v≤b and b≥4. A record has pairing depth at most 2H(n)+3 above its raw numerical leaves. Each binary constructor contributes two pairing levels, and each context cons contributes one. A path passing through j context entries has already spent at least j syntax nodes on those entries. The largest raw leaf is at most max(14,9+4H(n),n), from sorts, variable labels or residual input. This maximum and a are at most T(H(n)+n+10). Spend two exponential levels per pairing node along a path, then two levels for each accumulator update. [Term and context codes](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/pure.c#L1-L9)

## A lower bound on the exact δ

For every s≥16,

> δ(s) ≥ T(2^(s−16)).

Use the impredicative Church type Nat=∀X.(X→X)→X→X in strict CoC. Let one be Church 1 and double be the normal term λn X f x. n X f (n X f x). Define exp2=λn. n Nat double one and tower=λh. h Nat exp2 one. The local strict checker accepts these three functions at Nat→Nat. The four β-normal terms one, double, exp2 and tower have constructor heights 5, 9, 12 and 15, counting a leaf as height 1. A valid β-normal expression at constructor height h occurs at stage h in its typed context: variables and the sort axiom cost one, formation and introduction use their two subterms, and a neutral application uses its normal head and argument. This argument applies to these particular closed terms and their valid subexpressions. It uses the actual rule branches for the two sorts. [Generator](coc_kernel.py)

The stage lists are monotone as multisets by replaying the same derivation tree one stage later. Starting at stage 15, apply double to one k times, followed by one application of tower. Hereditary substitution computes the normal Church numeral T(2^k) by stage 16+k. Its term alone has at least T(2^k) leaves.

## The bootstrap and the remaining four calls

The finite check obtains C(99)=30,418 and H(99)=7. Both figures can also be reproduced by compiling Loader’s pinned C++ symbolic-tree harness with recursive search enabled and traversing its returned accumulator. No stream through 99 succeeds at an application step. The executable reproduces the masks around MAYBE, which can consume a bit even when a sort test is false. It also reproduces the exceptional judgment for stream 58. These values give x₁≤T(60,986) after substituting the exact number of updates in the bound. The starting accumulator grows from zero at every update, so x₁≥30,418>128. Independently, Loader’s original bootstrap utility reports a tower-height statistic of 30,419. That statistic measures a different feature of the encoding. [Reproduction](accumulator_check.py) · [Upstream bootstrap](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/boot.cc#L8-L25) · [Upstream report](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/README.txt#L85-L89)

Because δ(2)=7 and δ(4)=5,304, monotonicity gives δ²(2)≥5,304. The explicit tower witness now gives δ³(2)≥T(2^5288)>T(60,986)≥x₁.

For n≥32 set z=δ²(n). The tower bound twice gives z≥4n+64. Under the hypothesis H(n)≤2^(z−20), the sum 2·3ⁿ+5H(n)+n+16 is strictly below 2^(z−16). Consequently

> H(n)≤2^(δ²(n)−20) implies D(n,a)<δ³(n) for every 0≤a≤n, n≥32.

In particular even (n+3)·(2δ²(n)+n+3)² is below the permitted syntax budget. A binary syntax tree with L leaves has 2L−1 nodes. A context has at most n+1 entries since extensions consume parser bits. In fact its growth is logarithmic in n. If each individual type, term and context entry has at most δ²(n) unweighted nodes, every scoped index is bounded by the surrounding context length plus the depth within that component. This gives the joint unary-index bound just stated.

## Applying the quantitative syntax bound

The [translation proof](loader-translation.md) closes the required H bound for all n≥128. The following four estimates give the composition.

1. From the selected derivation, retain the unnormalized syntax at each application. A strict rank-h derivation then has a raw witness with fewer than 2ʰ nodes. Conversely the exact locally normalized generator emits the normal form of a raw, well-typed expression by its constructor height, including applications whose operator becomes a lambda. This follows by structural induction in the corresponding normalized context, using type conversion and the generator’s hereditary substitution.
2. Exceptional abstractions admit the virtual-binder translation. For an ordinary result with a proper type, abstract over the real context in the raw subject witness. Its closed inferred type normalizes to a product telescope containing the actual Loader type. The remaining task is to bound the size of a raw representative of that inferred type.
3. Raw type synthesis needs to expose a product at weak head at each application. In ordinary two-sort CoC an expression typed at □ has a rigid kind spine, ★ or products ending in ★. Erase the constructor computation to a simply typed lambda term, retaining an application for every object argument with a dummy base variable and an abstraction for its binder. This makes every weak-head β contraction count in the erasure. An erased s-node typable term admits a Curry typing of order ≤4s+4 by its acyclic principal-type constraint graph. Beckmann’s estimate with tower height equal to degree is explicit. Copying under each full raw substitution increases the node count at most quadratically. Thus F(s)=T(T(s)) bounds one raw inference operation for s≥16. [Beckmann, §2, inequality (2)](https://www.beckmann.pro/PaperFiles/lambda.pdf#page=7)
4. For b retained successful parser iterations, m=2^(5b+8) bounds the raw witness size and number of syntax visits. A strict Church term of raw height at most 5b+40 computes Fᵐ(m). Here b≤bitlength(n) implies 5b+40≤n for n≥128. Hence the raw type has size less than δ(n), and its normalized subject witness is covered by δ²(n). The real telescope and, where needed, the virtual one likewise cover the subject, domains and context. Their combined weighted H(n) is at most 10(δ²(n)+1)², within the allowance 2^(δ²(n)−20).

**Composition.** Since x₁≥30,418, each of x₁,x₂,x₃,x₄ meets the n≥128 cutoff. The general bound now gives xᵢ₊₁<δ³(xᵢ). Using monotonicity and x₁<δ³(2), the successive upper bounds are δ⁶(2), δ⁹(2), δ¹²(2) and **δ¹⁵(2)**. The tower bound makes the sixteenth iterate strictly larger again. This comparison retains the initial accumulator in each call.

Run the finite checks with `python3 -IB loader_checks.py` in this directory. They verify the bootstrap parser and fixed strict-CoC tower witnesses.
