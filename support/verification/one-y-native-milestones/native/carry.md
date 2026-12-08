# Independent review of the native radix carry

For the eight-entry word $`S=(1,2,2,5,3,4,7,4)`$, the increasing-clock 1-Y duration satisfies

```math
L_S(n)>F_{\Lambda^\omega}(n)\qquad(n\ge0)
```


under the exact fundamental sequences of the generated short-BM4 radix-card game. The comparison is pointwise with that game's **final bead count**. The argument does not compare the two games' durations. The all-input result is a paper proof using the published 1-Y termination and the checked multi-copy ancestry lemma. [Radix hierarchy and clock conventions](../cards/README.md) · [Lean ancestry theorem](../components.md#multicover)

## Identifying the numerical function

Let $`V_d(b;f)(x)`$ evaluate a card of $`d`$ digits at $`x`$, with all-zero rule $`f`$ and the radix game's other rules. Write $`D_d(f)(x)=V_d((B_{x+1},0^{d-1});f)(x)`$ for $`d\ge1`$. Thus $`D_1=R`$, the ordinary short-BM4 diagonal relative to $`f`$. For an operation $`O`$ on functions, put

```math
K^O_0(f)=f,\qquad K^O_{a+1}(f)=O(K^O_a(f)),\qquad
K^O_a(f)(x)=K^O_{a[x]}(f)(x)\quad(a\text{ limit}).
```


For fixed high digits $`a`$ and variable lower digits $`b`$ of width $`d`$, one has

```math
V_{m+d}((a,b);f)(x)=V_d(b;g)(x),\qquad
g(u)=V_{m+d}((a,0^d);f)(u).
```


Induct on the lower tuple. At zero this is the definition of $`g`$. A positive limit cut or a carry within the lower tuple reduces its rank with the high prefix unchanged. At a units successor the smaller tuple is evaluated $`x+1`$ times, each time at the previous evaluation's result. The induction hypothesis holds at each of these new arguments. The card evaluators on the left were already total by their lexicographic rank proof, so defining $`g`$ here is legitimate.

In particular $`V_{d+1}((a,0^d);f)=K^{D_d}_a(f)`$. For a successor in the high slot the carry goes to $`(a',B_{x+1},0^{d-1})`$. The frozen-prefix identity makes its evaluation $`D_d(K^{D_d}_{a'}(f))(x)`$. Zero and limit are exactly the other two $`K`$ clauses. Thus

```math
D_{d+1}(f)(x)=K^{D_d}_{B_{x+1}}(f)(x).
```


The $`n`$-blank opening of the radix game has endpoint $`D_{n+1}(x\mapsto x+1)(n)`$. This establishes the numerical convention independently of ordinal labels.

## The two-copy prefix implements a carry

A header $`P`$ starts with its only 1. All further entries are at least 2. A motif $`M`$ starts with its only 2 and all further entries are at least 3. Say that $`P`$ pays for $`f`$ if a start at every $`t\ge2x+6`$, $`x\ge1`$, takes more than $`f(x)`$ turns and leaves clock at least $`2f(x)+6`$. A motif realizes $`O`$ if adjoining $`M`$ to *any* such header for $`f`$ pays for $`O(f)`$. For a unit-top forest word $`w`$, put $`C_M(w)=M(w+2)`$, increasing every entry of $`w`$ by two.

The positive cut commutes with this translation. Original nonbare bottom parents are still the same, since a nearer smaller entry already occurs in $`w`$. Each original bare 1 becomes a 3 with its parent the motif's 2. That 2 has first difference 1 to the header's unique 1. A newly attached 3 also has first difference 1. When an old positive column has a row-one parent it is reached before the old bottom ancestor chain ends. If it previously had no row-one parent its row-one value, when defined, is its old top 1. The new values 1 cannot become a smaller parent. Higher rows then retain the old restricted chains. Nonbare tips still make their difference-one cut in layer zero. Every copy of a translated bare keeps its pointer to the exterior motif's 2, including a bare-root seam, while ordinary edges and the nonbare seams use the original block translations. This reconstructs $`P C_M(E_k(w))`$. A terminal bare 1 instead gives a 3, whose nearest smaller predecessor is the motif's initial 2. Hence cutting $`P C_M(w'1)`$ gives $`P C_M(w')^{k+1}`$ exactly. [Parent and seam laws](../components.md#dyad) · [Published literal evaluator](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/y1/engine.js)

Suppose a generated source digit $`a`$ is covered by the outer pointer forest of $`w`$, cropped at the final source image if necessary. Uniformly in $`P`$, the header $`P C_M(w)`$ pays for $`K^O_a(f)`$ when $`M`$ realizes $`O`$. Induct on the source digit rank, allowing every canonical target with the requisite cover and every entering input and clock.

* For zero, visit the original prefix $`P`$ and use its payment.
* For a nonbare source, successively prepare the positive target, preserving the cover, until rows and root images align. Each preparation is its stem plus first seam, hence is a prefix of the actual positive-clock cut and is reached on the finite native run. At alignment use the checked arbitrary-index cover at simulated index $`x`$. Its cropped target is a prefix of the actual cut at clock $`t\ge x`$, so the smaller source digit pays by induction.
* For a bare source, first align the target to a bare tip. While its tip is positive, visit its stem plus first seam as above. All earlier columns remain, and the *bare* source tip has no outgoing edges to recheck at the replacement seam. The old cover map therefore survives. Every preparation costs a native move, so finiteness forces a bare target. Let $`w'`$ denote that target's stem, and put $`C=C_M(w')`$. A prefix of this stem covers the predecessor $`a'`$. By induction, visiting the corresponding prefix if needed, the fixed header $`PC`$ pays for $`K^O_{a'}(f)`$ **at every future input**. Independently the actual bare cut at the current clock produces $`PC^{t+1}`$. Since $`C`$ begins with $`M`$ and $`t\ge1`$, it contains $`PCM`$ as a literal prefix. On visiting it, the realization property of $`M`$ on the now adequate header $`PC`$ supplies $`O(K^O_{a'}(f))`$, precisely the radix carry. This case uses only the first complete copy and the beginning of the second.

All visits are to literal word prefixes. Legal 1-Y termination and stem preservation ensure those visits regardless of intermediate forms. The induction in the bare case applies to a fixed target independently of its construction on this particular run. Without that uniform quantifier, the conclusion about the *function* carried by $`PC`$ would be unjustified. [Control preparation](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/CoverPreparation.lean) · [Prefix visitation](../components.md#runs)

## Adding a place and funding the first input

Let $`J=(3,4,7)`$. From $`PMJ`$ at any clock $`t`$ the first cut gives $`P C_M(T_{t+1})`$, where the triangle word is $`T_h=(1,2,4,\ldots,2^h)`$. The new 3 points to the motif's 2 and has first difference 1. The new 4 points to that 3 and its first difference is also 1. The 7 points to the 4 with difference 3. In row one the tip points to the 4 with difference 2. Consequently their tops are 2 and 1, respectively, and the upper pseudo-parent of the tip is the 4. The layer-one, row-zero cut has width one. Each new column in the lower copy has its live parents at the preceding column, gaining one in height per copy, with top 1. Relative to the previously established $`(2,5)`$ ramp the bottom baseline increases by 2: the root column's base is 4 and row one value 1. Its subsequent values are $`2+2^{b+1}`$ after $`b`$ copies. [Underlying lower-copy recurrence](../lift/header.md)

At a paid clock the prefix $`P C_M(T_{x+1})`$ is available. The two columns of the seed $`B_{x+1}`$ map to indices $`x,x+1`$ in that triangle, whose last column points to $`x`$ in all $`x+1`$ required rows. The previous induction therefore proves that appending $`J`$ to a motif for $`D_d`$ gives a motif for $`D_{d+1}`$. The established motif $`(2,5)`$ realizes $`D_1`$. It follows that $`M_n=(2,5)J^n`$ realizes $`D_{n+1}`$ for all $`n`$.

Start with $`P=(1,2)`$, which pays for successor. The terminal 4 of $`S=P(2,5)J4`$ points to the unique 3 of $`J`$ and copies exactly $`J`$. After the first turn the word is $`PM_{n+1}`$ at clock $`n+1`$. Its next cut gives $`PM_n`$ followed by $`n+3`$ positive triangle entries. The next positive-tip cut retains $`n+2`$ of these and appends at least $`n+2`$ more because the span is positive. When $`PM_n`$ is visited its clock is at least $`n+3+2n+4\ge2n+6`$. This funds the precise input $`n`$. At zero, the pinned $`B_1`$ cut at zero, followed by a bare crop and the single empty-digit evaluation, gives score 1. The nonempty eight-entry seed takes at least eight turns.

Run `node check-carry.cjs` in this directory. On 160 distinct outer words from dyadic triangles the full-block evaluator confirmed 4,077 positive commutations and 243 bare-tip copy equations, including the two-copy prefix whenever present. Another 90 launches cover heterogeneous headers and motifs. All 17 tested raw clocks reached the predicted prefix-length reserve. The checks test the geometry. The uniform native comparison and frozen-prefix identities above are paper proofs. [Reproducible checks](check-carry.cjs)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
