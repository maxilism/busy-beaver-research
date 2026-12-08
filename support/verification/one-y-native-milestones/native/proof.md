# Eight native 1-Y entries reach the short-BM4 radix power

Let $`V=(1,2,2,5,3,4,7,4)`$. Use the published full-block 1-Y cut with indices $`n,n+1,\ldots`$. If $`L_V(n)`$ counts the literal expansions up to the first empty word, then

```math
L_V(n)>F_{\Lambda^\omega}(n)\qquad(n\ge0).
```


Here $`\Lambda`$ is the order type of the generated numerical short-BM4 order. The numerical function on the right is exactly the output of the earlier card game, including its two limit conventions. The native and card games can have different trajectories and move counts. The comparison is a paper proof. The checked arbitrary-copy cover theorem and the published 1-Y termination and prefix lemmas are inputs. [Radix definition and ordinal calibration](../cards/README.md) · [Arbitrary-copy theorem](../components.md#multicover) · [Native prefix visits](../components.md#runs)

## A motif that adds one slot

A **header** $`P`$ starts with 1 and has no further 1. Call it adequate for a numerical function $`f`$ if at every $`x\ge1`$ and entry clock $`t\ge2x+6`$ the run takes strictly more than $`f(x)`$ turns and finishes at a clock at least $`2f(x)+6`$. Use functions on natural numbers with $`f(0)=1`$ and $`f(x)>x`$ at positive inputs. A **motif** $`M`$ starts with 2 and all subsequent entries are at least 3. Say it realizes an operation $`O`$ on these functions when, for every adequate $`(P,f)`$, $`PM`$ is adequate for $`O(f)`$. Concatenation is written without a symbol. In particular $`M_0=(2,5)`$ realizes $`O_1=R`$, the ordinary numerical BM4 diagonal with the empty-digit rule $`x\mapsto f(x)`$. This is the established uniform header theorem. The header $`P=(1,2)`$ is adequate for $`s(x)=x+1`$: it takes exactly $`t+2`$ moves from clock $`t`$. [Uniform base lift and adequacy](../lift/header.md)

For any operation $`O`$ and generated numeric BM4 digit $`a`$, define operations on functions by well-founded recursion:

```math
 K_0^O(f)=f,\quad
 K_{a+1}^O(f)=O(K_a^O(f)),\quad
 K_a^O(f)(x)=K_{a[x]}^O(f)(x)\quad(a\text{ limit}).
```

In the successor clause the predecessor is the crop of a bare final column. In the limit clause $`a[x]`$ is the literal short-BM4 $`x`$-copy cut. The generated digits have the required strict well-order. All functions produced retain zero value 1 and are strictly inflationary on positive inputs if $`O`$ preserves this class. Define

```math
O_{r+1}(f)(x)=K^{O_r}_{B_{x+1}}(f)(x),\qquad r\ge1.
```

The two-column seed $`B_j`$ has one bare column and then $`j`$ arrows back to it. The induction below gives a concrete program for these operations:

```math
M_{r}=M_0(3,4,7)^r\text{ realizes }O_{r+1}.
```

[Totality for proper numerical BM4 steps](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/formalization/Concrete/ZeroYConcrete.lean) · [Numerical seed and FGH](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/NumericFGH.lean)

## What adding two does to an outer forest

Let $`w`$ be a word for a 1-Y forest all of whose columns have top 1, obtained from a unit-top triangle by cuts and prefix crops. Such forests follow the short-BM4 parent copying rule. A bare column has bottom value 1, and an arrow-bearing column has bottom value greater than 1. Write $`w+2`$ for adding 2 to each bottom value. The whole native word takes the form $`PM(w+2)`$. All prefixes used as full words below are legal because they start with the header's 1. [Unit-top forest theorem](../components.md#dyad)

**An arrow-bearing tip.** For every copy count $`k`$,

```math
E_k(PM(w+2))=PM(E_k(w)+2).
```

In row zero all original edges survive the shift because they point to a nearer smaller entry within $`w`$. Each original bare 1 instead becomes a 3 pointing to the initial 2 of $`M`$, with row-one entry 1 and no higher edge. For an originally positive column, the row-one value is unchanged because both endpoints of the bottom edge increased by two. Its original candidate ancestors occur in the same order before the old bare root. If an original row-one parent existed it remains the nearest eligible original ancestor. If that entry was the original top, it equals 1, and every newly available row-one value on the extended ancestor chain is at least 1. It cannot acquire a strictly smaller parent. Consequently all original higher parents, values and tops are unchanged at positive columns: above row one the search again follows these same chains. The only extra edges in the displayed forest run from its translated bare columns to the motif's one 2.

For the positive original tip its first difference-one control edge still lies in layer zero with the same control row and internal endpoint. The original copied blocks therefore reappear. An extra bottom edge on an ordinary copied bare column still targets the exterior 2. For the seam, the copied root supplies its upper part and the old tip supplies the lower part. A bare source root can control only in row zero, since its height must be at least the control row. Its translated root contributes exactly the edge to the 2, which makes the new seam a 3. For a nonbare source root the seam has its original edges and height. The reconstructed values of positive columns above row zero stay fixed, while bottom values increase by two along each bottom parent chain starting at 3. This proves the identity for arbitrary $`P,M`$, and includes $`k=0`$. [Literal terminal copy and reconstruction](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/y1/engine.js)

**A bare tip.** Write $`w=u(1)`$ and $`C=M(u+2)`$. The new terminal 3 points to the initial 2 of the motif, since everything after that 2 is at least 3. The difference is one, and the full copied suffix is $`C`$. Thus

```math
E_k(PM(w+2))=P C^{k+1}.
```

In particular, when $`k\ge1`$ this contains $`P C M`$ as a literal prefix. [Row-zero block copying](../components.md#seeds)

**The slot selector.** Let $`J=(3,4,7)`$ and let $`T_j`$ denote the unit-top triangle with bottom word $`(1,2,4,\ldots,2^j)`$. For all such $`P,M`$,

```math
E_k(PMJ)=PM(T_{k+1}+2).
```

The three appended digits have bottom parent chain $`7\to4\to3\to2`$. The 3 and the 4 have row-one value 1 and top 1. The 7 has row-one value 3 pointing to the 4's row-one value 1, hence row-two value and top 2. There is no supporting row-two ancestor because the 4 has no row-one parent. The tip's pseudo-parent is the 4, so the extracted layer has a $`2\to1`$ control edge at the 4. The upper width-one cut makes tops one, and the lower-layer seam has floor one at the 4. Just as for the uniform $`(2,5)`$ opening, successive seam heights are $`1,2,\ldots,k+1`$, with all live edges going to the preceding column. All reconstructed *positive*-row values equal the original triangle values: seam $`j`$ has value $`2^{j-r}`$ at each $`1\le r\le j`$. Its bottom values satisfy $`v_0=3`$, $`v_j=v_{j-1}+2^{j-1}`$ for $`j\ge1`$, hence $`v_j=2+2^j`$. The argument only uses the motif's unique leading 2 and the two terminal edges. [Width-one seam induction](../lift/header.md#exact-opening-for-every-header)

## The cover argument, including a successor carry

Say $`a`$ is covered by the target forest $`w`$ if the standard increasing column injection sends source edges to same-row ancestry paths and maps the final source column to the final target column when the source is nonempty. The source here is a generated numerical digit encoded in parent coordinates. Target triangles, their expansions and their prefix crops are leftward, nested and unit-top. Prefixes preserve these properties. The source and target need not have identical final heights. [Cover definition](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/ParentGraph.lean)

**Claim.** For any such cover and any fixed motif $`M`$ that realizes $`O`$, if $`P`$ is adequate for $`f`$, then $`PM(w+2)`$ is adequate for $`K_a^O(f)`$. Prove this by well-founded induction on proper source cuts. The conclusion is a statement about *all* permissible argument and entry clocks for each fixed word, and quantifies over the header.

* **Empty digit.** The terminating native run reaches the prefix $`P`$ with its entry clock at least its starting clock. Adequacy of $`P`$ gives the result.
* **Positive, limit digit.** Fix $`x\ge1`$ and an entry clock $`t\ge2x+6`$. The arbitrary-copy cover simulation supplies finitely many fixed-index-one preparation steps with prefix crops, followed by an aligned $`x`$ cut and a crop covering $`a[x]`$. Its fixed-one termination premise holds on the undecorated unit-top forest by the 1-Y termination and forest correspondence. At positive tips the $`+2`$ identity executes every target step up to crop. A smaller index supplies a prefix of the current larger-index expansion. The actual terminating 1-Y run visits each required native prefix, in order. In any bare preparation the crop is also available as the original-copy prefix of $`P C^{k+1}`$. Thus the induction hypothesis can be invoked on a fixed target covering $`a[x]`$, at the same logical argument $`x`$ and a physical clock at least $`2x+6`$. [Preparation and arbitrary-copy theorem](../components.md#multicover) · [Prefix-visitation lemma](../components.md#runs)
* **Successor digit.** Its source consists of the predecessor $`a'`$ followed by one bare column. Truncate the original target at the last image of $`a'`$ to obtain $`w_0`$ covering $`a'`$. If $`a'`$ is empty take $`w_0`$ empty. This is a *proper* prefix because the last source column maps to the last target column. Follow the native run until its first bare outer tip. Until that time every cut is a positive outer cut with index at least one. It keeps the stem and adds at least one column. Hence it preserves $`w_0`$ and has at least one column after $`w_0`$ at every such step. There must be a first bare event, since otherwise these exact positive steps would give an infinite native run. At that event write the current unshifted forest as $`u(1)`$, with $`w_0`$ a prefix of $`u`$, and let $`C=M(u+2)`$. The physical cut gives $`P C^{k+1}`$ with $`k\ge1`$.

  For this **fixed** $`C`$ the word $`P C`$ is adequate for $`K_{a'}^O(f)`$ at every argument. From any adequate start it reaches $`PM(w_0+2)`$ as a prefix, and induction on $`a'`$ applies there. The header $`P C`$ still has just one 1. Therefore $`P C M`$ is adequate for $`O(K_{a'}^O(f))`$ by the uniform defining property of $`M`$. It is an actual prefix of $`P C^{k+1}`$, so the current native run reaches it with sufficient clock. This proves the desired strict duration and exit budget at the original argument. The choice of $`u`$ may depend on that argument and original entry clock. Uniform adequacy of the resulting fixed word $`P C`$ is available before the operation $`O`$ is applied. This is the step that produces a full lower-slot evaluation in a radix carry.

At a buffered input $`x`$, the selector from $`PMJ`$ yields $`PM(T_{t+1}+2)`$ with $`t\ge x`$. Its prefix $`PM(T_{x+1}+2)`$ is reached at a sufficient clock. Embed the two columns of $`B_{x+1}`$ into $`T_{x+1}`$ at positions $`x`$ and $`x+1`$. All $`x+1`$ required edges are immediate parents. The claim proves that $`MJ`$ realizes $`f\mapsto(x\mapsto K^O_{B_{x+1}}(f)(x))`$. Thus adjoining the same three symbols to a motif adds one entire slot. It also preserves that motif's unique leading 2.

## Identification with the earlier numerical radix, and its raw clock

Let the formal card evaluator use an arbitrary base map $`f`$ at a card whose slots are all empty. With any higher digit $`a`$ fixed, evaluating a lower-slot suffix agrees with the evaluation of the suffix using base $`g_a(x)`$ equal to the evaluation of $`(a,0,\dots,0)`$ at $`x`$. This follows by induction on the lower suffix: a positive cut and a carry within it leave the higher digit fixed, a last-slot successor runs $`x+1`$ consecutive copies with the identical higher digit, and exhaustion returns $`g_a(x)`$. Consequently $`g_0=f`$. A bare high digit crops to $`a'`$ and seeds a lower $`B_{x+1}`$, so $`g_{a'+1}=O_r(g_{a'})`$. A positive high digit uses $`g_a(x)=g_{a[x]}(x)`$. Here $`O_r`$ is the diagonal for $`r`$ lower slots. These are exactly the $`K^{O_r}`$ equations. One slot gives $`R(f)`$. By induction $`O_{n+1}(s)(n)`$ is the actual card output $`F_{\Lambda^\omega}(n)`$ at input $`n`$, with $`(\Lambda^\omega)[n]=\Lambda^{n+1}`$. This identifies the numerical functions under the written sequences, in addition to the ordinal ranks. [Original card rules and hierarchy](../cards/README.md)

The native seed is $`V=P M_0 J(4)`$. Its final 4 points to the 3 at the start of $`J`$ with difference one. Its cut at $`n`$ yields $`P M_0 J^{n+1}=P M_{n+1}`$. For $`n\ge1`$ put $`Q=P M_n`$. At clock $`n+1`$ the rightmost $`J`$ opens to give $`Q(T_{n+2}+2)`$. There are $`n+3`$ extra columns. The next cut is positive at clock $`n+2`$, so it keeps the first $`n+2`$ extra columns and appends at least $`n+2`$ more. A move shortens the word by at most one. When the native run reaches the literal prefix $`Q`$, its clock is therefore at least $`n+3+2n+4=3n+7\ge2n+6`$. Since $`M_n`$ realizes $`O_{n+1}`$, the remaining duration alone is strictly above $`O_{n+1}(s)(n)`$. At $`n=0`$ the target is 1 and the eight-entry seed already needs at least eight moves. This completes the same-input proof.

Run `node check.cjs` here. The full-block evaluator passed 16,512 positive and 384 bare shift tests on 704 outer words with six header/motif pairs, 96 slot openings including 4,896 seam entries, and all first moves and startup checks through input 26. These bounded tests check conventions and arithmetic. The statements for arbitrary indices use the arguments above. This result supplies no binary state count or historical priority claim. [Reproducer](check.cjs)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
