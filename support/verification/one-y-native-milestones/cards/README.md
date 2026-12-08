# A card game with the short-BM4 radix

Start with one opening tile and $`n`$ beads. The game puts a short-BM4 forest in each slot of a card. Under the explicit fundamental sequences below, the final bead count is exactly $`F_{\Lambda^\omega}(n)`$, where $`\Lambda`$ is the order type of the standard generated short-BM4 order. The number of turns strictly exceeds this count at every natural input. The game uses the same successor and BM4 expansion conventions as the pinned numerical hierarchy. The proof below covers every finite slot count. [Play](play.py) · [Pinned numerical hierarchy](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/NumericFGH.lean)

## Rules

A **slot** holds a forest. An empty slot has no columns. A **bare column** exists and contains no arrows. Every other column lists its arrows to earlier columns, from bottom to top. Denote by $`B_h`$ the two columns consisting of a bare column and a column with $`h`$ arrows to it. A card is a row of slots. Place cards on a stack and always play the top card. Use the current number of beads $`x`$ for each copy count.

| Position | One turn |
|---|---|
| Opening tile | Replace it with one card holding $`B_{x+1}`$ followed by $`x`$ empty slots. |
| All slots on the top card empty | Discard the card and add one bead. |
| Rightmost nonempty slot ends in an arrow-bearing column | Make the ordinary short-BM4 cut at $`x`$ in that slot. |
| Rightmost nonempty slot ends in a bare column | Delete that column. If there is a slot immediately to its right, put $`B_{x+1}`$ there. Otherwise replace the card with $`x+1`$ copies of the cropped card. |

Stop when the stack is empty. Every listed operation counts as one turn, including the opening and final discard. The bead counter advances when a card empties. Elapsed turns are counted separately. Only $`n`$ beads and one fixed tile are given as input. The tile creates $`n+1`$ slots, two columns and $`n+1`$ arrows on the first turn.

The ordinary cut can itself be drawn with one clipping and pasting operation. Draw each column as arrows from bottom to top followed by its closing bar. Erase the last bar and its highest arrow, which points to some bar $`c`$. Let $`h`$ be the remaining number of arrows at the open right edge. In the column ending at $`c`$, cut after its first $`h`$ arrows, or immediately before its bar if it is shorter. Add $`x`$ fresh copies of the suffix from this cut to the open right edge. Internal arrows follow their targets into the same copy, and exterior targets keep their identities. Erase any trailing arrows after the final bar. All clipping is confined to the active slot. [Copy law and worked example](../drawing/design.md) · [Coordinate specification](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/ParentBMS.lean)

At zero beads the opening yields $`B_1`$. Its cut at zero gives a single bare column. The next move deletes it and produces one empty card. The last move discards the card and adds a bead. The final score is 1 after four turns. For an example of a carry, start with a two-slot card containing a single bare column in its first slot and nothing in its second. At $`x`$ beads the next card has an empty first slot and $`B_{x+1}`$ in the second. The rest of this card computes the ordinary pinned BM4 diagonal on $`x`$.

## Why the ordinal index is a power of the genuine BM4 limit

Let $`G`$ be the standard generated, row-trimmed, numerical short-BM4 arrays with their strict descent order. The pinned concrete theorem proves this order is a well-order and gives global well-foundedness of proper numerical expansion. Parent-forest encoding preserves the last-column kind and every expansion, including index zero. Every forest digit reached here is an encoding of a generated array: opening and carries introduce standard seeds, and all other updates apply ordinary expansions. This avoids assigning ordinal meanings to arbitrary pathological arrow diagrams. In what follows $`|A|`$ is the rank of a generated digit and $`\Lambda=\operatorname{otp}(G)`$. [Concrete well-ordering](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/formalization/Concrete/ZeroYConcrete.lean) · [Order and finite descent agree](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/formalization/ZeroY/BMS/PaddedDescent.lean) · [Numerical-to-parent equivalence](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/NumericFGH.lean)

Every member of $`G`$ is reached by finite expansion from some $`B_h`$. For $`h\ge1`$, the index-one cut of $`B_{h+1}`$ is $`B_h`$ by the seam formula. Thus $`B_{x+1}`$ form an increasing cofinal sequence, precisely the one selected in the published $`F_\Lambda`$. The empty forest is zero. If a digit ends in a bare column every expansion gives its crop, making the crop its immediate predecessor: every strictly smaller element lies below some first expansion on a descent path. For an arrow-bearing tip, each successive $`E_k(A)`$ appends a nonempty block to the previous result. Repeated zero cuts remove the appended columns, so the sequence is strictly increasing in the generated order. Again, every proper descendant's path begins with one of these expansions. This proves cofinality and justifies using $`E_k(A)`$ as the fundamental sequence at this limit. [Generation from finite seeds](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/vendor/bms/YesMetaZFC/BMS/Generation.lean) · [Seed cut and positive indices](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/vendor/bms/YesMetaZFC/BMS/ExpansionOrder.lean)

A card with $`m`$ slots names the lexicographic product $`G^m`$ with the first slot most significant. Its order type is $`\Lambda^m`$. Leading empty slots leave the value unchanged. Writing $`a_i`$ for the ordinal of the digit $`i`$ slots from the right, the value is

```math
\Lambda^{m-1}a_{m-1}+\cdots+\Lambda a_1+a_0.
```


Suppose the active digit is $`i`$ slots from the right. An arrow-bearing limit digit is replaced by its ordinary BM4 approximant at the current argument, leaving all trailing slots empty. If the active digit is a successor and $`i>0`$, write its value as $`a+1`$. With higher digits contributing $`P`$, the card's value has fundamental sequence

```math
(P+\Lambda^i(a+1))[x]=P+\Lambda^i a+\Lambda^{i-1}|B_{x+1}|.
```


These sequences are cofinal by continuity of left ordinal multiplication and cofinality of the seeds. When $`i=0`$ the crop is an actual successor predecessor. Each new card is strictly smaller than the card it replaces, even when a carry fills a later slot. Well-founded induction proves termination for any entering bead count. For a successor, the finitely many smaller jobs terminate in sequence, using each returned bead count as the next input.

Use $`F_0(x)=x+1`$, $`F_{\beta+1}(x)=F_\beta^{\,x+1}(x)`$ and $`F_\lambda(x)=F_{\lambda[x]}(x)`$ with these digit sequences. At the upper limits use $`(\Lambda^\omega)[x]=\Lambda^{x+1}`$ and $`(\Lambda^{j+1})[x]=\Lambda^j |B_{x+1}|`$. When $`j=0`$ this recovers the pinned $`F_\Lambda`$. Induct on the card's rank. An empty card raises the score by one. A successor runs $`x+1`$ copies of the predecessor in sequence with the updated score. A limit makes one transfer to its designated fundamental-sequence term. The opening card is exactly the result of the two upper-limit evaluations at the original $`n`$. Therefore the endpoint is $`F_{\Lambda^\omega}(n)`$. The two mathematical limit clauses are covered by the single physical opening turn, and the number of turns is counted by the actual rules.

If the final bead count is $`y`$, exactly $`y-n`$ turns discarded empty cards. Before the first such turn the rightmost live slot must have visited all $`n+1`$ positions. It begins in position 1. A cut on a positive tip in a generated forest retains at least one earlier column. An interior bare deletion fills the next slot with a nonempty seed, so it moves the rightmost live slot by at most one position. A fully empty card can only appear through the rightmost position. This takes at least $`n`$ carry turns. The opening adds another non-scoring turn. Hence the number of turns is at least $`y-n+n+1=y+1`$. No output loop or extra waiting step is needed.

## How far above the earlier result

The one-row forests already contain all hereditary Cantor normal forms below $`\varepsilon_0`$. Represent a sum by its ordered forest of exponent trees. Write its nodes in preorder, using a bare column at every top-level node and one pointer to its immediate parent at every other node. A successor adds a bare root. At a limit the last leaf is attached to its parent, and the ordinary one-row cut removes that leaf and makes $`x`$ additional copies starting at its parent. This is exactly $`(\rho+\omega^{\beta+1})[x]=\rho+\omega^\beta(x+1)`$ and, at a limit exponent, recursive descent to its final child. The cuts of $`B_2`$ produce all single chains $`T_k`$ with $`T_0=1`$ and $`T_{k+1}=\omega^{T_k}`$. Their supremum is $`\varepsilon_0`$. Every smaller Cantor form is reachable from some such chain by choosing successive cofinal approximants, or a predecessor. Distinct ordered trees have distinct parent forests. This proves $`\varepsilon_0\le\Lambda`$ inside the same generated notation. Consequently $`\Lambda+\varepsilon_0\cdot\omega\le\Lambda\cdot\omega<\Lambda^\omega`$. [Earlier five-entry bound and conventions](../higher/five-entries.md)

This is a strict comparison of ordinal indices. The precise numerical theorem is the all-input endpoint and move bound for the stated radix fundamental sequences. A pointwise inequality against the runtime of the earlier five-entry 1-Y seed would be a separate comparison. This game uses the established BM4 clipping operation with a new rule for finite rows of slots. It is an explicit composition of a known notation, and priority for the presentation is unexamined.

Run `python3 -IB play.py 0` here for a full game, or `python3 -IB play.py 2 --turns 4` for the opening of a larger one. `python3 -IB check.py` checks 80 literal forest cuts against an independent arrow-and-bar implementation, 172 complete card computations against a recursive reference including their exact move counts, and seven opening traces. Another 138 cases exceeded the reference's explicit work cap. These finite checks test the transcription. The all-input result uses the proof above. [Checker](check.py)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
