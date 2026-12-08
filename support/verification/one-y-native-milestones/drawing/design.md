# A three-token copying game with the four-entry 1-Y runtime

Write a hatch, an arrow pointing to that hatch, and an arrow pointing to the first arrow. This is the fixed starting position. There are three kinds of tokens in the game. They are hatches, arrows and bars. Every arrow points to a particular earlier token. The clock starts at any natural number $`n`$. Take one turn at the current clock $`k`$, then increase it by one. The empty board ends the game.

**Copying.** Make a fresh copy of every token in the selected interval. A copied arrow follows its target into the same copy if the target lies in the interval. Otherwise it still points to the original target. Each of the $`k`$ copies is made from the original interval.

| Rightmost token | One turn |
| --- | --- |
| Arrow | Erase the arrow. Starting at its target, copy the entire remaining suffix $`k`$ additional times at the right edge. Include the target token itself. |
| Hatch | Replace it by one bare bar, followed by $`k`$ more bars. Before the $`i`$-th added bar draw $`i`$ arrows, all pointing to the immediately preceding bar. |
| Bar | Erase the bar. If the preceding token is an arrow to a bar, perform the cut below. Otherwise the turn is over. |

**The cut.** Erase that last arrow and remember its target bar $`c`$. Count the remaining consecutive arrows to bars at the right edge, say $`h`$. Immediately before $`c`$ is its own run of arrows to bars. Mark the spot after the first $`h`$ of them, or just before $`c`$ if the run is shorter. Copy the suffix from that spot to the open right edge $`k`$ additional times. Erase all remaining trailing arrows to bars. This completes the turn.

The distinction “to a bar” matters. An arrow on a waiting hatch can stand immediately left of the last bare bar of a computation. Erasing that bar exposes the waiting arrow for the next turn. [Executable rules](simple_game.py)

## Playing from the fixed seed

For the display only, $`Ha^j`$ means a hatch followed by $`j`$ arrows pointing to that particular hatch. A superscript on a parenthesized group copies the group with a fresh hatch in each instance. Let $`q`$ point to the arrow $`a`$ in the starting position. At initial clock 2 the sequence begins

| Clock | Board before the turn |
| --- | --- |
| 2 | $`Haq`$ |
| 3 | $`Ha^3`$ |
| 4 | $`(Ha^2)^4`$ |
| 5 | $`(Ha^2)^3(Ha)^5`$ |
| 6 | $`(Ha^2)^3(Ha)^4H^6`$ |
| 7 | $`(Ha^2)^3(Ha)^4H^5T_6`$ |

$`T_6`$ here displays the seven bars made by the hatch at clock 6. With just a hatch at clock 1, the entire game takes five turns. It makes two bars with one arrow between them. At clock 2 the cut produces three bare bars, and the next three turns remove them. Run the following in this directory to print the first three turns from the fixed seed. An arrow’s number is the position of its target token, starting at one.

```sh
python3 -IB simple_game.py --clock 2 --moves 3
```

## A cut where both kinds of pointer matter

Name bars $`A,B,C,D,E`$ in reading order and use lowercase $`a,b,c,d,e`$ for arrows pointing to them. In this display `|C` is a single named bar. The five-column position below arises from the hatch triangle $`T_3`$ by short forest cuts of indices 2 and 1. At index 2 its cut is

```text
|A a|B bb|C cc|D dc|E
|A a|B b [ b|C cc|D d ]             erase |E and c, mark after one b
|A a|B bb|C cc|D db|C′ c′c′|D′ d′b|C″ c″c″|D″
```

The square brackets mark the original suffix. Its initial $`b`$ always points to the original $`B`$, outside the cut. The two $`c`$'s and final $`d`$ point to bars carried by the suffix. The last $`d''`$ after the second copy is trimmed. In zero-based addresses the four appended columns are $`(3,1),(4,4),(5,1),(6,6)`$. At each join the lower arrows of the old tip meet the upper arrows of the copied root by concatenation.

## Proof of exact runtime

Interpret a reference forest by writing each column's parents, in increasing row order, as arrows followed by one bar. Interpret a waiting $`S_j`$ as $`Ha^j`$ and the initial $`U`$ as $`Haq`$. Concatenate all these encodings. Two boards agree up to renaming when corresponding tokens have the same kind and their arrows target corresponding tokens.

1. **Initial and waiting positions.** Popping $`q`$ copies the singleton suffix $`a`$ exactly $`k`$ times. Its target $`H`$ lies outside that suffix, giving $`Ha^{k+1}`$. Popping the rightmost $`a`$ of $`Ha^{j+1}`$ selects the whole remainder of that card. The original and $`k`$ fresh copies independently encode $`S_j`$, with the prior cards untouched. Popping $`H`$ constructs exactly the reference triangle $`T_k`$, including one bare bar at $`k=0`$.
2. **Positive-height forest tip.** Let $`x`$ be the index of the last bar, $`c<x`$ its last parent, $`h`$ the number of lower parents, and $`w=x-c`$. After erasing the bar and the final arrow, the selected suffix consists of the original column $`c`$ above its first $`h`$ arrows, **including its bar**, then the complete columns $`c+1,…,x-1`$, then the lower $`h`$ arrows of $`x`$. It contains precisely the bars $`c,…,x-1`$. Thus a pointer copied in copy $`b`$ (numbered from 1) keeps an original target $`p<c`$ and sends every $`p\ge c`$ to bar $`p+bw`$. This includes equality $`p=c`$. The upper piece of column $`c`$ itself points strictly left of $`c`$.
3. **Reading the joins.** The first completed column of copy $`b`$ has the lower $`h`$ arrows of $`x`$ from the preceding piece, followed by the upper arrows of $`c`$ from the new one. Those lower arrows therefore have offset $`(b-1)w`$ on targets at least $`c`$, and the upper arrows retain all their original targets. Every other completed column in this copy is an ordinary column with offset $`bw`$. Trimming the last piece removes exactly the extra lower $`h`$ arrows. These are the published short-BM4 equations for every column. This derivation also covers $`w=1`$, $`h=0`$, and a root with fewer than $`h`$ arrows. When $`k=0`$, trimming removes the old last column. A bare last bar is simply removed. All bar scans stop at launch arrows, so erasing a singleton forest costs exactly one turn in a mixed board. [Pinned parent equations](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/ParentBMS.lean#L17-L38)
4. **Whole run.** Induction on the number of turns now relates the boards at the identical clock after every move. Every nonempty reference job has a nonempty encoding and the empty stack encodes to the empty board. Consequently the two first-empty times agree exactly. This proof works for every natural starting clock and every individual forest with strictly backward parents. Only forests reached from the specified seed are needed for the 1-Y conclusion. The bound from the four-entry theorem transfers with the identical hierarchy and move-count convention, for every natural input. In symbols, $`L(n)=\mathrm{fourMoves}(n)>F_{\Lambda+\omega}(n)`$, where $`(\Lambda+\omega)[n]=\Lambda+n+1`$. [Reference game](../forest-game/README.md) · [Statement with all natural inputs](../components.md#final) · [Build and verification status](../README.md)

## Scope and evidence

The three-token presentation eliminates the integer stage labels, the two separate launch expansions, the numeric relocation of parents, and the special action on each copy's first column. It still uses a triangular hatch and graphical copying with shared exterior targets. The hand proof above transfers the four-entry 1-Y runtime theorem. The separate graphical correspondence is currently a paper proof. The underlying four-entry 1-Y seed, its clock, and the BM4 copying semantics have published precedents. Priority for the token presentation is open. [Historical sources](../background/history.md) · [Formal forest correspondence](../components.md#dyad)

The executable agreed with the reference on every nonempty backward-parent forest with at most five columns and at most two arrows per column, for indices 0 through 3. That gives 6,031 distinct forests and 24,124 moves. Another 310 turns from pure and mixed launch stacks agreed token by token, including pointer destinations. The independent review covers the final bare bar next to a waiting launch arrow, targets at the cut bar, and a position in an actual seed run with an internal and an external pointer in the same column. [Independent review](review.md) · [Executable checks](check.py)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
