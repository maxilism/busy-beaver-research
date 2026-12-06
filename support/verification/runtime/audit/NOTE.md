# Slower routes to the same tape

**maxilism** · Original contributions: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

A million steps can demonstrate a delay. They cannot demonstrate that the delay persists to halt. The question here is whether a change to a binary Turing machine preserves its tape and position every time it completes a short piece of work. If so, comparing those pieces also compares the two *first* halting times, provided the original machine halts.

We use three particular blank-start machines, not the maximum over a state count. The originals are roromachine14 and Gemini (19 states), and hzyhhzy and GPT (20 and 21 states), as credited by [Champions, revision 12384](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=12384). The hzyhhzy tables also appear in the author's [20-state](https://github.com/hzyhhzy/busy-beaver-results/tree/e003bff313bb43732f23c32fc07896c8fc6106b6/bb20) and [21-state](https://github.com/hzyhhzy/busy-beaver-results/tree/e003bff313bb43732f23c32fc07896c8fc6106b6/bb21) analyses. We test the previously proposed W13 aligned 19-state and 20-state variants and the H1 variant of the 21-state table. `machines.py` specifies all six exactly. Coordinates increase to the right, start at zero in A, and refer to the original labels without reflection. Entry into Z writes and moves once. There is no step out of Z.

| States | Last compared prefix, original | Variant | Excess | Common head and state | Ones |
|---|---:|---:|---:|---|---:|
|19|1,000,000|1,000,058|58|−1770, M|2473|
|20|1,000,001|1,002,153|2152|373, L|356|
|21|1,000,000|1,001,854|1854|2, F|324|

These are full-tape comparisons, not just counts. The last 20-state prefix ends at a two-bit block boundary. Here is what justifies extrapolating the differences.

**19 states.** Five substitutions work in small windows. The issue is why the necessary neighbors are present when the head arrives. A finite invariant stores nine bits centered at the head and the set of five-bit words allowed anywhere in each half-tape. On a move right, the newly written bit joins the left half. The next unseen bit on the right must extend the four known right bits to one of the allowed five-bit words. The mirror argument applies on a move left. Starting at blank, this test closes with 1,730 possible centered windows. All satisfy the five required guards. Checking both short routes on each window now proves synchronization for the entire run. This is a halting *transfer*, not a proof that the original blank run halts.

**20 states.** The forest proof starts after 209 steps in the original, 231 in the variant. Each subsequent piece operates on one pair of cells. Treating all exits as equivalent would be incorrect: on pair `11` in T the original exits in A but the variant exits in T. The role called F (binary state T) in the author's forest analysis only inspects the next spare or blank pair, never `11`. We use the domain of the author's scan algorithm, not the set of cases observed in the prefix. On that domain the output, head and next state always agree. The costs never decrease. Here both blank halting and the domain restriction have an external mathematical source, the 20-state forest argument. They do not follow from replaying small forests.

**21 states.** There is just one route into H, and that route writes 1 on the right neighbor. On H1 the original passes through K and reaches F two cells right. The altered H1 passes through E, C and D, then reaches exactly the same F. Both leave `10` in the two cells visited. Every H1 visit therefore adds exactly two moves. The author's separate termination argument runs the forest to exhaustion, consumes a restart marker, runs a second finite forest and then halts. Our comparison itself does not need that argument.

In each case where blank halting is established, the terminal tape is identical in absolute coordinates, all ones included. The final difference is at least the excess in the corresponding row. Run `python3 -IB support/verification/runtime/verify.py check audit --cache <DIR>` with Python 3 for the literal replays and the finite checks. `AUDIT.md` distinguishes mathematical dependencies from what the program checks. (Blank halting of the literal 19-state reference is proved separately in [`../reference19/NOTE.md`](../reference19/NOTE.md).)
