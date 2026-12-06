# A running-time comparison for the 20-state forest machine

maxilism · CC BY 4.0 for original material

Let R be hzyhhzy's 20-state binary table in [Champions, revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384). In the same labels, let C change C0 to `0RD`, N0 to `1RS`, R0 to `0LA`, R1 to `1RT` and T1 to `1RR`. Both start in A at cell 0 on the two-way blank tape. The table constants in `pair20.py` fix all 40 actions in each machine.

**Claim.** Using the published block-domain and termination proof for R, C first halts on exactly the same tape, at the same head position, **at least 2,152 steps later**. The block check below is independent of ordinal conventions. It does use a result about which blocks occur. An arbitrary supplied tape need not satisfy it.

**Published input.** [hzyhhzy, 20-state construction, §§1–2, pinned commit](https://github.com/hzyhhzy/busy-beaver-results/blob/e003bff313bb43732f23c32fc07896c8fc6106b6/bb20/README.zh-CN.md) gives the forest encoding, scan table and descent to halt. Its initial forest has depths `0123445`, width 9, pair origin −10, state M and head 3 after 209 steps. The eight roles S,P,B,R,K,A,F,T in the source correspond respectively to literal states M,N,L,D,F,A,T,E. Section 1 follows both copying and deletion, including the fused end-of-copy match and the last two isolated roots. In those cases the scans still use entries of its table. In particular the copy reader K reads a processed opening or closing symbol. On a deletion it sees the first processed opening or the empty separator at halt. It does not read 10. The scan role F reads a spare pair or blank after P has reached its separator or fresh blank. It does not read 11. [English outline](https://github.com/hzyhhzy/busy-beaver-results/blob/e003bff313bb43732f23c32fc07896c8fc6106b6/bb20/README.md).

**Matched blocks.** Write a pair's bits as the binary number 0,1,2,3. Slots 0 and 1 denote the left and right cells of the pair. Here is the full domain used from that forest through halt, including the writing halt at F on pair 00.

|Literal state|Slot|Pair values|
|---|---:|---|
|M|1|0,1,2,3|
|N|0|0,1,2,3|
|L|1|0,1,2,3|
|D|1|1,2,3|
|F|0|0,1,3|
|A|0|0,1,2,3|
|T|0|0,2|
|E|1|1,2,3|

For each row and permitted pair value, step both literal machines until the head first leaves these two cells or enters Z. Only those two bits can be read or written. For all 27 cases both machines give the same two output bits, next state and head displacement, including the last write and right move into Z. Of the 26 nonterminal cases, A on 10 and N on 00 cost two extra steps each in C. T on 10 costs four extra. The other entries have equal costs. It would be wrong to assert this for all 32 possible pairs, for example T on 11 has different exits.

**Induction.** R reaches the published forest at 209 steps. C reaches the identical configuration at 231. Direct replay compares the complete finite support `{−9,−8,−5,−4,−2,0,1,2,6,8}`. All other cells are zero. From this join, apply the next permitted reference scan. The block check restores equality at the next boundary and accounts for every extra step. The published reference run consists of finitely many such scans, ending in the writing halt. Count occurrences of the three costly entries after the join by A₂, N₀, T₂. The exact time difference is `22 + 2*A₂ + 2*N₀ + 4*T₂`. Thus costs on all subsequent scans can only increase the difference.

**Numerical margin.** By the first pair boundary at or beyond one million reference steps (step 1,000,001), these counts are 558, 237 and 135. Both literal runs are still live. Direct binary replay gives identical full configurations at 1,000,001 and 1,002,153 steps. The formula gives a difference of at least `22 + 2·558 + 2·237 + 4·135 = 2,152` at first halt. This finite prefix sets the margin. The all-time conclusion uses the induction above.

Replay the calculation with `python3 -B pair20.py`. No downloads are needed. The program checks the 27 local paths and the finite prefixes. The general forest theorem is the cited paper proof, not an output of this program.
