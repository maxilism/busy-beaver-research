# Five detours on a 19-state machine

**maxilism** · Original proof and replay code: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

**Theorem.** Start roromachine14's reference table and the aligned `W13_BB19_S19` table in state A at cell 0 of an all-zero, two-way infinite binary tape. If the reference first halts at time \(T\), the variant first halts at a time \(U\ge T+22\), with the same head position and the same bit at every integer coordinate. In fact they either both halt or both run forever. This is a transfer theorem, **not** an independent proof that the reference halts.

The difficulty is not just to find short paths that rejoin. Changing O on zero, for example, need not work on an arbitrary tape. We first prove a safety property of *every* reference step using a finite set of local observations. Only then do we partition the computation into paths that rejoin.

## Machines and clock

The reference is the BB(19) entry credited to **roromachine14 and Gemini**, [Busy Beaver Champions, revision 12384](https://wiki.bbchallenge.org/w/index.php?oldid=12384). The five edits and the mirrored table are from the **W13-B2-BB19** comparison, machine **`W13_BB19_S19`**. The literal tables are `REF`, `ALT` and `MIRROR` in `proof.py`. In A through S order each row gives the actions on 0 then 1. `ALT` differs from `REF` exactly here:

|Read|Reference|Variant|
|---|---|---|
|F1|1LE|1RE|
|G0|1RH|1RQ|
|N0|0LA|0LO|
|O0|0LC|0LQ|
|S1|0LA|0LB|

A transition writes a bit, moves one cell and enters its target state. Entering Z ends the run. In particular J0 writes 1 and moves right even though it targets Z. There is no transition *from* Z. Runtime counts transitions through the first entry to Z, inclusive.

## A four-cell look in each direction

Keep a set \(C\) of contexts `(q,l,a,r)`. Here \(a\) is the scanned bit and \(l,r\) are words of length four, looking away from the head on their respective sides. Bit 0 of the integer encoding is the nearest bit. Also keep two vocabularies \(V_L,V_R\) of five-bit words, encoded nearest bit first in the same way. The assertion about a concrete configuration is:

1. Its context belongs to \(C\).
2. **Every** block of five consecutive cells strictly on one side of the head, at any distance, belongs to the vocabulary of that side when read outward.

We do not assert that every combination these sets permit is reachable. Allowing extra combinations is safe provided all combinations checked still satisfy the desired guards.

Start with the blank context `(A,0,0,0)` and the single all-zero word in each vocabulary. Repeatedly apply the following insertions. From any nonterminal context, read the reference action `(w,d,p)`. Call the side the head is leaving the *pushed* side (left for a right move). Let \(u\) be its four-bit word and \(v\) the other side's four-bit word.

* Insert \(g=2u+w\) into the pushed side's vocabulary. The new four-bit word on that side is \(g\bmod16\).
* For each \(b\in\{0,1\}\) with \(v+16b\) in the other vocabulary, insert the successor context. Its state is \(p\), its scanned bit is \(v\bmod2\), and the remaining four-bit word on that other side is \(\lfloor v/2\rfloor+8b\).

**Why this covers arbitrary time.** At a fixed point containing the seeds, the blank configuration satisfies both assertions, including every five-cell block in the infinite blank tails. Suppose they hold just before a step. The actual fifth bit on the side we move into is some \(b\). The five cells starting next to the head already lay strictly on that side, so \(v+16b\) was in its vocabulary. Thus the concrete successor is among the inserted contexts. On the pushed side, the only potentially new five-cell block is the one starting at the just-written cell. This is exactly \(g\). All more distant blocks are unchanged, and on the side we move into we only discard a cell. Both assertions follow at the next step, including a step entering Z. Induction gives them at every time at which the reference configuration is defined. No assumption on which side is blank, the stage of the computation, or its duration is used.

**Finite check.** `invariant()` saturates from the seeds. A cap fails the check if equality of the sets has not been reached. The result has **1,730 contexts**, **23 left words** and **32 right words**. To check the result without relying on the insertion routine's bit arithmetic, it also lays out ten bits in physical left-to-right order for each context, once for each choice of the outer bit on the side moved into. It checks the pushed block unconditionally and the successor for every admitted old block. The vocabulary test here is justified by assertion 2, not by seeing the block on a sampled run. Only Z has no outgoing cases. Finally the following implications are checked by inspection of every member of \(C\). Strings in this table are in physical tape order, with the scanned cell bracketed.

|Reference read|Guaranteed local form|
|---|---|
|F1|`[1]1`|
|G0|`0[0]0`|
|N0|`1[0]`|
|O0|`0110[0]`|
|S1|`1[1]`|

In particular the incoming transition to G explains the zero on its right but does not alone explain the zero on its left. Both are certified here.

## Rejoining at the same absolute cell

These are finite straight simulations. Each starts with the indicated common window and state, and stops with the indicated common window, state and head. `x` takes **both** values.

|State and window|Endpoint|Reference steps|Variant steps|
|---|---|---:|---:|
|F `x[1]1`|E `[x]11`|1|3|
|G `0[0]0`|H `01[0]`|1|5|
|N `1[0]`|A `[1]0`|1|3|
|O `0110[0]`|E `[0]1110`|6|14|
|S `1[1]`|A `[1]0`|1|5|

`window()` checks bounds *before* every read and write. Nothing depends on extending either end of a window with zeros. For example, the six reference reads from O are `O0 C0 D0 E1 E1 E1`. The variant reads `O0 Q0 R1 R1 R0 I1 H1 C0 D0 E1 E0 F1 E1 E1`. It actually executes the changed F1 inside this block. The interiors need not agree or qualify as new block starts. There are no interior halts. Since nothing outside the window was touched, agreement at its end is agreement of the entire configurations on the original coordinate system.

## Partition and time inequality

First execute a fixed prefix on each blank tape. After **204** reference steps and **226** variant steps the state is N, the head is at \(-12\), and the set of cells containing 1 is exactly

```
{-13, -12, -11, -10, -8, -7, -5, -4, -2, -1, 1, 2, 3, 6}.
```

`boot()` stores integer positions, not a trimmed tape string. Neither prefix halts. This is the initial synchronized boundary, with a time difference of 22.

At a common boundary not in Z, the reference is on its actual blank run. If it reads one of the five edited slots, the invariant supplies that row's entire window. Take the whole block in the table. Otherwise take the identical single transition on both machines. The next boundary again agrees exactly. The reference advances by at least one, and the variant advances by at least as much. This rule partitions the suffix without trying to match a detour to each interior reference step. Induction on completed blocks preserves agreement and a time difference of at least 22.

If the reference first halts at \(T\), a chosen block cannot step past \(T\): all its prescribed steps start outside Z, and the only block that can enter Z is an identical single step. Since boundary times strictly increase, one reaches \(T\) after finitely many blocks. The variant has also stayed live up to the final transition and makes it exactly once. This proves the theorem, including equality of the terminal numbers of ones. If the reference runs forever, the rule instead gives infinitely many consecutive nonhalting variant blocks of positive length. This proves the converse halting implication without supplying a halting time for either machine.

## Conventions and replay

For the reported `1RB` presentation, reflecting coordinates \(i\mapsto-i\) and mapping aligned states A through S in order to `ABCDEFGKJLMNSPQRHIO` carries every action of `ALT` to `MIRROR`. `check_tables()` checks the bijection, writes, directions and targets. Step induction from the reflection-invariant blank tape gives a **mirrored**, not necessarily identical, final tape and no time change. For the separate aligned P-start, P0 writes 0 and moves left into A on an otherwise blank tape. Translation invariance of each transition makes the subsequent run the A-start translated by \(-1\). This adds one step (227 at the checkpoint, at least \(T+23\) on halting) and is not part of the A-start margin.

Run `python3 -IB support/verification/runtime/verify.py check 19 --cache <DIR>` (or `python3 -IB proof.py` directly for the transfer check alone) with Python 3. The finite calculations certify the premises of the inductions above. No simulation of the enormous putative run, growth bound, external library or independent blank-halting result is needed. (Blank halting of the literal reference is proved separately in [`../reference19/NOTE.md`](../reference19/NOTE.md).)
