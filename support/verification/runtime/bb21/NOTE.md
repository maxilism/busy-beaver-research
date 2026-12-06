# Two more moves on each H1

**maxilism**

Change one instruction of hzyhhzy's 21-state binary relay machine, from `H1 = 1RK` to `H1 = 0RE`. Start each table in A at cell 0 of a blank tape. **If the reference first halts after T moves, the variant first halts after exactly T + 2V moves**, where V counts instructions executed by the reference in H while reading 1. Both finish in Z at the same integer coordinate with the same bit at every integer coordinate. Thus they tie on final ones. The comparison transfers halting. It does not establish reference halting independently.

## Where the two moves go

It would not suffice to test the new instruction on an isolated 1. Its behavior depends on the cell to the right. But there is only one way to enter H in the reference: `E0 = 1LH`. That move writes a 1 and leaves it immediately right of the new head. The initial state is A, so this accounts for *every* reference visit to H, including those during startup.

Suppose H reads 1 at cell x. The bits at x and x+1 must then be `11`. The following traces list instructions in execution order. The final move in each trace reaches x+2 without inspecting it.

| Table | Instructions | Final bits at x, x+1 | Next state and position |
|---|---|---|---|
| Reference | H1 `1RK`, K1 `0RF` | `10` | F at x+2 |
| Variant | H1 `0RE`, E1 `0LC`, C0 `1RD`, D0 `0RF` | `10` | F at x+2 |

Nothing outside these two cells is written. In particular, a match here needs neither a translation of the tape nor a convention that identifies reflected tapes.

Now induct on the number of reference moves left before first halt, starting at a matching pair of configurations. Away from H1 take the common instruction. At H1 take the two complete traces in the table. The reference cannot halt halfway through this block because the intermediate state is K. Nor can any of the variant's intermediate states E, C, D be Z. Exactly one H1 visit was counted in this block, since K is not H. Apply the induction hypothesis at the common endpoint. With no moves left, both machines are already in the same terminal configuration. This accounts for all moves, including the write and move that enter Z.

## How much delay is certified?

Lean checks that among the first 241 reference instructions one is H1. This makes the strict gain part of the kernel theorem itself. A separate finite check gives a stronger number: there are **927** H1 visits among instructions issued at times 0 through 999,999. At reference time 1,000,000 and variant time 1,001,854 the direct simulations meet in F at coordinate 2, with exactly the same set of 324 marked cells. These are checkpoints, not halts. Visits already counted cannot be lost. Hence V ≥ 927 on any terminating run and its extra time is at least 2 × 927 = **1,854**. Later visits would increase the gain.

For comparison, the unchanged table has a different blank-start option. In S its first move is `S0 = 0LA`, so after one move it is in A on a blank tape at −1. By induction the rest of that run is the reference run translated one cell left: corresponding heads read equal bits, and identical instructions write and move at corresponding positions. The S-start reference therefore takes T+1 moves, with its final tape translated by −1. Against that reference the A-start variant gains 2V−1, at least 1,853 moves. No change of start state is used in the main theorem.

## Replay and interpretation

Run `python3 -IB support/verification/runtime/verify.py check 21 --cache <DIR>` with Lean 4.36.0 and Python 3. `reference.txt` and `variant.txt` give the complete tables in original orientation and labels. `prefix.py` checks the Lean rows against the reference literal and the single edit against the variant literal. Its simulator represents ones by a set of integer positions, independently of the Lean tape representation.

In `Transfer.lean`, `HChange.blank_transfer` quantifies over T and the terminal configuration. Its only premise is `First false T blank terminal`. `false` selects the reference and `true` selects the variant. `First` consumes a transition only when not already in Z and requires Z at the endpoint. The totalized step at Z cannot be used to pad the runtime. `prefix_delay` bounds the final runtime from below by T plus twice the visit count of any prefix. The million-step count is checked in Python, not by a million-step kernel reduction.

The Lean head carries an integer coordinate. On each side is a list of bits, nearest first, understood to continue with zeros forever. `outsideBlank`, `moveLeft` and `moveRight` describe every ray index, including moves into either empty list. An empty list does not stop or reflect the head. The proof rejoins with equality even of the stored lists, which is stronger than equality after ignoring trailing blanks. No claim about a forest encoding, an ordinal measure or a post-startup tape language enters this proof.

## Sources and license

- Reference: hzyhhzy and GPT, [21-state binary forest machine with one restart](https://github.com/hzyhhzy/busy-beaver-results/tree/main/bb21), especially `relay-21.bbchallenge.txt`. The authors give their separate forest-based argument there.
- Table citation: [Busy Beaver Wiki, *Champions*, revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384), binary BB(21) row. Its TM field agrees with the reference literal. The one-slot H1 comparison is the variant analyzed here, not a second Wiki entry.

Original contributions to this note and its verification files: maxilism, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Machine attribution remains as above.
