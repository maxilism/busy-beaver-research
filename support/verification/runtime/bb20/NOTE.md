# Why the three exceptional block entries do not break the BB20 comparison

by maxilism. Original proof and verification code: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Let R be `BB20_HZY` and C be `M20_S_WR` in its state-renumbered form. Start both in A at cell 0 on the two-way infinite blank tape. **If R halts, C halts on exactly the same tape with its head at exactly the same cell.** In fact their first-halting times satisfy

```
T(C) = T(R) + 92 + 2 v(A,#) + 2 v(N,.) + 4 v(T,#).
```

The counts are entries to the indicated two-cell blocks in the post-boot block run of R. Thus the time gain is at least 92, with no port-avoidance hypothesis. This is halting transfer, not an independent proof of blank halting. No growth-rate estimate is needed.

The obstacle is visible on just two cells. State T entering a `1` block exits in A on one machine and in T on the other. What prevents this is not a coincidence between transition tables. At the relevant turnarounds, the tape to the right is a unary counter. Another obstruction, state F on `#`, requires keeping track of both sides of the tape. Below, the number of unmatched opening parentheses on the left bounds the number of separators that could confront F from the right.

## Finite part: bit steps and common entry

The literal tables are `ref`, `raw` and `new` in `check.py`. R is the hzyhhzy and GPT BB(20) machine listed on the [Busy Beaver Champions page, revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384), attributed there to the [original machine collection](https://github.com/hzyhhzy/busy-beaver-results). C is the W13-B2 BB20 construction `M20_S_WR`. In reference labels its five edits are `C0=0RD`, `N0=1RS`, `R0=0LA`, `R1=1RT`, `T1=1RR`. The raw and renumbered strings specify the same candidate. They are not both renamings of R.

Run `python3 -IB support/verification/runtime/verify.py check 20 --cache <DIR>` (or `python3 -IB check.py` directly) to reproduce the finite parts. A bit step looks up the current state and scanned bit, changes membership of the head cell in the set of ones, moves the head, and adopts the target state. This also applies when the target is Z. There is no instruction with source Z. Induction on the number of calls to `step` identifies the finite set with the whole tape support, including for negative coordinates. The two boots give these data:

* R at 1545 and raw C at 1637 both have state M and head −11.
* On consecutive blocks starting at physical cell −12 the tape is `.11111010010010010010.##`. All other blocks are blank. The head scans the **right** cell of the first dot. The checker constructs the expected support and compares sets, not just a window.
* The raw discovery order `ABCEIHLPOFKJNSTRDGMQ` maps in order to `ABCDEFGHIJKLMNOPQRST` and Z maps to Z. For every one of the 40 instructions the write and move agree under this bijection and the targets correspond. It fixes the start state and maps M to S. So the renumbered run agrees at every bit step by induction. Its boot is also replayed directly.

## What one block does

Use blocks `[2i,2i+1]`, with `.`, `0`, `#`, `1` denoting `00`, `01`, `10`, `11`. From here on letters for states use the raw labels. Enter A,F,N,T on the left bit, D,E,L,M on the right. The reference results follow. Each triple gives output symbol, direction into the next block, and state there.

| entry | `.` | `0` | `#` | `1` |
|---|---|---|---|---|
| A | #<E | 1>A | 1<D | 0>A |
| D | .>F | 1<D | #>F | 0<D |
| E | #<L | .<M | .<L | #<E |
| F | 0>Z | .>N | 1>K | #>A |
| L | 1>F | 1<L | 1<M | 0<L |
| M | .>F | #>N | #>N | #<M |
| N | 1>T | 1>N | 0<L | 0>N |
| T | .<L | 0<L | 1<D | 0>A |

For each entry the verifier performs bit steps until the first exit or halt, failing on budget exhaustion. All entries terminate within seven steps including for raw C. Until that stopping point the only cells read or written are the two in the block. Thus the calculation applies at every block coordinate, independently of the rest of the tape. Except for T on `1`, C gives the same triples. In particular T on `0` agrees. F on `#` agrees but goes to **K**, not one of our eight entries. On T reading `1`, C gives `1>T`. A test on the isolated block `11` starting in T halts on R at step 14, while C is live through 100. We do not extrapolate that test to an infinite run.

On the matching triples the only cost changes are A on `#` (3 to 5), N on `.` (2 to 4) and T on `#` (3 to 7). The halt entry F on `.` takes `0RJ` then `1RZ`. Its final block is `01`, and the head lands just beyond it. This is a write and a move, not an undefined transition.

## Safety proof: three forms of a boundary

We prove that entire finite pieces of block computation fit together. Long sweeps need only one elementary induction: while A or N moves right over a binary word `u`, it complements each digit and stays in its state. D or L moving left over the complemented word restores `u` in place. Each assertion follows by removing the next scanned digit, applying the corresponding `0` or `1` column, and inducting on the length. The empty word costs no such steps. The verifier's `check_patterns` uses this induction to replay the phase identities below on symbolic words, not bounded-length samples. A token `u` denotes any binary word, `v` its complement, and `b`, `d`, `g` denote equal-length runs of `0`, `1`, `#` respectively. A whole token may be crossed only after checking that every possible letter gives the claimed output letter in one common direction without changing the macro state. Crossing left starts at the last letter and crossing right starts at the first. When the word is empty, its left and right cuts coincide. The run never reads unspecified surrounding blocks to justify a rewrite. A sweep of E to the left over a run of `1`s likewise changes them to `#`s. All the calculations below include the separate transitions at the ends of the sweeps.

A binary word has height equal to the number of `1`s minus the number of `0`s. Call it *legal* if every prefix has nonnegative height, and *Dyck* if also its total height is zero. An instruction word `P` uses the three symbols `0,#,1`. Decode each `0` or `#` as binary `1` and each `1` as binary `0`. Write `p` for the decoding of `P`. For example, consuming an instruction `1` **from the right** of `P` increases the height of the remaining decoding by one.

Here are the boundary forms. Each display is in spatial order with implicit blank blocks on both sides. A bar denotes a cut, not a symbol. In M the scanned block is just **left** of the cut, in F it is just **right** of the cut. If a word there is empty the adjacent symbol or implicit blank is scanned. Exponents denote repetitions, including zero repetitions.

1. **Return (M):** `P | U0 # U1 # ... # Uj . #^n`. Here `U0` through `Uj` are Dyck words, possibly empty. The word `p` is legal and `j ≤ height(p)`. In particular if `P` is empty, the right side consists of a single Dyck word, a dot and a counter.
2. **Start (F):** `| w . #^n`, with `w` Dyck.
3. **Rotate (F):** `P | w #^k .` with `w` nonempty and of total height zero. The word `p w` is legal, although `w` alone need not be. In length two we impose an additional end condition: if `w=01` then `P` ends in `#`, and if `w=10` then `P` ends in `#1`. The tape after the displayed dot is blank, even when `k=0`.

The extra length-two condition remembers the most recent deposited symbol. It is needed at the point where E would scan all the complemented digits without finding a `0`.

At the common boot the machine is in Return with `P` empty, `j=0`, `n=2`, and `U0=11111010010010010010`. The prefix test in the verifier checks that this word is Dyck. We now show each boundary either halts safely or makes positive, finite, safe progress to another boundary. Here safe means all steps use matching entries, without ever leaving the eight-state table except to Z.

### Return: account for every separator

If `P` is empty, M on the left blank moves right to F, leaving that blank intact. Since `j=0`, this is Start. If the final instruction is `1`, M changes it to `#` and moves left in M. The new first Dyck word is empty, before that new separator. There is one more separator but the shortened left decoding has one more unit of height and is still legal. This is Return again.

Otherwise write `P=V a` with `a` either `0` or `#`. M writes `#` as a marker and moves right in N. N complements `U0`. There are three cases:

* If `j>0`, N on the first separator writes `0` and turns left in L. L restores `U0` and turns the marker into `1`, moving left in M. The first two words have become `1 U0 0 U1`, which is Dyck by the prefix definition. Both the separator count and the height of the left decoding decrease by one. The new left word `V` is a prefix of the old one, hence still decodes legally.
* If `j=0` and `n=0`, N on the dot writes `1` and goes right to T on a blank. T leaves that blank alone and turns left in L. L flips the newly written `1` to `0`, restores `U0`, and changes the marker into `1` on its way left to M. This gives Return on `V` with single word `1 U0 0`, dot and zero counter. No separator bound is needed beyond nonnegativity.
* If `j=0` and `n>0`, N again writes `1` on the dot. T now sees `#`, writes `1`, and turns left in D. D flips the digit left by N, restores `U0`, and on the marker `#` leaves it alone and moves right to F. The result is `V # | U0 01 #^(n-1) .` in Rotate. The new left decoding is the old `p`, ending with an opening digit and having height at least one. `U0` is Dyck and the suffix `01` dips only one unit before returning, so the legality and zero-total requirements hold. In length two `U0` was empty and the left marker is indeed `#`.

In particular, T was only used on a blank or on the unary counter, not on a binary digit.

### Rotate: carry a digit to the end

First suppose `k>0` and split `w=c u` at its first digit. For `c=1`, F deposits `#` and sends A across `u`. A complements `u`, changes the first counter `#` to `1` and sends D back. D restores `u` and reverses at the deposited `#` into F. For `c=0`, F deposits a dot and sends N across `u`. N complements `u`, changes the first `#` to `0` and sends L back. L restores `u` and changes the deposited dot to `1` on reentry to F. In each case the new right word is `u c`, followed by one fewer `#` and a dot. The new left instruction word appends `#` for `1`, or `1` for `0`. Its decoding therefore appends `c`.

When `k=0` and `c=0`, the same rotation is possible without consuming a `#`. This time N on the dot writes `1`, T on the next blank leaves it blank and turns left in L. L flips that `1` to `0`, restores `u`, and turns the deposited dot into `1` before reentry to F. The word is again `u c`, now followed by blanks.

In all these rotations the new complete decoded prefix and word together are `p w c`. Its prefixes up to `p w` were already legal. Its final height equals that of `p c` because `w` totals zero. The latter is nonnegative since `p c` was a prefix of `p w`. The rotated word still totals zero. In length two the rotation from `01` extends the final `#` of `P` by `1`, and the rotation from `10` deposits a fresh final `#`. This preserves both end conditions.

### The last forward sweep: Start or Rotate with no leading counter left

At Start with empty `w`, F on the dot halts. Otherwise a Start word begins with `1`, since it is nonempty and Dyck. In Rotate the only outstanding case is `k=0` with `w` beginning with `1`. In both cases write `w=1u`. In Start take `P` empty. F deposits `#`, and A complements `u`, writes `#` on the dot, and turns left in E. There are now only hashes out to the right blank, starting with the hash just written. To the left up to and including the cell scanned by E is the instruction string `P # complement(u)` (if `u` is empty E starts on the marker). Its decoding is exactly `p w` and is legal.

E turns the trailing `1`s of that instruction string into more hashes, scanning left. It must meet a `0` of the complemented substring or the deposited `#` itself. On `0` it writes a dot and moves left in M. The decoding of the remaining instruction string is a prefix of `p w`. To the right is a dot followed by hashes. This is Return with a single **empty** Dyck word and zero separators.

If E reaches the marker, all digits of `u` were `0`. Since `w=1u` totals zero, `w=10`. E on the marker writes a dot and moves left in L. At Start the left is blank, so L writes `1`, moves right in F onto that dot, and F halts. In Rotate the end condition gives `P=V # 1`. L flips the last `1` to `0`, changes `#` to `1`, and moves left in M. Now the tape at the cut is `V | 10 . #^n'` for the accumulated counter `n'`. The new first word is Dyck, the left decoding remains legal by prefix closure, and there are no separators. This is Return.

This exhausts the boundary cases. Every intervening F entry is either the start of a named F form or an explicit F on a dot. None reads `#`. The T entries have been listed explicitly and none reads `0` or `1`. In particular the proof does not need to guess the behavior after a K exit. The inequalities and the two-letter end condition are properties preserved by the tape rewrites, not filters on a simulated run.

## From boundaries to first halt

The finite positive pieces above concatenate by induction from the common boot. If arbitrarily many pieces occur, they cover arbitrarily many reference bit steps, since each has at least one bit step. Otherwise the last piece halts. Thus if R has a finite first halt it must lie at the halt entry of a piece. This argument needs no well-founded descent for the boundary dynamics.

Induct also on the individual block entries within these pieces. Equal entry tapes, heads and raw states give the same input block. The checked exit changes only that block and gives equal exit heads, outputs and states, with precisely the tabulated cost difference. Each trace stops at the *first* exit or halt. Neither machine can have halted inside a nonterminal trace, nor during its boot. Summing the differences through the terminal write and move gives the stated identity, and equality of the whole terminal configurations up to the state renaming. In particular the terminal numbers of ones agree. An infinite sequence of reference pieces also produces an infinite live candidate run, but this simulation does not determine which alternative occurs from blank.
