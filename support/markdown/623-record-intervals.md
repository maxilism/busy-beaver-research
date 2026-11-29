# At most one halting test per record in BB(6) #623

maxilism · 29 November 2026

The six-state machine `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` reaches a family of checkpoints $D(a,d)$. Its head, in state D, scans the first symbol of $(10)^{a+1}0\,1^d$ on an otherwise blank tape. The [Lean acceleration of Dos Santos et al.][source] starts at $D(0,7)$ after 66 machine steps. Every successful return on blank preserves even $a$. The [logarithmic strip bound][strip] limits where a particular return can halt. The record budget determines which returns need testing.

**Theorem.** Number the sampled inputs from zero at $D(0,7)$. Every strict lower-budget record from input 9 onward launches successfully. Its interval ends immediately before the next strict record, or at the launch that halts if the computation halts first. In that interval at most one launch meets the small-budget test below. Its input, if it exists, is computable from the two counters at the record. It is either an upper launch or the first subsequent lower launch. If the run continues forever, it sets infinitely many strict records. Whether it does so remains open.

## Budgets and returns

A *launch* is one application of the sampled return. At $a=0$ it goes directly to $(d,7)$ for even $d$ and $(d-1,14)$ for odd $d$. We count this as a lower launch of score $d$. For positive even $a$ set $s=d\bmod 2$. The other launches begin a digit calculation with budget $A$, block $b$ and initial height parameter $m$.

| Launch | Condition | $A$ | $b$ | $m$ |
|---|---|---:|---:|---:|
| Upper | $a\ge d+2+3s$ | $a-d-2-3s$ | $d+2+s$ | $2+3s$ |
| Lower | otherwise | $d-a+1+3s$ | $a+1-2s$ | $3s$ |

The even upper includes the seam $a=d+2$. An ordinary lower's score is $A$. A **strict record** has score larger than every earlier lower score. Input 9 is $(2,321)$, a record of score 323, and input 10 is $(322,10)$. The [checker][check] reproduces these ten launches directly from the published map.

The digit calculation uses the [normalized block rules][digits]. At each positive $b$ remove the unique digit $e\in\{3,1,-1\}$ congruent to $b$ modulo three, replacing $b$ by $(b-e)/3$. The table gives the change in budget and an excess height, initially zero. When $b$ reaches zero, the output is $(A+D,3b_{\rm in}+m+E)$ with $D,E$ the accumulated changes. Here $A$ denotes the entrance budget.

| Digit and condition | Budget change | Excess height |
|---|---:|---:|
| $3$ | $+1$ | $0$ |
| $1$ with positive budget | $-1$ | $4$ |
| $-1$ with positive budget | $-1$ | $2$ |
| $-1$ with zero budget | $0$ | $1$ |

The last row removes the effective digit $2$ in place of $-1$. Reading $1$ at zero budget halts. A completed word of $n$ digits has $b_{\rm in}\ge (3^{n-1}+1)/2$, since its last digit is positive and each earlier digit is at least $-1$. A prefix with positive block remaining satisfies the same bound by including that residual in the expansion. A launch funded beyond the maximum possible length therefore follows the ordinary digits and succeeds.

## Size throughout a record interval

Write $B$ for the largest lower score so far, initially 323 after input 9. Put
$$
 L(B)=1+\lfloor\log_3(4B+2)\rfloor .
$$
For $B\ge323$, $L(B)\le B/20$. The unfloored bound holds at 323 and its derivative is smaller than $1/20$ thereafter. At every subsequent input $a\le2B$. Indeed an upper has $A+b\le a$ and at most $b$ gains. A lower has $b\le2B+1$, so it makes at most $L(B)$ decisions. Its first output is at most its score plus $L(B)$, which is at most twice the updated maximum. The direct lower satisfies the same bound. This induction starts at $(322,10)$. An upper likewise has $b\le a\le2B$. A new ordinary record has budget larger than the previous $B$, hence funds its entire launch.

Let $W=2a+d$. At an ordinary successful launch its increase is
$$
 4+\mathbf1_{\rm lower}A+2p+c,
$$
where $p$ counts effective digits $3,1$ and $c$ counts uses of the zero-budget row. Substitution in the launch table gives $2A+3b+m=W+4+\mathbf1_{\rm lower}A$; the four digit rows add $2,2,0,1$ respectively to this weight. At a direct lower the increase is $d+7$ or $d+12$. In particular $W$ strictly increases. Each successful upper adds at least five, since a positive block cannot terminate using only $-1$ digits.

Fix a record of score $B$ and first counter $r$. Its output has weight at least $2B+3r$, with an additional seven when $r=0$. For an ordinary lower this follows from $W_{\rm in}=B+3r-(1+3s)$ and the charge above. We claim that at the first subsequent lower, and hence at every later input in the interval,
$$
                         W>2B+2\log_3 B.                         \tag{1}
$$
Let $h$ count the preceding uppers after the record. The record output height is at most $7r+7$ for $r\ge2$, using $b\le r+1$, $E\le4b$ and $3b+m\le3r+3$. For $r=0$ it is at most 14. Each upper output satisfies $d'+9\le4(d+9)$. Indeed $d'\le3d+14+4n$ and $n\le1+\log_3(2d+6)$, so $4n\le d+13$. The latter inequality follows from $(2d+6)^4\le3^{d+9}$, checked at $d=0,1,2,3$ and then in increments of four.

At the first lower $a\le d+3$, so $2B\le W\le3d+6$. Consequently $B\le4^h C$, where $C=3(7r+16)/2$ for $r\ge2$ and $C=69/2$ for $r=0$. Thus $B^2\le16^hC^2$. For even $r\ge4$ we have $C^2<3^{3r}$, since $66^2<3^{12}$ at $r=4$ and increasing $r$ by one multiplies $C^2$ by less than four. For $r=2$, $C=45$ and $h\ge1$ since $B\ge323$. Here $16\cdot45^2<3^{11}$. As $16<3^5$, both ordinary cases give $B^2<3^{3r+5h}$. At $r=0$, $(69/2)^2<3^7$ gives $B^2<3^{7+5h}$. Taking logarithms and using the upper charges proves (1).

## Why only one launch needs testing

At an ordinary lower with score $A\le B$ write $v=1+3s$. If it succeeds with output $(x,y)$, then $x=A+D$ and $y=3a+4-v+E$. If $x\ge y$, the input would have
$$
 W=3a+A-v\le2A+D-E-4\le 2B+L(B)-4.
$$
This contradicts (1). Thus every successful nonrecord lower gives $x<y$ and the next launch is lower. A zero-first lower has score $W>2B$ and already begins the next record.

Now take two consecutive nonrecord lowers, with entrance budgets $A_0,A_1$, offsets $v_0,v_1$, and first-launch changes $D_0,E_0$. The second input satisfies $a_1=A_0+D_0$ and $d_1=a_1+A_1-v_1=3a_0+4-v_0+E_0$. Eliminating $a_0$ gives the weight at the first input,
$$
              W_0=2A_0+A_1+D_0-E_0-4-v_1 .
$$
If $A_1\le L(B)$, then $W_0\le2B+2L(B)-5<2B+2\log_3 B$. The strict inequality uses $4+2/B<3^{3/2}$. This again contradicts (1). Every nonrecord lower after the first therefore funds its entire word.

Starting from the record output, compute the ordinary digits of each upper with $A>L(B)$. Stop at the first upper with $A\le L(B)$ and test it. If it succeeds, its output has $x\le2L(B)$ and $y\ge2B-4L(B)$ by the weight bound. Hence $y-x\ge2B-6L(B)>B$ and the next launch sets a strict lower record. If the uppers end without requiring a test, inspect the first lower. Only an ordinary nonrecord with $A\le L(B)$ needs testing there. This procedure determines the possible halting input without consulting later record values.

An interval with no halt must end. While its record remains $B$, an upper input has $d\le a\le2B$, and a nonrecord lower has $d\le a+B\le3B$. The integer $W$ cannot increase indefinitely in this bounded region.

For a nonblank example, the launch from $(222,221)$ has score 3 and reaches $(0,676)$. This direct lower launch sets a new record of 676 and returns $(676,7)$. Three upper launches then reach $(464,461)$, where the first nonrecord lower halts with entrance budget one. The [Python verifier][check] compares the test to the literal return on consecutive blank records and independently initialized halting examples.

[source]: https://github.com/google-deepmind/cryptids/blob/3647718b5df22e1a61462dec0376bd204526285a/BusyBeaver/BB6/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean
[strip]: https://github.com/maxilism/busy-beaver-research/blob/c4ed10b7615dd6672d37079e061218c366e576b2/support/markdown/six-state-623.md
[digits]: https://github.com/maxilism/busy-beaver-research/blob/c4ed10b7615dd6672d37079e061218c366e576b2/support/markdown/623-predecessor-density.md
[check]: ../verification/bb-6-2/623/record_intervals.py

© 2026 maxilism. [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
