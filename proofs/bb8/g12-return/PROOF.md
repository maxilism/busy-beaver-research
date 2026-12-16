# First halt of the 1RB machine

maxilism · 15 December 2026

## Statement

Start in A on a tape of zeros, infinite in both directions. Each row gives the write, shift and next state on 0 and on 1, in that order. Rows run from A through H.

~~~text
1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ
~~~

The machine has eight working states and two symbols. All 16 slots are defined. Its sole transition to Z is `H1`. Let $T$ count transitions through the first entry into Z, including the final write and shift. Let $S$ count the ones then on the tape. For natural arguments use function powers for iteration, with the zeroth power the identity. Define

```math
f_0(n)=n+1,\qquad f_{i+1}(n)=f_i^n(n),\qquad
f_\omega(n)=f_n(n),\qquad f_{\omega+1}(n)=f_\omega^n(n).
```

**Theorem.** The run halts and $`T>S>f_{\omega+1}(f_{\omega+1}(38))`$.

This proof uses Jeff Ketchersid’s G12 machine and its counter dynamics. In the G12 table `F1` goes to D. Here it goes to H, whose transition on 0 agrees with `D0`. We follow the G12 opening up to the first read of `E0`, where G12 halts. Here `E0` restarts in B. The resulting continuation makes repeated returns to one tape shape. At return number $N$ a remainder changes and the run reaches `H1`.

The Rocq results include the run to the restart, local counter and arithmetic lemmas, the final sweep and a conditional bound. The argument between the restart and the final sweep uses the joined Python check and the inductions below. The hypothesis `middle_segment` of `conditional_bound` specifies this intervening run and its growth. The written proof supplies the hypothesis.

## Tape and counter rules

Reflect the tape for display, so a machine L moves to the right on the page. Use juxtaposition for concatenation and powers of words for repetition. Put

```math
X=10,\quad Y_b=00,\quad Z_b=110,\quad W=Z_bZ_b,\quad P=XZ_b,
\quad B_p=01110,\quad V=01101110,\quad J=01.
```

Write $\operatorname{DD}(\ell,h,z,v)$ for the following configuration, with blanks outside the displayed word. Literal state C scans the blank immediately to its right.

```math
\ell X^h W\,\operatorname{body}_z(v).
```

Here $h$ is a natural number, $z$ is 0 or 1 and $v$ is a nonempty vector of even integers. Its first entry is at least 2 and each later entry at least 4. Replace each entry $u$ by $X^u W$ in order to form the body. If $z=0$, replace the last block instead by $X^{u-1}$. The level is $j=|v|-1+z$.

For each natural $j$ the vector evaluator $U_j$ takes an admissible list to a vector of length $j+1$. It is called `f` in the G12 counter proof. Admissible lists obey the same entry conditions as $v$ above, with the empty list allowed as input to the recursion. Let $v_i$ count from 1, with missing entries given value 4, and let $\operatorname{tl}$ drop one entry if present. Write $\langle a\rangle w$ for prepending $a$ and $w\langle a\rangle$ for appending it. Set

```math
\begin{aligned}
U_0(v)&=\langle 2\operatorname{head}(v)+6\rangle,\qquad E_0(v)=\langle14\rangle,\\
U_{j+1}(v)&=E_{j+1}(v)
 =\langle v_2-2\rangle\, U_j^{\,v_1+1}(E_j(\operatorname{tl}^2 v)).
\end{aligned}
```

Only the head in $U_0$ defaults to 0. Recursion on the level followed by finite iteration gives a total evaluation on the inputs used here.

A *turn* enters the rightmost bit of $\ell$ in F, with blank space available on the left, and exits just past the right end in C without reading the suffix. The rules use the resulting left word. Trailing copies of $X$ can be included in the height.

* **Fold** (`ow`). If $h=0$ and $v=\langle u\rangle w$ with $w$ nonempty, take $(\ell W,u,z,w)$. This is the same configuration.
* **Even** (`ov` with argument $d$). For positive even $h$ and turn output $mX^d$, take $(m,h-2+d,1-z,v')$. Here $v'=v$ for $z=0$ and $v'=v\langle4\rangle$ for $z=1$.
* **Positive** (`op1` with argument $d$). For odd $h$, $z=0$ and turn output $mX^d$, take $(m,h-1+d,0,U_j(v))$.
* **Reset** (`oz`). For odd $h$, $z=1$, $v=\langle u\rangle w$ and turn output $m$, take $`(mY_b,u-1,0,U_{j-1}^{h+1}(w\langle4\rangle))`$.

These are the G12 sweep identities with the turn separated out. In the reflected G12 proof the seven states A through G correspond to E, F, G, D, A, C, B here. Away from a turn the partial transition table suffices. Its steps cannot use `E0` or `H1`. For positive height, three initial steps and the sweep towards $\ell$ replace each $X^u W$ by $X^{u-1}V$, leave a bare tail of copies of $X$ alone and leave $J$ at the far end. After the turn C crosses pairs of copies of $X$. Its crossing of $X^{h-1}V$ gives $X^{h-2}WX^2$ for even $h$ and $X^{h+1}Y_bX$ for odd $h$. In the even case the pair carries through the body to the tail. In the odd case the evaluator consumes pairs of entries, leaving the second less two and iterating the next lower evaluator once more than the first entry. This is the recursion for $E$ above. With the zero tail the first entry moves to the height less one and the $h+1$ iterations act on the padded remainder. The block crossings and induction on evaluator depth are in `GPass`, `GExpand` and `GEval`. The scalar rules are `pulse_step`. The split at the external turn matters because that turn may use `E0`.

Immediately before that turn the untouched right word is $X^{h-1}V$ followed by the swept body and $J$. Immediately afterwards C is at the start of that same right word. The proofs of the block crossings use an arbitrary left context at this point. The even continuation is `even_prepared`. For odd height and a first body block $X^u W$, crossing the odd block and applying the even continuation at $u$ gives height $u-1$ over the remaining vector with toggled flag, and appends $X^{h+1}Y_b$ to the left word. Here the last $X$ of the odd crossing supplies the extra unit in $u-1=(u-2)+1$. With incoming flag 1, the remaining vector has a 4 appended. Each internal reflection $`XY_b\mapsto Y_bX`$ at odd height evaluates the positive rule once and restores that height. This is `consume_XY` and gives the reset exponent $h+1$.

With incoming flag 0 and $j>0$, the same interior calculation twice, with an internal reflection for the second, is the first step of `expand_positive` after its external turn. It puts the first pair of exponents in the paired word and pads the tail with 4. Repeating gives C after the word

```math
mX^d X^h\,(Y_bX^{v_1}Y_bX^{v_2})\cdots
 (Y_bX^{v_{2j-1}}Y_bX^{v_{2j}})Y_bY_bX^{12}.
```

The empty pair list in `eval_empty` returns the final exponent plus two. For a nonempty list, evaluate the tail, use `consume_XY` for $v_1$ reflections, then the internal turn $`XY_bY_b\mapsto W`$ for one more call. This leaves $v_2-2$ as the new head. This proves the displayed recursion and yields the positive rule by `eval_all`. The whole argument only uses the external turn between the two crossings of the same suffix. The remaining internal turns use the partial machine. The actual left word and its turn are tested separately below.

### Entries retained by the calculation

For a call $U_k(w)$ its *raw power* is

```math
R=\operatorname{second}(U_k(w))+2k+4.
```

A pair $(u,d)$ attached to that power denotes the actual integer $R-2u-d$, where $u$ is the producing level and $d$ is an offset. A positive call produces a new second entry $(k,4)$ and moves the old second to the head with 2 subtracted. A reset uses at least two calls at level $k=j-1$, so the two new entries have pairs $(k,6),(k,4)$ from the last two calls. When an entry is taken out for use as a scalar we number its raw power, starting at 1. A scalar subtraction of 2 after taking out $(k,6)$ thus gives $R-2k-8$. Overwritten entries need no number. The calculation rejects a required entry whose origin is unknown.

For a repeated script of even and positive actions, one copy restores the flag and height parity, translates the height by an even integer $\Delta$, and increases $j$ by $c\ge0$. The call levels are nondecreasing. In $n$ copies the changes are $n\Delta,nc$. Check the minimum required height at the first and last starts. The last two visits give the new pairs at their actual levels. The last copy starts at $j+(n-1)c$, so its visit offsets are measured from there. If it has just one visit the preceding one comes from the preceding copy. With no visits the pairs persist.

The other repeated scripts are concatenations of

~~~text
ov 2, ov 2
ov 1, oz, op1 1, op1 0
~~~

starting with even $h\ge4$, flag 0 and at least two retained entries. The first group preserves height and adds one level. The second goes through height $h-1$, uses $h$ reset calls and two positive calls at the original level, and finishes at height $u-2$ for incoming head $u$. Its level is unchanged and its two entries are the new pairs above. Their size ensures the next height requirement. Each script has at least two second groups. Let $c$ count first groups and let $r,s$ be the counts of first groups preceding the last two second groups respectively. Put $k=j+(n-1)c$. The final height comes from the penultimate second group and is $R-2(k+r)-8$. The final pairs are $(k+s,6),(k+s,4)$ and the final level is $j+nc$. These identities follow by composition, regardless of the number of overwritten entries.

## From blank tape to the restart

The first visits to A through H occur respectively at times 0, 1, 2, 3, 13, 14, 15 and 17. Thus the table has strict first visit numbering. The literal blank tape check takes 2019 steps to C scanning the blank after

```math
P^3XY_b^2X^2(Y_b X^4)^5Y_b^2X^{12}.
```

It checks the entire set of ones and excludes `E0` and `H1` on those steps. The G12 lemmas `initial_path`, `first_fold` and `enter_after_fold` evaluate the two pairs of fours and perform seven turns with one fold to give `common_path`. At that common configuration put

```math
w=U_2^3(E_2(\langle4,4,4,4\rangle)).
```

The left word is $`P^3XY_bX^3Z_b`$, the height is the head of $w$, the flag is 0 and the vector is $U_3^2((\operatorname{tl} w)\langle4,4\rangle)$. This is the common starting point of the G12 driver and the scalar calculation. The height is $R_1-10$.

The joined check reconstructs all 481 opening plans against the plan declarations used by the G12 proof. It checks the operation lists, repeat records and joins. Each repeated plan gives a register $v$, a stop value $s$ and a positive stride $d$. Its repeat count is the exact positive quotient $(v-s)/d$. The adjustable marker counts change by the listed increments per copy. A join inserts a specified count, removes a specified count after testing equality or translates a count.

To identify the two executions, start with the common configuration in the constructive proof of the opening. Given its data, `exactq_ok` fixes the same repeat count. Each counter operation on the full vector has a unique result, hence so does each script and then each repetition. The joins fix the next marker values. Induct through `advance_plan_ok` in this way. The scalar calculation retains projections of the same full vectors, even when the driver stores a different selection of entries. There are 243 numbered powers through these plans. The proofs of the signs and remainders used here are given below, starting from the common configuration.

At the first `E0` put $u=2a+1$, $v=2b+1$ for the first two resulting marker counts $a,b$, and write $k$ for the third. The checked bounds are $a\ge20,b\ge31,k\ge21$. Between $P^{13}$ and the remaining sweep the 12 bits `100001101110` are scanned in E at offset 4, counting from zero. In 16 literal steps they become $X^6$ and C reaches the next bit. For $I(n)=X^{n-1}B_p$ the next $I(u)I(v)B_p^k$ become $`X^uZ_bX^vZ_bP^k`$. The remaining even sweep gives

```math
\operatorname{DD}\big(P^{13}X^6(XX)^aP(XX)^bPP^k,\ h_0-2,\ 1,\ t\big)
```

for the same even $h_0\ge2$ and valid vector $t$ obtained by the driver. This is the run in `restart1RB`. The quantifier in `middle_segment` ranges over every $d$ satisfying `entry1RB`. Each witness includes `at_cut` for a deterministic machine with no transition at `E0`. Thus its cut has the same time and tape as the one just constructed. The reflected suffix after the scanned 0 starts with `1101110` and continues with

```math
I(u)I(v)B_p^k X^{h_0-1}V\,\operatorname{swept}_0(t)\,J.
```

Here $\operatorname{swept}_0$ replaces every nonfinal entry $w$ by $X^{w-1}V$ and ends with $X^{w-1}$ for the last entry. The last 1 locates the end of $J$. Strip $J$ and the fixed prefix. Read two runs of $X$ terminated by $B_p$, then count the remaining copies of $B_p$ up to the nonempty run for $h_0$. The remaining $X$ runs are separated by $V$. This parsing is unique since $X$ starts with 1 and the delimiters with 0. It fixes $a,b,k,h_0,t$, hence $d$. No identification of the driver's auxiliary history with a list of numbered powers is required.

## Finite tape checks

The joined calculation tests literal turns on the same actions and counts used for the scalar checks. It uses three kinds of repeated words, $`P,XX,Y_bY_b`$. Seven crossings suffice for the unexpanded parts. Each row below gives the entering state, direction on the page, input and output. The exit state is the entering state.

~~~text
F  left   1010   1010
F  left   10110  01110
G  left   1010   1111
C  right  1010   1010
C  right  01110  10110
B  right  1010   1010
B  right  1111   0000
~~~

The local checks stop on the first departure from the block and verify the correct edge and absence of `E0` and `H1`. Thus any number of identical blocks can be crossed by induction. Direct turns expand small counts literally. For a count above 15 they keep three copies at each end and cross the interior by this rule. The grouping check consumes the output bits and unexpanded interiors in order. Only blank space on the left may be trimmed.

For a repeated body the checker allows an independent nonnegative excess over a lower bound for each incoming marker. It follows each excess through one entire body. At a join, expanding the lower bounds gives the same literal word and allows each excess to be inserted on both sides at a common position in the same phase of its repeated unit. The insertion positions are ordered, so all these identities hold simultaneously. The body restores the template with additive count changes.

For a decreasing count $v$ with change $-d$ the candidate number of copies is $\lfloor(v-24)/d\rfloor$. Include the height when it decreases by translation. Use the minimum of all candidates, testing the remainders even for losing candidates. The checks require at least two copies, all decreasing counts at least 24 afterwards and a limiting count below 24 after one further change. A decreasing marker thus starts each copy at least at $24+d$. The checker requires a lower bound of 15 for each remaining marker. Affine changes attain their extrema at endpoints. Together with the separate reset formula this proves validity through every copy.

An action is a direct turn, a fold or a whole repeated body. Offsets start at zero. The following finite checks are used in the induction. The body column counts turns in one copy of each body, summed over the repeated bodies.

| Segment | Actions | Direct turns | Repeated bodies | Body turns | Direct reads of `E0` at offsets |
| --- | --- | --- | --- | --- | --- |
| Prefix after restart | 26226 | 25898 | 272 | 4216 | 3572, 25540 |
| First ordinary phase | 25535 | 25214 | 266 | 4072 | 0, 24849 |
| Ordinary successor | 25535 | 25214 | 266 | 4072 | 0, 24849 |
| Exit before final sweep | 23521 | 23228 | 241 | 3634 | 0 |

All remaining actions here are folds. No repeated body uses `E0`. Every completed turn exits in C without reading the suffix or using `H1`.

## Size and separation of entries

The scalar calculation needs an ordering test that remains valid for arbitrarily many actions. For this we keep a bound on the whole vector and a separate lower bound on its front. Use the G12 functions

```math
\begin{aligned}
\Psi(x)&=40\cdot 2^x-8,\qquad b_1=\Psi,\qquad
b_{j+1}(x)=b_j^{\lfloor x/2\rfloor}(6)-2\quad(j\ge1),\\
m(r)&=16r+8\cdot2048+128,\qquad
g(x)=2^{2048}(x+1),\qquad
B(H,r)=b_H^r(6).
\end{aligned}
```

Here $b_j$ is `big`. It is nondecreasing in the argument from 2 onwards and in the level for arguments at least 6. It satisfies $b_j(x)\ge16x+64$ for $x\ge2$. These are the estimates `big_inc`, `big_level` and `big_grows`.

Let $H$ be a ceiling level and $L$ a floor, with $4\le L\le H$. Keep an allowance $r$, an epoch $e$ and a retained depth $d$. An epoch is an integer recording when a group of entries was produced. The invariant on the vector is the G12 `frame` with the following stronger bound at $L$.

1. The vector is valid and has at least $d+1$ entries. Its head is at least $m(r)$, its next $d$ entries at least $m(r+2)+2$, and every entry at most $B(H,r)$.
2. The history includes each required second entry and its value less two at its production epoch. Historical entries are at most $B(H,r)$. If $u$ is recorded earlier by epoch than $v$, then $g(u)\le v$. For an entry $u$ of epoch strictly below $e$ also require $g(u)\le b_L(m(r))$.

At the common configuration `initial_frame` gives $H=L=4,r=100,e=0,d=3$, with the initial height in the history. Appending 4 preserves $d$. Dropping the head costs one unit and the checker requires at least one unit left.

For a call $U_k$ with $L\le k\le H$, `front_f` restores depth 3 at allowance $r+2$. The cap estimate `f_cap` at $k$ and monotonicity up to $H$ give the new upper bound $B(H,r+2)$. By `f_second` the new second entry less two is at least $b_k(m(r))$, hence at least $b_L(m(r))$. Record both at $e$. This gives the required extension of `frame_f` to every such $k$. A head inherited from the old second retains its epoch.

If $k>H$, increase $e$ by one, set $L$ to the former $H+1$ and raise $H$ to $k$. The lemma `up_gap` bounds the gap of every previous entry at the new floor. In a nondecreasing group of calls we can raise the ceiling to the final level at the first crossing of the old ceiling. Every call after that crossing respects the new floor. Apply this to the levels in a repeated script, splitting off the two producing visits or groups that supply the final data. The repeated reset case requires $d\ge2$ before the first removal and restores 3 in each group. The checker tests the first permissible level and the producing levels. The three decreases below the running ceiling in the prefix all respect $L$. Later phases have none.

A reset permits one further epoch increase. Suppose a preceding reset consumed $u$ with allowance $r$ and used $q_1$ ordinary calls. Exactly two positive calls and any number of even actions intervene. Clear this option on a fold, a compressed repetition or a use of this increase. The present allowance is $r'=r+2q_1+4$. At the ceiling, for a new reset of $q$ calls, the checker tests

```math
u\ge8q_1,\qquad 8q\ge7u.
```

Since $u\ge m(r)$, these imply $q-2\ge 2r'+2\cdot2048+32$ by `surge_threshold`. Use `frame_jump` on the first $q-2$ calls. It advances the epoch at the same ceiling and gives the allowance

```math
r'+2(q-2)+g(B(H,r')).
```

The last summand makes the strengthened history inequality valid even with floor 4. The last two calls give the new pair of entries in this epoch. The allowance is a witness in the proof and never has to be computed as a tape counter.

A recorded entry $u$ with pair $(k,d)$ satisfies $4k+10\le u$, by the second entry bound and `big_head`. Hence $u\le R\le 2u$. This also holds at the initial height by `common_large`. Two raw powers with strictly ordered epochs are consequently separated by a factor of at least $2^{2047}$. The first raw power exceeds $2^{4096}$ and all later numbered ones have positive epochs. There is no ordering assumption on two powers of the same epoch.

## Powers and their uniform residues

To descend from a producer at level $j\ge3$ with input $w$, define

```math
\operatorname{prior}_k(w)=
 U_k^{w_1-1}(E_k(\operatorname{tl}^2 w)).
```

At level $k+1$ the second output is the second output of $`U_k(\operatorname{prior}_k(w))`$ less two. Indeed two calls remain after forming this prior vector, and the last takes the preceding second less two as its head. Descend using $k=j-1,\ldots,2$. Write $`K_i,Y_i`$ for the first and third entries of the resulting input to $U_2$ for power $i$. The level one rule is $U_1(\langle x,y+2\rangle)=\langle y,\Psi(x)+2\rangle$. Two such calls apply $\Psi$ independently to $x,y$. Thus for $w_1=2k$ the level two formula of `evalR_two` is

```math
U_2(w)=\langle w_2-2,\ \Psi^{k+1}(w_3),\ \Psi^{k+1}(w_4-2)+2\rangle.
```

The descent preserves the input conditions. In particular $K_i$ is even and $Y_i\ge2$. We obtain `raw_pulse` in the form

```math
R_i=\Psi^{K_i/2+1}(Y_i)+8
   =40\cdot 2^{\Psi^{K_i/2}(Y_i)}.
```

The subtractions of two in the descent account for the offset $2j+4$ at the producer.

Use

```math
M=40\cdot 2^{512}3^{120}5^{256}.
```

The joined computation verifies a representative $`Q_0=40q_0`$ in $[0,M)$ with $`c_0=Q_0-8\ge512`$ and $`2^{c_0}\equiv q_0\pmod{M/40}`$. To see why this suffices, take $x_i=\Psi^i(x)$ for $x\ge0$. Starting at $i=2$, $x_i\ge512$ and $`x_i\equiv c_0\bmod 4`$. If $`x_i-c_0`$ is also divisible by $3^{\min(k,120)}5^{\min(k,256)}$, then $`2^{x_i}-2^{c_0}`$ vanishes to the next digit at both odd primes, up to the indicated caps. The periods divide $2\cdot3^k$ and $4\cdot5^k$ at the next digits. Both powers vanish modulo $2^{512}$. Multiplication by 40 and the fixed congruence give the induction step. In particular $\Psi^n(x)+8\equiv Q_0\bmod M$ for $n\ge258$.

All numbered powers after the first come from calls at levels at least 4. For these `stabilized_inputs` gives $K_i+2$ and $Y_i-2$ each as at least 220 pulse iterations on an input at least 2. To see this, the last two descents are through $\operatorname{prior}_3$ and $\operatorname{prior}_2$. The former gives a head at least 6. In the latter the final four calls of $U_2$ have enough iterations to make the inputs of the last two calls large. Indeed two calls give a head at least 1022, since a second entry is at least $\Psi^2(2)$. The level two formula then gives the claimed long iterations for the penultimate second and the last third less two. Thus $K_i/2$ itself exceeds 258. At the common height, the first $U_2$ on $E_2(\langle4,4,4,4\rangle)$ has head at least $\Psi^2(2)-2$. The second makes a stabilized second entry and the third takes it less two as head. This proves $`R_i\equiv Q_0\bmod M`$ also for $i=1$.

For higher precisions write $Q$ for the compatible raw center, interpreted separately at each prime. Take $Q=0$ at 2. At 3 and 5 take the limit of $\Psi^n(0)+8$ in the corresponding residues, retaining exponent class 0 modulo 4. Existence and agreement with $Q_0$ to the needed finite precisions follow by the same argument, since any two sufficiently long iterations agree. Write $c=Q-8$, $q=2^c$ at the odd primes, so $Q=40q$ there. These symbols are used for modular arithmetic only. Put $`\delta_i=R_i-Q`$.

## The phase invariant and its finite checks

Number boundaries from 0, the first one occurring after the prefix. At a boundary the configuration is

```math
\operatorname{DD}\big(P^p\,1000001101\,(XX)^x\,110,\ h,\ 0,\ v\big),
\qquad y=(p,x,h,j,a)^{\mathsf T}.
```

Here $j$ is the level and $a$ is the common producing level of the first two entries. We maintain the following facts.

1. The full vector has the size and history invariant, with $H=a,L=a-2,d=3$. Both front entries belong to the current epoch $e$ with pairs $(a,6),(a,4)$. There is no pending reset comparison. Each coordinate exceeds 161 and $j\ge a+10$.
2. Every power numbered so far has epoch less than $e$. Write $U$ for the largest power numbered so far. Each coordinate of $y$ is at most $2^{34}U$.
3. After the first boundary, $y$ is the exact affine image of the preceding boundary $y_{\rm old}$ and the 183 powers numbered in that phase. Their epochs relative to the preceding boundary are the same in every ordinary phase and are nonnegative.
4. The scalar residue recurrence below holds with the powers actually produced.

We first describe what the joined calculation verifies for prescribed remainders. We then prove the remainders used in each case. These arguments are local in execution order. A power can be used for a sign or remainder only after it exists, and the stronger depth estimate for a batch is needed only at its output boundary.

### Exact affine forms

For an integer source $w$, division by a positive stride $m$ with remainder $r$ acts as $(w-r)/m$. Once the choices are fixed, all scalar formulas are affine over the rationals in their inputs and the new powers. This includes the producing levels of compressed groups because their offsets per copy are fixed integers.

For a scalar value $w$ the stored constant $`w_*`$ and integer coefficients $t$ represent

```math
w=w_*+\sum_{i>0} t_i\frac{R_i-Q_0}{M}
       +\sum_{k=1}^5 t_{-k}\frac{y_{{\rm old},k}-o_k}{M}.
```

The reference $o$ may be rational. Negative indices are absent in the prefix. In the first ordinary phase the five added variables are formal increments evaluated at zero. In later phases they represent actual preceding coordinates relative to $o$. None of the reasoning requires their quotients by $M$ to be integral.

The first boundary has 467 numbered powers and $e=1378$. Write $B_0$ for its five by 467 coefficient matrix on the raw values. To obtain the return matrix $A$, add independent columns of size $M$ at the five input coordinates. Dividing the corresponding output columns by $M$ gives $A$. The first ordinary check verifies each of the inherited 467 columns equals $A$ times the corresponding input column. There are 183 new columns, locally numbered 468 through 650. Write $G$ for their coefficients on the raw values. The first output, including its constant, therefore has the exact form

```math
y'=Ay+b+G R,
```

where $R$ is the new column of powers. It suffices to retain these 183 new columns and the previous five coordinates. The reference $o$ is the vector of constant terms at boundary zero. The check called `restore` performs this substitution.

For the ordinary successor, start with this expression in free previous coordinates and a retained batch. Number the next powers 651 through 833 locally. Subtract $A$ times the entire current input from the output, clearing each row's denominator. The checker verifies cancellation of every old coefficient, equality of the remaining columns to the same $G$ with the indices translated by 183, and the same constant after correcting the references. Thus the affine formula is reproduced. In both ordinary checks the tape returns to the stated word and flag, with the stated frame profile. The action templates, small counts, height tests, choices of repeated bodies and their guards agree. The epoch increases by 387 with 46 uses of the extra reset increase. The relative epoch list agrees entry by entry. Neither the coefficient bound nor the number of variables carried to the next phase depends on the number of previous returns.

### Signs

For a comparison use the affine form of the difference. After multiplication by $M$ its true constant is

```math
b_* = Mw_*-\sum_{i>0}t_iQ_0-\sum_{k=1}^5 t_{-k}o_k .
```

In the first ordinary check omit the artificial increments at zero. For every nonconstant comparison the checker requires a positive index $i$ with nonzero coefficient whose epoch strictly exceeds all the other raw epochs present. When previous coordinates occur, the leading epoch must also be at least the preceding boundary epoch. The check on the norm is

```math
|b_*|+\sum_j |t_j|<2^{1460}.
```

Thus each lower raw power is at most $R_i/2^{2047}$. The previous coordinates are at most $2^{34}$ times a maximum strictly earlier by epoch than $R_i$, and so at most $R_i/2^{2013}$. The same bound holds for 1. The terms other than the leading one have total magnitude below $2^{1460-2013}R_i$. Since the leading coefficient is a nonzero integer, its sign decides the comparison. A constant comparison is evaluated exactly. A comparison involving only previous coordinates with uncancelled coefficients would fail the check. These are the inequalities `old_coordinate` and `phase_sign` after clearing a positive denominator for $`b_*`$.

Each output row at a boundary has norm below $M2^{32}$. At the first boundary this gives the required coordinate bound by the triangle inequality. At a subsequent one every retained previous coordinate is at most $U$ because a later batch is separated by $2^{2047}$ from the powers bounding it. Every raw variable and 1 are also at most $U$. The row bound therefore yields $|y_i|\le2^{32}U$, sufficient to renew the invariant by `output_bound`. The bound is checked again with the changed reference used at exit.

## A scalar recurrence for the residues

Use a subscript $m$ for the boundary after $m$ ordinary returns. Define $c_y(Q)$ by substituting $Q$ for every initial raw power in $y_0$, keeping the specified quotient remainders. Let $\mathbf 1$ be a column of ones of the indicated size and let $e_p$ be the first coordinate vector. The finite checks give

```math
\begin{aligned}
\big((c_y(Q))_i\big)_{i=2}^5 &=(3,-30,11+Q/2,6+Q/2)^{\mathsf T},\\
 A c_y(Q)+b+G\mathbf 1Q&=c_y(Q)-80e_p .
\end{aligned}
```

The identities are checked in both the constant and the coefficient of $Q$. In particular the $-80$ is the change at the center. Physical growth of the first coordinate uses the raw powers.

Set

```math
s=(0,-24,-10,-40,25),\qquad
 \lambda=-\frac{41579740005877786780611644851546338719043}{2^{76}5^{36}} .
```

Rows 2 through 5 of $A$ are $\lambda\alpha_i s$ for a column $\alpha$ with $s\alpha=1$. The first component of $\alpha$ is determined by the first row of $A\alpha=\lambda\alpha$, using $A_{11}=1$. The check verifies this identity and $`Ae_p=e_p`$. The last four entries of $\alpha$ admit a common denominator,

```math
28000482591704
\begin{pmatrix}\alpha_2\\\alpha_3\\\alpha_4\\\alpha_5\end{pmatrix}
=
\begin{pmatrix}-384092920831\\3625793707395\\-2389036234944\\-1620850393282\end{pmatrix}.
```

Since $s$ has first coordinate zero and $s\alpha=1$, we get $sA=\lambda s$. Define

```math
C_m=s(y_m-c_y(Q))=s y_m+62+\frac{15}{2}Q.
```

Writing $\delta_{\rm init}$ for the initial column of differences from $Q$ and $\delta^{(m)}$ for the batch in phase $m$, we have

```math
C_0=sB_0\delta_{\rm init},\qquad
 C_{m+1}=\lambda C_m+sG\delta^{(m)}.
```

Use $v_p$ for the exponent of prime $p$ in a rational or a compatible system of residues, with $v_p(0)=+\infty$. The joined check counts the nonzero coefficients and takes the minimum at each prime separately.

| Row | Nonzero coefficients | $v_2$ | $v_3$ | $v_5$ |
| --- | --- | --- | --- | --- |
| $sB_0$ | 40 | $-56$ | $-1$ | $-26$ |
| $sG$ | 55 | $-77$ | $-1$ | $-35$ |
| $\lambda$ | 1 | $-76$ | 5 | $-36$ |

The first nonzero index of $sB_0$ is 320 and its coefficient is

```math
d_{320}=\frac{959788023847956968254601260851}{2^{56}5^{26}}.
```

### Separation of pulse depths

Write $K=K_{320}$. The separation required here concerns the *inputs* to the last pulse iterations. We obtain it by descending from the producing levels.

Let $`H_*`$ be the ceiling at exposure of power 320 and $`r_*`$ the allowance there. The lemma `seed_ceiling` bounds $K$ by the second entry at production, hence by $`B(H_*,r_*)`$. For a later call at $`j>H_*`$ with head $u\ge m(r)$ and $`r\ge r_*`$, the first prior vector has head at least $B(j-1,u/2-1)$. This follows from `prior_floor` by grouping lower calls in pairs after the first two. Further descents preserve this lower bound by `descend_mono`. Since $`j-1\ge H_*`$ and $u/2-1$ exceeds $`r_*`$ by more than 2048 iterations, `age_gap` gives

```math
K_i\ge 2^{2048}(K+1)+2.
```

The joined check follows each actual producing level, including the penultimate group in a repeated reset. For the 39 remaining nonzero initial columns the producer is strictly above $`H_*`$. Those producers must occur later since $`H_*`$ already bounds every earlier call. The first boundary has $`a_0>H_*+2`$. Both entries brought into an ordinary phase were produced at its entering $a$, and all single calls and repeated groups start at or above this level. The checks give $a'>a$. This proves the same depth separation for every one of the 55 supported fresh powers on every completed return. The allowance never decreases. The partial exit needs only the uniform finite residues.

## The return number

For $j\ge4$, `phase_class` gives $K_i\equiv6\bmod144$ and `seed_center` gives

```math
K_i+2\equiv Y_i-2\equiv\Psi^{220}(0)\pmod{4\cdot5^{438}} .
```

Indeed a pulse is even, a pulse on an even input is 2 modulo 6, and one on an input that is 2 modulo 6 is 8 modulo 144. Apply this to $K_i+2$. At 5, a difference of inputs divisible by 4 gains two digits per iteration since

```math
v_5(16^u-1)=1+v_5(u)
```

for positive $u$, and 40 contributes another factor of 5. The formula follows by expanding a fifth power successively, starting with $16-1=15$. This gives the modulus in the seed congruence after 220 iterations.

In particular

```math
N=\frac{K-42}{36}
```

is a positive integer with $N\equiv3\bmod4$. We will prove that phases $0,\ldots,N-1$ are ordinary and phase $N$ exits.

### Exact valuation and leading digits

At 5 the first pulse starting from $c+2$ differs from $c$ by $120q$ and its quotient by 5 is $24q\equiv4\bmod5$. Each later pulse adds exactly two to the valuation. Starting instead at $Y_i$ changes the result after $j$ pulses by a multiple of $5^{438+2j}$. Hence

```math
v_5(\delta_i)=K_i+1,\qquad
 \frac{\delta_i}{5^{K_i+1}}\equiv4\pmod5.
```

The integer version in `valuation_center` replaces $c$ by a sufficiently long pulse iteration from 0. The remaining error is divisible by $5^{K_i+440}$.

For a supported power, `pulse_exp` also gives

```math
v_2(R_i)=3+\Psi^{K_i/2}(Y_i)\ge3+50K_i>76N+512 .
```

At 2 this is the valuation of $\delta_i$. At 3 every $\delta_i$ has valuation at least 120. It follows from the coefficient table and expansion of the scalar recurrence through $m\le N$ that

```math
v_2(C_m)\ge456,\qquad v_3(C_m)\ge119.
```

For the binary bound, even a fresh term losing 77 digits has at least one fewer multiplier than an initial term. The ternary multipliers gain five digits each.

At 5 the contribution $`\lambda^m d_{320}\delta_{320}`$ has valuation

```math
K-25-36m=17+36(N-m).
```

All other initial terms have at least 180 more digits by the depth separation. A fresh term introduced in phase $i<m$ has at least

```math
K+1+153-35-36(m-1-i)=197+36(N-m+i)
```

digits, using just 153 of the available depth gap. Thus no other term can affect the first 23 digits of the leading unit. This applies to any finite sum, independently of its length.

The finite calculation of the unit uses the following linear recurrence. At pulse depth $j\ge1$ put $m=2j-1$ and write

```math
\Psi^j(c+2)-c=4\cdot5^m u_j,\qquad
 A_m=\frac{16^{5^m}-1}{5^{m+1}} .
```

Expanding $`(1+5^{m+1}A_m)^{u_j}`$ and dividing the new difference by $4\cdot5^{m+2}$ gives

```math
u_{j+1}\equiv 2q A_m u_j\pmod{5^m}.
```

The expansion can be made on integer representatives, since a change of $5^m$ in $u_j$ vanishes to the required precision. Expanding the fifth power also gives $`A_{m+1}\equiv A_m\bmod5^m`$ and $A_m\equiv3\bmod5$. Thus from $m\ge23$ onward a single slope $\sigma=2qA_{23}$ works modulo $5^{23}$. It is 1 modulo 5, so its exponent is needed only modulo $5^{22}$. The lemmas `linear_tail` and `finite_formula` prove the finite reduction with a natural starting point $Y_i-2$ in place of $c$.

The computation `packet(23)` works modulo $4\cdot5^{50}$, enough to divide by $5^{27}$ at depth 14. It evaluates depths 13 and 14, checks the ratio of their normalized differences against the slope, then raises that slope to the remaining power. It uses $K\equiv c-2\bmod5^{23}$ and $N\equiv3\bmod4$ to determine the exponents. The unit of $\lambda$ requires $N$ modulo $4\cdot5^{22}$. The values modulo $5^{23}$ are

```math
\begin{aligned}
 \sigma &\equiv3083943448810156,\\
 \delta_{320}/5^{K+1}&\equiv5778062431036429,\\
 C_N/5^{17}
 &\equiv(\delta_{320}/5^{K+1})(5^{26}d_{320})(5^{36}\lambda)^N\\
 &\equiv11248909062484117.
\end{aligned}
```

### Ordinary and exceptional remainders

For every tested modulus $m$ the joined check verifies $m\mid30^6$ and coefficientwise divisibility by $m$ in the stored variables. The source constant gives the proposed remainder. In a division the checker also verifies the exact quotient identity in the constant and every coefficient. Positive indices contribute integers after division because $`M\mid R_i-Q_0`$. This proves the remainders throughout the opening and the first ordinary phase, where any formal input increments have value zero.

In a successor check the row on the actual previous coordinates after division by $m$ is

```math
\frac{1}{mM}(t_{-1},\ldots,t_{-5})=z s .
```

For each test the checker verifies the proportionality. In particular the coefficient on the first coordinate vanishes. Taking the product with $\alpha$ recovers $z$ since $s\alpha=1$. The minimum valuations of $z$ over these tests, including unselected repetition candidates, are

| Check | $v_2$ | $v_3$ | $v_5$ |
| --- | --- | --- | --- |
| Ordinary successor | $-156$ | 5 | $-73$ |
| Exit | $-141$ | 5 | $-76$ |

The remaining condition is that $z s(y_{\rm old}-o)$ be integral at the primes dividing $m$. Indeed the physical source $w$ is an integer by induction. For a proposed remainder $r$, the denominator of $(w-r)/m$ in lowest terms divides $m$. With the ordinary reference $`o=c_y(Q_0)`$ we have

```math
s(y_{\rm old}-o)= C_{\rm old}+\frac{15}{2}(Q_0-Q).
```

The correction vanishes to at least 514, 121 and 258 digits at the three primes. In ordinary phase $i$ with $1\le i<N$ the previous coordinate vector is $y_{i-1}$, so its scalar has at least $17+2\cdot36=89$ digits at 5. Together with the binary and ternary bounds this proves every ordinary remainder.

In phase $N$ the preceding scalar has only 53 digits at 5. Choose the integer $t$ computed by the Chinese remainder construction so that

```math
t\equiv5^{17}\cdot11248909062484117\pmod{5^{40}},
 \qquad v_2(t)\ge512,\quad v_3(t)\ge120,\quad
 t\alpha\in\mathbb Z^5.
```

Concretely take the least common multiple of the denominators of $5^{17}\alpha$ and multiply it by $M/5^{257}$. The resulting integer is invertible modulo $5^{23}$. Multiply it by the residue of the desired unit times its inverse, then by $5^{17}$. For this choice the valuation triples of $t$ and $t/\lambda$ are $(518,122,17)$ and $(594,117,53)$ respectively.

Add $t\alpha$ to the current representative and change the previous reference from $o$ to $o+(t/\lambda)\alpha$. This keeps all real coordinates identical because

```math
A((t/\lambda)\alpha)=t\alpha .
```

The sign calculation uses precisely this changed reference in the corrected constant. The scalar to test now contains $C_{N-1}-t/\lambda$. At 5, $C_N-t$ has at least 40 digits and the fresh contribution from phase $N-1$ has at least 221. Thus

```math
v_5(C_{N-1}-t/\lambda)
 =v_5\big((C_N-t-sG\delta^{(N-1)})/\lambda\big)\ge40+36=76.
```

The bounds at 2 and 3 are at least 456 and 117. The correction from $Q_0$ still vanishes to the required precision. This is enough even at the weakest exit test and explains why 23 digits of the unit suffice.

The first changed repetition guard occurs at action 9048, repeated body number 99, counting both from zero. The joined calculation checks the earlier templates, direct operations and competing residues. At this guard the limiting register is the height, with change $-20$. Its residue modulo 20 changes from 16 to 12. One can also see this change from the five formal columns of the first ordinary phase. Just before division at this guard, take the row for $h$, divide by 20 and multiply by $\alpha$. The resulting scalar is

```math
\beta=\frac{126224591303149443}{65536000000000000000000},
\qquad v_5(\beta)=-18 .
```

Thus $20\beta t$ is 0 modulo 4 and 1 modulo 5, using $t/5^{17}\equiv2\bmod5$. This gives a change of 16 modulo 20. The source $h-24$ used for the quotient therefore changes from 12 to 8 modulo 20. The exit calculation continues with its own tested remainders until the last sweep at offset 23521.

## Induction on the actual run

We can now apply the finite computations in sequence. For the opening and the prefix use the fixed finite residues, the history starting at the common configuration and the comparison bound. At each action these justify the choices on the existing counters. The tape identities give the next configuration. The vector lemmas supply the bounds and residues for newly produced entries. For a repeated body use induction on its finite number of copies with the endpoint bounds already established. This yields boundary zero, including the 40 initial scalar coefficients and their depths.

The first ordinary check gives boundary one. Suppose boundary $i$ has been reached with $1\le i<N$. Insert the actual preceding coordinates and actual retained powers into the successor calculation. The sign and ordinary remainder tests just proved apply at each action in order. At the output the affine identity, epochs, vector bounds and tape template recur. The depth argument applies to the new powers, so the scalar recurrence also continues. This proves the invariant through boundary $N$. The same action induction using the shifted reference then gives the exit word. All iterations here are over finite natural numbers. No test uses a magnitude or a depth assumption for a power whose producing call is still to come.

## Growth

The G12 hierarchy lemma `big_exp` gives

```math
b_j(2)\ge64 f_\omega(x)+64\qquad (x\ge2,\ j\ge x+2).
```

For a producer at $j\ge3$, `raw_lower` gives $R\ge b_j(2)$ from the lower bound on its second entry. For a producer with head at least $m(r)$, `K_big` also gives $`K_i\ge b_{j-1}(2)`$ by the first prior descent.

The joined calculation uses the following chain of power indices.

~~~text
3 7 11 50 54 57 60 63 66 70 108 114 117
120 123 126 128 130 132 137 140 143 145 150 152 156
233 238 240 243 246 249 295 298 301 303 307 317 320
~~~

Power 3 was produced at level 7. On each edge let $R$ be the preceding power, $j$ the next producing level and $b$ the subtraction in the next entry. The checked comparisons are $R\le4b\le4(2j+6)$. We start with

```math
R_3\ge b_7(2)\ge64 f_\omega(5)+64\ge64\cdot38+64,
```

since $`f_\omega(5)\ge f_2(5)=160`$. If $R\ge64x+64$ for $x\ge2$, the edge gives $j\ge8x+5$ and the next power is at least $64 f_\omega(x)+64$. After the 37 edges through power 317 this yields

```math
R_{317}\ge64 f_\omega^{37}(38)+64.
```

The last edge gives the actual producer level $H$ of power 320 at least $f_\omega^{37}(38)+3$. Therefore

```math
K\ge b_{H-1}(2)\ge64 f_{\omega+1}(38)+64,\qquad
 N>f_{\omega+1}(38).
```

The initial boundary has $`a_0>R_{320}\ge K>N`$. On each ordinary return the check gives

```math
4p'\ge R_{646},\qquad 8a'\ge R_{649}
```

in the numbering of the first return, translated by 183 for the successor. Both producing levels are at least $a+2$. Applying `big_exp` at $a$ gives

```math
p'\ge16 f_\omega(a),\qquad a'\ge8 f_\omega(a).
```

By induction, using monotonicity on arguments at least 2, $`a_i\ge f_\omega^i(N)`$ for $0\le i\le N$ and $`p_i\ge16 f_\omega^i(N)`$ for $1\le i\le N$. In particular

```math
p_N\ge16 f_{\omega+1}(N).
```

## First halt and final population

The last DD has flag 0, positive height $h$, valid vector $t$ and left word

```math
P^A X\,11101\,(XX)^b Z_b X^6P^c
```

with $b>0$. The exit check gives $A\ge p_N-29$ and $h>3p_N+1$. Together with the opening chain, the input to the producer of power 320 and the ordinary growth inequalities, this is the middle segment required by `conditional_bound`. For the natural number functions $a,p$ in that statement extend the boundary values arbitrarily beyond $N$. Only indices through $N$ occur in the hypotheses.

Since $(XX)^bZ_b=X^{2b-1}P$, the sweep in F crosses the suffix up to the displayed `11101`. It crosses each $X$ unchanged and each $P$ as $B_p$, preserving the number of ones. The last five reads are `F1`, `H0`, `E1`, `F1`, `H1`. The last transition writes 1, moves right in the machine convention and enters Z. The opening, all intervening turns and all counter sweeps have been accounted for without an earlier entry into Z.

Write $n$ for the number of transitions from blank A to this last DD and $\Sigma t$ for the sum of the vector entries. Counting the three initial steps, the crossed blocks and the final five transitions, `terminal1RB` gives

```math
\begin{aligned}
 T&=n+2(h+\Sigma t)+6|t|+4b+5c+21,\\
 S&=h+\Sigma t+4|t|+3A+2b+3c+13.
\end{aligned}
```

Each transition increases the number of ones by at most one. The final write leaves an existing 1. Thus $T>S$. Also $S>h>p_N$ and $f_{\omega+1}$ is nondecreasing on arguments at least 2. The bound in `terminal1RB_bounds` uses $S\ge3(p_N-29)$, which also suffices. We conclude

```math
\boxed{T>S>f_{\omega+1}(f_{\omega+1}(38)).}
```

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
