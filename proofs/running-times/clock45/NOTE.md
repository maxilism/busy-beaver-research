# Two clocks with a common middle (G45Q16 vs G45Q17)

Original clock analysis and verification code by **maxilism** ([CC BY 4.0](../../../LICENSE)). Let 16 and 17 here mean **G45Q16 and G45Q17**, not the wiki's J machines (see [`../wiki45/NOTE.md`](../wiki45/NOTE.md) for the predecessor comparison). From blank A, with the physical `N0 = 1RZ` counted, the difference of their activities is

\[ T_{17} - T_{16} = 4X + 153 + D + (2k + 5)(a' - a) > 4X + 153. \]

**Inputs from prior work.** Uses `machines/G45Q{16,17}.v.in` and `cert/Residue.v` in [`proofs/binary/productivity-16-17/`](../../binary/productivity-16-17/) (in particular `residue45`: `X45 ≡ 2 (mod 9)`). Our additions are the charged action words, their all-input ISL checks, the weighted recursion, and the cancellation argument.

### The local calculation

Write `rl(ds)` for digits concatenated as unary words `1^d 0`. In `L | R`, `L` is written nearest first, `R` in increasing position; the cut is before position 0. `F` and `E` scan 0; `H` and `G` in left-facing notation scan −1.

* `CI(x,ds;R)` has all-zero `L`, state `H`, right `1^x 0 rl(ds) R`.
* `CO(a,ds)` has `L = 001` padded by zeros, `F`, right `1^a 0 rl(ds)` padded by zeros.
* `SW(l,j,y,ds;R)` has `L = 1^y (01)^j 0 l`, `F`, right `0 rl(ds) R` (`l = 0∞` inner, `l = 01 0∞` outer).
* `EX(B)` has `L = 1` padded by zeros, `E`, right `0 1^B` padded by zeros.

1. Entering `SW` costs `x+1` from `CI` (`(0,x+1)`) or `a` from `CO` (`(0,a)`). Passing a unit digit costs `2y+8`. A digit `d ≥ 2` costs `y+2j+6` to arrive in `G`. On exhaustion: inner exit costs `y+2j+8` to `CO(y+2j+1; R)`; outer exit costs `y+2j+6` to `EX(y+2j+2)`.
2. Inner `G0` costs 1 to `H`, giving `Ilocal(m,x) = 2x + 9 + m(2x+12)` and inner exit `2x + 10 + n(2x+12)`.
3. Outer `G` with `m > 0` costs 25 more actions to `CO(5, [1]^(m-1), a+2, d-1, ds)` (total `2a + 31 + m(2a+10)`). For `m = 0`, `a = 3t+2`, `6t+15` actions enter `CI(3, [2]^(t+1); 0 S)` (total `2a + 6t + 21`). Exhausting `n` unit digits from `CO(a)` to `EX(a+2n+2)` costs `E(a,n) = 2a + 6 + n(2a+10)`.
4. At `EX(3t+1)` on 16 or `EX(3t+2)` on 17, the refills cost the **same function** `6t+31`, yielding `CO(5, [2]^t + [1])` on 16 and `CO(5, [2]^t)` on 17. At `EX(3j+3)`, either halts in `3j+5` moves including `N0 = 1RZ`.

[`certificate.py`](certificate.py) checks all move-word identities universally over arbitrary nonnegative integer parameters using `libisl.so.23` exact integer-set operations, and [`replay.py`](replay.py) replays both blank boots (`1087` and `1214` moves).

### Lifting the weights and strict cancellation

[`clock.py`](clock.py) specifies `inner(m,x)` and `outer(m,a)` over mathematical naturals. Booting to `CO(5, [46] + [1]^r)` (`r = 2, 4`) and applying level-zero `outer` **45 times** gives the common pair `(X, U)` with `X = 9u+2` (`k = (X+7)/3 = 3u+3`). First exits reach `EX(3k+1)` / `EX(3(k+1)+2)`; refills differ by 6. Chaining `outer` from 5 over levels `0 .. k−1` gives common `(a, C)`. Machine 17 executes one additional level-`k` reduction `(a', D) = outer(k, a)` with `a' > a`. Both then have `l = k+1` unit digits and halt from `EX(B(v))` (`B(v) = v + 2l + 2`):

```text
T_16 = 1087 + U + E(X,3) + 6k+31     + C     + E(a,l)  + B(a)+2
T_17 = 1214 + U + E(X,5) + 6(k+1)+31 + C + D + E(a',l) + B(a')+2 .
```

Subtracting gives `T_17 − T_16 = 4X + 153 + D + (2k+5)(a' − a) > 4X + 153`, whose algebraic identity and positivity are also checked in [`../ClockJoin.lean`](../ClockJoin.lean) (`MoveJoin.clocks`, `MoveJoin.strict`).

Replay with `python3 -IB proofs/running-times/verify.py check 16-17 --cache <DIR>`.
