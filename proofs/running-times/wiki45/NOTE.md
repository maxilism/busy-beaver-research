# Both wiki predecessor clocks fit below G45Q16

Original clock analysis and verification code by **maxilism** ([CC BY 4.0](../../../LICENSE)). Count one action per literal instruction from blank A, including the writing `1RZ`. Let `U = JZ_UB`, `W_L = U.f_wk L`, and use the published G45 verification package [`proofs/binary/productivity-16-17/`](../../binary/productivity-16-17/) together with pinned upstream `BB16_J16_w2.v`, `BB17_J17_w2_champ.v`, and `JZ_UB.v`. The result is

```text
max(T(J16_w2), T(J17_champ)) <= threshold < T(G45Q16) < T(G45Q17),
threshold = U.f_w2 (U.iter 4 U.f_omega (U.f 15 2)).
```

This is a time upper bound on both predecessors, derived from the tape rules on paper with universal executable local action-word checks ([`verify.py`](verify.py)) and a Coq 8.20.1 arithmetic certification ([`../overhead/PredecessorBudget.v`](../overhead/PredecessorBudget.v), theorems `old16_clock` and `old17_clock`).

## Charging the two literals

Use `CI,CO,SW,EX,rl` as in `BB16_J16_w2.v` and `BB17_J17_w2_champ.v`. Machine-specific constants `(16, 17)`: outer seed/reset `s = (5, 4)`, inner chain seed `b = (3, 2)`, outer residue `r = (2, 1) (mod 3)`, outer positive-level reset `reset = (25, 26)`, outer level-0 transfer constant `e = (15, 13)`.

With `P(y) = 2y+8`, `H(j,y) = y+2j+6`, and `E(a,n) = a + n P(a) + H(n,a)`:

* `Inner(m,x)`: charge `y + m P(y) + H(m,y) + 1` (`y = x+1`). If `m = 0` return `x+4`; else loop `x+2` calls at `m-1` from `2`.
* `Outer(m>0,a)`: charge `a + m P(a) + H(m,a) + reset`; loop `a+1` calls at `m-1` from `s`.
* `Outer(0,3t+r)`: charge `a + H(0,a) + 6t + e`, apply `Inner(i)` for `i = 0, ..., t` from `b` ending at `v`, charge `v+1 + (t+1)P(v+1) + H(t+1,v+1) + 2`, and return `v + 2(t+1) + 2`.

Exact symbolic specifications live in [`../predecessor_clock.py`](../predecessor_clock.py).

* **J16_w2:** 172-move boot to `CO(5; [3])`, two level-0 calls to `g = G(44)`, `E(g,1)` to `EX(3k+9)`, refill in `6k+56` to `CO(5; [3] ++ [2]^k)`, repeat both level-0 calls, apply levels `1..k` from `g` to `A = hoc(1,k,g)`, pay `E(A,k+1)` to `EX(3j+4)`, and `9j+28` moves to `Z`.
* **J17_champ:** 135-move boot to `CO(4; [6,1])`, five level-0 calls to `g = G^5(4)`, `E(g,2)` to `EX(3k+7)`, refill in `6k+42` to `CO(4; [1] ++ [2]^(k+1))`, apply levels `1..k+1` from `4` to `A = hoc(1,k+1,4)`, pay `E(A,k+2)` to `EX(3j+6)`, and `3j+8` moves to `Z`.

[`verify.py`](verify.py) checks all local words universally via `libisl.so.23` and [`../clock15/rules.py`](../clock15/rules.py); [`../check-wiki45/spot.py`](../check-wiki45/spot.py) provides independent concrete discriminators directly from the wiki literals.

## Bounding the charged tree and spending the unused iterate

With `D = A + 100`, extensivity bounds every node's accumulator by `A` (including J17's reset since `g = 3k+1 < 4 + 6(k+1) <= A`), edge depth is at most `2A+2`, branching is `< D`, and local cost per node is `< D³`, giving

```text
T < D^(2A+6) <= 2^(3 D^2) = 2^(3 (A + 100)^2).
```

[`../overhead/Absorb.v`](../overhead/Absorb.v) (`clock_absorb`) and [`../overhead/PredecessorBudget.v`](../overhead/PredecessorBudget.v) (`old16_clock`, `old17_clock`) certify in Coq 8.20.1 that this upper bound plus the reached register equations (`J_hoc_ub` / `K_hoc_ub` and `J16_Z_ub` / `J17_Z_ub` in `BB16_G6_cmp.v`) imply `T <= threshold`. Finally, `Published.PredecessorOrder.named_predecessors`, `Cert.Residue.improves`, and `Cert.Physical.Phys16.lift` give `threshold < 2j'+3 <= T(G45Q16)`, and [`../clock45/NOTE.md`](../clock45/NOTE.md) gives `T(G45Q16) < T(G45Q17)`.

Replay with `python3 -IB proofs/running-times/verify.py check 16-17 --cache <DIR>`.
