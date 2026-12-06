# A charged decrement tree for the 15-state pair

Original runtime argument and checks by **maxilism** ([CC BY 4.0](../../../../LICENSE)). Let `J` be the BB(15) literal in [Champions, revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384) (`J15_fw13`), and `W` be `W2_S` (both strings in [`rules.py`](rules.py)). From blank, including the first `1RZ` action, **T(J) < T(W)**. In fact, with the functions of `JZ_UB.v`,

```text
T(J) <= f_wk(16,38) <= f_w2(f(14,2)) < N(W) < T(W),
```

where `N` is the number of marks immediately *before* the halt action. The upper bound is on actions, not marks.

### Local accounting for J

Use the `CI,CO,SW,RQ` encodings of `BB15_J15_fw13.v` (in pinned `jeff87654/busy-beaver@830ef24141c48b7e779e4d8a024440ea6e36c26f`). A digit `d` is `1^d 0`; concatenating these encodes a list. `L|Q>|R` scans the first bit of `R`, `L|Q<|R` the first of `L`; both strings run nearest-first; `#` is unending zero. `CI(x)` is `#|H<|1^x 0 [...]`; `CO(a)` is `001#|F>|1^a 0 [...]`; `SW` after `j` passes is `1^y (01)^j 0l|F>|0 [...]` (inner `l = #`, outer `l = 01#`).

| action | cost | effect |
|---|---:|---|
| inner-enter | `x+1` | CI to SW(0, x+1) |
| outer-enter | `a` | CO to SW(0, a) |
| pass | `P(y)=2y+8` | consume digit 1, increase j by 1, y unchanged |
| big | `E(j,y)=y+2j+6` | consume one unit of first non-one digit, reach `l` scanned left in A |
| inner-turn | `1` | A on inner blank to H on next blank |
| reset | `26` | A on outer context, right starts 101: make CO(4) |
| expand | `6c+13` | A on outer context, right starts `1^(3c+3)0`: make CI(2) with c+1 digits 2 and separator |
| inner-end / outer-end | `X(j,y)=y+2j+8` | no more digits: make CO / RQ on merged `1^(y+2j+1)` |
| finish | `3k+1` | RQ(3k) to writing halt |

[`rules.py`](rules.py) symbolically checks all ten parametric word rows over opaque tails and arbitrary exponents. The blank prefix is 1,012 literal actions to state F, head −44, `CO(4)` with fourteen digits 2, verified by exact mark-set equality in [`verify.py`](verify.py).

### Exact cost recursion (mathematical naturals)

The paired routines `inner(m,x)` and `outer(m,a)` return the new accumulator and elapsed actions for one decrement of a digit `d ≥ 2` behind `m` ones, restoring those `m` ones:

* `inner(m,x)`: put `y = x+1`; charge `y + m P(y) + E(m,y) + 1`. If `m = 0` return `x+4`; else start at `2` and loop `x+2` calls to `inner(m-1)`.
* `outer(m>0,a)`: charge `a + m P(a) + E(m,a) + 26`. Start at `4` and loop `a+1` calls to `outer(m-1)`.
* `outer(0, 3c+1)`: charge `a + E(0,a) + 6c + 13`, set `n = c+1`, apply `inner(i)` for `i = 0, ..., n-1` from `2` ending at `v`, charge `v+1 + n P(v+1) + X(n,v+1)`, and return `v + 2n + 2`.

From the 1,012-step endpoint, apply `outer(m)` for `m = 0, ..., 13`, giving final accumulator `A = hoc 0 14 4` and cost sum `S`, then exhaust fourteen unit digits and finish (`RQ` has `A+29` ones, divisible by 3 by `J_gen`):

```text
T(J) = 1012 + S + A + 14 P(A) + X(14,A) + A + 29 + 1.
```

### Size of the cost tree and hierarchy comparison

Attaching each invocation as a tree node (loops add siblings, not nesting), extensivity (`ho_ge`, `h_ge`) bounds every accumulator argument and result by `A`, maximum edge depth is at most `A + 15`, branching is at most `D = A + 100`, and each node's local cost is `< D³`. Hence

```text
T(J) < D^(A+19) <= 2^(D^2).
```

From the published W2 proof package [`support/verification/bb-x-2/w2/`](../../bb-x-2/w2/) (`Joined15.same_function`, `BB15_W2_cmp.J15_hoc_ub`, `JZ_UB`), `A + 20 <= V = f_wk(15, 38)`. For `V >= 38`, `(V+100)^2 <= 2^V`, so `2^(D^2) <= f_3(V) <= f_wk(15, V) <= f_wk(16, 38) <= f_w2(38) <= f_w2(f(14, 2))` (via `U_f14_2_ge_38`). By `BB15_W2_cmp.W2S_bound`, `W2_S` halts from blank with pre-halt marks `N(W) > f_w2(f(14, 2))`, and `T(W) >= N(W) + 1 > T(J)`.

### Evidence boundary & replay

```sh
python3 -IB support/verification/runtime/verify.py check 15 --cache <DIR>
```

Checks source digests, transition tables, wiki row, exact 1,012-step boot, all 10 parametric symbolic rows, and the concrete `outer(0,4) = (40, 657)` control. The composition, cost-tree bound, and hierarchy comparison above are paper proofs using the named Coq theorems in `support/verification/bb-x-2/w2/` and pinned upstream `JZ_UB` / `BB15_J15_fw13`.
