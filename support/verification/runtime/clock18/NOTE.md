# An upper clock for the 18-state roromachine14 blank run

Original time-bound argument and structural replay by **maxilism** ([CC BY 4.0](../../../../LICENSE)). Not a bound on all 18-state machines, and not a runtime comparison to `R18c`.

Let `T` include the first transition writing into Z, once. For the three literals in the reconstructed [`support/verification/bb-x-2/r4-5d/proof/BB18_R4_5D.v.in`](../../bb-x-2/r4-5d/proof/BB18_R4_5D.v.in) named `BB18_roro` (the Champions rev. 12384 BB(18) row), `tm` (canonical R4-5D), and `tm_0RB` (its 0RB twin), the result is

```text
T(roro) < 2*k4 + 1 <= T(5D) = T(twin) - 1 .
```

Here `k4` is the **5D** stage index, not the incumbent's. The key new estimate, in the incumbent's own parameters, is

```text
b = 3*r2 + 100,    Q = 65536*(b + 1),    T(roro) <= Q^(2*b + 15).
```

We bound the path length of the explicit derivation `run_BB18_roro_gen` in `New18.BB18_R4_5D`.

### Stage budget

Write `F_m(a) = F m a`, `U_m(a) = U m a`, with `F_m(a) >= a+4` (`a >= 1`) and `U_m(a) >= a+4` (`a >= 2`). Put `L = R2 = 3*r2 + 1`. The incumbent runs 338 moves to `G0(11; rl([2,2,2,2,0,1,0,2]))` with blank tail, followed by three sweeps in `run_BB18_roro_gen`:

| sweep | main outputs | next G1 argument | following selection |
|---|---|---|---|
| `Uc(0,4,11)` then exit with 4 | `x0 = Uc(0,4,11)` | `R0 = x0 + 9 = 3*r0` | R3 |
| `Uc(0,r0-2,11)`, `G0_U(r0-1,2,...)`, exit with `r0` | `x1`, `y1 = U_(r0-1)^2(x1)` | `R1 = y1 + 2*r0 + 1 = 3*r1` | R4 |
| `Uc(0,r1-2,11)`, `G0_U(r1-1,3,...)`, exit with `r1` | `x2`, `y2 = U_(r1-1)^3(x2)` | `R2 = y2 + 2*r1 + 1` | R5, K reading zero |

Since `r0 >= 12` and `r1, r2 >= 20`, we have `R0 < R1 < R2 = L`, and all outer and nested intermediate arguments are bounded by `L`.

### Cost tree, residual local work, and hierarchy gap

Expanding each `G0_Uc`, `G0_U`, `G0_H_3k*`, `C_step_1`, `G0_exit`, `G0_push`, `G1_R*` into sibling children (decreasing rank within the U family and then within the F family) gives root-to-leaf edge height at most `2b + 10` and fanout `< Q = 65536(b+1)` where `b = L + 99 = 3*r2 + 100`.

Every allowed detour atom (`B0, F1, G0, P0, O0`) costs at most 6 moves on `roro` (checked with open exterior by [`replay.py`](replay.py)), `execM` uses explicit fuel `96` (at most 576 moves), and each scan rule (`walk*`, `pair*`, `tri*`) costs at most `18n` concrete moves. [`replay.py`](replay.py) audits all fixed bodies in `BB18_R4_5D.v` and confirms pointwise maxima of `(6, 2, 4)` for `(#execM, #explicit atoms, #scan calls)`, so every node's residual local cost is `< Q`. Summing over `<= Q^(2b+11)` nodes yields `T(roro) <= Q^(2b+15)`.

With `W = f_w2` and `X = W(W(f_wk 13 11))`, `Roro_r2_upper` gives `X >= 2*r2 + 2 >= 42`, so `b <= 4X`, `Q <= 2^X`, `2b+15 <= 9X`, and

```text
T(roro) <= 2^(9 X^2) <= 2^(2^X) <= f 3 X <= W(X) <= W(W(X)).
```

By `W14_k4_lower` and `score_exact`, `W(W(X)) < 2*k4 + 1 <= T(5D)`. Finally `twin_0RB_strict_steps` adds one pre-halt move on `5D_0RB`, and physical `K0 = 1RZ` adds one move on both.

### Verification & evidence boundary

```sh
python3 -IB support/verification/runtime/verify.py check 18 --cache <DIR>
```

Reconstructs `BB18_R4_5D.v` from pinned sources, runs [`replay.py`](replay.py), freshly compiles `BusyCoq` and `New18.BB18_R4_5D` with Coq 8.20.1, verifies all 7 theorems in [`assumptions.v`](assumptions.v) (`run_BB18_roro`, `BB18_roro_score_exact`, `Roro_r2_upper`, `W14_k4_lower`, `score_exact`, `sigma_lower_bound`, `twin_0RB_strict_steps`) print `Closed under the global context`, and runs recursive `coqchk`. The recursive cost-tree bound and hierarchy inequality above are a paper proof using those Coq-verified endpoints.
