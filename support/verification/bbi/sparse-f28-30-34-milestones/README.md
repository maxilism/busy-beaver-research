# F28 Sparse FOREST Champions (30 to 34 Instructions)

maxilism · CC BY 4.0

This package defines seven instruction-limited sparse Turing machines built on a 28-instruction left-sentinel adaptation (`F28`) of hzyhhzy's 26-transition four-symbol `FOREST` parser (`BB(20)`). Every machine starts on a blank tape, preserves a dedicated left sentinel throughout the `FOREST` descent, and proves strict lower bounds for $`\mathrm{BB}_i`$, $`\Sigma_i`$, $`\mathrm{num}_i`$, $`\mathrm{BLB}_i`$, and $`\mathrm{BB}_{\mathrm{clean},i}`$ across 30 to 34 defined instructions.

Let $T_9 = 10 \uparrow\uparrow 9$ and $\alpha = \omega^{\omega^{\omega+2}+1} > \omega^{\omega^\omega}$. In the shifted fast-growing hierarchy of hzyhhzy's `FOREST` paper ($`F_0(x) = x + 1`$, $`F_{\beta+1}(x) = F_\beta^{x+1}(x)`$, $`F_\lambda(x) = F_{\lambda[x]}(x)`$ with $`\varepsilon_0[n] = \theta_n`$), crossing from uppercase $F_\beta$ to Wainer's lowercase $f_\beta$ uses the upstream `FOREST` CNF fundamental-sequence convention (under which $`F_\beta(x) \ge f_\beta(x)`$ for every $\beta \le \varepsilon_0$ and $x \ge 1$). Let $M_2$ denote the final tape width of the $S_6$ round and $M_3$ denote the final tape width of the restarted $`S_{M_2+2}`$ round. The [proof](PROOF.md) establishes

```math
M_2 > F_{\alpha}(T_9) > f_{\omega^{\omega^\omega}}(10 \uparrow\uparrow 9), \qquad
M_3 > F_{\varepsilon_0}(M_2 - 1) > F_{\varepsilon_0}\!\left(F_{\alpha}(T_9) - 1\right).
```

In particular, `BBI31_F28` (31 defined instructions) improves on the published lower bound at 35 instructions. By monotonicity $`\mathrm{BB}_i(31) \le \mathrm{BB}_i(35)`$, so this comparison is strictly between proven lower bounds.

| Name | Inst | Shape | Init | Target metrics | Tape outcome | Proven lower bound | Table SHA-256 (first 16) |
|---|---:|---|---|---|---|---|---|
| `BBI30_F28` | 30 | `10x5` | `1RB` | $`\mathrm{BB}_i(30),\ \Sigma_i(30)`$ | Halts on $`1\,0\,3^{M_2}`$ | $`> F_{\alpha}(T_9)`$ | `18bbad641f2dec64` |
| `NUMI31_F28` | 31 | `11x5` | `3RB` | $`\mathrm{num}_i(31)`$ | Halts on pure $1^{M_2}$ | $`> F_{\alpha}(T_9)`$ | `ce31cfed3f6ec075` |
| `BLBI32_F28` | 32 | `10x5` | `1RB` | $`\mathrm{BLB}_i(32)`$ | Blanks (non-halting, 0 premature blanks) | $`> F_{\alpha}(T_9)`$ | `7e39b561b7586dfa` |
| `BBI31_F28` | 31 | `11x5` | `1RB` | $`\mathrm{BB}_i(31),\ \Sigma_i(31)`$ | Halts on $`1\,0\,3^{M_3}`$ | $`> F_{\varepsilon_0}(M_2 - 1)`$ | `02165e7143e475f3` |
| `NUMI32_F28` | 32 | `12x5` | `3RB` | $`\mathrm{num}_i(32)`$ | Halts on pure $1^{M_3}$ | $`> F_{\varepsilon_0}(M_2 - 1)`$ | `27b2fbf7d52bd565` |
| `BLBI33_F28` | 33 | `11x5` | `1RB` | $`\mathrm{BLB}_i(33)`$ | Blanks (non-halting, 0 premature blanks) | $`> F_{\varepsilon_0}(M_2 - 1)`$ | `f66c3968adf3c5f6` |
| `BBCLEAN34_F28` | 34 | `13x5` | `1RB` | $`\mathrm{BB}_{\mathrm{clean},i}(34),\ \mathrm{BLB}_i(34)`$ | Halts on blank tape (`first_blank == halt`) | $`> F_{\varepsilon_0}(M_2 - 1)`$ | `5d75c4cae4aec05f` |

All seven transition tables live in [champions.json](champions.json). Undefined slots are serialized as `null`, halt immediately in zero steps, and contribute zero instructions. Five tables (`BBI30_F28`, `BLBI32_F28`, `BBI31_F28`, `BLBI33_F28`, and `BBCLEAN34_F28`) start with `1RB`. The two `num_i` tables (`NUMI31_F28` and `NUMI32_F28`) start with `3RB`: they apply the physical `1 <-> 3` symbol conjugacy to the canonical `1RB` tables (mapping sentinel `4` to physical `3` and spare `2` to literal `1`) plus one extra sentinel-erasing instruction so the terminal tape contains pure consecutive literal `1`s.

## Verification

Run the standalone Python 3.10+ checker with assertions enabled:

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py
```

The checker verifies all table hashes and instruction counts, confirms all 28 core `F28` transitions and 6,484 exhaustive small-forest rounds (both adjacent and gapped sentinels, both normal and fused `[0, 0]` exits), replays every machine from a blank tape through round 200 of `S_6` (`80,366` or `80,367` steps, `H = 166`, `len = 83`), checks end-to-end exit behavior on `M = 0` and `M = 1`, audits every writer and reader of the left sentinel to prove zero premature blanks, and validates the exact rational lower-bound `W_p(h)` chain, CNF ordinal normality, and restart threshold inequalities.

## Provenance and License

The 26-transition four-symbol `FOREST` parser (`S, P, B, R, K, A, F, T` on symbols `{0, 1, 2, 3}` with `(K, 0)` undefined) is credited to hzyhhzy's `BB(20)` `root-20` machine. Adding `(K, 0) -> 3LK` produces the 27-transition self-restarting `FOREST` beeper, and adding `(S, 4) -> 4RK` produces the 28-instruction bounded-restart core `F28` used by all seven sparse machines here.

Original contributions by maxilism in this package are licensed under [CC BY 4.0](LICENSE). Upstream attribution and terms are retained.
