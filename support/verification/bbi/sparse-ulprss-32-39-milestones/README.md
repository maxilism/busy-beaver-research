# Sparse ULPrSS Champions (32 to 39 Instructions)

maxilism · CC BY 4.0

This package defines seven canonical `1RB` instruction-limited sparse Turing machines built on a unified 30-instruction `NO-S1` unbounded-jump LPrSS core (`CORE_30`, 8 states, 7 symbols). Eliminating the dedicated `S1` state from the 34-instruction sparse ULPrSS controller saves 4 core instructions while preserving exact difference-stack termination below $\varphi_\omega(0)$ and full Veblen stack simulation. Because every machine writes `#` (symbol `1`) on its first move, each halting table simultaneously witnesses $`\mathrm{BB}_i`$, $`\Sigma_i`$, and literal consecutive ones $`\mathrm{num}_i`$ on a single contiguous block $1^N$ without requiring a symbol conjugate.

Let $F_\alpha$ denote the shifted Veblen fast-growing hierarchy ($`F_0(x) = x + 1`$, $`F_{\alpha+1}(x) = F_\alpha^{x+1}(x)`$, $`F_\lambda(x) = F_{\lambda[x]}(x)`$) with $`\varphi_\omega(0)[x] = \varphi_x(0)`$ and $`\zeta_0 = \varphi_2(0)`$.

| Name | Inst | Shape | Init | Target metrics | Tape outcome | Proven lower bound | Table SHA-256 (first 16) |
|---|---:|---|---|---|---|---|---|
| `BBI32_ULPRSS` | 32 | `8x7` | `1RB` | $`\mathrm{BB}_i(32),\ \Sigma_i(32),\ \mathrm{num}_i(32)`$ | Halts on pure $1^N$ | $`> F_{\varphi_5(0)}(10^{10}) + 100`$ | `0056f851f09fef20` |
| `BBCLEAN34_ULPRSS` | 34 | `9x7` | `1RB` | $`\mathrm{BB}_{\mathrm{clean},i}(34),\ \mathrm{BLB}_i(34)`$ | Halts on blank tape (`first_blank == halt`) | $`> F_{\varphi_5(0)}(10^{10}) + 100`$ | `be22a811d99ab381` |
| `BBI34_ULPRSS` | 34 | `8x7` | `1RB` | $`\mathrm{BB}_i(34),\ \Sigma_i(34),\ \mathrm{num}_i(34)`$ | Halts on pure $1^N$ | $`> F_{\varphi_{20}(0)}(10^{10}) + 100`$ | `af112832cb8a67b2` |
| `BBCLEAN36_ULPRSS` | 36 | `9x7` | `1RB` | $`\mathrm{BB}_{\mathrm{clean},i}(36),\ \mathrm{BLB}_i(36)`$ | Halts on blank tape (`first_blank == halt`) | $`> F_{\varphi_{20}(0)}(10^{10}) + 100`$ | `f1cd033be7ebdc95` |
| `BBI36_ULPRSS` | 36 | `10x7` | `1RB` | $`\mathrm{BB}_i(36),\ \Sigma_i(36),\ \mathrm{num}_i(36)`$ | Halts on pure $1^{N_5}$ | $`> F_{\varphi_\omega(0)}^4\!\left(F_{\zeta_0}(10^{10})\right) + 100`$ | `0de25b0fb8047426` |
| `BLBI38_ULPRSS` | 38 | `10x7` | `1RB` | $`\mathrm{BLB}_i(38)`$ | Blanks (0 premature blanks, all parities) | $`> F_{\varphi_\omega(0)}^4\!\left(F_{\zeta_0}(10^{10})\right) + 100`$ | `0eef5e0eb3518121` |
| `BBCLEAN39_ULPRSS` | 39 | `12x7` | `1RB` | $`\mathrm{BB}_{\mathrm{clean},i}(39),\ \mathrm{BLB}_i(39)`$ | Halts on blank tape (`first_blank == halt`) | $`> F_{\varphi_\omega(0)}^4\!\left(F_{\zeta_0}(10^{10})\right) + 100`$ | `17372eb84f58a4b9` |

All seven transition tables live in [champions.json](champions.json). Undefined slots are serialized as `null`, halt immediately in zero steps, and contribute zero instructions. Full derivations appear in [PROOF.md](PROOF.md).

## Verification

Run the standalone Python 3.10+ checker with assertions enabled:

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py
```

The checker verifies all compact-JSON SHA-256 hashes and instruction counts, validates `CORE_30` against the exact `NO-S1` turn law across all 3,069 small normalized difference-encoded inputs (`len <= 5`, `max_v <= 3`, `e in 0..2`, `n in 1..3`) with zero left-sentinel breaches, checks the 4-instruction reflector (`REFLECT_4`) across all `m in 0..4` and `K in 2..25`, replays all seven physical integer tables from blank tape in lockstep through 100 to 200 turns with zero boot re-entry and zero premature blanks, performs an exhaustive nonblank-to-blank writer audit plus all-parity wipe verification (`K = 1..30`), and checks every rational inequality of the uniform `NO-S1` amplification theorem (`d >= 21`) and concrete FGH lower bounds in exact `fractions.Fraction` arithmetic.

## License

Original work by maxilism, licensed under [CC BY 4.0](LICENSE).
