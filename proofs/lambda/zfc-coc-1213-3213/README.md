# Binary Lambda Calculus Milestones: Strict CoC (`1,213` bits) to `ZF + Berkeley` (`5,800` bits)

maxilism · [CC BY 4.0](LICENSE)

This package contains 19 closed pure Tromp Binary Lambda Calculus (`.blc`) deliverables across two families: eight Calculus of Constructions terms in `coc/release/` and eleven set-theoretic diagonal and consistency-search terms in `zfc/release/`. Every `.blc` file ships with a direct-compile single-binder `.lam` listing (`\a.\b.`, matching Tromp's pinned `AIT` `Lambda.lhs` grammar) that compiles bit-for-bit to `.blc` with zero hidden $`\beta`$-steps. Each distinct architecture also includes a readable `.textbook.lam` listing verified pure-$`\beta`$ (`eta=False`) equivalent to its `.blc` bitstream.

**Acknowledgments:** Direct $`\Delta_0`$-over-`HF` nonempty-set minimum-witness extraction and the standalone `Con(ZFC)` shortest-undecidable-term problem were inspired by discussions with John Tromp.

## CoC Deliverables (`coc/release/`, 8 terms)

Full soundness proofs (five-shape `{Nil, Cons}` AST disjointness, typed-matcher injectivity for Automath $`\lambda = \Pi`$, and dominance over Loader's number $`D_{\mathrm{Loader}}^5(99)`$) are given in [coc/PROOF.md](coc/PROOF.md).

| Deliverable | System | Clock / Role | Bits | SHA-256 (prefix) | Normal Form |
|---|---|---|---:|---|---|
| `coc/release/coc-1213.blc` | Strict CoC ($`\lambda C`$) | `16` iterations (`two`-shared) | **1,213** | `755bb61fc9576e1f` | $`C_{\delta_{\mathrm{nc5}}^{16}(2)} > C_{D^5(99)}`$ |
| `coc/release/coc-1217.blc` | Strict CoC ($`\lambda C`$) | `65,536` iterations | **1,217** | `513034c398ae0556` | $`C_{\delta_{\mathrm{nc5}}^{65536}(2)}`$ |
| `coc/release/coc-worker-1181.blc` | Strict CoC ($`\lambda C`$) | Standalone closed worker | **1,181** | `bb2da3116de1b16c` | $`\lambda D.\, C_{\delta_{\mathrm{nc5}}(D)}`$ |
| `coc/release/coc-bp-1271.blc` | Strict CoC ($`\lambda C`$) | Boosted clock $`B' = g^4(2)`$ | **1,271** | `0f00d4396aa09874` | $`C_{\delta_{\mathrm{nc5}}^{B'}(2)}`$ |
| `coc/release/coc-exact-1283.blc` | Strict CoC ($`\lambda C`$) | `16` iterations (exact NF) | **1,283** | `b2db90c9c1fd0e39` | Exact $`C_{\delta^{16}(2)}`$ (bit-identical NF to `coc-1490.blc`) |
| `coc/release/coc-exact-worker-1251.blc` | Strict CoC ($`\lambda C`$) | Exact-NF standalone worker | **1,251** | `d1eb28d2b18a61b2` | $`\lambda D.\, C_{\delta(D)}`$ |
| `coc/release/coc-lcp-1202.blc` | Automath $`\lambda C^+`$ | `16` iterations | **1,202** | `0e582746eb10b94e` | $`C_{\delta_{\lambda C^+}^{16}(2)} > C_{D^5(99)}`$ |
| `coc/release/coc-lcp-worker-1170.blc` | Automath $`\lambda C^+`$ | Standalone closed worker | **1,170** | `40bc7383052b654f` | $`\lambda D.\, C_{\delta_{\lambda C^+}(D)}`$ |

## Set-Theoretic Deliverables (`zfc/release/`, 11 terms)

Full soundness, equiconsistency, literal `HF**` transfer, strict 2-continuation CPS termination, and uniform Ackermann-interval bounded-tableau dominance proofs are given in [zfc/PROOF.md](zfc/PROOF.md). Termination of each diagonal term assumes arithmetic 1-consistency of its target theory. Each `con-*` term normalizes to $`I = \lambda z.\, z`$ if and only if the corresponding theory proves $`\bot`$.

| Deliverable | Theory | Bits (Nodes) | SHA-256 (prefix) | Semantics |
|---|---|---:|---|---|
| `zfc/release/zfc-3213.blc` | `ZF-2` (`Sep' + GC`, equiconsistent with `ZFC`) | **3,213** (`1,009n`) | `f988ae563ceadc34` | Scott $`S_N`$, clock $`B = 2^{65536}`$, direct $`\Delta_0`$ over `HF**` |
| `zfc/release/zfc-zf3-3374.blc` | `ZF-3` (`Ext + Sep' + GC`, textbook `ZF-`) | **3,374** (`1,069n`) | `20e96d44fc7df3ef` | Extensionality-inclusive backup |
| `zfc/release/zfc-bp-3225.blc` | `ZF-2` | **3,225** (`1,015n`) | `cfcb6a2858fdc7e2` | Scott $`S_N`$, boosted clock $`B' = g^4(2)`$ |
| `zfc/release/zfc-rank-3277.blc` | `ZF-2` | **3,277** (`1,038n`) | `66f125f2b2c83de2` | Church $`C_{f_N(2)}`$ via rank fold sharing outer $`Y`$ |
| `zfc/release/zfc-coc-4486.blc` | `ZF-2` + Strict CoC | **4,486** (`1,472n`) | `299728e43f14d608` | Joint witness with clock $`C_{2^{65536}}(\mathrm{coc\text{-}bp\text{-}1271})`$ |
| `zfc/release/con-zf2-1785.blc` | `ZF-2` (`Con(ZFC)`) | **1,785** (`591n`) | `206595f720b60781` | Halts to $`I`$ iff `ZFC` proves $`\bot`$ |
| `zfc/release/con-zfc-2012.blc` | `ZF-3` (`Ext`-inclusive `Con(ZFC)`) | **2,012** (`616n`) | `8974bac4d8931774` | Halts to $`I`$ iff `ZFC` proves $`\bot`$ |
| `zfc/release/reinhardt-4266.blc` | Choiceless `ZF(j) + Reinhardt` (no `DC`) | **4,266** (`1,238n`) | `615e8b9cdecc3779` | Scott $`S_N`$, clock $`2^{65536}`$ (BKW 2019 Theorem 8.1 strength) |
| `zfc/release/con-reinhardt-2861.blc` | Choiceless `ZF(j) + Reinhardt` (no `DC`) | **2,861** (`820n`) | `e156d4f37c3489db` | Halts to $`I`$ iff `ZF(j) + Collection(j) + Sep(j) + Ext + Found + Reinhardt` proves $`\bot`$ |
| `zfc/release/berkeley-5800.blc` | `ZF-4 + Berkeley` (no Choice) | **5,800** (`1,589n`) | `b68e06e1ddb0ff6c` | Scott $`S_N`$, exact 1,328-node Berkeley sentence (`SHA-256 = 4b83bfdc...`) |
| `zfc/release/con-berkeley-4376.blc` | `ZF-4 + Berkeley` (no Choice) | **4,376** (`1,200n`) | `07b9e2d97a840fdf` | Halts to $`I`$ iff `ZF + Berkeley` proves $`\bot`$ |

## Offline Verification

With Python 3.10 or later (standard library only) and `sha256sum`:

```sh
sha256sum -c SHA256SUMS
ulimit -v 2097152 && python3 -IB coc/verify_coc.py
ulimit -v 2097152 && python3 -IB zfc/verify_zfc.py
```

Both verifiers enforce `if not __debug__` (refusing `python3 -O`), verify every `.blc`, `.lam`, and `.textbook.lam` artifact directly against `manifest.json`, check exact bit-for-bit `.lam -> .blc` compilation and open pure-$`\beta`$ (`eta=False`) `.textbook.lam` equivalence via `blc_tools.py` and `blc_superopt.py`, and execute small-stage normalization and control checks.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
