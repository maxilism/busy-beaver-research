# Pure BLC Milestones: CoC (`1,193`b), `Con(CombNF)` (`1,113`b), `Con(ZFC)` (`1,385`b), `BBλ(ZFC)` (`2,340`b), and Large Cardinals (`2,638`b / `3,786`b)

*maxilism · CC BY 4.0*

Self-contained verification package for 19 closed pure Binary Lambda Calculus (BLC) terms across five subfamilies. Every deliverable includes a raw zero-newline `.blc` bitstring, a multi-line strict pinned-AIT single-binder `.lam` listing compiling bit-for-bit (`0` hidden $`\beta`$-steps) to `.blc`, a readable `.textbook.lam` specification verified pure-$`\beta`$ (`eta = False`) equivalent to `.blc`, and a layered `AUDIT_WALKTHROUGH.md`.

## Attribution

- **Binary Lambda Calculus (BLC)** wire format, pinned single-binder `Lambda.lhs` grammar, standalone `Con(T)` undecidable-term problem, and direct $`\Delta_0`$-over-`HF` minimum-witness extraction: **John Tromp**.
- **Self-bootstrapping CoC driver `s (\a. a) s (\a. a)`** ($`\delta_{\mathrm{nc5}}^{19}(1)`$): **`samb3984`** (bbchallenge Discord).
- **Large-cardinal reduction** `ZF(j) + DC + Reinhardt` $`\vdash \mathrm{Con}(\mathrm{ZFC} + I_0)`$: Theorem 2.2 (G. Goldberg) in J. Bagaria, P. Koellner, and W. H. Woodin (*Large Cardinals Beyond Choice*, Bull. Symbolic Logic, 2019).
- **Stratified combinatory NF (`CombNF` / `CombNF + AxCount`)**: M. R. Holmes (1991), R. Gutin, and M. R. Holmes & S. Wilshaw (2024).

## Release Manifest

| Subfamily | Artifact | Target / Role | Bits | Nodes | On-Disk SHA-256 (`.blc`) | Walkthrough |
|---|---|---|---:|---:|---|---|
| `coc/` | `coc-1193.blc` | Strict $`\lambda C`$ $`> D_{\mathrm{Loader}}^5(99)`$ (`s I s I`) | **1,193** | 443 | `55e1741ea89e19501d3197c4704bfaa2a9863a6b8aeac13629f61335e70943c2` | [coc/AUDIT_WALKTHROUGH.md](coc/AUDIT_WALKTHROUGH.md) |
| `coc/` | `coc-worker-1171.blc` | Strict $`\lambda C`$ standalone worker (`w(0..2)=[2,19,303]`) | **1,171** | 432 | `0f7010a606d81a8855b8c63f7911c779935376719b3ab58aa5374c0309e0ccc4` | [coc/AUDIT_WALKTHROUGH.md](coc/AUDIT_WALKTHROUGH.md) |
| `coc/` | `coc-s1s1s1-1203.blc` | Strict $`\lambda C`$ tower driver (`s I s I s I`) | **1,203** | 448 | `62f0df3e6156923c9e48bfb7e0e126182e51b1971a70ad1ec6627be6a1528d47` | [coc/AUDIT_WALKTHROUGH.md](coc/AUDIT_WALKTHROUGH.md) |
| `coc/` | `coc-lcp-1187.blc` | Automath $`\lambda C^+`$ (`s I s I`, `w(I)=24`) | **1,187** | 439 | `ad3aee9794e77c358e81f7bf6ddc24b6b8d35a8bcf8fe5932eabbccfd0ba5044` | [coc/AUDIT_WALKTHROUGH.md](coc/AUDIT_WALKTHROUGH.md) |
| `coc/` | `coc-lcp-worker-1165.blc` | Automath $`\lambda C^+`$ standalone worker (`w(0..2)=[2,24,407]`) | **1,165** | 428 | `27e492eb04c96380f2d3aa73317c13eddafed606fc44ae5495df71db8cd34ff0` | [coc/AUDIT_WALKTHROUGH.md](coc/AUDIT_WALKTHROUGH.md) |
| `con-zfc/` | `con-hull0-1385.blc` | `Con(ZFC)` (`FixedE` + Dual-`E` `Hull_0`, `[M]`) | **1,385** | 514 | `b96b0d770590445f5722be1839c17db196d03c945178dad75a7ddfc6db16ab27` | [con-zfc/AUDIT_WALKTHROUGH.md](con-zfc/AUDIT_WALKTHROUGH.md), [con-zfc/PROOF.md](con-zfc/PROOF.md) |
| `con-zfc/` | `con-hull0-1401-yopq.blc` | `Con(ZFC)` (`FixedE` + Dual-`E` `Hull_0`, `[Y]` intact) | **1,401** | 518 | `454bdbbfe77dc366e434eadd1eda8a46214eca04471d6b1ddc5ebe4bf569f1a6` | [con-zfc/AUDIT_WALKTHROUGH.md](con-zfc/AUDIT_WALKTHROUGH.md) |
| `con-zfc/` | `con-zf1-1413.blc` | `Con(ZFC)` (`FixedE` + `ZF-1`, `[M]`) | **1,413** | 532 | `313546281a462512178f24571eba96d915924da23c0c4f7b67380ea46f0da487` | [con-zfc/AUDIT_WALKTHROUGH.md](con-zfc/AUDIT_WALKTHROUGH.md) |
| `con-zfc/` | `con-zf1-1429.blc` | `Con(ZFC)` (`FixedE` + `ZF-1`, `[Y]` intact) | **1,429** | 536 | `4fd0c24db1d16ba1c7b1a967d71fa72549a6af2883165901ebe1cd00154d567b` | [con-zfc/AUDIT_WALKTHROUGH.md](con-zfc/AUDIT_WALKTHROUGH.md) |
| `con-zfc/` | `con-hull0-pureproof-1516.blc` | `Con(ZFC)` (`PureProof` zero `pow_fn` + `Hull_0`, `[M]`) | **1,516** | 551 | `e113db832dcc3ef5aef881d939298bba08f9c67aa2aefeacb82791573645c9a3` | [con-zfc/AUDIT_WALKTHROUGH.md](con-zfc/AUDIT_WALKTHROUGH.md) |
| `con-zfc/` | `con-hull0-pureproof-1526-yopq.blc` | `Con(ZFC)` (`PureProof` zero `pow_fn` + `Hull_0`, `[Y]` intact) | **1,526** | 547 | `b67fbe47d7ce3b6a4cc4516b4df5a342dcd1fe0d84719687b1daacd95d0ae0a6` | [con-zfc/AUDIT_WALKTHROUGH.md](con-zfc/AUDIT_WALKTHROUGH.md) |
| `bb-zfc/` | `zfc-fixede-hull0-2340.blc` | `BBλ(ZFC)` (`FixedE` + Unified-`G` + `Hull_0`, `[M, C2]`) | **2,340** | 845 | `f39910bab3107486dd4ae9b0e91c41ed3ac387db3eb2b8a57a0389884bce7543` | [bb-zfc/AUDIT_WALKTHROUGH.md](bb-zfc/AUDIT_WALKTHROUGH.md) |
| `bb-zfc/` | `zfc-fixede-hull0-yopq-2382.blc` | `BBλ(ZFC)` (`FixedE` + Unified-`G` + `Hull_0`, `[Y, C2]` intact) | **2,382** | 845 | `b12818c1dd3aacb04ccdb99ac89b55ab55468f83bc6a229705ba9675b4546bd2` | [bb-zfc/AUDIT_WALKTHROUGH.md](bb-zfc/AUDIT_WALKTHROUGH.md) |
| `bb-zfc/` | `zfc-pureproof-hull0-2510.blc` | `BBλ(ZFC)` (`PureProof` + Unified-`G` + `Hull_0`, 0-patch runnable) | **2,510** | 898 | `98268384f0e9d0a6e1cd33a06152ba1b46b859674e25c0ebe99cab4cd7762bfb` | [bb-zfc/AUDIT_WALKTHROUGH.md](bb-zfc/AUDIT_WALKTHROUGH.md) |
| `bb-zfc/` | `zfc-pureproof-zf1-2556.blc` | `BBλ(ZFC)` (`PureProof` + Unified-`G` + `ZF-1`, 0-patch runnable) | **2,556** | 917 | `bfb8d2aac4dc8280537deb331712b2fb12c4913359598d45f641e38499abb930` | [bb-zfc/AUDIT_WALKTHROUGH.md](bb-zfc/AUDIT_WALKTHROUGH.md) |
| `large-cardinals/` | `con-reinhardt-dc-2638.blc` | `Con(ZF(j) + DC + Reinhardt)` (`FixedE`, `M_0 = 2^{512}`) | **2,638** | 900 | `9e6629ed7e7b58ff2cc86742ca0c0991d5ecbd65ce4669c34fcbe018f315f46c` | [large-cardinals/AUDIT_WALKTHROUGH.md](large-cardinals/AUDIT_WALKTHROUGH.md) |
| `large-cardinals/` | `con-berkeley-3786.blc` | `Con(ZF + Berk)` (set-witnessed proto-Berkeley, `FixedE`, `M_0 = 2^{512}`) | **3,786** | 1,082 | `ca536b6c388375def40bced9c9fc78a4816f2721ff2b5e96133ba52c4efc3d83` | [large-cardinals/AUDIT_WALKTHROUGH.md](large-cardinals/AUDIT_WALKTHROUGH.md) |
| `combnf/` | `con-combnf-nf-v3.blc` | `Con(CombNF)` ($`\equiv_{\mathrm{con}}`$ `NF` / `Mac` / `CoC`) | **1,113** | 406 | `a992e289a36682d0dfe9a1033b49aef5ebd9bfa928a57aab4868f5f009d6baf2` | [combnf/AUDIT_WALKTHROUGH.md](combnf/AUDIT_WALKTHROUGH.md) |
| `combnf/` | `con-combnf-axcount-v3.blc` | `Con(CombNF + AxCount)` ($`> \mathrm{Con}(\mathrm{Z})`$) | **1,175** | 429 | `49e810f9745188e6c44c0d065e83465fa8ec7fc4c8461990e22687ef6cb410be` | [combnf/AUDIT_WALKTHROUGH.md](combnf/AUDIT_WALKTHROUGH.md) |

> **Metatheoretic Scope:** Non-halting of `con-reinhardt-dc-2638.blc` rests on $`\mathrm{Con}(\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt})`$ (and not on $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$ alone, although `ZF(j) + DC + Reinhardt` proves $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$). Non-halting of `con-berkeley-3786.blc` rests on $`\mathrm{Con}(\mathrm{ZF} + \mathrm{Berk})`$ (set-witnessed proto-Berkeley, implied by $`\mathrm{Con}(\mathrm{ZF} + \mathrm{Berkeley})`$). Termination of the `bb-zfc/` diagonalizers to canonical Scott numerals rests on arithmetic 1-consistency of `ZFC`.

## Verification

Requires Python 3.10+ (standard library only). Both verifiers refuse `python3 -O` via `if not __debug__:`.

```sh
# 1. Verify SHA-256 checksums for every file in the package
sha256sum -c SHA256SUMS

# 2. Run the full 6-gate zero-trust verification suite across all 19 deliverables
ulimit -v 2097152 && python3 -IB verify_all.py

# 3. Run the standalone 8-gate Con(ZFC) suite directly
cd con-zfc && ulimit -v 2097152 && python3 -IB verify_con_zfc.py
```

### Package Contents

- [blc_tools.py](blc_tools.py): Self-contained Tromp BLC parser/encoder, strict pinned-AIT single-binder compiler, NbE normalizer, and open pure-$`\beta`$ (`eta = False`) equivalence checker.
- [verify_all.py](verify_all.py): Standalone 6-gate verifier checking all 19 deliverables, direct `.textbook.lam` symbolic AST decoding (Gate 4), concrete execution and adversarial soundness across all 5 subfamilies (Gate 5), and exact In-Bounds margins including the exact Herbrand-term bound $`H_{\max} = (F_D + D + 2) U`$ (Gate 6).
- [con-zfc/verify_con_zfc.py](con-zfc/verify_con_zfc.py): Standalone 8-gate verifier for all 6 `Con(ZFC)` deliverables.
- [SHA256SUMS](SHA256SUMS): On-disk SHA-256 manifest for every file in the package.
