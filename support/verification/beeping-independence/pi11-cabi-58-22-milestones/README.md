# Beeping Turing Machines Independent of $`\Pi^1_1\text{-CA} + \mathrm{BI}`$: `58×2`, `22×5`, and `22×4`

maxilism · [CC BY 4.0](LICENSE)

This package contains four zero-boot, single-tape, non-halting `UBH_OMEGA_TRUE` Buchholz-hydra beeping Turing machines whose infinite beeping from the blank tape $`0^\infty`$ is true in $`\mathbb{N}`$ and independent of Mira-Cult's Hilbert calculus `Pi11CABI` ($`\Pi^1_1\text{-CA} + \mathrm{BI}`$, proof-theoretic ordinal $`\mathrm{TFBO} = \psi_0(\varepsilon_{\Omega_\omega + 1})`$). The complete self-contained mathematical proof of uniform termination in `ZFC`, arbitrary-mask core refinement, all-$`K`$ reflection, `TextbookBuchholz` dominance, and two-sided independence appears in [UBH_OMEGA_TRUE_INDEPENDENCE.md](UBH_OMEGA_TRUE_INDEPENDENCE.md).

## Champions Summary

| Machine | Shape / Defined Arms | Beep Mode | Blank-Tape Boot (0-indexed steps) | Table SHA-256 |
|---|---|---|---|---|
| [champions/bin_pi11cabi_true_Q58.tm](champions/bin_pi11cabi_true_Q58.tm) | `58×2`, `116/116` total (`0` halts, static-BFS `1RB`-TNF) | Transition `(44, 0)` and exclusive state `56` (`2` visits per reflector, `0` in core) | BEEP #1 `t = 7` (`K = 1`) -> `0(0) #^2` (`t = 26`) -> BEEP #2 `t = 203` (`K = 8`) -> `0(ω^2) #^3` (`t = 444`) | `bd7401555254e3a3b10b986a4779be54d8f56ee402e44f3bd94232fa2ae47bdb` |
| [champions/ms_pi11cabi_true_22x5_75arm.tbl](champions/ms_pi11cabi_true_22x5_75arm.tbl) | `22×5`, `75` defined arms ($`Q\Sigma = 110`$) | Transition `(18, 0)` only | BEEP #1 `t = 97` (`X #^9`) -> `0(ω^3) #^3` (`t = 293`) | `572fc95390a9e8e970092b0f943f78b224be0caf84afd3d1f1ba405d85455d0e` |
| [champions/ms_pi11cabi_true_22x4_80arm.tbl](champions/ms_pi11cabi_true_22x4_80arm.tbl) | `22×4`, `80` defined arms ($`Q\Sigma = 88`$) | Transition `(18, 0)` only | BEEP #1 `t = 3` (`#`) -> `0(ω) #^3` (`t = 47`) | `b78dee7e1cf25ded1e12afe9707ca112d7350810ddfad24ced1ee77c91297919` |
| [champions/bin_pi11cabi_true_Q59.tm](champions/bin_pi11cabi_true_Q59.tm) | `59×2`, `118/118` total (archived secondary backup) | Transition `(45, 0)` | BEEP #1 `t = 17` -> BEEP #2 `t = 213` -> Round 2 (`t = 450`) | `dd76761e452d387ecb53237ac3396e9470d84efc3911cdad7a221e4d6a7fc89c` |

**Scope of state-beeper independence:** State-beeper independence applies strictly to the binary `58×2` champion at reflector-only state `56` (which is visited `0` times before BEEP #1, `0` times across all `59` core windows, and exactly twice per reflector at local offsets `+8` and `+10`). The multi-symbol `22×5` and `22×4` champions are transition-beepers on `(18, 0)` only, because native state `18` (`S1`) executes on nonblank reads inside core rounds (`t = 79` on `22×5`, `t = 50` on `22×4`).

Compared against Mira-Cult's published `Π¹₁-CA + BI` records (`M59` `59×2` transition, `M60` `60×2` state, `B6` `24×6` / `76` arms, `B4` `25×4` / `77` arms / `QΣ = 100`), `58×2` reduces binary transition-beeping by `1` state and binary state-beeping by `2` states, `22×5` reduces overall multi-symbol states by `2` and defined arms by `1`, and `22×4` reduces four-symbol states by `3` and table cells `QΣ` by `12`.

## Files

- `champions/`: Frozen champion tables (`.tm` 1-line extended TNF for binary `58×2` and `59×2`, `.tbl` row-per-state tables for `22×5` and `22×4`) and companion `.json` metadata.
- `packed/sf1_beeper_Q58_cert.json`: Certified 60-window `sf1` F15+reflector block certificate for `bin_pi11cabi_true_Q58`.
- `verify_champions_readonly.py`: Standalone, read-only, stdlib-only Python verifier for all four machines.
- `UBH_OMEGA_TRUE_INDEPENDENCE.md`: Complete mathematical proof of two-sided independence from `Pi11CABI`.
- `SHA256SUMS`: Cryptographic checksums for all files in this package.
- `LICENSE`: CC BY 4.0 license and upstream citation.

## Offline Verification

With Python 3.10 or later (standard library only) and `sha256sum`:

```sh
sha256sum -c SHA256SUMS
ulimit -v 2097152 && python3 -IB verify_champions_readonly.py
```

## Upstream Attribution

The target calculus `Pi11CABI`, `TextbookBuchholz` final-age bounding theorems (`pi11_cabi_sound`, `pi11_cabi_pi02_bounded`, `R_cTower_*`), and prior baseline machines (`M59`, `M60`, `B4`, `B6`) are from Mira-Cult's pinned Lean 4 development:
- [Mira-Cult/math (`BuchholzOrdinals` and `buchholz-hydra-beeper` at commit `e24839b6`)](https://github.com/Mira-Cult/math/tree/e24839b60f47bc477791bd19253eeda98e2685b8)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
