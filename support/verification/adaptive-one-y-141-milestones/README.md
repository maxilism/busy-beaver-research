# Adaptive 1-Y Turing Machines (`X5e`): `141×2`, `109×3`, and `91×4`

This package contains three halting single-tape Turing machines compiled from a unified `221`-state, `333`-arm binary source controller (**Construction `X5e`**). Starting from an all-zero two-way infinite tape, all three machines halt and prove, without large-cardinal axioms (in $`\mathrm{ZFC}`$, or $`\mathrm{PRA}`$ plus short-BM4 / 1-Y well-ordering), that

```math
\mathrm{BB}(141, 2) > F_{\Lambda+\omega}(1), \qquad \mathrm{BB}(109, 3) > F_{\Lambda+\omega}(1), \qquad \mathrm{BB}(91, 4) > F_{\Lambda+\omega}(1),
```

and likewise exceed $`F_\Lambda(13)`$ under the short-BM4 fundamental-sequence conventions ($`f(x) = F_\Lambda(x) = F_{B_{x+1}}(x)`$, $`F_{\alpha+1}(x) = F_\alpha^{\,x+1}(x)`$, $`(\Lambda+\omega)[1] = \Lambda + 2`$, $`f(1) = 7`$, $`z = f(7)`$, $`F_{\Lambda+\omega}(1) = f^{\,z+1}(z)`$). Full mathematical details, legal-run refinement invariants, and pinned references are given in [PROOF.md](PROOF.md).

## Machine Summary

| Machine | States × Symbols | First Move | Unique Halt (0-based) | Covered Slots | Canonical Table Digest (SHA-256) | ASCII `.tbl` Digest (`replay_x5e.c`) |
|---|---|---|---:|---:|---|---|
| `x5e_141` | `141 × 2` | `1RB` (`reflected=True`) | `(13, 0)` | `282 / 282` | `.bin`: `f18a7c37e33fed017c2783f79903bad644ab1fb88070ba48f2e88b2f9032e266` | Same raw `.bin` stream |
| `x5e_q3_109` | `109 × 3` | `1RB` (`reflected=True`) | `(5, 0)` | `311 / 327` | `.json` `row_sha256`: `2baca10cf7e3660d0d9947f07d592d67292cf605c67f4d1f7bbe85cc48faadbf` | `2bf816a607c37d162b394e0feb3adee9c24a56204167876b9f4bdab39927cd53` |
| `x5e_q4_91` | `91 × 4` | `1RB` (`reflected=True`) | `(6, 0)` | `335 / 364` | `.json` `row_sha256`: `690d17b6d4ca96dc4f69ccf729c1211a883046cca66fcb46abcbec2739b963ab` | `135b1c4fd46d2d88524136a49010ca29ec0ab153f614929f361ee64dcdea90c1` |

The `141×2` machine lowers the state count for a proven $`F_{\Lambda+\omega}(1)`$ and $`F_\Lambda(13)`$ lower bound compared to `182×2` (`trimmed-binary`) and Patcail's `150`-state bound. By monotonicity $`\mathrm{BB}(141, 2) \le \mathrm{BB}(150, 2) \le \mathrm{BB}(182, 2)`$, this is strictly a state-count improvement for the proven bound, not a runtime comparison.

## Offline Verification

With Python 3.10 or later and `sha256sum`, verify package integrity, tamper resistance, and all three packing certificates:

```sh
sha256sum -c SHA256SUMS
python3 -IB verify_x5e_cert.py --tamper-test \
  --verify x5e_141.cert.json.gz x5e_141.bin.gz
python3 -IB verify_x5e_cert.py --verify x5e_q3_109.cert.json.gz x5e_q3_109.json.gz
python3 -IB verify_x5e_cert.py --verify x5e_q4_91.cert.json.gz x5e_q4_91.json.gz
```

Both `verify_x5e_cert.py` and `x5e_source.py` enforce `if not __debug__` and refuse execution under `python3 -O`.

To reproduce the standalone pure ISO C99 literal blank-tape replays (`1,552,979,968` single steps, Modes 1 to 4, archived in [x5e_triple_replay.md](x5e_triple_replay.md)):

```sh
gcc -std=c99 -O3 -Wall -Wextra -Werror replay_x5e.c -o replay_x5e
./replay_x5e x5e_141.bin x5e_141_lockstep.txt 1363446611 1552979968
./replay_x5e x5e_q3_109.tbl x5e_q3_109_lockstep.txt 1363446611 1552979968
./replay_x5e x5e_q4_91.tbl x5e_q4_91_lockstep.txt 1363446611 1552979968
```

## Upstream References and Attribution

- Short-BM4 numerical evaluator: [hzyhhzy/laver-table-results (`NumericFGH.lean`)](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/NumericFGH.lean)
- Short-BM4 kernel, covering, and fixed-index counting: [bb68/kernel.txt](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/kernel.txt), [bb68/lemmas/fixed-index.md](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/lemmas/fixed-index.md), [bb68/lemmas/counting.zh-CN.md](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/lemmas/counting.zh-CN.md)
- 1-Y well-ordering Lean formalization: [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/tree/03d794fc667b094a9d86a082beaf04c113cfd368)

© 2026 maxilism. Original proofs, Construction `X5e` controller, packed tables, certificates, verification scripts, and C99 replay code are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (full text in [LICENSE](LICENSE)). Inherited short-BM4 interior kernel transitions (`C6..F8`) originate from hzyhhzy's `bb68` construction and retain their upstream attribution.
