# Multicolor Laver Table Yarn Turing Machines: `27×4` and `35×3`

This package contains two halting single-tape Turing machines (`lty-27x4.tbl` and `lty-35x3.tbl`) that compute Renrui Qi's exact Laver Table Yarn integer $`F_1(2)`$ from an all-zero two-way infinite tape under $`\mathrm{ZFC} + I_2`$. Both machines erase their trial workspace on every positive return (zero reliance on the First-Hit $`x = W/2`$ history invariant) and halt on their unique designated halt arm leaving pure contiguous $`1^{F_1(2)}`$ on the tape (`0` debris). Full proof details, legal-run refinement invariants, and replay receipts are given in [PROOF_SUMMARY.md](PROOF_SUMMARY.md).

## Machine Summary

| Machine | States × Symbols | First Move (1-based / 0-based) | Unique Halt Arm (1-based) | Slot Density | Final Ones | Runtime Lower Bound | Table SHA-256 |
|---|---|---|---:|---:|---:|---|---|
| [lty-27x4.tbl](lty-27x4.tbl) | `27 × 4` | `2R2` (`2RB`, symbol conjugacy) | `(7, 2) -> 0R0` | `108 / 108` | $`F_1(2)`$ | $`T > F_1(2)^3 / 4`$ | `978e8cba95a0d9615702670e638e831dffadf3f8fe0846a85aef82b8e056a5a2` |
| [lty-35x3.tbl](lty-35x3.tbl) | `35 × 3` | `1R2` (`1RB`) | `(17, 0) -> 0L0` | `105 / 105` | $`F_1(2)`$ | $`T > F_1(2)^3 / 4`$ | `dfaa40e60b205e475aa7f6c16db64173696961530f0bb62b0ca3a18e041e8e45` |

Each table file uses 1-based working state labels with `0` denoting external halt (`<write><L|R><dest>`). State `1` starts on blank symbol `0`. `lty-27x4.tbl` opens with `2R2` (`2RB`), a valid symbol conjugacy exchanging `1` and `2` on the start move while preserving literal physical `1`s on the terminal tape.

## Growth-Chain Citations

1. **Definition and termination of $`F_1(2)`$ under $`\mathrm{ZFC} + I_2`$:** Renrui Qi, [Definition 4.13 (`arXiv:2501.06733v5`)](https://arxiv.org/html/2501.06733v5#S4.Thmlemma13).
2. **Comparison with hzyhhzy's named period-32 detectors and $`q(5)`$:** [detector-comparison.md (lines 31 to 39)](https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/laver-table-yarn-milestones/detector-comparison.md#L31-L39) proves $`F_1(2) > \max(T_3, T_4)`$ and $`F_1(2) > q(5)`$, where $`T_3`$ and $`T_4`$ are the complete blank-start runtimes of hzyhhzy's named `15×3` (`q5-15x3`) and `10×4` (`q5-10x4`) period-32 detectors (not the unknown maximum halting times $`\mathrm{BB}(15, 3)`$ or $`\mathrm{BB}(10, 4)`$).
3. **Fast-growing hierarchy lower bound on $`q(5)`$:** [hzyhhzy/laver-table-results (`endpoints/README.md`)](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/endpoints/README.md) gives $`q(5) > F_{\varepsilon_{\Lambda+1}}(6)`$ under that source's fundamental-sequence conventions. Laver's period theorem alone proves termination without establishing this numerical FGH bound.

## Offline Verification

With Python 3.10 or later, `gcc`, and `sha256sum`, verify package integrity, tamper-resistant certificates, lockstep $`F_1(1) = 4`$ halts, all-history differential trials, and strict ISO C99 Round 1 replays:

```sh
sha256sum -c SHA256SUMS
python3 -IB verify_all.py
```

Both `tm_core.py` and `verify_all.py` enforce `if not __debug__` and raise `RuntimeError` if invoked with `python3 -O`. The full billion-step literal ISO C99 blank-tape transcripts through Round 2 `W = 64` (`1,233,967,018` steps for `lty-27x4.tbl` and `1,237,468,107` steps for `lty-35x3.tbl`) are archived in [replay_transcripts/c99_replays_27x4_35x3.txt](replay_transcripts/c99_replays_27x4_35x3.txt).

## Upstream Attribution and License

The `lty-27x4.tbl` and `lty-35x3.tbl` controllers adapt the arithmetic kernels of hzyhhzy's `q5-10x4` and `q5-15x3` programs at pinned revision `99963e702ed4b898f28d936dbc9dcb78439af918`:
- [q5-10x4 (`hzyhhzy/laver-table-results`)](https://github.com/hzyhhzy/laver-table-results/tree/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-10x4)
- [q5-15x3 (`hzyhhzy/laver-table-results`)](https://github.com/hzyhhzy/laver-table-results/tree/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-15x3)

© 2026 maxilism. Original proofs, controllers, contributions to the packed tables, certificates, verification scripts, and C99 replay code are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (full text in [LICENSE](LICENSE)). The inherited arithmetic transitions from hzyhhzy's `q5-10x4` and `q5-15x3` programs retain their upstream attribution.
