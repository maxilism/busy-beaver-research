# Strict `CoC > D^5(99)` Champion: `BB(320)` (`-62` States vs `BB(382)`)

**Author:** maxilism · CC BY 4.0 ([LICENSE](LICENSE))

Self-contained verification packet for a **320-state, 2-symbol Turing machine** (`1RB`-start `rows[0][0] == [1, "R", 1]`, unique halt `Z`) proving $`\mathrm{BB}(320) > D_{\mathrm{Loader}}^5(99)`$ via 100% strict Calculus of Constructions ($`\lambda C`$, zero $`\lambda C^+`$ extension) in pure $`\mathrm{ZFC}`$. (Note: `table.json` is `1RB`-start normalized, not strict execution-order TNF, with `first_out_of_order = (2, 246)`.)

## Summary Metrics

| Metric | Value |
|---|---|
| **Total States** | **`320`** (`269` writer + `51` evaluator) |
| **Improvement vs Previous Record** | **`-62` states** (`382 -> 320`) |
| **Logical Kernel** | 100% strict $`\lambda C`$ (`coc-1213-ref.blc`, Automath $`\lambda = \Pi`$ 5-shape AST, 1-stage-shifted $`W_{\mathrm{CoC}}(n) > C(n+1) > C(n)`$, `n=0..3` leaves `[2, 19, 303, 17,545]` vs `C(0..4) = [0, 1, 7, 97, 5,304]`, $`W_{\mathrm{CoC}}^{16}(2) > C^{16}(2) > C^{15}(2) > D_{\mathrm{Loader}}^5(99)`$) |
| **Pure-$`\beta`$ (`eta=False`) Source** | `source.blc` (`1,310` BLC bits, exact Re-Pair-targeted pure-$`\beta`$ equivalent to `coc-1213-ref.blc`) |
| **Safe $`\Delta_2`$ Ops** | `hybrid1` (`A=5b, E=138b, N=22b, H=21b, TAIL=13b`, `0` unsafe arities verified via `strict_run_d2`, `>= 4N + 3` post-handoff physical steps on $`C_N`$, `69N + 76` `D0:0` returns on canonical input numerals $`C_N`$) |
| **Writer Architecture** | `DAG-DFS v5` (`FWD`, `1RB`-start `INIT -> SL_GAP`, dummy leaf `d=1`, `R=246`, `effR=245`, `free=1`, `z=5` zero-run width, `2*z+14 = 24` raw control states, untouched `q41 -> D0:0`) |
| **Evaluator** | Exact untouched 51-state `Delta_2_EFB v8 c3` (`102/102` eval arms, `70/70` local windows, `SHA-256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`) |
| **Table SHA-256** | `a8a44a5d0f479e00aa180d8d7d4262bf8031b434d6f753198c1de45e34b45087` (see `table.json`) |
| **Blank-Tape Handoff (`0^∞ -> D0:0`)** | Step `1,983,143,601`, state `275` (`eval+6`), `head = 7`, `62,900` physical bits, **`0` mismatches, `0` debris** |
| **Literal 1-Step C99 (`sim_full_c99`)** | Cross-checked blank-tape -> `D0:0` -> `RETURN #10` at step `28,909,805,995` (`26,926,662,394` post-handoff steps, `0` escapes) |
| **Exact Block-12 C99 (`sim_block16_c99`)** | Exact bit-for-bit replay to **`RETURN #132`** at step **`609,714,481,489`** (`607,731,337,888` post-handoff steps, `head = -1,954,833`, **`0` escapes**) |

## Files

- `table.json`: Complete 320-state transition table, metadata, and SHA-256 pins
- `table.tbl`: Flat transition table for C99 simulators
- `best.slp`: Exact binary SLP (`R=246, z=5`) expanding to `bits_fwd + "1"`
- `source.blc`: Pure-$`\beta`$ (`eta=False`) BLC program (`1,310` bits)
- `coc-1213-ref.blc`: Sealed strict $`\lambda C`$ 16-iteration reference (`1,213` bits)
- `textbook.lam`: Readable strict $`\lambda C`$ worker in strict single-binder syntax (composed with the 16-iteration driver `two two two W two` for comparison against `coc-1213-ref.blc`)
- `want_2bit.txt`: Exact expected 62,900-bit physical tape at `D0:0`
- `receiver.json`: Audited 51-state `Delta_2_EFB v8 c3` evaluator and 70 local window certificates
- `sim_full_c99.c` / `sim_c99_literal.txt`: Literal 1-step-at-a-time C99 simulator and blank-tape + 10-return log
- `sim_block16_c99.c` / `sim_block12_132.txt`: Exact 12-bit-block precomputed-table C99 simulator and full blank-tape + 132-return log
- `meta.json`: Compact structural packet parameters
- `verify.py`: Standalone zero-dependency verifier (`python3 -IB verify.py`)
- `PROOF.md`: Complete mathematical soundness proof
- `LICENSE`: Attribution and CC BY 4.0 license notice
- `SHA256SUMS`: Cryptographic checksums of all packet files

## Quick Verification

```bash
python3 -IB verify.py
# Optional full C99 blank-tape + 132-return exact replay (~4 min on 1 CPU core):
gcc -O3 -march=native -o sim_block16_c99 sim_block16_c99.c
./sim_block16_c99 table.tbl want_2bit.txt 269 132 0
```
