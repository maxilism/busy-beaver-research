# Pure Textbook `CC_ω > CoC > D^5(99)` Champion: `BB(334)` (`-98` States vs `BB(432)`, `-48` vs `BB(382)`)

**Author:** maxilism · CC BY 4.0 ([LICENSE](LICENSE))

Self-contained verification packet for a **334-state, 2-symbol Turing machine** (`1RB`-start `rows[0][0] == [1, "R", 1]`, `334/334` states reachable from state `0`, unique halt `Z` at `(317, 0)`) proving the numeral lower-bound chain $`\mathrm{BB}(334) > W_{\mathrm{v8}}^{16}(2) > W_{\mathrm{orig}}^{16}(2) > C^{16}(2) > C^{15}(2) > D_{\mathrm{Loader}}^5(99)`$ via **100% pure textbook `CC_ω`** (functional PTS with sorts $`S_0 = \mathrm{Prop}`$ and $`S_{k+1} = \mathrm{Type}_k`$, axioms $`S_i : S_{i+1}`$, and exact $`\max(i, j)`$ predicative product rule, provably strongly normalizing in pure $`\mathrm{ZFC}`$ via embedding into Luo's ECC, Luo 1990 Theorem 5.2.13 and Ken et al. Theorem 4.5). `CCW-334` is obtained from its pre-pruning `335`-state conjugate by deleting unreachable state `270` (`INC_1`, whose sole incoming edge was its own `1`-arm self-loop because `best.slp` has zero rules with right child `1`) and decrementing every state `s > 270` by `1`. (Note: `table.json` is `1RB`-start normalized, not strict execution-order TNF, with `first_out_of_order = (2, 261)`.)

## Summary Metrics

| Metric | Value |
|---|---|
| **Total States** | **`334`** (`283` writer + `51` evaluator, `334/334` reachable) |
| **Improvement vs Previous Records** | **`-98` states** vs `BB(432)` (`-48` states vs old `BB(382)`) |
| **Logical Kernel** | 100% textbook `CC_ω` PTS (`S_i : S_{i+1}`, `(i, 0, 0)`, `(i, j, max(i, j))`) via `nc5-CC_ω v8` Automath ($`\lambda = \Pi`$) 4-shape `Cons` AST (`1,410`-bit closed worker `ccw-v8-worker.blc`, 1-stage-shifted `D=0..3` matching published ref stages `d=1..4` with `1, 6, 79, 6,586` judgments, **`0` typed-pair / `0` type-only collisions**, `0, 2, 24, 962` distinct ambiguous erasure keys and `0, 2, 40, 3,912` non-first subject occurrences at `D=0..3`, leaves `[2, 29, 761, 115,999]`, pointwise $`\ge 2\times`$ original `CC_ω`) |
| **Pure-$`\beta`$ (`eta=False`) Source** | `source.blc` (`1,978` BLC bits, exact Re-Pair-targeted pure-$`\beta`$ equivalent to `ccw-v8-ref.blc`) |
| **Safe $`\Delta_2`$ Ops** | `base` (`d2_v3_reader`, `0` unsafe arities verified on `CCw-v8-worker(0..1)` via `strict_run_d2`, `>= 4N + 3` post-handoff physical steps on $`C_N`$, `75N + 76` `D0:0` returns on canonical input numerals $`C_N`$) |
| **Writer Architecture** | `DAG-DFS v5` (`FWD`, `1RB`-start `INIT -> SL_GAP`, dummy leaf `d=0`, `R=261`, `effR=260`, `free=1`, `z=5` zero-run width, `23` reachable control states after pruning unreachable `INC_1` state `270`, unique crossing `(275, 1) -> (1, L, 324 [eval+41]) -> D0:0`) |
| **Evaluator** | Exact untouched 51-state `Delta_2_EFB v8 c3` (`102/102` eval arms, `70/70` local windows, `SHA-256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`) |
| **Table SHA-256** | `10d5e59ab3950dc25652a7ce6beaf7f71fd9a1663ec8e022fd0415c7065cc438` |
| **Blank-Tape Handoff (`0^∞ -> D0:0`)** | Step `7,637,139,417`, state `289` (`eval+6`), `head = 7`, `123,488` physical bits, **`0` mismatches, `0` debris** |
| **Literal 1-Step C99 (`sim_full_c99`)** | Archived pre-pruning `335`-state conjugate log (identical step-for-step via `s > 270 -> s - 1`, never visiting `270`, mapping `state=290` to `289`): blank-tape -> `D0:0` (`7,637,139,417` steps, `0` mismatches, `0` debris) -> `RETURN #1` at step `7,637,139,422` (`0` escapes) |
| **Exact Block-12 C99 (`sim_block16_c99`)** | Archived pre-pruning `335`-state conjugate log (identical step-for-step, `0` state-270 visits): exact bit-for-bit replay to **`RETURN #132`** at step **`2,177,949,087,336`** (`2,170,311,947,919` post-handoff steps, `head = -3,462,988`, **`0` escapes**) |

## Files

- `table.json`: Complete 334-state transition table (`CCW-334`), metadata, and SHA-256 pins
- `table.tbl`: Flat 334-state transition table for C99 simulators
- `best.slp`: Exact binary SLP (`R=261, z=5`) expanding to `bits_fwd + "0"`
- `source.blc`: Pure-$`\beta`$ (`eta=False`) BLC program (`1,978` bits)
- `ccw-v8-ref.blc`: Canonical 16-iteration `nc5-CC_ω v8` reference (`1,526` bits)
- `ccw-v8-worker.blc`: Compact closed `nc5-CC_ω v8` worker (`1,410` bits, verified `D=0..2 -> [2, 29, 761]`)
- `textbook.lam`: Readable `nc5-CC_ω v8` lambda source in strict single-binder syntax (including the 16-iteration driver)
- `want_2bit.txt`: Exact expected 123,488-bit physical tape at `D0:0`
- `receiver.json`: Audited 51-state `Delta_2_EFB v8 c3` evaluator and 70 local window certificates
- `sim_full_c99.c` / `sim_c99_literal.txt`: Literal 1-step-at-a-time C99 simulator and archived blank-tape + 1-return log from the pre-pruning `335`-state conjugate (identical step-for-step via `s > 270 -> s - 1`, never visiting unreachable state `270`, with `state=290` corresponding to `289 = eval+6` in `CCW-334`)
- `sim_block16_c99.c` / `sim_block12_132.txt`: Exact 12-bit-block precomputed-table C99 simulator and archived full blank-tape + 132-return log from the pre-pruning `335`-state conjugate (identical step-for-step, preserving `7,637,139,417` to `HANDOFF_D0` and `2,177,949,087,336` to `RETURN #132`)
- `meta.json`: Compact structural packet parameters (`states: 334`, `writer_states: 283`, `eval_offset: 283`, `halt_arm: [317, 0]`, `table_sha256`)
- `verify.py`: Standalone zero-dependency verifier (includes built-in textbook `CC_ω` PTS kernel for `D=0..3` and negative `F F != Y I` self-test)
- `PROOF.md`: Complete mathematical soundness and Automath $`\lambda = \Pi`$ uniqueness proof
- `LICENSE`: Attribution and CC BY 4.0 license notice
- `SHA256SUMS`: Cryptographic checksums of all packet files

## Quick Verification

```bash
python3 -IB verify.py
# Optional full C99 blank-tape + 132-return exact replay (~14 min on 1 CPU core):
gcc -O3 -march=native -o sim_block16_c99 sim_block16_c99.c
./sim_block16_c99 table.tbl want_2bit.txt 283 132 0
```
