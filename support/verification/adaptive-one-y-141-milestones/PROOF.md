# Adaptive 1-Y Turing Machines (`X5e`): Lower Bounds for `BB(141, 2)`, `BB(109, 3)`, and `BB(91, 4)` Exceeding $`F_{\Lambda+\omega}(1)`$

## Summary of Verified Champions

All three halting single-tape Turing machines below are certified exact step-for-step compilations of a single unified `221`-state, `333`-arm binary source controller (**Construction `X5e`**, [x5e_source.py](x5e_source.py), source SHA-256 `d8cdb03fa337b77c4a8a5ba0178ce1c93c5028cc323814e3421a275041c93978`) running on an initially all-zero two-way infinite tape. Each machine is normalized to canonical `1RB`-TNF (`reflected=True`) with a **unique syntactic halt arm** and zero local home-directory path leaks.

| Alphabet ($`Q`$) | New State Count | Prior Best State Count | State Reduction | Unique Halt Arm | Covered Arms | Canonical Table Digest (SHA-256) | Verified Literal Blank Replay |
|---:|---:|---:|---:|---:|---:|---|---|
| **2 (Binary)** | **`141` states** | `182` (`trimmed-binary`) / Patcail `150`-state bound (`BB(150)`) | **-41** (-9 vs `150`) | `(13, 0)` | `282 / 282` (100%) | `.bin` stream: `f18a7c37e33fed017c2783f79903bad644ab1fb88070ba48f2e88b2f9032e266` | `1,552,979,968` steps (`BLANK_T60_POS1`) |
| **3 (Ternary)** | **`109` states** | `144` (`adaptive144`) | **-35** | `(5, 0)` | `311 / 327` | `.json` `row_sha256`: `2baca10cf7e3660d0d9947f07d592d67292cf605c67f4d1f7bbe85cc48faadbf` | `1,552,979,968` steps (`BLANK_T60_POS1`) |
| **4 (Quaternary)** | **`91` states** | `92` (`west4-sat`) | **-1** (from binary source) | `(6, 0)` | `335 / 364` | `.json` `row_sha256`: `690d17b6d4ca96dc4f69ccf729c1211a883046cca66fcb46abcbec2739b963ab` | `1,552,979,968` steps (`BLANK_T60_POS1`) |

**State-count vs runtime note:** The `141`-state binary machine improves the **state count required for a proven $`F_{\Lambda+\omega}(1)`$ and $`F_\Lambda(13)`$ lower bound** relative to `182` (`trimmed-binary`) and Patcail's `150`-state lower bound. This is strictly a state-count reduction for the proven threshold, not a machine-runtime comparison, since by monotonicity $`\mathrm{BB}(141, 2) \le \mathrm{BB}(150, 2) \le \mathrm{BB}(182, 2)`$.

**Digest serialization note:** For `109×3` and `91×4`, the table above gives the decompressed compact `.json` `row_sha256` verified by `verify_x5e_cert.py` on `x5e_q3_109.json.gz` and `x5e_q4_91.json.gz`. The standalone C99 replay driver `replay_x5e.c` (transcript in [x5e_triple_replay.md](x5e_triple_replay.md)) reads and hashes the equivalent uncompressed ASCII `.tbl` serializations, whose file SHA-256 digests are `2bf816a607c37d162b394e0feb3adee9c24a56204167876b9f4bdab39927cd53` (`x5e_q3_109.tbl`) and `135b1c4fd46d2d88524136a49010ca29ec0ab153f614929f361ee64dcdea90c1` (`x5e_q4_91.tbl`).

Every machine proves, without large-cardinal axioms (provable in $`\mathrm{ZFC}`$, or $`\mathrm{PRA}`$ plus short-BM4 / 1-Y well-ordering), the lower bounds

```math
\mathrm{BB}(141, 2) > F_{\Lambda+\omega}(1), \qquad \mathrm{BB}(109, 3) > F_{\Lambda+\omega}(1), \qquad \mathrm{BB}(91, 4) > F_{\Lambda+\omega}(1),
```

and likewise exceeds $`F_\Lambda(13)`$ under the short-BM4 fundamental-sequence conventions defined as follows. Put $`f(x) = F_\Lambda(x) = F_{B_{x+1}}(x)`$, with successor iteration $`F_{\alpha+1}(x) = F_\alpha^{\,x+1}(x)`$ and limit fundamental sequence $`(\Lambda+\omega)[1] = \Lambda + 2`$. Here $`f(1) = 7`$ and $`z := f(7) = F_\Lambda(7)`$, giving $`F_{\Lambda+1}(1) = z`$ and $`F_{\Lambda+\omega}(1) = f^{\,z+1}(z)`$. Pinned upstream references: [Short-BM4 evaluator (`NumericFGH.lean`)](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/NumericFGH.lean), [Fixed-index counting (`fixed-index.md`)](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/lemmas/fixed-index.md), [Counting and covers (`counting.zh-CN.md`)](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/lemmas/counting.zh-CN.md), [Parent projection (`bb68/README.md`)](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/README.md), and [1-Y well-ordering Lean formalization (`1Y-Well-Ordering-Lean`)](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/tree/03d794fc667b094a9d86a082beaf04c113cfd368).

---

## 1. Architecture of Construction `X5e` (`221` States, `333` Arms)

Previous binary adaptive 1-Y constructions (`Gap().trimmed()`, `298` named states, `435` arms) hit an incompatibility-clique lower bound of **`162` states** (packing to `182` states) because of their `132`-state `tri_small`/`united`/`Vskip` triangle constructor and separate metadata-copying loops. Construction `X5e` lowers this clique barrier by more than `40` states while preserving the exact `CORE3` short-BM4 engine ([core3_source.json](core3_source.json), `label: BM4_H9_mul5x3_nopad_b4`) unmodified on `C6..F8`:

1. **Direct `cursor-W` + Western $`1^W`$ Prototype Constructor:**
   - For any even height $`H \ge 2`$, let $`K = 2H`$ and $`W = 2H + 4 \equiv 0 \pmod 4`$.
   - The triangle $`T_H`$ consists of columns $`j = H, H-1, \dots, 1`$, where column $`j`$ holds $`K - j`$ nulls (`111`, field value `3`) followed by $`j`$ positives ($`1^W`$, field value $`W`$), terminated by column `0` holding $`K + 1`$ nulls (`111`).
   - Avoiding a separate register for $`H`$, `X5e` maintains a single cursor block of length $`W - 1 = 2H + 3`$ in the form $`1^{1 + 2j}\,00\,1^{2(H-j)}`$ together with a western prototype block $`1^W`$ left of the growing board.
   - A single 7-state `copy_pos` primitive handles all three copying operations: Call A duplicates precursor fuel $`P' = W'`$, Call B creates `cursor-W` with a `000` east boundary, and Call C creates `proto` and enters `null_L_take` at $`j = 0`$. The same routine emits every positive field ($`1^W`$) during triangle construction.
   - A unified L-parity return loop (`nr_B -> nr_ev/nr_od`) distinguishes positives (odd offsets of $`L`$), $`L`$-nulls (even offsets of $`L`$), and $`R`$-nulls (all $`2(H-j)`$ bits of $`R`$) with zero extra state tags.
   - Upon completing $`j = H`$, `adv_cut1` detects empty $`R`$ (`0`) and enters `cl_L` directly to erase `cursor-W`, followed by `cl_board -> er_proto -> next_field`, leaving exact zero west debris ($`0^\infty`$ west of the board) and exact initial passive east gap $`g_0 = 2 + (W - 1) + 3 = W + 4`$.

2. **Exact Preserved-`111` Threshold Copier and Unified West Return:**
   - `next_field -> read2 -> read_three -> read4` preserves `111` at cells `0, 1, 2` while probing cell `3`.
   - On a positive cut (`read4(1)`), `seed0..seed_5` seeds `5` ones at cells `-3..1` (`00` at `2, 3`), and a right-to-left half-read (`restore_T -> take_T`) samples odd offsets $`W-3, W-5, \dots, 1`$ of $`1^W`$ ($`W/2 - 1`$ ones), producing exact threshold $`S = 5 + (W/2 - 1) = W/2 + 4 = H + 6`$ (always even when $`H`$ is even, matching the even $`S`$ invariant of `CORE3`).
   - Return from `end_T_sep` shares `west_data/west_zero` via `west_peek`. When cell `1` holds `1`, control enters `cross_1 -> skip_z2 -> C6`, and when cell `-3` holds `0`, control enters `to_left2 -> er_proto -> next_field`.

3. **Passive East-Gap Null Tally and Exact Even-Height Recurrence:**
   - Each of the $`D - 1`$ nonfinal null cuts (`has_tail(1)`) shifts the surviving suffix left by `4` cells, increasing the east gap $`g`$ by `4` (so $`g = W + 4 + 4(D - 1) = W + 4D`$ on entry to the final null).
   - On the final null (`has_tail(0)`), `er_sep -> er2 -> er1 -> er0 -> fm1 -> fm2 -> fill_gap` erases cells `2, 1, 0` (leaving $`0^\infty`$ west of cell `3`) and fills all $`g = W + 4D`$ zeros of the passive gap with `1`s, extending $`1^W`$ to a single solid block of exact width

```math
W' = W + (W + 4D) = 2W + 4D \equiv 0 \pmod 4, \qquad H' = \frac{W' - 4}{2} = 2H + 2 + 2D \text{ (always even).}
```

4. **Fuel Gate Schedule ($`P`$):**
   - **Blank Warmup ($`P_0 = 1, W_0 = 8, H_0 = 2`$):** Eleven boot states write bits `1 00 11111111` right-to-left (`L`), leaving west-to-east logical tape $`1^8\,00\,1`$ (matching the $`1^W\,00\,1^P`$ layout) and entering `left_W -> copy_pos`, building $`T_2`$ at step `2,250`. Executing $`T_2`$ takes `32` cuts with $`D_0 = 27`$ nulls, yielding exact $`W_1 = 2(8) + 4(27) = 124`$, $`H_1 = 60`$, and incrementing $`P: 1 \to 2`$ at step `25,642`.
   - **Precursor ($`P_1 = 2, W_1 = 124, H_1 = 60`$):** Builds $`T_{60}`$ at step `1,363,446,611` and executes its first positive cut (after `60` leading nulls) at step `1,552,979,968`. Since $`H_1 = 60 \ge 2(13) + 6 = 32`$ and $`H_1 = 60 \ge 2(7) + 6 = 20`$, by the covering and fixed-index counting theorems in [fixed-index.md](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/lemmas/fixed-index.md) and [counting.zh-CN.md](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb68/lemmas/counting.zh-CN.md) (under the short-BM4 evaluator of [NumericFGH.lean](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/NumericFGH.lean) and 1-Y well-ordering in [1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/tree/03d794fc667b094a9d86a082beaf04c113cfd368)), $`T_{60}`$ terminates after $`D_1`$ null deletions with $`D_1 > f(13) = F_\Lambda(13)`$ and $`D_1 > z := f(7) = F_\Lambda(7)`$, yielding even $`H_2 = 122 + 2D_1 > 2z + 6`$. At phase end, $`P = 2`$ is erased to $`P = 0`$, triggering Call A to set $`P_2 = W_2 = 2H_2 + 4 > 4z + 16`$.
   - **Batch ($`P \ge 4 \to P - 1`$):** Each phase decrements $`P`$ by `1` and advances $`H \mapsto 2H + 2 + 2D`$, iterating $`f`$ across $`P_2 - 3`$ nonterminal batch phases (conservative by `1` phase, as including the terminal $`P = 3`$ phase yields $`P_2 - 2`$ batch phases in total) with $`P_2 - 3 > z + 1`$ from height $`> 2z + 6`$, exceeding $`f^{\,z+1}(z) = F_{\Lambda+\omega}(1)`$ steps.
   - **Terminal Halt ($`P = 3`$):** After the final phase reaches `fuel4` reading `0`, the machine halts cleanly on its unique syntactic halt arm.

---

## 2. Soundness of Last-Writer / Departure-Colored Packing ($`Q = 2, 3, 4`$)

- **Domain Coverage and Legal-Run Refinement:** Construction `X5e` (`221×2`) has `333` declared active arms and `109` excluded logical slots. `x5e_source.py` verifies dynamically that all `333 / 333` active source arms are executed across the reachable phases ($`T_2`$, $`W_1 = 124`$, $`P = 2`$, $`P = 3`$ halt, $`P = 5 \to 4`$, and Call A at $`W = 16`$), with `0` dead arms. The `5,499` writer/virgin incidences verified by `verify_x5e_cert.py` certify **one-step refinement on legal source runs**, retaining the source control invariant across all phases $`H \ge 2`$ that none of the `109` excluded logical slots fire on the blank run.
- **Excluded Logical Slots and Regular Tape Invariants:** Conservative arrival closure (`compute_writers_and_virgin`) admits candidate writers or virgin arrivals at `39` of the `109` excluded logical slots (such as `next_field/0`, `fuel/0`, `D3/0`, `read2/0`, `read_three/0`, `prev1..4/0`, `shorten1..4/0`, `col_start/0`, `null_L_skip0/0`, `null_L_take/0`, `cc_p0..3/0`, `ext2..3/1`, `last0..2/0`, `cb_p2/1`, `sh_er1..2/0`, `adv_cut2/0`, `rt_skipW2/0`, `fuel_sep/1`, and `null_c2/1`). Across every even-height phase $`H \ge 2`$, the regular tape invariants rule out all `109` excluded arms:
  - `next_field/0` is unreachable because every entry to `next_field` lands on the leading `1` of a nonempty field (width at least `3`), while the final null exits directly via `has_tail(0) -> er_sep`.
  - `fuel/0` is unreachable because every completed phase enters `fuel_east -> fuel_sep -> fuel` with a nonempty unary fuel block $`P \ge 1`$ separated by `00` east of $`1^W`$ ($`P = 1 \to 2`$, $`P = 2 \to 0`$ invokes Call A installing $`P_2 = W_2 \ge 12`$, $`P \ge 4 \to P - 1`$, and $`P = 3`$ halts at `fuel4(0)`).
  - `D3/0` and all excluded interior BM4 arms are unreachable by the inherited `CORE3` / `bb68` field-width, reachable-margin, and rightmost-block invariants (all fields have width at least `3`, single `0` internal separators, and `00` outer boundaries).
  - All excluded constructor and 4-cell shift arms are unreachable because every field has width at least `3`, $`W = 2H + 4 \ge 8`$ is a multiple of `4`, and the `00`/`000` cursor and gap separators maintain fixed alignment throughout construction and shifting.
- **Last-Writer / Virgin Closure:** Using least-fixed-point first-return relations $`R_d(q, b)`$ and extremum traversal from blank, `verify_x5e_cert.py` independently computes all `5,499` `(writer/virgin, reader)` incidences directly from `build_x5e()` (never trusting certificate-supplied masks).
  - For **`Q = 2`** (`x5e_141`): Every read complement $`c_q \in \{0, 1\}`$ and write complement $`e_{q,b} \in \{0, 1\}`$ satisfies $`c_q = 0`$ on virgin reads and $`e_{q',b'} = c_q`$ for every possible last writer $`(q', b')`$ of $`(q, b)`$, and every physical transition matches the quotient equation.
  - For **`Q = 3, 4`** (`x5e_q3_109`, `x5e_q4_91`): Every writer arm $`k \in \{0,\dots,2n-1\}`$ and the virgin blank $`2n`$ receives a physical color $`\mathrm{codes}[k] \in \{0,\dots,Q-1\}`$ with $`\mathrm{codes}[2n] = 0`$, such that at every state $`q`$ the read color sets for logical `0` and logical `1` are disjoint (`353` color obligations for `Q = 3`, `379` for `Q = 4`), and every permitted physical arm matches the exact colored write, direction (up to global `reflected` orientation), and image destination.
- **Tamper Resistance and `-O` Guard:** Both `verify_x5e_cert.py` and `x5e_source.py` enforce a top-level `if not __debug__` guard that raises `RuntimeError` if invoked with `python3 -O`. Running `verify_x5e_cert.py --tamper-test` verifies rejection of zeroed-mask 1-state forged certificates and valid-domain single-arm and complement/color mutations across `Q = 2`, `Q = 3`, and `Q = 4`.

---

## 3. Independent Pure ISO C99 Literal Verification (`replay_x5e.c`)

All three normalized physical machines (`x5e_141`, `x5e_q3_109`, `x5e_q4_91`) were verified with standalone pure ISO C99 (`gcc -std=c99 -O3 -Wall -Wextra -Werror`, zero warnings, embedded FIPS 180-4 SHA-256, zero memoization, zero scan batching), with the full transcript archived in [x5e_triple_replay.md](x5e_triple_replay.md):

1. **Mode 1 (Pure Raw Physical Blank-Tape Replay, Zero Source):** Executes `1,552,979,968` literal 1-step physical transitions from an all-zero tape, hashing the live physical tape window at steps `2,250` (`BLANK_T2`), `25,642` (`BLANK_W124_P2`), `1,363,446,611` (`BLANK_T60`), and `1,552,979,968` (`BLANK_T60_POS1`).
2. **Mode 2 (Strict 1-Step Lockstep + Mathematical Oracle):** Runs the physical machine and the `221`-state logical source in 1-step lockstep for all `1,552,979,968` steps (`0` divergences, `0` undefined arms), matching the physical SHA-256 digests of Mode 1 bit-for-bit and matching the independently computed mathematical board oracle (`0` left debris, `0` right debris, `0` bit diffs at all four checkpoints).
3. **Mode 3 (Prepared Physical Fixtures):**
   - Terminal $`T_2`$ (`P = 3`): halts literally at step `23,266` on the unique syntactic halt arm (`(13,0)` for `141×2`, `(5,0)` for `109×3`, `(6,0)` for `91×4`) at physical head `-4`.
   - Batch $`T_2`$ (`P = 4 -> W' = 124, P' = 3`): completes cleanly at step `23,398` (`0` debris, `0` bit diffs).
   - Precursor Call A (`W = 16, P = 0 -> T_6, P' = 16` -> `6` nulls + 1st positive cut): exact oracle match at steps `64,411` and `125,484` (`0` debris, `0` bit diffs).
4. **Mode 4 (Negative Control):** Mutating a single live physical transition arm is immediately detected at step `0`.

## 4. Reproduction Commands

```bash
sha256sum -c SHA256SUMS
python3 -IB verify_x5e_cert.py --tamper-test \
  --verify x5e_141.cert.json.gz x5e_141.bin.gz
python3 -IB verify_x5e_cert.py --verify x5e_q3_109.cert.json.gz x5e_q3_109.json.gz
python3 -IB verify_x5e_cert.py --verify x5e_q4_91.cert.json.gz x5e_q4_91.json.gz

gcc -std=c99 -O3 -Wall -Wextra -Werror replay_x5e.c -o replay_x5e
./replay_x5e x5e_141.bin x5e_141_lockstep.txt 1363446611 1552979968
./replay_x5e x5e_q3_109.tbl x5e_q3_109_lockstep.txt 1363446611 1552979968
./replay_x5e x5e_q4_91.tbl x5e_q4_91_lockstep.txt 1363446611 1552979968
```

Original exposition by maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Inherited short-BM4 kernel transitions retain upstream attribution to hzyhhzy (see [LICENSE](LICENSE)).
