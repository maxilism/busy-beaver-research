# Multicolor Laver Table Yarn (27×4 and 35×3): Proof and Verification Summary

## 1. Headline Results (Exact Qi $`F_1(2)`$ under $`\mathrm{ZFC} + I_2`$)

Both machines start on an all-zero (`0`) blank tape, implement Renrui Qi's exact outer search for $`F_1(2)`$ with **zero reliance on the First-Hit $`x = W/2`$ history invariant** (trial workspace is erased on every positive return), and halt on the unique designated halt arm leaving pure contiguous $`1^{F_1(2)}`$ on the tape (zero debris):

| Champion | Prior Baseline | Target | **Final Size** | Delta | First Move (1-based / 0-based) | Slot Density | Source to Packed | Target SHA-256 |
|---|---:|---:|---:|---:|---|---:|---:|---|
| **Quaternary** (`lty-27x4.tbl`) | `38×4` | `<= 28×4` | **`27×4`** | **-11 (-28.9%)** | `2R2` (`2RB`, symbol conjugacy) | `108/108` (`100.0%`) | `92×4 -> 27×4` | `978e8cba95a0d9615702670e638e831dffadf3f8fe0846a85aef82b8e056a5a2` |
| **Ternary** (`lty-35x3.tbl`) | `48×3` | `<= 38×3` | **`35×3`** | **-13 (-27.1%)** | `1R2` (`1RB`) | `105/105` (`100.0%`) | `77×3 -> 35×3` | `dfaa40e60b205e475aa7f6c16db64173696961530f0bb62b0ca3a18e041e8e45` |

**First-move convention:** Both `.tbl` tables print 1-based working state labels with `0` denoting external halt. `lty-35x3.tbl` opens with `1R2` (`1RB` in 0-based TNF), whereas `lty-27x4.tbl` opens with `2R2` (`2RB`), a valid symbol conjugacy exchanging `1` and `2` on the opening write while preserving literal physical `1`s on the terminal $`1^{F_1(2)}`$ tape.

**Separated three-link growth chain:**
1. **Definition and termination of $`F_1(2)`$:** Renrui Qi, [Definition 4.13 (`arXiv:2501.06733v5`)](https://arxiv.org/html/2501.06733v5#S4.Thmlemma13) defines $`F_1(2)`$ and establishes termination of the Laver Table Yarn search under $`\mathrm{ZFC} + I_2`$.
2. **Comparison against named period-32 detectors and $`q(5)`$:** [detector-comparison.md (lines 31 to 39)](https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/laver-table-yarn-milestones/detector-comparison.md#L31-L39) proves $`F_1(2) > \max(T_3, T_4)`$ and $`F_1(2) > q(5)`$ (specifically $`F_1(2) \ge K_{q(5)-1} + q(5) - 1 > 2^{2^{2^{q(5)-4}}} > 2^{1536 \cdot 2^{3 q(5)}} > \max(T_3, T_4)`$), where $`T_3`$ and $`T_4`$ are the complete blank-start runtimes of hzyhhzy's named `15×3` (`q5-15x3`) and `10×4` (`q5-10x4`) period-32 detectors at pinned commit `99963e702ed4b898f28d936dbc9dcb78439af918`.
3. **FGH lower bound on $`q(5)`$:** [hzyhhzy/laver-table-results (`endpoints/README.md`)](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/endpoints/README.md) establishes $`q(5) > F_{\varepsilon_{\Lambda+1}}(6)`$ under that repository's specific fast-growing hierarchy fundamental-sequence conventions. Laver's period theorem alone guarantees termination of the search without establishing this numerical FGH comparison.

---

## 2. Architecture and Correctness Sketch

### 2.1 Exact Qi $`F_1(2)`$ Outer Recursion (Both Machines)
- Initial parameters for $`n = 2`$: $`y = 2 \Rightarrow b = 2^2 = 4`$, initial width $`W = 2b = 8`$, round index $`i = 1`$.
- At each $`(W, b, i)`$ with $`W = 2^z \ge 2b`$, the machine mirrors its master record $`M(W, b, i)`$ to the west of a blank separator `0` to form an isolated trial input, runs $`i - 1`$ self-squares $`Z(p, p + 1)`$ starting from $`p = W - 1`$ ($`w_1 = 1`$, $`w_{j+1} = w_j \star_W w_j = 1 \star_W w_j`$), and evaluates the final query $`Z(p, q)`$ with $`q = W - b + 1`$:
  - At $`W > 2b`$: least power of two $`C \ge W - b`$ is $`C = W`$, so $`Z(p, W - b + 1) = W - (w_i \star_W b)`$.
  - At $`W = 2b`$: $`q - 1 = b = C`$ triggers immediate dyadic return `0` on any proper row $`p > 0`$ (whose period divides $`b`$, so $`w_i \star_{2b} b = 2b`$), and returns $`Z(0, b + 1) = b > 0`$ on the identity row $`p = 0`$ (where $`w_i \star_{2b} b = b < 2b`$).
- **Retry ($`w_i \star_W b = W`$):** $`(W, b, i) \mapsto (2W, b, i)`$, so $`W - b \mapsto 2W - b`$ (+$`W`$) and $`W - 1 \mapsto 2W - 1`$ (+$`W`$).
- **Positive ($`w_i \star_W b < W`$):**
  - If $`W = 4`$: halts with pure contiguous $`1^{i+1}`$ (exact $`F_1(2)`$).
  - If $`W \ge 8`$: $`(W, b, i) \mapsto (W/2, W/4, i + 1)`$, so $`W' - b' = W/4`$ and $`W' - 1 = W/2 - 1`$.

### 2.2 Quaternary Champion `lty-27x4.tbl` (`unified4v5-lr-k3`, `92×4 -> 27×4`)
- **Opening move and symbol conjugacy:** `lty-27x4.tbl` opens with `2R2` (`2RB` in 0-based TNF), using a valid symbol conjugacy on the start cell while preserving `decode = [0, 1, 2, 3]` on all persistent terminal writers so the halting tape consists strictly of literal physical `1`s.
- **Master encoding:** $`M(W, b, i) = 1^{W-b}\, 2\, 3^{i-1}\, 1\, 3^{W-1}`$ (length $`2W - b + i`$).
- **Cold boot (`boot0..boot4`):** Writes `2 1 3 3 3` from blank tape and enters `rEndW`. One Retry pass produces exact $`M(8, 4, 1) = 1^4\, 2\, 1\, 3^7`$.
- **Key innovations over prior `38×4`:**
  1. Unpacked 19-role `10×4` kernel (omitting unreachable `middle/0`) + `fast_insp` copier-reuse self-square with 1-state `sqP` (eliminating `normB`, `normG`) and `last/kill -> 3` erasure ink freedom.
  2. Unified $`q = W - b + 1`$ master allowing Retry and Positive Return to share one west emitter (`leftP..rightJ` writing a single `1`), one finish scan (`seek2(1) -> 0 L rFin`), and one home return (`mHomeJ -> mHomeQ`).
  3. Left-to-right sentinel-shift Retry (`rEndW(0) -> 2 R emitMk`, `seek2(3) -> 2 R rAdd`, `rAdd(1) -> 2 R emitMk`), eliminating `seekStart`, `rSeek`, `rTake`, `rChk`, `rAddF`, and `rAdd(0)`.
  4. Grammar-split mirror copy (`copy1/copy3`), grammar-split positive cleanup (`clrW1/clrW`, `clrGap/clrQ`, removing `group` via `skipJ(1) -> 1 R seek0`), direct $`3^{W-1}`$ 4-grouping, and 1-state `termJ` pure-$`1^F`$ halt.

### 2.3 Ternary Champion `lty-35x3.tbl` (`pinch3b-uc-w0`, `77×3 -> 35×3`)
- **Master encoding (prefix-free):** $`M(W, b, i) = 2^{W-b}\, 1^i\, 2^{W-1}`$ (eliminating the constant `2 1` prefix carried by prior `48×3`).
- **Cold boot (`boot0..boot3`):** Writes `1 0 2 2` from blank tape and enters `rEndW`. One Retry pass produces exact $`M(8, 4, 1) = 2^4\, 1\, 2^7`$.
- **Key innovations over prior `48×3`:**
  1. Unpacked 20-role `15×3` kernel (omitting unreachable `middle/0`) with `last(0)/wipe(0) -> 0 L wipe` erasure ink freedom.
  2. **Two-Ends Pinch Unification:** Eliminates the entire 4-grouper (`drop2/3/4`, `leftGap`, `lastGap`, `emit2`, `emit2b`, `pLeft2`, `seek2`, `seek0`, `emitL2`, `pFinL2`) by pinching $`2^{W-1}`$ from both ends (erasing 2 twos from the right via `pDel1/pDel2` and converting 2 twos to `1` on the left via `pC1/pC2`), sharing `rightI`, `rSeek0`, `pOrR`, `rL1`, `rRest`, `pFinI`, and `pFinQ` seamlessly between Retry and Positive Return. On $`W = 4`$, `pDel1/pDel2` erases both remaining twos and `pChk4(0) -> 0 L HALT` halts immediately on pure contiguous $`1^{F_1(2)}`$.
  3. Grammar-split `hClr` (`hC1/hC2/hC3` along the exact $`0\,1^r\,2\,1\,0^*`$ return grammar) + 1-arm `zGap` + compact unsplit mirror copy (`77` source states, only `144` live arms).

---

## 3. Exact Simulation Certificate and Same-State Identical-Action Sharing

Both packed tables are certified by exact writer-coloring state-quotient bisimulation (`verify_writer_certificate` in `tm_core.py`), with both `tm_core.py` and `verify_all.py` enforcing top-level `if not __debug__` guards (refusing `python3 -O`) and explicit non-empty physical reader checks (`if not phys_reads: raise ValueError(...)`):
- Let $`w_{\mathrm{arm}}(x) \in \{0, \dots, nK\}`$ denote the last logical source arm (or virgin `blank = nK`) that wrote tape cell $`x`$.
- By exact first-return and virgin-frontier closure (`arrivals_closure`), whenever the logical machine enters state $`q`$ reading symbol $`b`$ along a legal source run, $`w_{\mathrm{arm}}(\mathrm{head}) \in \mathrm{readers}[q][b]`$.
- The certificate supplies a physical write color `writes[u]` for every writer $`u`$ (with `writes[blank] = 0`) and state quotient `mapping[q]` (with `mapping[0] = 0`).
- **Legal-Run Refinement Soundness:** If every declared live logical arm $`(q, b) \mapsto (w, d, t)`$ has non-empty physical read set and every $`a \in \{\mathrm{writes}[u] : u \in \mathrm{readers}[q][b]\}`$ satisfies

```math
\mathrm{tgt}[\mathrm{mapping}[q]][a] = (\mathrm{writes}[qK + b],\; d,\; \mathrm{mapping}[t]),
```

then by step-by-step induction the verified obligations (`177` for `27×4`, `144` for `35×3`) certify **one-step refinement on legal source runs**, retaining the Section 4 source control invariant that no undeclared logical arm fires on the blank run. In particular, conservative arrival closure (`arrivals_closure`) admits candidate readers at `27` of the `191` excluded logical slots in `lty-27x4-source.tbl` and `30` of the `87` excluded logical slots in `lty-35x3-source.tbl`, all of which are excluded along the blank run by the regular tape invariants of Section 4. On every legal step, the physical machine preserves exact head position, state $`\mathrm{mapping}[q]`$, and cell color $`\mathrm{writes}[w_{\mathrm{arm}}(x)]`$.
- **Same-State Identical-Action Sharing:** Two logical arms $`(q, b_1), (q, b_2)`$ of the same source state $`q`$ may validly share a physical read color $`a`$ whenever their emitted target action $`(\mathrm{writes}[qK + b_k], d_k, \mathrm{mapping}[t_k])`$ is identical. This sharing occurs at `4` states in `lty-27x4.tbl` (`gRt(2/3)`, `c3Rt(2/3)`, `next(2/3)`, and `pop(2/3)`) and `1` state in `lty-35x3.tbl` (`pop(0/1)`, allowing `hGap` to merge into `pop`).
- **Terminal Output Exactness:** Every writer in the conservative terminal persistence set `persists` satisfies `decode[writes[u]] = logical_sym(u)` with `decode = [0, 1, ...]`, guaranteeing exact literal $`1^{F_1(2)}`$ on the physical tape at HALT (`0` debris).

---

## 4. Undeclared-Arm Unreachability and Elementary Runtime Lower Bound

- **Undeclared arms and source control invariant:**
  - `lty-27x4-source.tbl`: `177` declared live arms (`191` undeclared, of which `27` receive conservative candidate readers in `arrivals_closure`).
  - `lty-35x3-source.tbl`: `144` declared live arms (`87` undeclared, of which `30` receive conservative candidate readers in `arrivals_closure`).
  - Unreachability of every undeclared arm on the blank run follows directly from the exact regular tape grammar invariants of boot, mirror copy, Retry, Positive Return, and the `10×4`/`15×3` arithmetic kernels (where `middle/0` is provably unreachable because `middle` always has a guard `1` or divider `2` to its east). Empirically, zero undeclared arms fire across $`F_1(1) = 4`$ end-to-end halts, all `30/30` (`×4`) and `24/24` (`×3`) all-history differential trials, and all `1.233B+` / `1.237B+` blank-tape lockstep steps through Round 2 `W = 64`.
- **Runtime lower bound (strictly beating the complete blank-start runtimes $`T_4`$ and $`T_3`$ of hzyhhzy's named `10×4` and `15×3` period-32 detectors):**
  - By Renrui Qi, [Definition 4.13 (`arXiv:2501.06733v5`)](https://arxiv.org/html/2501.06733v5#S4.Thmlemma13), $`F = F_1(2)`$ is well-defined and finite under $`\mathrm{ZFC} + I_2`$.
  - By [detector-comparison.md (lines 31 to 39)](https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/laver-table-yarn-milestones/detector-comparison.md#L31-L39), $`F_1(2) \ge K_{q(5)-1} + q(5) - 1 > 2^{2^{2^{q(5)-4}}} > 2^{1536 \cdot 2^{3 q(5)}} > \max(T_3, T_4)`$ and $`F_1(2) > q(5)`$, where $`T_3`$ and $`T_4`$ are the complete blank-start runtimes of hzyhhzy's named `15×3` (`q5-15x3`) and `10×4` (`q5-10x4`) period-32 detectors.
  - By [hzyhhzy/laver-table-results (`endpoints/README.md`)](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/endpoints/README.md), $`q(5) > F_{\varepsilon_{\Lambda+1}}(6)`$ under that source's fundamental-sequence conventions (Laver's period theorem alone proves termination without establishing this numerical FGH bound).
  - Every round $`i \in \{1, \dots, F - 1\}`$ executes at least one full mirror copy of a master word of length $`L_i \ge i + 5`$ ($`L_i \ge i + 6`$ for `27×4`, $`L_i \ge i + 5`$ for `35×3`). Copying the $`k`$-th symbol of a word of length $`L_i`$ traverses at least $`2k`$ cells round-trip, taking at least $`\sum_{k=1}^{L_i} 2k = L_i(L_i + 1) > i^2`$ steps.
  - Summing over all $`F - 1`$ rounds yields the elementary lower bound (valid algebraically for all $`F \ge 6`$)

```math
T > \sum_{i=1}^{F-1} i^2 = \frac{(F - 1)F(2F - 1)}{6} > \frac{F^3}{4} > F_1(2) > \max(T_3, T_4), \qquad F_1(2) > q(5) > F_{\varepsilon_{\Lambda+1}}(6).
```

---

## 5. Independent Verification and 1.23B+ Literal C99 Blank-Tape Replays

All checks are reproduced cleanly by running `sha256sum -c SHA256SUMS` and `python3 -IB verify_all.py`:

1. **Tamper-Resistant Certificates (`verify_all.py` and `tm_core.py`):**
   - `lty-27x4.tbl`: `177` obligations, `17` terminal writers, `108/108` slots.
   - `lty-35x3.tbl`: `144` obligations, `22` terminal writers, `105/105` slots.
   - Both `tm_core.py` and `verify_all.py` raise `RuntimeError` under `python3 -O`, and `tm_core.py` raises `ValueError` on any empty physical reader set.
   - All 4 adversarial tamper classes (zeroed-mask 1-state garbage, dropped live arm, corrupted `physical_masks`, flipped packed transition) are strictly **REJECTED**.
2. **Direct Frozen-Packed $`F_1(1) = 4`$ Halt and All-History Differential Oracle:**
   - `lty-27x4.tbl`: exact lockstep halt in `6,052` steps leaving literal physical `1111`, with `30/30` all-history differential trials (`W = 4, 8, 16`) passing.
   - `lty-35x3.tbl`: exact lockstep halt in `6,025` steps leaving literal physical `1111`, with `24/24` all-history differential trials (`W = 4, 8, 16`) passing.
3. **Full Billion-Step Literal ISO C99 Blank-Tape Replays (`replay.c`, `gcc -std=c99 -O3 -Wall -Wextra -Werror`, zero memoization/acceleration):**
   - Archived verbatim in `replay_transcripts/c99_replays_27x4_35x3.txt`:
   - **`lty-27x4.tbl`:** `1,233,967,018` literal single steps through **Round 2 `W = 64`**. All `6` roots match with `0` debris (R1 `W = 8, 16, 32` at steps `500`, `2,766`, `78,398`, and R2 `W = 16, 32, 64` at steps `616,834,972`, `616,845,522`, `1,233,967,018`). Lockstep matches standalone raw bit-for-bit (`fnv64 = 4323332679b18474`), and the negative control diverged (`cbf29ce484222325 != 64e87c5d1ae43935`).
   - **`lty-35x3.tbl`:** `1,237,468,107` literal single steps through **Round 2 `W = 64`**. All `6` roots match with `0` debris (R1 `W = 8, 16, 32` at steps `471`, `2,687`, `78,717`, and R2 `W = 16, 32, 64` at steps `618,585,245`, `618,595,695`, `1,237,468,107`). Lockstep matches standalone raw bit-for-bit (`fnv64 = e51352c3d8979e2b`), and the negative control diverged (`1a189cd283523a7c != b42da13c9e9f704c`).

Original exposition by maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Inherited arithmetic transitions from hzyhhzy's `q5-10x4` and `q5-15x3` programs retain their upstream attribution (see [LICENSE](LICENSE)).
