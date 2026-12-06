# `R4_1`: Graham-scale strictly more moves than `P6_G64`, with identical final ones

Original Lean proof (`R4Activity.lean`), standalone Python checker (`verify_r4_standalone.py`), and exposition by **maxilism** ([CC BY 4.0](../../../../LICENSE)). Upstream `P6_G64` proof (`bb9-gt-g64-lean` at commit `a32b0465719aa6b3d1610cf245425b0ecc90d2a8`): Teruhashisama (MIT License).

> **Scope (activity / halting moves only):** Every machine proved in this bundle halts in the **exact same `StdCfg`** (identical halting state `I`, identical absolute integer head coordinate, and identical `Int → Bool` tape) as `P6_G64`, hence **identical final ones (`σ = σ(P6_G64)`)**. This is a tie in productivity (`Σ(9, 2)`), not a productivity improvement.

## Result and physical halt convention

Apply four synchronized detour edits (`B0=1LA`, `C1=0LD`, `D1=0LI`, `H1=0RF`) to the BB(9) entry `P6_G64` of [Champions, revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384), starting on the blank `Int → Bool` tape in state `A` at head `0`:

```text
Physical A-start (I1 = 1RZ): 1RC1RA_1LA0RG_0RD0LD_0LE0LI_0LF1LE_1RB1LF_0LD0RA_1LG0RF_1LH1RZ
Formal Lean table (I1 = none): 1RC1RA_1LA0RG_0RD0LD_0LE0LI_0LF1LE_1RB1LF_0LD0RA_1LG0RF_1LH---
```

In pinned Lean **4.16.0**, [`R4Activity.lean`](R4Activity.lean) compiles directly against freshly compiled sources of [`Teruhashisama/bb9-gt-g64-lean` at commit `a32b0465719aa6b3d1610cf245425b0ecc90d2a8`](https://github.com/Teruhashisama/bb9-gt-g64-lean/tree/a32b0465719aa6b3d1610cf245425b0ecc90d2a8) and proves unconditionally (`BB9.R4Activity.all_six_synchronized_activity_gain` and `BB9.R4Activity.R4_1_strictly_beats_all_baselines`) that all six synchronized machines below reach the exact same halting `StdCfg` (state `I` reading `1`) with `HasAtLeastOnes c.tape (graham (arrow 3 3 3) + 1)`:

| Machine | Edits vs `P6_G64` | Exact pre-`I1` step formula | Blank → `K([0,1,1,1];4,0)` | Blank → `P6@200k` | Lean-proved `R4_1` margin |
|---|---|---:|---:|---:|---|
| `P6_G64` (wiki rev. 12384) | — | `n` | `535` (`+0`) | `200,000` (`+0`) | `≥ 10·G + 50` |
| `P6_B0` | `B0=1LA` | `n + 2·b0` | `549` (`+14`) | `200,848` (`+848`) | `≥ 6·G + 36` |
| `P6_232` | `G0=1LC` | `n + 2·g0` | `557` (`+22`) | `200,034` (`+34`) | `≥ 10·G + 28` |
| `P6_B0_G0` | `B0=1LA, G0=1LC` | `n + 2·b0 + 2·g0` | `571` (`+36`) | `200,882` (`+882`) | `≥ 6·G + 14` |
| `R3_1` | `C1=0LD, D1=0LI, H1=0RF` | `n + 6·d1` | `571` (`+36`) | `202,532` (`+2,532`) | `≥ 4·G + 14` |
| **`R4_1`** | **`B0=1LA, C1=0LD, D1=0LI, H1=0RF`** | **`n + 2·b0 + 6·d1`** | **`585` (`+50`)** | **`203,380` (`+3,380`)** | **`0`** |

Here `G = graham (arrow 3 3 3)` in the Lean proof.

**Physical `I1 = 1RZ` convention:** In `R4Activity.lean`, `I1` is `none`, so the Lean proof stops immediately before executing `I1` (with `I` scanning a cell already containing `1`). Executing the physical `I1 = 1RZ` transition on both `P6_G64` and `R4_1` writes `1` onto `1`, moves right into `Z`, adds exactly 1 move to both clocks, leaves the final ones unchanged, and preserves the exact difference `T(R4_1) − T(P6_G64) ≥ 10G + 50`. Note that the smaller `6G + 36` comparison refers to the separate table `P6_B0`, not to the wiki row `P6_G64`.

## Reproduction

```sh
python3 -IB support/verification/runtime/verify.py check 9 --cache <DIR>
```

This freshly builds all six `BB9/*.lean` modules of pinned `bb9-gt-g64-lean@a32b0465719aa6b3d1610cf245425b0ecc90d2a8` with Lean 4.16.0 in a temporary directory, compiles `R4Activity.lean`, audits `#print axioms` (zero `sorry`, zero `native_decide`), and runs the independent pure-Python check [`verify_r4_standalone.py`](verify_r4_standalone.py).
