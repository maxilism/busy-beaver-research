# Sources, provenance, and licensing boundaries (runtime verification suite)

**Credit and license by file type.** Original exposition, Python verifiers, Lean proofs (`bb8/lean/*`, `bb9/R4Activity.lean`, `bb12-14/Detours.lean`, `bb21/Transfer.lean`, `ClockJoin.lean`, `other-times/Suffix.lean`), and original Coq modules (`overhead/Absorb.v`, `overhead/PredecessorBudget.v`, `reference19/Halt.v`, `reference19/Algebra.v`) are by **maxilism** and licensed under [CC BY 4.0](../../../LICENSE).

Mixed-source or upstream-derived Coq files (`bb11/BB11_C4D.v`, `bb11/probe_c4d.v`, `reference19/Core.v.in`, `reference19/New18/BB182.v.in`) carry **no whole-file maxilism byline or CC BY 4.0 claim**. External sources listed in [`manifest.json`](manifest.json) are never vendored into this repository; they are fetched by exact revision in the explicit `fetch` step, checked by SHA-256, and retain their own credits and terms.

## Pinned external sources (`manifest.json`)

| Key | Source & pinned revision | Upstream license status | Used by |
|---|---|---|---|
| `busycoq` | [`meithecatte/busycoq`](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e) @ `bd2e36f6aa204eb011742d2ca6c8741102b2e59e` | MIT (with `LICENSE-LibTactics` for `LibTactics.v`) | Coq builds for 11, 12–14, 16–17 (`overhead`), 18, 19 (`reference19`) |
| `busybeaver` | [`jeff87654/busy-beaver`](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f) @ `830ef24141c48b7e779e4d8a024440ea6e36c26f` | **No upstream LICENSE file** (all rights reserved by default; fetched read-only, not redistributed) | 10 (`BB10_n1*`), 11 (`BB11_C4*`), 12–14 (`BB12_P12`, `BB14_M14_fw3x4`), 15 (`BB15_J15_fw13`, `JZ_UB`), 16–17 (`BB16_J16_w2`, `BB17_J17_w2_champ`, `JZ_UB`), 18 & 19 template includes |
| `bb9_p6` | [`Teruhashisama/bb9-gt-g64-lean`](https://github.com/Teruhashisama/bb9-gt-g64-lean/tree/a32b0465719aa6b3d1610cf245425b0ecc90d2a8) @ `a32b0465719aa6b3d1610cf245425b0ecc90d2a8` | MIT | 9 (`R4Activity.lean` imports freshly compiled `BB9.Main`) |
| `hzy` | [`hzyhhzy/busy-beaver-results`](https://github.com/hzyhhzy/busy-beaver-results/tree/e003bff313bb43732f23c32fc07896c8fc6106b6) @ `e003bff313bb43732f23c32fc07896c8fc6106b6` | **No upstream LICENSE file** (read-only pinned reference; not redistributed) | 20 & 21 reference literals (`root-20.bbchallenge.txt`, `relay-21.bbchallenge.txt`) and cited paper forest termination proofs (`bb20/{README,forest}.zh-CN.md`, `bb21/README.md`) |
| `champions_12384` | [Busy Beaver Wiki *Champions*, rev. 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384) via MediaWiki API | Wiki content (CC BY-SA; fetched at fetch time, not redistributed) | All 13 comparator literals (SHA-256 `97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19`) |

## Mixed-source Coq files in this tree

- [`reference19/Core.v.in`](reference19/Core.v.in) and [`reference19/New18/BB182.v.in`](reference19/New18/BB182.v.in): use the `(*%include ... *)` template mechanism of [`support/verification/lib/check_coq.py`](../lib/check_coq.py) (see [`../lib/SOURCES.md`](../lib/SOURCES.md)). Both adapt the engine and state scaffolding derived from `jeff87654/busy-beaver@830ef24` and `support/verification/bb-x-2/r4-5d/`.
- [`bb11/BB11_C4D.v`](bb11/BB11_C4D.v) and [`bb11/probe_c4d.v`](bb11/probe_c4d.v): import and build directly on upstream `BB11_C4` and `BB11_C4_bound` (and mirror `BB11_C4` induction idioms in the `C4@A` step-count section). [`bb11/coq820.patch`](bb11/coq820.patch) is a proof-body-only Coq 8.20.1 compatibility patch.

## In-repository dependencies

This runtime tree reads (without modifying) the repository's existing verification packages:
- [`support/verification/bb-8-2/rank56/`](../bb-8-2/rank56/) (24 unchanged base Lean modules and `certificate.py` for size 8).
- [`support/verification/bb-x-2/`](../bb-x-2/) (`ten-parity/BlankRun.v` for size 10; `w2/` templates for size 15; `g45/` templates and certificates for sizes 16–17; `r4-5d/` templates for sizes 18 and 19; literal bindings in `other-times/check.py`).
- [`support/verification/lib/check_coq.py`](../lib/check_coq.py) (template expansion with SHA-256 verification).
