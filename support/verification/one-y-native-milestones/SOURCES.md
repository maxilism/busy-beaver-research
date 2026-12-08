# Definitions and source credits

Yukito introduced the 1-Y sequence notation and increasing-input evaluation. Naruyoko’s numerical implementation records the additional-block convention used for the cut index. Phyrion1343 gives the exact-natural expansion and a proof of well-ordering. [Yukito’s definition](https://googology.fandom.com/ja/wiki/ユーザーブログ:ゆきと/Y数列) · [Naruyoko’s 2020 implementation](https://github.com/Naruyoko/YNySequence/blob/6339b1908c1f89e5048840738414dd349506f7cc/script.js#L175-L226) · [Earlier analyses of the four-entry seed](background/history.md)

| Upstream revision | Material used |
|---|---|
| Phyrion1343/1Y-Well-Ordering-Lean, `03d794fc667b094a9d86a082beaf04c113cfd368` | Numerical specification of the generated 1-Y layer, full-block cuts and the well-ordering theorem for legal sequences. [Pinned numerical reference](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/y1/engine.js) · [Well-ordering](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/formalization/Concrete/OneYTruth/ActualWellOrdering.lean) |
| hzyhhzy/laver-table-results, `99963e702ed4b898f28d936dbc9dcb78439af918` | Numerical short-BM4 hierarchy, parent-matrix representation, copying and cover lemmas. [Numerical evaluator](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/NumericFGH.lean) · [Cover descent](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/CoverDescent.lean) |

The [local numerical implementation](one-y.cjs) reconstructs the 1-Y mountain by columns. Finite comparisons against the pinned reference used its exact file SHA-256 `3070c9eaeb31e14319bcd9331ce0a2d8b4c09637f113496b752f8e73989753d3`. The release’s finite suites use local implementations and require no downloads. Compiling the [Lean components](components.md) requires the two upstream checkouts at the revisions above.

© 2026 maxilism. The project’s original proofs, card rules, numerical implementations and verifiers are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The cited implementations and theorems retain their upstream attribution and licenses.
