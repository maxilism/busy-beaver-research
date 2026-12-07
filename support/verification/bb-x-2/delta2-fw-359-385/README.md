# Delta2-FW (359, 381, and 385 states): `System F_ω`, `System F_4`, and `CoC` on 54-State `Δ_2`

[Note](../../../markdown/delta2-fw-359-385.md) · maxilism

Blank-tape binary Turing machines (`Q = Q_boot + 54`) combining a 54-state `Delta_2_EFB` evaluator with a radix-$M$ blank-tape boot and an 859-symbol native-`Δ` BLC interpreter, halting unconditionally by Strong Normalization for `System F_ω` and `CoC`:
- `BB359_LIMBOX_FW` (`359` states = `305 + 54`): `System F_ω` 16-order `LimBox` tower (`884` BLC bits, handoff at step `124,082,744`).
- `BB381_METABOX_F4` (`381` states = `327 + 54`): `System F_4` active kind-order-3 `MetaBox` (`1,237` BLC bits, handoff at step `183,814,996`).
- `BB385_METABOX_COC` (`385` states = `331 + 54`): `CoC` ($\lambda C$, `(*, Box)`) dependent `Eq` transport + active `System F_4` `MetaBox` (`1,269` BLC bits, handoff at step `189,250,014`).
- `BB389_SLIM_OMW_PROBE0` (`389` states = `335 + 54`): direct `System F_ω` witness `Slim_Om_w(0)` executing literally from $0^\infty$ to `HALT` at step `219,711,615` (`0` ones).

## Files

- [`delta2_eval_54.json`](delta2_eval_54.json): 54-state `Delta_2_EFB` evaluator table and 73 macro windows.
- [`champions.json`](champions.json): total transition tables and metadata for `BB(359)`, `BB(381)`, `BB(385)`, and `BB(389)`.
- [`system_fw_coc.py`](system_fw_coc.py): standalone `System F_ω` and `CoC` ($\lambda C$ PTS) type checkers, type erasers, BLC encoder, and $\Delta_2$ reducer.
- [`verify_delta2_fw.py`](verify_delta2_fw.py): self-contained stdlib-only verifier (automatically compiles temporary C simulators with `cc`/`gcc` when available, with pure-Python fallback via `--pure-python-all`).
- [`verify.sh`](verify.sh): entry point.

## Verify

Run from this directory:

```sh
sh verify.sh
```

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
