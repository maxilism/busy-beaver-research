# UBH (65, 66, 80, and 104 states): Extended Unary-Label Buchholz Hydras

[Note](../../../markdown/ubh-65-104.md) · maxilism

Four total canonical `1RB`-TNF zero-boot machines halt unconditionally in Buchholz's inductive tree-ordinal hierarchies ($\mathrm{ID}_\omega$, $\mathrm{ID}_{<\omega\cdot 2}$, $\mathrm{ID}_{<\omega^2}$) with exact $\Sigma = 2K_{2^b}$:
- `UBH65_OMEGA_INT` (`65` states, `4` passes, halt `x1 = 0RZ`): Pass 4 launches $\psi_0(\Omega_\omega \uparrow\uparrow 3)$.
- `UBH66_IDW` (`66` states, `8` passes, halt `[56]1 = 0RZ`): $\Sigma(66) > F^4_{\psi_0(\Omega_{\omega+1})}(4) = F^4_{|\mathrm{ID}_\omega|}(4)$.
- `UBH80_W2` (`80` states, `8` passes, halt `[63]1 = 0RZ`): $\Sigma(80) > F^3_{\psi_0(\Omega_{\omega\cdot 2})}(4)$ (provably terminating; lies above the 68-state position of the unproved `lim(BMS)` claim).
- `UBH104_W2SQ` (`104` states, `8` passes, halt `[63]1 = 0RZ`): $\Sigma(104) > F^4_{\psi_0(\Omega_{\omega^2})}(4)$ (provably terminating; lies above the 68-state position of the unproved `lim(BMS)` claim).

## Files

- [`ubh_data.json`](ubh_data.json): total canonical `1RB`-TNF tables (with unreachable dead slots `F0, M0, a0` in `BB(80)` and `A1` in `BB(104)` filled with `0LA`) and fused-window contracts (`67`, `76`, `108` windows).
- [`verify_ubh.py`](verify_ubh.py): standalone stdlib-only verifier checking all 4 machine pillars (fused windows, global `min_bit >= -2` left-wall bound, exhaustive `K = 1..25` reflection & clean halt, literal blank-tape replay, dead-slot unreachability) plus `591` $\mathrm{OT}(\omega^2)$ descents, `655` cyclic-prefix checks, and `742` $\mathrm{OT}(\omega+1)$ descents.
- [`verify.sh`](verify.sh): entry point.

## Verify

Run from this directory:

```sh
sh verify.sh
```

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
