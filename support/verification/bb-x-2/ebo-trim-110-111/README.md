# EBO-TRIM (110 and 111 states): Extended Buchholz Ordinal $\psi_0(I)$

[Note](../../../markdown/ebo-trim-110-111.md) · maxilism

Three total canonical `1RB`-TNF machines compiling a 107-state `EBO-TRIM` core halt provably in $\Delta^1_2\text{-CA}_0 + \mathrm{BI}$:
- `BB110_EBO_TRIM_OCOOOCOO` (`110` states, halt `k0 = 0RZ`): Round 1 `OCOOOCOO`, $S(110) > f_{\psi_0(\Omega_{2^{2060}-1})}(2) > f_{\mathrm{BO}}(2^{2059})$.
- `BB111_EBO_TRIM_H5_OCOOOOOO` (`111` states, halt `P0 = 0LZ`): Round 1 height-5 cardinal tower `OCOOOOOO` $= \psi_0(\Omega_{\Omega_{\Omega_{\Omega_{\Omega_1}}}})$.
- `BB111_EBO_TRIM_DISJOINT_OCOOOOCOOO` (`111` states, strictly disjoint boot, halt `k0 = 0RZ`): Round 1 `OCOOOOCOOO`, $S(111) > f_{\psi_0(\Omega_{\Omega_{\Omega_1}})}(2^{2059})$.

These are provably-terminating lower bounds in $\Delta^1_2\text{-CA}_0 + \mathrm{BI}$; they lie above the 68-state position of the unproved `lim(BMS)` claim.

## Files

- [`EboBin.lean`](EboBin.lean): Lean 4.36.0 proof of `EBO-BIN` order-isomorphism, injectivity, `#C = 2#O` balance, and lockstep comparison (4 public theorems, zero external imports).
- [`EboTrimProof.lean`](EboTrimProof.lean): Lean 4.36.0 kernel proof of totality, unique halt, 133-window bisimulation with static dead-slot isolation, and blank-tape Round 1/2 landings for all three machines (33 public theorems, zero external imports).
- [`champions.json`](champions.json): machine tables, port maps, and physical window specifications.
- [`verify_ebo_trim.py`](verify_ebo_trim.py): standalone stdlib-only verifier (including Lean axiom audit, 13 milestones, 6 full binary halts, 200 random EBO terms, 6 literal blank-tape rounds, and $L_2$ audit).
- [`verify.sh`](verify.sh): entry point.

## Verify

With Lean 4.36.0 (`lean` on `PATH`, or `LEAN=/path/to/lean`) and Python 3.10+, run from this directory:

```sh
sh verify.sh
```

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
