# Sparse LTY Champions (89 and 93 Instructions)

maxilism · CC BY 4.0

This package defines two canonical `1RB` instruction-limited sparse Turing machines implementing Qi's exact outer search for the Laver-table halting threshold $`F_1(2)`$ under $`\mathrm{ZFC} + I_2`$, packed directly from the verified `77x3` ternary source `lty-35x3-source` (`144` live arms) via exact `489`-obligation writer-coloring state-quotient bisimulation on legal source runs. The lower bound $`F_1(2) > q(5) > F_{\varepsilon_{\Lambda+1}}(6)`$ combines three distinct steps: (a) Qi's definition and termination of $`F_1(2)`$ ([Qi, Definition 4.13](https://arxiv.org/html/2501.06733v5#S4.Thmlemma13)), (b) $`F_1(2) > q(5)`$ ([`laver-table-yarn-milestones/detector-comparison.md`](https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/laver-table-yarn-milestones/detector-comparison.md#L31-L39)), and (c) $`q(5) > F_{\varepsilon_{\Lambda+1}}(6)`$ using the fundamental sequences of [`laver-table-results/endpoints/README.md`](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/endpoints/README.md).

| Name | Inst | Shape | Init | Halt slot | Target metrics | Tape outcome | Proven lower bound ($`\mathrm{ZFC} + I_2`$) | Table SHA-256 (first 16) |
|---|---:|---|---|---|---|---|---|---|
| `BBI89_LTY` | 89 | `20x5` | `1RB` | `(17, 0)` | $`\mathrm{BB}_i(89),\ \Sigma_i(89),\ \mathrm{num}_i(89)`$ (plus `20x5` grid) | Pure contiguous `1^{F_1(2)}` | $`> F_{\varepsilon_{\Lambda+1}}(6)`$ | `156ca0527033fd6b` |
| `BBCLEAN93_LTY` | 93 | `21x6` | `1RB` | `(20, 0)` | $`\mathrm{BLB}_i(93),\ \mathrm{BB}_{\mathrm{clean},i}(93)`$ | Halts blank (`first_blank == halt`) | $`> F_{\varepsilon_{\Lambda+1}}(6)`$ | `57bc4f6976b29904` |

`BBI89_LTY` uses 15 fewer defined instructions than the dense `35x3` packing (`104` defined) and 6 fewer than the 95-instruction $`\lim(\mathrm{BMS})`$ milestone, halting on pure contiguous $`1^{F_1(2)}`$ while fitting on a `20x5` grid. Padding the 10 unreachable `null` slots with `0RA` makes `(17, 0)` the unique halt arm of a standard `20x5` Turing machine, where setting `(17, 0) -> 0LH` leaves pure contiguous $`1^{F_1(2)}`$ (or `(17, 0) -> 1RH` leaves pure contiguous $`1^{F_1(2)+1}`$), witnessing conditional lower bounds $`\mathrm{BB}(20, 5)`$, $`\Sigma(20, 5)`$, and $`\mathrm{num}(20, 5) > F_{\varepsilon_{\Lambda+1}}(6)`$. Comparing this proven lower bound against a listed incumbent's published lower bound establishes a stronger proven lower bound and does not by itself establish a runtime ordering of the two machines. `BBCLEAN93_LTY` adds a 2-instruction terminal wipe to a `91`-instruction (`20x6`) nonblank-preserving core, halting on an all-blank tape (`0` final nonblank output, `first_blank == halt_steps = T_core + F_1(2) + 1`), lowering the `BLB_i(95)` instruction count by 2 while witnessing both $`\mathrm{BLB}_i(93) > F_{\varepsilon_{\Lambda+1}}(6)`$ and $`\mathrm{BB}_{\mathrm{clean},i}(93) > F_{\varepsilon_{\Lambda+1}}(6)`$.

Both tables, the authenticated `77x3` source table (`source_sha256` pinned), and both `489`-obligation certificates live in [champions.json](champions.json). Undefined slots are serialized as `null`, halt immediately in zero steps, and contribute zero instructions. Full derivations appear in [PROOF.md](PROOF.md).

## Verification

Run the standalone Python 3.10+ checker with assertions enabled:

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py
```

The checker authenticates `lty-35x3-source` (`77x3`, `144` live arms, `23` terminal writers), verifies both table SHA-256 digests and exact instruction counts (`89` and `93`), re-derives first-return and virgin-frontier arrivals from scratch to check all `489` bisimulation obligations establishing refinement on legal source runs (retaining the source control invariant), terminal literal `0`/`1` persistence, nonblank preservation ($`w \ne 0 \implies \mathrm{physical} \ne 0`$ for `BBCLEAN93_LTY`), and tamper rejection, replays both raw tables from blank tape in lockstep with the source for `100,000` steps (hitting Round 1 roots `W = 8, 16, 32` at exact steps `471`, `2,687`, `78,717`), and certifies end-to-end halts on `F_1(1) = 4`, multi-round `M(8, 2, 1) -> 1111` (`5,776` core / `5,781` wiped steps with `first_blank == halt_steps`), and all `24/24` all-history differential trials (`W = 4, 8, 16`).

## License

Original work by maxilism, licensed under [CC BY 4.0](LICENSE).
