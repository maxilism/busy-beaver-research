# Sparse BM4 Champion (70 Instructions)

maxilism · CC BY 4.0

This package defines a canonical `1RB` instruction-limited sparse Turing machine (`BBI70_BM4_X6`, 12 states, 15 symbols, 70 defined instructions) implementing native short-BM4 (`H = 9`, `K = 19`, `m = 11`) with exact premature-blanking impossibility (`first_blank == halt_steps`). It lowers the 95-instruction sparse BM4 baseline by 25 instructions while halting on an all-blank tape (`0` nonblank symbols at halt) and witnessing $`\mathrm{BB}_i(70) \ge \mathrm{BB}_{\mathrm{clean},i}(70) > F_{B_7}(6)`$ and $`\mathrm{BLB}_i(70) > F_{B_7}(6)`$ (ordinal $`\lim(\mathrm{BMS})`$).

| Name | Inst | Shape | Init | Halt slot | Target metrics | Tape outcome | Proven lower bound | Table SHA-256 (first 16) |
|---|---:|---|---|---|---|---|---|---|
| `BBI70_BM4_X6` | 70 | `12x15` | `1RB` | `(9, 0)` | $`\mathrm{BB}_i(70),\ \mathrm{BLB}_i(70),\ \mathrm{BB}_{\mathrm{clean},i}(70)`$ | Halts on blank tape (`first_blank == halt`) | $`> F_{B_7}(6)`$ | `800311f1c463c04d` |

The packed `12x15` table, its unpacked 75-instruction (`20x14`) native short-BM4 source table, and the exact nonblank-preserving writer-coloring bisimulation certificate live in [champion.json](champion.json). Undefined slots are serialized as `null`, halt immediately in zero steps, and contribute zero instructions. Full derivations appear in [PROOF.md](PROOF.md).

## Verification

Run the standalone Python 3.10+ checker with assertions enabled:

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py
```

The checker verifies both table SHA-256 digests and exact instruction counts (`70` and `75`), re-derives first-return and virgin-frontier arrivals from scratch to check all 237 bisimulation obligations establishing refinement on legal source runs (retaining the source control invariant), nonblank preservation ($`w \ne 0 \implies \mathrm{physical} \ne 0`$), terminal blank exactness, and tamper rejection, audits all 3 nonblank-to-blank writers of the raw `12x15` table, replays the raw `12x15` table from blank tape in lockstep with the unpacked source through the 4,559-step boot (`[19]^9 + [0]^{10}`) and 4 full live BM4 cuts (`435,035` steps, zero premature blanks), runs 72 adversarial cuts and 6 terminating blank-halt seeds (`first_blank == halt_steps`), and certifies the Cut 10 cover of $`\Sigma(W(B_7) Z^6)`$ (`342` physical fields completed to `349` with `7` implicit trailing zeros, keeping the implicit zero suffix in the all-cut projection, `17/17` parent edges under $`H = 9 \le m = 11 \le K - H + 1 = 11`$).

## License

Original work by maxilism, licensed under [CC BY 4.0](LICENSE).
