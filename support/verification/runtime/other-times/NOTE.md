# Counting moves, not just marks (8–11 and 15–18 overview)

Original note and checks by **maxilism** ([CC BY 4.0](../../../../LICENSE)). Cited proofs retain their own credits and terms; see [`../SOURCES.md`](../SOURCES.md).

Let `T(M)` count moves from blank A@0 through the **first** move into Z, and `σ(M)` count ones after that write. Exact literals are in [`machines.tsv`](machines.tsv); full claim labels and commands are in [`../README.md`](../README.md).

| States | Local / pairwise comparison verified here | Relation to Champions rev. 12384 |
|---:|---|---|
| 8 | `T(rank56) = totalClock 27 2 > σ(rank56)²/2`. | `rank56` **is** the wiki table; see [`../bb8/NOTE.md`](../bb8/NOTE.md) for the slower blank-start activity variant. |
| 9 | `T(R4_1) − T(P6_G64) ≥ 10G + 50`, `G = graham (arrow 3 3 3)`, identical final tape. | **Strict against P6_G64** after installing physical `I1 = 1RZ` on both ([`../bb9/NOTE.md`](../bb9/NOTE.md)). |
| 10 | `T(TEN_PARITY_STEP+) − T(M10) = 2(a₀ + 1)`, identical final tape. | Wiki row is **n1**; see [`../clock10/NOTE.md`](../clock10/NOTE.md) for `T(n1) < N(n1)⁴ < N(STEP+) < T(STEP+)`. |
| 11 | `T(C4 from D) > T(C4 from A)` (`C4D_beats_C4A_steps`). | **Strict against C4A** ([`../bb11/README.md`](../bb11/README.md)). |
| 15 | `T(W2_S) > T(W2)`, same terminal tape. | Wiki row is **J15_fw13**; see [`../clock15/NOTE.md`](../clock15/NOTE.md) for `T(J15_fw13) < T(W2_S)`. |
| 16, 17 | `T(G6_S) > T(G6)` and `T(G12_S) > T(G12)`; optional `J1 = 1RI` adds `2h` on `G45Q16` / `G45Q17`. | Wiki rows are **J16_w2** and **J17_champ**; see [`../wiki45/NOTE.md`](../wiki45/NOTE.md) and [`../clock45/NOTE.md`](../clock45/NOTE.md) for `max(T(J16), T(J17)) < T(G45Q16) < T(G45Q17)`. |
| 18 | `T(5D_0RB) = T(5D) + 1`, identical head-relative halt tape. | Wiki row is **roro18**; see [`../clock18/NOTE.md`](../clock18/NOTE.md) for `T(roro18) < T(5D) < T(5D_0RB)` (not compared to R18c). |

### A directly countable part of the G45 runs

The blank-run proofs for `G45Q16` and `G45Q17` pass through `EX(B)` with `B = 3j+3`. Reading from `EX(B)` to `Z` takes exactly `3j+5` right moves and leaves `s = 2j+3` ones (checked for all `j` in [`Suffix.lean`](Suffix.lean), `ExitClock.exactExit`). Combining with the certified boots `(b, p) = (1087, 54)` and `(1214, 56)` yields (`ExitClock.physicalFloor`):

- `T(G45Q16) ≥ 3σ(G45Q16) + 1033`
- `T(G45Q17) ≥ 3σ(G45Q17) + 1158`

**One-slot activity variants of G45Q16 and G45Q17.** Replacing `J1 = 1LI` by `1RI` in either G45 table gives `T(edited) = T(base) + 2h`, with identical absolute head, state, and tape at synchronized endpoints (including halt): only `I0` enters `J` (moving left writing 1), so at `J1` the right neighbor is 1 and the two extra `I1` steps restore the configuration. The certified boots contain `h ≥ 2` and `h ≥ 5` such visits (at least +4 and +10 moves).

Replay with `python3 -IB support/verification/runtime/verify.py check other-times --cache <DIR>`.
