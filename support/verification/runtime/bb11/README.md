# C4 starting in D: Coq 8.20.1 strict step-count comparison (`C4D_beats_C4A_steps`)

**Provenance notice.** `BB11_C4D.v` and `probe_c4d.v` build on and adapt proof structure from `BB11/verify_c4/multifile/{BB112,Individual112,BB11_C4,BB11_C4_bound}.v` in [`jeff87654/busy-beaver` at `830ef24141c48b7e779e4d8a024440ea6e36c26f`](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f) and [`meithecatte/busycoq` at `bd2e36f6aa204eb011742d2ca6c8741102b2e59e`](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e). See [`../SOURCES.md`](../SOURCES.md); no whole-module CC BY 4.0 license is claimed over upstream-derived files.

## What is proved

Unlike the shorter published score comparison [`support/verification/bb-x-2/c4-start-d/StartD.v`](../../bb-x-2/c4-start-d/StartD.v) (which orders final ones `S nA < S nD`), [`BB11_C4D.v`](BB11_C4D.v) proves a strict blank-tape **step-count** comparison between Ketchersid's 11-state machine `C4` started in `D` (equivalently `C4D_swap` or mirrored `C4D_TNF` started in `A`) and the wiki BB(11) row `C4A` started in `A`:

- `C4D_beats_C4A_steps : exists nA nD, halts_in tm c0 nA /\ halts_in tm c0_D nD /\ nA < nD`
- `C4D_AD_halts_in_iff : forall n, halts_in tm c0_D n <-> halts_in tm_AD c0 n` (linking `C4@D` to the `A`-start `C4D_swap` table `tm_AD` in `runtime-rows.tsv`)
- `C4D_TNF_beats_C4A_steps : exists nA nD, halts_in tm c0 nA /\ halts_in tm_TNF c0 nD /\ nA < nD`

The proof upper-bounds `C4@A`'s entire pre-write blank runtime by `10^8 * (fst nFIN + snd nFIN + 10)^5` (`C4A_steps_upper_gen`), shows two extra `Rnd` rounds dominate that polynomial (`Rnd2_dwarfs_poly`), and places `C4@D`'s final pre-write population above those two extra rounds (`C4D_steps_ge_score`, `nFIN_A_le_D_plus2`).

**Physical halt convention:** The formal BusyCoq machine leaves `K0 = None` and stops immediately before the final writing instruction (`K` scanning `0`). Completing physical `K0 = 1RZ` adds exactly one move and one mark to both `C4@A` and `C4@D` (and `C4D_swap` / `C4D_TNF`), strictly preserving `T(C4D_swap) > T(C4A)`.

## Coq 8.20.1 proof-only patch (`coq820.patch`)

[`coq820.patch`](coq820.patch) modifies only proof tactics inside `BB11_C4D.v` so Coq 8.20.1 arithmetic tactics do not attempt to unfold large closed terms. All definitions, machine slots, halting conventions, and theorem statements are unchanged.

## Verification

```sh
python3 -IB support/verification/runtime/verify.py check 11 --cache <DIR>
```

In a fresh temporary directory, the driver exports pinned `BusyCoq` and `BB11` upstream modules, verifies the SHA-256 of `BB11_C4D.v` and `coq820.patch`, applies the patch strictly (zero fuzz), checks zero `Admitted`/`Axiom`/`Parameter`/`Conjecture`, compiles all modules from source with Coq 8.20.1, verifies all 11 assumption probes in [`probe_c4d.v`](probe_c4d.v) print `Closed under the global context`, and runs recursive `coqchk`.
