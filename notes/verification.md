# Reproducing the proofs and finite checks

maxilism · CC BY 4.0

Run each command block from the repository root. The Python scripts use the standard library. Leave assertions enabled.

## Milestone constructions

The [release index](../README.md#milestone-constructions) links each threshold to its construction. Each package describes which finite checks its verifier runs and which mathematical arguments establish the full bound.

The machine indexes group tables by [two](../proofs/binary/), [three](../proofs/ternary/) or [four](../proofs/four-symbol/) tape symbols. The [instruction-limited index](../proofs/instructions/) counts defined state and symbol pairs.

The [multisymbol Free Return proofs](../proofs/families/free-return/#verify) use Lean 4.36.0 and `leanchecker` to check all five tables and their lower bounds on running time from blank.

For the packages below, run `sh verify.sh` in the linked directory. The fast checks run offline. Each package documents its inputs and any longer replay.

| Construction | What the verification materials cover |
|---|---|
| [40-instruction ULPrSS](../proofs/instructions/sparse-40/) | Both table digests, the symbol swap, and blank-start turn boundaries |
| [95- and 96-instruction BM4](../proofs/instructions/sparse-95-96/) | Field launches, cut witnesses, and terminal blanks |
| [432-state CCω](../proofs/binary/cc-omega-432/) | Source, binary table and the evaluator input produced by the writer |
| [899-state Berkeley](../proofs/binary/berkeley-899/) and [1,371-state limit club Berkeley](../proofs/binary/limit-club-berkeley/) | Each membership formula, its compiled source, and the corresponding writer and evaluator |
| [33-state Laver machine](../proofs/binary/laver-33/) | Transition table and period search in row 17 |
| [Ordered Laver stacks](../proofs/families/laver-stacks/) | The 7×4 and 10×3 tables and the first retry from blank. With a fresh output directory, `sh verify.sh ../laver-build` runs Lean 4.36.0 and `leanchecker` on the halting criteria and conditional running times |
| [Laver Table Yarn machines](../proofs/families/laver-yarn/) | Source-to-table certificates, legal reads, and literal tape checks for the 88-, 48-, 38- and 149-state machines |
| [Adaptive 1-Y and ternary BM4](../proofs/families/adaptive-one-y/) | Adaptive packing, fixed-input ternary tables, and the two compositions with the 24-state ULPrSS machine |
| [Eight-entry 1-Y and the radix card game](../proofs/families/one-y/) | Finite expansion examples and the relation between the card-game bead count and the 1-Y running time |
| [155-state machine above Loader's number](../proofs/binary/free-return-155/) | `sh verify.sh` compares all 310 actions and replays 1,309,085 startup steps. The [Lean build](../proofs/binary/free-return-155/#verification) checks halting and the runtime bound. |
| [186-state machine above Loader's number](../proofs/binary/free-return-186/) | Table and grammar, the evaluator windows on the shared states, the blank-tape run to the evaluator entry, small terms and negative controls |
| [384-bit lambda term above Loader's number](../proofs/lambda/loader-384/) | `sh verify.sh` checks the term offline. The [build instructions](../proofs/lambda/loader-384/#verification) cover source restoration, Lean 4.36.0, kernel replay and the contest text |
| [397-bit lambda term above Loader's number](../proofs/lambda/loader-397/) | `sh verify.sh` checks the bits and listing offline. `restore.py` expands the pinned GitHub sources. Lean 4.36.0 and `leanchecker` check the proof, with `build.py` as an optional driver |
| [473-bit lambda term above Loader's number](../proofs/lambda/loader-473/) | Offline checks of the bits, closure, listing and outer iteration. `--contest` compares the C program with the contest page and `--lean` builds the proof |
| [511-bit lambda term above Loader's number](../proofs/lambda/loader-511/) | Offline checks of the bits, closure, listing and outer iteration. `--contest` compares the C program with the contest page and `--lean` builds the proof |
| [519-bit lambda term above Loader's number](../proofs/lambda/loader-519/) | Offline checks of the bits, closure, listing and outer iteration. `--contest` compares the C program with the contest page and `--lean` builds the proof |
| [Nine CoC and ZFC lambda terms](../proofs/lambda/zfc-coc/) | BLC bit lengths, closure, and reduction certificates for the normal-form constructions |

## BB(3,3)

The Bigfoot check reproduces the change of input at checkpoint 49 and checks 1,728 three-block residue calculations.

```sh
python3 proofs/bb3x3/bigfoot/bigfoot-spacing-check.py
```

For the Lean proof of Bigfoot’s four-sweep return criterion, see the [package and build instructions](../proofs/bb3x3/bigfoot/four-sweeps/). With Elan installed:

```sh
cd proofs/bb3x3/bigfoot/four-sweeps
lake build
```

For #758 and #153, these scripts check guarded predecessors, conditional running times, and the two machines’ common future.

```sh
python3 proofs/bb3x3/ternary-entry/back-wall.py
python3 proofs/bb3x3/ternary-entry/clock758.py
python3 proofs/bb3x3/ternary-entry/twin758.py
```

To reproduce the finite entry calculation on a little-endian system, compile the enumerator with a C++17 compiler supporting 128-bit integers. Keep assertions enabled. The output contains 16,000,001 unsigned 16-bit return increments. The entry check computes the predecessor labels from those increments.

```sh
cd proofs/bb3x3/ternary-entry
g++ -O3 -std=c++17 basin758.cpp -o basin
./basin 16000000 returns.bin
python3 entry-audit.py returns.bin
```

## BB(5)

The [seventeen-machine proof bundle](../proofs/bb5/regular-separation/) contains the Lean 4.36.0 classification, the width lower bounds, the finite certificate checks and the seven-state census replay. Its README gives the commands and the hypotheses checked by each program.

The [cubic helix checker](../proofs/bb5/cubic-helix/) regenerates the separator automaton, compares it with the supplied transition table and finds an accepted configuration whose successor is rejected. This witness concerns the supplied automaton. The [paper](../papers/bb5/cubic-helix.pdf) rules out every regular inductive separator.

```sh
python3 proofs/bb5/cubic-helix/check-dfa.py
```

## BB(5,5)

The [mixed-counter verification package](../proofs/bb5x5/mixed-counter/) checks the blank-tape halt and nonzero count in Lean 4.36.0. It also checks the comparison machine’s clock bound under the schedule derived in the [paper](../papers/bb5x5/mixed-counter.pdf).

```sh
(cd proofs/bb5x5/mixed-counter && ./verify.sh)
```

## BB(6)

For #184, the script compares the arithmetic updates with the published return rule on a finite grid and checks consecutive runs of updates from the blank launch. The options below give a short run.

```sh
python3 proofs/bb6/184/184-check.py --limit 80 --eras 100
```

For #623, the [two block-sieve checkers](../proofs/bb6/623/) verify the finite minima used in the [predecessor-density bound](623-predecessor-density.md).

```sh
cd proofs/bb6/623
python3 digit-masks.py
python3 blocks-check.py
```

## BB(7)

The first Jacobzheng script compares the checkpoint formulas with literal tape transitions. The second enumerates all 351 single-instruction changes and prints the classification for each one.

```sh
python3 proofs/bb7/jacobzheng/second-check.py
python3 proofs/bb7/jacobzheng/jacob-sphere.py --list
```

For the tape-restoring detours, each manifest records the seven-state table and its five-state reduction. The row numbers refer to the historical files identified in the paper. [Scan manifest](../data/bb7/restoring-detours/restoring-shadow-crosswalk.tsv) · [Toggle manifest](../data/bb7/restoring-detours/toggle-crosswalk.tsv)

## BB(x,2)

For [BudPlus](../proofs/binary/budplus-31/), run `sh proofs/binary/budplus-31/verify.sh` to check all 62 actions and the first 465 steps from blank. The [full proof](../proofs/binary/budplus-31/#verification) uses Lean 4.11.0 and ctpoyo’s B33b archive.

For [Thirteen](../proofs/binary/thirteen-32/), run `sh proofs/binary/thirteen-32/verify.sh` to check all 64 actions and the first 2,448 steps from blank. The [comparison with B33b](../proofs/binary/thirteen-32/#verification) uses Lean 4.11.0 and the same archive.

The [BB(22) and BB(23) Hydra reflection package](../proofs/binary/hydra-22-23/) checks the canonical `1RB`-TNF tables (`M22_NAT_TNF`, `M23_F3_TNF`), blank-tape boots, 2-bit block bisimulation, reflection counters, terminal halts, all-$`m \ge 3`$ Tower Law 2, and Base-$`\omega`$ even-exit in Lean 4.36.0 (`50` audited theorems) alongside a standard-library Python verifier:

```sh
(cd proofs/binary/hydra-22-23 && ./verify.sh)
```

The [BB(25, 26, 28, 29, 31, 32) LPrSS self-reflection package](../proofs/binary/lprss-reflect-25-32/) checks all six canonical `1RB`-TNF tables (`LPRSS25_F2`, `LPRSS26_F4`, `LPRSS28_F2`, `LPRSS29_F4`, `LPRSS31_F2`, `LPRSS32_F4`), `23 + 4d` core bisimulation, global `min_pos >= -2` left-wall invariance, blank-tape boots, all-$`K \ge 2`$ `J = 9` reflection laws, all-$`K \ge 0`$ framed halts, and concrete `1,629`-step Pass 1 + Visit 1 on `LPRSS26_F4` in Lean 4.36.0 (`124` theorems total, `87` audited) alongside a standard-library Python verifier (including exact rational bounds for $`d \in \{2, 3, 4\}`$ and the $d = 5$ extension):

```sh
(cd proofs/binary/lprss-reflect-25-32 && ./verify.sh)
```

The [BB(42) Buchholz / Pair-Sequence package](../proofs/binary/buchholz-42/) checks the canonical `1RB`-TNF table (`BB42_BHO_TNF`), 38-state core embedding and dead-slot `E1` exclusion, 51-window and 43-fused-window mirrored bisimulation, framed halt lifting ($`\Sigma \ge 2(\#_{\text{pre}} + 1)`$), blank-tape boot (`step 495 -> 496` exit, `step 508` Turn 0 = $`\psi_0(\Omega_1 \uparrow\uparrow 5)`$), strict `0..41` TNF visitation (`step 944`), and Turn 1 / Turn 36 (`fuel = 10`) milestones in a single self-contained Lean 4.36.0 file (`95/95` audited theorems, zero external imports) alongside a standard-library Python verifier (through Turn 300, sorted-`OT` closure, and 23 literal binary halts):

```sh
python3 -IB proofs/binary/buchholz-42/verify.py
```

## One-sided two-state machines

The [proof bundle](../proofs/families/two-state-halting-times/proof-bundle.zip) contains the rational certificates and the partition of all 4,096 tables. The [independent replay](../proofs/families/two-state-halting-times/independent-replay.zip) reconstructs the partition and checks the time bounds. Extract the archives into **separate** directories: each has its own `two-state/` directory.

In the proof bundle’s `two-state/` directory, run `python3 marked-replay.py`, `python3 six-edge-prefix.py`, `python3 coverage.py` and `python3 small-corollary.py`. In the independent archive’s `two-state/` directory, run `python3 all-replay.py`. The [paper](../papers/families/two-state-halting-times.pdf) gives the archive digests and explains how the finite checks give bounds for arbitrary input width.

## BB(8)

The [eight-state return](../proofs/bb8/g12-return/) halts on a blank tape. Its step count $T$ and final population $S$ satisfy $`T>S>f_{\omega+1}(f_{\omega+1}(38))`$. The first command checks the finite calculations in the [paper proof](../proofs/bb8/g12-return/PROOF.md). The second also checks the induction and a [stronger score bound](../proofs/bb8/g12-return/rocq/Physical/Score.v) in Rocq.

```sh
sh proofs/bb8/g12-return/verify.sh
sh proofs/bb8/g12-return/verify.sh --coq
```

The [eight-state proof](../proofs/bb8/g12-halt/) checks a blank-tape halt with more than $G_{172}$ ones, including the final write on `H0`. Use Python 3.10 or later and Coq 8.20.1. The verifier fetches pinned sources, checks their hashes and runs `coqchk` on the result.

```sh
sh proofs/bb8/g12-halt/verify.sh
```

<a name="blank-tape-move-counts-bb8bb21"></a>

## Blank-tape move counts (BB(8) to BB(21))

The [runtime verification suite](../proofs/running-times/) checks all 13 pairwise first-halt move-count comparisons (sizes 8 to 12 and 14 to 21) using a two-step fetch-then-offline-replay workflow with pinned upstream commits and toolchains (Coq 8.20.1, Lean 4.36.0 and 4.16.0, Python 3.10+, and `libisl.so.23`):

```sh
python3 -IB proofs/running-times/verify.py fetch --cache /path/to/runtime-cache
python3 -IB proofs/running-times/verify.py all --cache /path/to/runtime-cache
```

See the [runtime claim/evidence table](../proofs/running-times/README.md) for per-size commands and evidence classifications.
