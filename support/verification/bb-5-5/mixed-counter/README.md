# A lower bound for the five-state, five-symbol Busy Beaver problem

[Paper (PDF)](../../../../results/bb-5-5/mixed-counter.pdf)

## Check the proof

With **Lean 4.36.0** on `PATH`, run from this directory:

```sh
./verify.sh
```

With Elan, `lean-toolchain` selects the version; to install it in advance, run `elan toolchain install leanprover/lean4:v4.36.0`. Once installed, verification is offline. The script uses a Unix shell and Lean's bundled library, compiles the sources into a fresh temporary directory and removes the build products. It prints the axioms of the three endpoints (`propext`, `Classical.choice`, `Quot.sound`) and ends with `Verification passed.`

## What is checked

* [`Raw.lean`](proof/Raw.lean) starts with the two literal transition tables (`canonicalTable`). A starts; B scans the blank at each checkpoint. `boot` and `U0_boot667` check the blank entries after 153 and 667 steps. The tape rules L1–L4 include exact step counts and preserve an arbitrary left prefix. L5, the writing halt, requires a blank left exterior.
* [`Growth.lean`](proof/Growth.lean) defines the hierarchy and proves the estimates for the counter operations. `F k` represents the paper’s `F` at rank `k+1`; a pair `(k,n)` represents physical rank `k+2` and `n` ones. [`Compose.lean`](proof/Compose.lean) applies the tape rules to obtain the terminal pair without expanding its entries.
* [`Machine.lean`](proof/Machine.lean) joins these proofs. `BB55Machine.U_lower_bound` certifies a first halt from blank after `t` steps with a block of `K` twos, where `2 * fw3 2 < K ≤ t` and `fw3` is the paper’s `f_(ω+3)`. `BB55Machine.U_exact_score` gives the exact count of **all** nonzero cells at that halt. Neither theorem assumes a schedule.
* For the comparison machine `U0`, [`Clock.lean`](proof/Clock.lean) proves `Clock.actual_upper`: **if** `Clock.Schedule N2 S` holds, then `S + 100 ≤ fw2 (N2 + 25) < fw3 2`. The paper, not a Lean theorem, identifies that schedule with `U0`’s blank run: two rank‑22 evaluations, five low-tier operations, then `N2 + 24` evaluations of a three, with the halt included in the last. Here `N2` is the result of twice applying the rank‑22 function to 1. The auxiliary hypothesis `767 ≤ N2 + 25` follows from `T(2,19) = (22,N2)` and `N2 > 2 f_8(8)`, by the growth estimate in the paper. The paper uses the elapsed time after the first two evaluations as its majorant instead.

© 2026 maxilism. The paper and original verification sources are licensed under [CC BY 4.0](../../../../LICENSE). Third-party material retains its own licenses.
