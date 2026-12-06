# $\Sigma(10,2)>\sigma(\mathrm{n1})$

[Note](../../../../results/bb-x-2/ten-parity.pdf) · [TeX source](ten-parity.tex) · [Blank-tape proof](BlankRun.v) · [Coq comparison](Comparison.v)

With Coq 8.20.1 and curl on `PATH`, run:

```sh
sh verify.sh
```

The verifier builds the pinned BusyCoq and `n1` sources sequentially in a temporary directory. For an offline build, set `BUSYCOQ_REPO` and `N1_REPO` to local Git clones of `meithecatte/busycoq` and `jeff87654/busy-beaver`, respectively; the verifier reads the same pinned commits. The last theorem, `ten_parity_beats_n1`, uses the upstream `BB10_n1_fgh.fgh_level` and witnesses both blank-to-halt runs with strictly ordered scores. Both machines stop on J0, so the conventional final write adds one to each BusyCoq tape count. The expected final output is `Closed under the global context`. This compares two specific machines, not all ten-state machines.

To limit each process to 3 GiB of address space on Linux, run `(ulimit -v 3145728; sh verify.sh)` in Bash.

For a quick finite check (not a substitute for the Coq proof):

```sh
python3 -B verify.py
```

The script checks the state permutation, the 124-step blank-tape entry, instances of the tape rewrites, and the 384 wall cases with $1\le k\le24$ and $0\le\mu\le15$.
