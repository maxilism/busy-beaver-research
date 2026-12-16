# Binary Turing machine for the choiceless Reinhardt diagonal

maxilism · [CC BY 4.0](LICENSE)

**613 working states, two symbols, one external halt.** The 562-state writer installs a program for the 51-state Delta₂ evaluator (`Delta_2_EFB v8 c3`). The table starts with `1RB`. The only halt arm is `0LZ` at zero-based state 596 on symbol 0 (`D1:0` reading blank). All 613 working states are reachable in the transition graph, with zero evaluator-to-writer escapes and a unique writer-to-evaluator crossing `(40, 1) -> 568`. [Frozen table (JSON)](table.json) · [Extended-TNF table](table.tm) · [Build record](build.json)

## Mathematical scope

The operand is the bundled 4,266-bit [`reinhardt-4266.blc`](reinhardt-4266.blc) (`SHA-256 = 615e8b9cdecc3779ff70985b42f69c5a003183a00c3984ce03722491771669bd`). It evaluates the fixed iterate $D^{2^{65536}}(0)$ using the closed Church clock $`C_{661} = (\lambda c.\, c\, c\, c\, c\, c)(\lambda f\, x.\, f\,(f\, x)) = 2^{65536}`$ over the diagonal function $D$ for choiceless `ZF(j) + Reinhardt` (`ZF(j) + Collection(j) + Separation(j) + Ext + Found + Reinhardt`). No Choice or Dependent Choice (`DC`) axiom is assumed. By Bagaria, Koellner, and Woodin (2019), [Theorem 8.1](https://par.nsf.gov/servlets/purl/10149501#page=44), in pure `ZF` without `DC`, a Reinhardt cardinal yields a forcing extension of a rank segment satisfying `ZFC` with proper classes of huge and extendible cardinals. Obtaining `Con(ZFC + I_0)` from a Reinhardt cardinal (Bagaria, Koellner, and Woodin 2019, Theorem 2.2, and Goldberg 2020) additionally assumes `DC`, which `reinhardt-4266.blc` omits.

Assuming arithmetic 1-consistency of the expanded choiceless theory, the diagonal evaluates to a finite canonical Scott numeral. The observer `((Y (\w n. n w (\x. x))) source)` inspects every successor and returns the identity at Scott zero, transferring conditional termination to the closed binary machine. Compiling `walk` through the 961-symbol reader and applying it to an open Scott numeral takes 35 `K` and 32 `S` contractions (at least 7 and 11 physical moves respectively), giving a lower bound of **597 physical moves per Scott demand**. Eventual dominance is a property of the unary diagonal $D$. The 2,861-bit consistency-search program (`con-reinhardt-2861.blc`) is a separate witness.

The packet uses the 961-symbol `f3=0` parity reader (`SHA-256 = 38af4b04af860499749dcce818c39a8a91cb374b17d4e1698fd8614dab7308ba`) with two unused outer binders and a five-zero trailer (`00000`, total 3,809 bits). The reader discards the first trailer slot (`T_0`). Strictly closed scope (`max_free = 0`) leaves the initial environment (`T_1`) unused, the two outer binders ignore the next two slots (`T_2`, `T_3`), and the identity at Scott zero exposes the terminal halt sentinel (`T_4 = H`).

## Evidence

- A blank-tape trace of the raw 616-state writer took 2,892,906,726 moves and recorded every executed arm. Quotient packing preserved the write, direction, and target class of every used arm in 562 states. Because the raw start moved right over a blank cell while leaving it blank, starting at its successor saves one move by tape translation. Breadth-first renumbering produces the `1RB` start.
- Clean-room C99 blank-tape replay of the packed 613-state table reached evaluator entry state 568 (`D0:0`) at move **2,892,906,725** with the exact expected **27,606 active cells**, head `+7,617`, and zero exterior debris (`handoff_sha256 = 1483f53baedf4ca919694c62a3ee7c6f5fa348dbe7a7775d3df2f0bc4bd7fe51`). Bit-for-bit full-tape comparison then passed on every consecutive combinator return through **Port 132** at move **7,919,678,407** (head `-137,625`, 39,552 cells) and **Port 150** at move **9,926,580,023** (head `-187,955`, 56,790 cells) with zero debris, zero escapes, and `max_d1_loop = 1`. [Verification receipt](verification.json)
- The standalone verifier checks all 102 evaluator arms (`SHA-256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`), all 70 two-cell macro windows, strict pure-beta equivalence (`eta=False`, `Y` and `C661` opaque, with negative controls rejecting eta-conversion and faulty fixed-point rewrites), static scope (`max_free = 0`), poisoned-trap `[TRAP_0..TRAP_3, H]` trailer invariance, the exact 597-move open-walk demand bound, and row-for-row agreement between `table.json` and `table.tm`. Under poisoned traps, the live full-clock word completes 500,000 safe contractions (`ALIVE@500000`), and replacing the clock with zero, one, or two iterations halts in 242,943, 268,889, and 445,737 contractions. [Verification script](verify.py)
- Abstractly through the full 961-symbol reader, `Scott_0`, `Scott_1`, and `Scott_2` halt in 2,520, 3,174, and 3,877 safe contractions under poisoned traps. Their unshared flat Polish words peak at **5.38 billion** (5,378,637,307), **123.87 billion** (123,870,328,159), and **925.62 billion** (925,622,229,075) symbols, making literal flat-tape simulation through the full reader physically intractable. Instead, physical blank-tape halting to `(596, 0) -> Z` (`final_ones = 0`, `max_d1_loop = 1`) is verified literally on the 51-state C99 evaluator for both independently bracket-abstracted bare safe `SKI->H` `Scott_0`, `Scott_1`, and `Scott_2` (**16,087,499**, **74,628,069**, and **224,431,043** moves from evaluator entry) and full-reader wrapped identity `I` (**47,367,718,425** moves from evaluator entry, 323 returns). [Verification receipt](verification.json)

## Files

- `table.json` and `table.tm`: sealed 613-state binary machine table in JSON and extended-TNF formats.
- `reinhardt-4266.blc`: frozen 4,266-bit BLC source operand.
- `build.json` and `verification.json`: build metadata and verified execution receipts.
- `verify.py`: self-contained offline read-only verifier (Python 3.10+ stdlib and a C99 compiler).
- `build.py`: archival rebuild script (requires the external Radix-v5P-Lean writer directory via `--writer-dir`).
- `LICENSE` and `SHA256SUMS`: CC BY 4.0 license text and file digests.

## Reproduction

Run the self-contained verifier from any working directory with Python 3.10 or later and a local C99 compiler (`cc`, `gcc`, or `clang`). The default command completes in under two seconds without modifying any file on disk. Pass `--replay` to re-run the embedded C99 blank-tape replay through handoff and 150 evaluator returns, and `--replay-identity` to also replay the 47.37-billion-move wrapped identity halt.

```sh
python3 -IB verify.py
python3 -IB verify.py --replay
sha256sum -c SHA256SUMS
```

The SHA-256 of the complete `table.json` file (including its terminal newline) is `9f3b65db449e3930b52274d696d220f98b875f16447d6e02080aeb66ce0d1365`, and its compact-row digest without trailing newline is `b2ab090ba9d7378594cd36ded5ba080d729255384b743e5d30a0ba3d5bb84769`.

© 2026 maxilism. [CC BY 4.0](LICENSE).
