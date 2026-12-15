# BB(x,2) verification

maxilism · CC BY 4.0

| States | Paper / Proof | Verification files and instructions |
|---|---|---|
| 8 | [An eight-state return in the G12 family](g12-return/PROOF.md) | [Machine, Python checks and Coq lemmas](g12-return/) |
| 8 | [More than G₁₇₂ ones on blank tape](g12-8/BB8.v) | [Machine table and Coq verifier](g12-8/) |
| 10 | [Ten-parity](../../../results/bb-x-2/ten-parity.pdf) | [Ten-parity verifier](ten-parity/) |
| 11 | [C4 starting in D](../../../results/bb-x-2/c4-start-d.pdf) | [C4 verifier](c4-start-d/) |
| 14 | [BB14-R9 (`BB14_W16_R9`)](../../markdown/bb14-r9.md) | [BB14-R9 verifier](bb14-r9/) |
| 15 | [W2](../../../results/bb-x-2/w2.pdf) | [W2 verifier](w2/) |
| 16 and 17 | [G45](../../../results/bb-x-2/g45.pdf) | [Joint G45 verifier](g45/) |
| 18 | [R4-5D](../../../results/bb-x-2/r4-5d.pdf) | [R4-5D verifier](r4-5d/) |
| 22 and 23 | [Hydra reflection (`M22_NAT_TNF`, `M23_F3_TNF`)](hydra-22-23/PROOF.md) | [Lean 4.36.0 + Python verifier](hydra-22-23/) |
| 22 | [V1Z-P4 (`W16_BB22_V1Z_P4`)](../../markdown/v1z-p4.md) | [V1Z-P4 verifier](v1z-p4/) |
| 23 | [EPS0P1 (`W16_BB23_EPS0P1`)](../../markdown/eps0p1.md) | [EPS0P1 verifier](eps0p1/) |
| 25, 26, 28, 29, 31, and 32 | [LPrSS self-reflection (`LPRSS25_F2` to `LPRSS32_F4`)](lprss-reflect-25-32/PROOF.md) | [Lean 4.36.0 + Python verifier](lprss-reflect-25-32/) |
| 32 and 33 | [ULPRSS (`ULPRSS32_F4`, `ULPRSS33_F8`)](../../markdown/ulprss-32-33.md) | [ULPRSS verifier](ulprss-32-33/) |
| 33 | First period 64 in row 17 of a finite Laver table, assuming ZFC + I3 | [Table and proof](laver-33-milestone/) |
| 42 | [Destructive-`#` Buchholz / PSS (`BB42_BHO_TNF`, with proof erratum)](bho-42/PROOF.md) | [Lean 4.36.0 + Python verifiers (incl. `verify_erratum.py`)](bho-42/) |
| 40, 41, and 42 | [BPSS_NOPOP (`BB40` to `BB42`)](../../markdown/bpss-40-42.md) | [BPSS_NOPOP verifier](bpss-40-42/) |
| 43, 44, and 47 | [TON_OMEGA (`BB43`, `BB44`, `BB47`)](../../markdown/ton-omega-43-47.md) | [Lean 4.36.0 + Python verifier](ton-omega-43-47/) |
| 65, 66, 80, and 104 | [Unary-Label Buchholz Hydras (`UBH65` to `UBH104`)](../../markdown/ubh-65-104.md) | [UBH verifier](ubh-65-104/) |
| 67, 68, 69, 70, 83 and 86 | [BM4 diagonal input thresholds](bm4-milestones/) | [Tables and verification](bm4-milestones/) |
| 88 and 149 | Laver Table Yarn on inputs 2 and 13, assuming ZFC + I2 | [Binary tables and certificates](../laver-table-yarn-milestones/) |
| 110 and 111 | [Extended Buchholz Ordinal (`EBO-TRIM`)](../../markdown/ebo-trim-110-111.md) | [Lean 4.36.0 + Python verifier](ebo-trim-110-111/) |
| 182 | Adaptive 1-Y runtime above $`F_{\Lambda+\omega}(1)`$ and $`F_\Lambda(13)`$ | [Binary table and packing proof](../adaptive-one-y-milestones/) |
| 359, 381, and 385 | [System F<sub>ω</sub>, System F<sub>4</sub>, and CoC on 54-state Δ<sub>2</sub>](../../markdown/delta2-fw-359-385.md) | [Delta2-FW verifier](delta2-fw-359-385/) |
| 314, 317, 382 and 384 | [Z₂ and CoC diagonals, including Loader's number](diagonal-milestones/) | [Tables and verification](diagonal-milestones/) |
| 432 | Strict CCω diagonal above Loader’s number | [Table, compiler and comparison](cc-omega-432-milestone/) |
| 661 and 663 | [Cumulative ZF-4 diagonals under arithmetic 1-consistency of ZFC](zfc-diagonal-milestones/) | [Tables and verification](zfc-diagonal-milestones/) |
| 899 | ZF with a Berkeley cardinal, under the stated arithmetic soundness and interpretation hypotheses | [Berkeley diagonal](berkeley-899-milestone/) |
| 1,371 | ZF with a limit club Berkeley cardinal, under the stated arithmetic soundness and interpretation hypotheses | [Limit club Berkeley diagonal](limit-club-berkeley-milestone/) |
| 141 | Unified `X5e` adaptive 1-Y runtime above $`F_{\Lambda+\omega}(1)`$ and $`F_\Lambda(13)`$ | [Binary table, certificate, and C99 replay](../adaptive-one-y-141-milestones/) |
| 320 | Strict CoC ($`\lambda C`$) diagonal exceeding Loader's number $`D_{\mathrm{Loader}}^5(99)`$ in ZFC | [Table, proof, and verifier](coc-320-milestone/) |
| 334 | Pure textbook CCω diagonal exceeding Loader's number $`D_{\mathrm{Loader}}^5(99)`$ in ZFC | [Table, proof, and verifier](cc-omega-334-milestone/) |
| 522, 523, 529, and 645 | Three-tier ZFC diagonals (`ZF-2`, `ZF-3`, and classic 2CM `ZF-4`) under arithmetic 1-consistency of ZFC | [Tables and verifier](zfc-522-milestones/) |
| 613 | Choiceless `ZF(j) + Reinhardt` diagonal (no `DC`, BKW 2019 Theorem 8.1), under arithmetic 1-consistency | [Table and verifier](reinhardt-613-milestone/) |
| 840 | Compact `ZF + Berkeley` cumulative ZF-4 diagonal, under arithmetic 1-consistency and the stated interpretation | [840-state Berkeley packet](berkeley-840-milestone/) |
| 874 | Compact `ZF + limit club Berkeley` cumulative ZF-4 diagonal, under arithmetic 1-consistency and the stated interpretation | [874-state LCB packet](limit-club-berkeley-874-milestone/) |
| 919 | Compact `ZF + limit HLCB` cumulative ZF-4 diagonal, under arithmetic 1-consistency and the stated interpretation | [919-state HLCB packet](hyper-limit-club-berkeley-919-milestone/) |
| 358 | Direct `CDAG-VM` $`V_{2h}`$ rank-reflection ZFC diagonalizer (`-164` vs `BB(522)`) with true-tetration clock $`B' = h^{f^{44}(0)}(0) > 2 \uparrow\uparrow (2^{2^{44}})`$, halting under arithmetic 1-consistency of ZFC (plus `351`-state `B=1`/`B=2` smoke builds) | [358-state ZFC table, proof, and 7-suite verifier](zfc-358-cdag-milestone/) |
| 339 | `CDAG-VM` `Con(ZFC + 0#)` machine halting iff `ZFC + 0#` is inconsistent (non-halting rests on `Con(ZFC + 0#)`) | [339-state ZFC + 0# table, proof, and 6-suite verifier](zfc-0sharp-339-milestone/) |
| 287 and 336 | `CDAG-VM` consistency machines for choiceless `ZF(j) + Reinhardt` (`287`, no `DC`) and `ZF(j) + DC + Reinhardt` (`336`, proves `Con(ZFC + I_0)` via BKW 2019 Thm 2.2, while non-halting rests on `Con(ZF(j) + DC + Reinhardt)`) | [287- and 336-state Reinhardt tables, proofs, and 8-suite verifiers](reinhardt-287-336-milestones/) |
| 228, 272, and 298 | Sub-300 ordinal notation Hardy diagonalizers for `SRPD` (`228` states, `653`-bit BLC, `> lim(TBMS)` via paper transfer from `RPD(1,2)`), `RPD` (`272` states, `947`-bit BLC, `>= 1-Y`, Lean-4 proved well-ordered), and skyline `ARD2` (`298` states, `1,183`-bit BLC, diagonalizing `ARD2` with order type `> ARD > RPD >= 1-Y`, Lean-4 proved well-ordered), plus five blank-tape-to-HALT smoke TMs (`114` to `136` states) | [SRPD-228, RPD-272, and ARD2-298 tables, BLC terms, proofs, and verifiers](srpd-rpd-ard2-228-272-298-milestones/) |
