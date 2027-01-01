# Busy Beaver research

We use BB(n,k) for machines with n states and k symbols, and BB(n) for binary machines.

[Papers](papers/) · [Proofs](proofs/) · [Notes](notes/) · [Data](data/) · [Verification guide](notes/verification.md)

## Highlights

- An eight-state binary machine gives lower bounds for both final ones and moves using Pavel Kropitz’s seven-state evaluator. [Paper](papers/bb8/rank56.pdf) · [Machine table and verification](proofs/bb8/rank-56/)
- With at most one left-moving nonhalting instruction in its table, a 7-state binary machine that halts from blank takes fewer than $2^{251}$ steps, even if it uses that instruction repeatedly. [Running-time bound](papers/families/one-left.pdf)
- For both binary Bigfoot and Jacobzheng’s machine, every context-free language of marked tapes that contains the whole run from blank also contains a configuration from which the machine halts. [Context-free tape separators](papers/bb7/certificate-barriers.pdf)

## Milestone constructions

Write $X=2\uparrow\uparrow\uparrow 5$. Each diagonal package identifies its function and gives a finite lower bound for the blank-tape runtime.

| Milestone | Construction and verification |
|---|---|
| Reach the specified BM4 hierarchy thresholds for inputs 7, 13, 14, 15, $10^{15}$ and $10^{600}$ in fewer binary states | [67, 68, 69, 70, 83 and 86 states](proofs/binary/bm4/) |
| Reach the published ULPrSS bound $F_{\varphi_\omega(0)}^2(6)$ with a three-symbol machine | [24-state ternary construction](proofs/ternary/ulprss-24/) |
| Exceed Loader's number at 382 states and exceed the CoC diagonal $\delta(X)$ at 384 | [CoC tables and verification](proofs/binary/diagonal/) |
| Realize sixteen Z₂ diagonal iterations from 2 at 314 states and exceed $D(X)$ at 317. ZFC proves both machines halt | [Z₂ tables and verification](proofs/binary/diagonal/) |
| Realize the cumulative ZF-4 diagonal at 661 states and exceed $D_{\mathrm{ZF}}(X)$ at 663, assuming arithmetic 1-consistency of ZFC and the stated ZF-4 interpretation | [Conditional ZFC tables and verification](proofs/binary/zfc-diagonal/) |
| Exceed Loader's number in full normal-form size at 1,508 bits and exceed $\delta(X)$ at 1,542 bits | [Two binary lambda terms](proofs/lambda/loader/) |
| PA independence for infinitely many visits to a marked binary transition or state, under the stated arithmetic soundness and forest assumptions | [20-state transition and 21-state state observers](proofs/beeping/pa/) |
| At 432 binary states, the strict CCω diagonal exceeds the sixteenfold CoC diagonal at 2 and thus Loader's number. ZFC proves halting | [CCω construction](proofs/binary/cc-omega-432/) |
| The cumulative ZF-4 diagonal gives conditional running-time bounds for ZF with a Berkeley cardinal and ZF with a limit club Berkeley cardinal, assuming arithmetic 1-consistency of the respective theory and the stated halting interpretation | [899-state Berkeley machine](proofs/binary/berkeley-899/) · [1,371-state limit club Berkeley machine](proofs/binary/limit-club-berkeley/) |
| A 33-state binary machine halts at the first finite Laver table in which row 17 has period 64. ZFC + I3 proves existence | [Row-17 construction](proofs/binary/laver-33/) |
| A 7×4 machine halts exactly when row 1 of a finite Laver table attains period 32. A 10×3 machine halts exactly when $(4\star 5)\star 4$ is nonzero at some order $m\ge 3$. For either machine, a first success at order $n$ gives more than $2^{2^{n-1}-1}$ transitions | [Ordered stacks and Lean proofs](proofs/families/laver-stacks/) |
| Under ZFC + I2, the 88-state binary and 48-state ternary machines halt with $`F_1(2)+2`$ ones. The 38-state four-symbol machine leaves $`F_1(2)`$ ones, and the 149-state binary machine leaves $`F_1(13)+4`$ | [Laver Table Yarn machines](proofs/families/laver-yarn/) |
| Adaptive 1-Y machines with 182 binary, 144 ternary and 92 four-symbol states each exceed $`F_{\Lambda+\omega}(1)`$ and $`F_\Lambda(13)`$ in moves. The 78- and 79-state ternary compositions each run longer than both of their component machines | [Adaptive 1-Y and ternary BM4 tables](proofs/families/adaptive-one-y/) |
| With 40 defined instructions, the running time and final nonblank count exceed $`F_{\varphi_\omega(0)}(52)+100`$. Exchanging two symbols gives the same bound for consecutive final ones | [40-instruction ULPrSS tables](proofs/instructions/sparse-40/) |
| With 95 and 96 defined instructions, the times to halt and to the first positive-time blank exceed $`F_{B_7}(6)`$ and $`F_{B_9}(8)`$, respectively | [95- and 96-instruction BM4 tables](proofs/instructions/sparse-95-96/) |
| A 1,490-bit CoC term exceeds Loader’s number in full normal-form size. A 1,494-bit term gives 65,536 diagonal iterations from 2. Five ZFC terms give conditional full normal forms under arithmetic 1-consistency and the stated ZF-4 interpretation | [Nine closed binary lambda terms](proofs/lambda/zfc-coc/) |
| At each natural input $n$, the radix card game finishes with exactly $`F_{\Lambda^\omega}(n)`$ beads. The eight-entry 1-Y seed takes strictly more moves than this bead count | [1-Y seed and radix card game](proofs/families/one-y/) |
| The 140×3, 84×4, 64×5, 56×6 and 45×7 machines each halt after more than Loader’s number of steps | [Free Return tables and Lean proofs](proofs/families/free-return/) |
| A 155-state binary machine runs the 397-bit term and halts after at least Loader's number plus 1,309,088 transitions | [Machine and Lean proof](proofs/binary/free-return-155/) |
| A `186`-state binary machine halts after more than Loader's number $`D^5(99)`$ of transitions. It runs `hzyhhzy`'s Free Return evaluator on the 519-bit lambda term | [186-state Free Return machine](proofs/binary/free-return-186/) |
| Strict CoC (`320` states) and pure textbook CCω (`334` states) binary machines exceed Loader's number $`D_{\mathrm{Loader}}^5(99)`$ in pure ZFC | [320-state CoC](proofs/binary/coc-320/) · [334-state CCω](proofs/binary/cc-omega-334/) |
| Under arithmetic 1-consistency of ZFC, binary machines with `522` (`ZF-2`), `523` (`ZF-2`), `529` (`ZF-3`), and `645` (classic 2CM `ZF-4`) states evaluate $`D^{2^{65536}}(0)`$ | [522-, 523-, 529-, and 645-state ZFC packet](proofs/binary/zfc-522/) |
| Compact cumulative ZF-4 binary machines give conditional running-time bounds for choiceless `ZF(j) + Reinhardt` (`613` states, no `DC`), `ZF + Berkeley` (`840` states), `ZF + limit club Berkeley` (`874` states), and `ZF + limit HLCB` (`919` states), assuming arithmetic 1-consistency of the respective theory | [613-state Reinhardt](proofs/binary/reinhardt-613/) · [840-state Berkeley](proofs/binary/berkeley-840/) · [874-state LCB](proofs/binary/limit-club-berkeley-874/) · [919-state HLCB](proofs/binary/hyper-limit-club-berkeley-919/) |
| Unified `X5e` adaptive 1-Y machines with `141` binary, `109` ternary, and `91` four-symbol states halt in ZFC and exceed $`F_{\Lambda+\omega}(1)`$ and $`F_\Lambda(13)`$ | [141×2, 109×3, and 91×4 adaptive 1-Y packet](proofs/families/adaptive-one-y-141/) |
| Under `ZFC + I_2`, `27`-state four-symbol and `35`-state ternary Laver Table Yarn machines halt leaving exactly $`F_1(2)`$ consecutive ones | [27×4 and 35×3 Laver Table Yarn packet](proofs/families/laver-yarn-27-35/) |
| Instruction-limited sparse machines reach $`F_{\varepsilon_0}(M_2 - 1)`$ (`30` to `34` instructions), $`F_{\varphi_\omega(0)}^4(F_{\zeta_0}(10^{10}))`$ (`32` to `39` instructions), $`F_{B_7}(6)`$ (`70` instructions, blank halt), and $`F_{\varepsilon_{\Lambda+1}}(6)`$ under `ZFC + I_2` (`89` and `93` instructions) | [F28 (30-34)](proofs/instructions/sparse-f28-30-34/) · [ULPrSS (32-39)](proofs/instructions/sparse-ulprss-32-39/) · [BM4 (70)](proofs/instructions/sparse-bm4-70/) · [LTY (89, 93)](proofs/instructions/sparse-lty-89-93/) |
| Nineteen closed binary lambda terms span `1,213`-bit strict CoC, `3,213`-bit `BBλ(ZFC)`, `1,785`-bit `Con(ZFC)`, `4,486`-bit `zfc-coc`, `4,266`- and `2,861`-bit choiceless Reinhardt, and `5,800`- and `4,376`-bit `ZF + Berkeley` | [Nineteen BLC terms and proofs](proofs/lambda/zfc-coc-1213-3213/) |
| Zero-boot beeping independence witnesses establish PA independence at `7×4` (`27` transitions) and `8×4` (`28` transitions, state beeper), and $`\Pi^1_1\text{-CA} + \mathrm{BI}`$ independence at `58×2` (transition and state `56`), `22×5` (`75` transitions), and `22×4` (`80` transitions) | [PA 7×4 / 8×4 (Lean 4)](proofs/beeping/pa-ms-7x4-27/) · [Π¹₁-CA + BI 58×2 / 22×5 / 22×4](proofs/beeping/pi11-cabi-58-22/) |
| A `358`-state binary `CDAG-VM` machine (`-164` vs `BB(522)`) realizes a direct $`V_{2h}`$ rank-reflection ZFC diagonalizer with true-tetration clock $`B' = h^{f^{44}(0)}(0) > 2 \uparrow\uparrow (2^{2^{44}})`$, halting under arithmetic 1-consistency of ZFC and eventually dominating every ZFC-provably-total unary function (with `351`-state blank-tape-to-HALT smoke builds `B=1` and `B=2`) | [358-state ZFC diagonalizer](proofs/binary/zfc-358/) |
| A `339`-state binary `CDAG-VM` machine halts from blank iff `ZFC + 0#` is inconsistent (non-halting rests on `Con(ZFC + 0#)`) | [339-state ZFC + 0# machine](proofs/binary/zfc-0sharp-339/) |
| Binary `CDAG-VM` consistency machines halt from blank iff choiceless `ZF(j) + Reinhardt` (`287` states, no `DC`) or `ZF(j) + DC + Reinhardt` (`336` states) is inconsistent. `ZF(j) + DC + Reinhardt` proves `Con(ZFC + I_0)` via BKW 2019 Theorem 2.2, while non-halting rests on `Con(ZF(j) + DC + Reinhardt)` | [287- and 336-state Reinhardt packet](proofs/binary/reinhardt-287-336/) |
| Nineteen closed pure BLC terms span `1,193`-bit strict CoC (`samb3984` driver, `1,187`-bit Automath $`\lambda C^+`$), `1,113`-bit `Con(CombNF)` and `1,175`-bit `Con(CombNF + AxCount)`, `1,385`-bit `Con(ZFC)` (`1,516`-bit zero-`pow_fn` `PureProof`), `2,340`-bit `BBλ(ZFC)` (`2,510`-bit `PureProof`), `2,638`-bit `Con(ZF(j) + DC + Reinhardt)`, and `3,786`-bit `Con(ZF + Berk)` (set-witnessed proto-Berkeley) | [Nineteen BLC terms and walkthroughs](proofs/lambda/coc-1193-zfc-1385-2340/) |
| A closed 384-bit lambda term has a unique reachable β-normal form, the Church numeral of an integer greater than Loader's number. The Lean proof uses hzyhhzy's Free Return construction | [384-bit term and Lean proof](proofs/lambda/loader-384/), earlier [397-bit](proofs/lambda/loader-397/) and [473-bit](proofs/lambda/loader-473/) terms |
| Three sub-300 binary machines and closed pure BLC terms realize Hardy diagonalizations of `hzyhhzy`'s column ordinal notations: `SRPD-228` (`228` states, `653`-bit BLC, `> lim(TBMS)` via paper transfer from `RPD(1,2)`), `RPD-272` (`272` states, `947`-bit BLC, `>= 1-Y`, Lean-4 proved well-ordered), and skyline `ARD2-298` (`298` states, `1,183`-bit BLC, diagonalizing `ARD2` with order type `> ARD > RPD >= 1-Y`, Lean-4 proved well-ordered), with five blank-tape-to-HALT smoke TMs (`114` to `136` states) | [SRPD-228, RPD-272, and ARD2-298 packet](proofs/binary/hardy-228-298/) |

## BB(3,3)

| Paper | Result |
|---|---|
| [Factor complexity of Bigfoot’s exact rows](papers/bb3x3/bigfoot-complexity.pdf) | On the arithmetic continuation from blank, the number of distinct blocks of length $m$ grows faster than any constant multiple of $m$. |
| [Spacing of prescribed reserve changes in Bigfoot](papers/bb3x3/bigfoot-spacing.pdf) | Fix $A>0$. In the arithmetic model, every word of length $L$ over the reserve changes from −2 to +3 occurs in every interval of $\lceil C_A 81^L/L^A\rceil$ consecutive nonnegative starting sizes, with $C_A$ depending only on $A$. |
| [Entry into a halting interval for #758 and #153](papers/bb3x3/ternary-entry.pdf) | From 3,732,721 consecutive starting values, #758 first crosses the lower edge of the halting interval in the same configuration and then halts. Whether the blank run enters the interval is open. [Conditional timing calculation](papers/derivations/ternary-capture-clock.pdf) |

[Bigfoot’s four-sweep return (Lean)](proofs/bb3x3/bigfoot/four-sweeps/). A block halts if its signed final reserve is negative. The only other halting blocks start with zero reserve and an original House size congruent to 8, 13, 32 or 37 modulo 81.

[Verification code](proofs/bb3x3/) · [Private prime factors of Bigfoot checkpoint sizes](notes/bigfoot-private-primes.md)

## BB(5)

| Paper | Result |
|---|---|
| [Regular separation for the seventeen weighted BB(5) machines](papers/bb5/regular-separation.pdf) | All seventeen lack a regular inductive separator. Only #4817065 admits an ordinary regular separator. For the other sixteen, separation through input span $W$ takes $\Theta(W)$ states. [Lean proofs and replay files](proofs/bb5/regular-separation/) |
| [Regular separation for the cubic helix](papers/bb5/cubic-helix.pdf) | For machine 4817065, a regular language contains the blank orbit and excludes every configuration that eventually halts. No such regular language is closed under machine steps. [Automaton, proofs, and checks](proofs/bb5/cubic-helix/) |
| [The state cost of bounded induction for a five-state cubic helix](papers/bb5/cubic-helix-state-complexity.pdf) | For machine 4817065, separating the blank orbit from all eventually halting configurations takes $\Theta(W)$ states for both deterministic and nondeterministic finite automata when step closure is required from every accepted source of span at most $W$. |

## BB(5,5)

| Paper | Result |
|---|---|
| [A lower bound for the five-state, five-symbol Busy Beaver problem](papers/bb5x5/mixed-counter.pdf) | A machine halts from blank with more than $2 f_{\omega+3}(2)$ nonzero cells. A second machine differing in two transitions halts in fewer than $f_{\omega+3}(2)$ steps. [Lean proofs and replay instructions](proofs/bb5x5/mixed-counter/) |

## BB(6)

| Paper | Result |
|---|---|
| [Arithmetic invariants for #184 and #724](papers/bb6/six-state-invariants.pdf) | Suppose a test on the two counters accepts every checkpoint on the blank run. If the test is built from finitely many polynomial inequalities and congruences modulo fixed integers, it also accepts a checkpoint that leads to a halt. The same holds for finite Boolean combinations of context-free languages on marked tapes. |
| [Return rules for #623](papers/bb6/six-state-623.pdf) | At each sampled return from blank, a halting inner branch requires the two counters to lie within a logarithmic distance of each other. |
| [Parents and grandparents of fatal checkpoints for #623](papers/bb6/623-predecessor-density.pdf) | For one family of halting targets indexed by even $t$, the parameters admitting a parent under the sampled return map have relative density $1/3$ among even parameters. Among targets with a parent, the lower relative density of those without a grandparent is at least $70/729$. [Source](notes/623-predecessor-density.md) · [Finite checks](proofs/bb6/623/) |
| [At most one halting test per record in BB(6) #623](papers/bb6/623-record-intervals.pdf) | From sampled input 9 onward, the counters at each strict budget record identify at most one return to test before the next record or a halt. [Source](notes/623-record-intervals.md) · [Finite checks](proofs/bb6/623/record_intervals.py) |
| [Halting inputs for Antihydra](papers/bb6/antihydra.pdf) | At fixed reserve, every arithmetic progression of sizes contains a subprogression of halting inputs, with an explicit bound on the number of return-map attempts. |
| [Multiplicative independence in machine 66813](papers/bb6/66813-rank.pdf) | Each of the 1,567 digit-map terms in level 1 introduces a prime absent from the earlier terms, so they are multiplicatively independent. [Source](notes/66813-rank.md) · [Finite check](proofs/bb6/66813/check.py) |
| [One extra tape word in BB(6) machine 66813](papers/bb6/66813-budget-pair.pdf) | At the level-1 checkpoint, a tail of 53 copies of `1110` leads to a halt. With 54 copies the machine runs forever. [Source](notes/66813-budget-pair.md) · [Arithmetic checker](proofs/bb6/66813/budget_pair.py) |

[Finite checks for #184](proofs/bb6/184/184-check.py)

## BB(7)

| Paper | Result |
|---|---|
| [Certificate obstructions for Bigfoot and Jacobzheng](papers/bb7/certificate-barriers.pdf) | For either machine, an inductive safety certificate that contains the blank checkpoint and is closed under adding reserve needs at least linearly many size intervals as the reserve grows. |
| [Changing one instruction in Jacobzheng](papers/bb7/jacob-neighbors.pdf) | Of 351 neighbors, 176 halt and 172 run forever. Each of the other three halts exactly when the original does. |
| [Comparing Jacobzheng size trajectories](papers/bb7/jacob-size.pdf) | Among all positive starting sizes, 2 (the blank start) gives the smallest value after each iteration. From a checkpoint with at least four units of reserve, the machine runs forever if another size trajectory stays within a bounded distance of its own. [Sweep and companion calculations](papers/derivations/jacob-derivations.pdf) |
| [Two tape-restoring detours](papers/bb7/restoring-detours.pdf) | Deleting two helper states reduces 721 machines from a historical BB(7) holdout list to 33 five-state nonhalters. |

[Jacobzheng verification code](proofs/bb7/jacobzheng/) · [Seven-to-five-state reduction data](data/bb7/restoring-detours/)

## BB(8)

| Paper | Result |
|---|---|
| [An eight-state return in the G12 family](proofs/bb8/g12-return/) | [Rocq proof](proofs/bb8/g12-return/#verify) that the blank run halts with more than $`f_{\omega+1}(f_{\omega+1}(38))`$ ones. |
| [Eight states above G₁₇₂](proofs/bb8/g12-halt/) | This machine takes at least 449 more steps than G12-8S and leaves the same number of ones, more than $G_{172}$. [Coq theorem](proofs/bb8/g12-halt/BB8.v) |
| [Busy Beaver lower bounds for Σ(8) and S(8)](papers/bb8/rank56.pdf) | The machine halts from blank with $W^{[3]}(56)<\sigma<W^{[3]}(57)$ ones and takes at least $\sigma$ moves. Ketchersid’s M8 takes fewer than $W^{[3]}(13)$ moves on the same scale, where $[3]$ denotes iteration. [Machine table and verification](proofs/bb8/rank-56/) |
| [An improved lower bound for S(8,2) from the rank-56 machine](papers/bb8/rank56-time.pdf) | Its first halting time $T$ satisfies $S(8,2)\ge T>\sigma^2/2$, where $\sigma$ is its final number of ones. A recurrence gives the exact move count. [Lean verification](proofs/bb8/rank-56/#check-the-running-time) |

## BB(x,2)

[Papers](papers/binary/) · [Verification](proofs/binary/)

- $\Sigma(10,2)>\sigma(\mathrm{n1})$. [Note](papers/binary/ten-parity.pdf) · [Tape verification](proofs/binary/ten-parity/)
- $\sigma(\mathrm{C4}_D)>\sigma(\mathrm{C4}_A)$, where the subscript denotes the initial state. [Note](papers/binary/c4-start-d.pdf) · [Coq proof](proofs/binary/c4-start-d/)
- **14 states:** BB14-R9 halts from blank with $\Sigma > f_{\omega+3}^8(f_{\omega+2}^3(f_\omega(4))) > f_{\omega+3}^9(3)$ via nine 6-adic $f_{\omega+3}$ stages on `C4_W13`, exceeding `M14_fw3x4` ($`> f_{\omega+3}^4(f_\omega(4))`$) by five stages. [Note](notes/bb14-r9.md) · [Verifier](proofs/binary/nine-stages-14/)

- **15 states:** On a blank tape, W2 leaves more ones than `J15_fw13` and exceeds the four-loop `M14_fw3x4` count by at least two. [Note](papers/binary/w2.pdf) · [Coq proof](proofs/binary/activity-15/)
- **16 and 17 states:** G45Q16 leaves more ones than `J16_w2`, `J17_champ`, G6 and G12. G45Q17 leaves at least four more ones than G45Q16. [Note](papers/binary/g45.pdf) · [Coq proof](proofs/binary/productivity-16-17/)
- **18 states:** R4-5D leaves more ones than roromachine14 and R18c. Its `0RB` twin leaves the same count in one more step. [Note](papers/binary/r4-5d.pdf) · [Coq proof](proofs/binary/four-rounds-18/)
- **22 and 23 states:** On a blank tape, `M22_NAT_TNF` leaves more than $f_{\varepsilon_0}(f_{\omega^3}(f_{\omega^2+\omega+1}(2)))$ ones (exceeding $`S(\mathrm{BB}(21))`$) and `M23_F3_TNF` leaves more than $f_{\varepsilon_0}^3(f_{\omega^{\omega^3+1}}(2))$ ones. [Proof](proofs/binary/hydra-22-23/PROOF.md) · [Lean proof and verifier](proofs/binary/hydra-22-23/)
- **22 states (updated):** `W16_BB22_V1Z_P4` halts from blank with $\Sigma > f_{\varepsilon_0}(f_{\omega\uparrow\uparrow 17}(2)-4) > f_{\varepsilon_0}^2(16)$ via a depth-20 boot and Stage-2 reloader (strictly dominating `W15_BB22_V1Z` in steps on the same terminal tape). [Note](notes/v1z-p4.md) · [Verifier](proofs/binary/hydra-22/)
- **23 states (updated):** `W16_BB23_EPS0P1` halts from blank with $\Sigma > f_{\varepsilon_0+1}(f_{\omega\uparrow\uparrow 5}(2)/2) > f_{\varepsilon_0+1}(f_{\varepsilon_0}(4))$ via an unconditional even-fuel invariant and a linear-time chunk-writer sweep. [Note](notes/eps0p1.md) · [Verifier](proofs/binary/hydra-23/)
- **25, 26, 28, 29, 31, and 32 states:** Six blank-tape LPrSS self-reflection machines unconditionally prove $\Sigma(25) > F_{\zeta_0}(G_2(4))$, $\Sigma(26) > F_{\zeta_0}(G_2(G_2(17)))$, $\Sigma(28) > F_{\varphi_3(0)}(G_3(4))$, $\Sigma(29) > F_{\varphi_3(0)}(G_3(G_3(61)))$, $\Sigma(31) > F_{\varphi_4(0)}(G_4(4))$, and $\Sigma(32) > F_{\varphi_4(0)}(G_4(G_4(79)))$ (with a companion $d=5$ extension to `BB(34)` and `BB(35)`). [Proof](proofs/binary/lprss-reflect-25-32/PROOF.md) · [Lean proof and verifier](proofs/binary/lprss-reflect-25-32/)
- [**31-state BudPlus**](proofs/binary/budplus-31/) adapts the B33b construction. The Lean proof gives the first halting time and final number of ones in terms of the final field widths and the cost of the cuts.
- [**32-state Thirteen**](proofs/binary/thirteen-32/) halts with more than $(T+1)^{10^{14}}$ ones, where $T$ is the full running time of ctpoyo’s 33-state B33b.
- **32 and 33 states (updated):** `ULPRSS32_F4` and `ULPRSS33_F8` compile a 27-state unbounded-jump difference-stack LPrSS core with zero boot states and halt unconditionally with $\Sigma(32) = N_4 + 2 > F_{\varphi_\omega(0)}^2(6)$ and $\Sigma(33) = N_8 + 3 > F_{\varphi_\omega(0)}^5(10^{42})$. [Note](notes/ulprss-32-33.md) · [Verifier](proofs/binary/ulprss-32-33/)
- **42 states:** On a blank tape, `BB42_BHO_TNF` compiles an original 15-state destructive-`#` Buchholz / Pair-Sequence macro-core into 38 core + 4 boot states and unconditionally halts (in $`\mathrm{ID}_1`$) with $`F_{\psi_0(\Omega_1 \uparrow\uparrow 4) + 1}\!\bigl(F_{\varphi_{\omega^{\omega+2}}(0) + 1}(F_{\zeta_0 + 1}(F_{\varepsilon_0}(F_{\omega+1}(8))))\bigr) < \Sigma(\mathtt{BB42}) < F_{\psi_0(\Omega_1 \uparrow\uparrow 5)}(21)`$ (in particular $`\mathrm{BB}(42) \ge \Sigma(42) > F_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10) \ge f_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10)`$). Includes a Sections 4 and 5 proof erratum (correcting the informal ordinal-map notation and adding `verify_erratum.py` without changing the Lean-verified `BB42` table or bounds). [Proof (with erratum)](proofs/binary/buchholz-42/PROOF.md) · [Lean proof and verifiers](proofs/binary/buchholz-42/)
- **40, 41, and 42 states (updated):** `BB40_BPSS35_LVO`, `BB41_BPSS36_O1_59`, and `BB42_BPSS36_O1_88` compile `BPSS_NOPOP_14x4` into strictly disjoint 35- and 36-state cores plus 5- and 6-state boots, halting unconditionally in $`\mathrm{ID}_1`$ from Turn-0 ordinals $\mathrm{LVO} = \psi_0(\Omega_1 \uparrow\uparrow 3)$, $\psi_0(\Omega_1 \uparrow\uparrow 59)$, and $\psi_0(\Omega_1 \uparrow\uparrow 88)$ with $\Sigma(40) > F_{\Gamma_0}(10)$, $\Sigma(41) > F_{\psi_0(\Omega_1 \uparrow\uparrow 58)}(10)$, and $\Sigma(42) > F_{\psi_0(\Omega_1 \uparrow\uparrow 87)}(10)$. [Note](notes/bpss-40-42.md) · [Verifier](proofs/binary/bpss-40-42/)
- **43, 44, and 47 states:** `BB43_TON_OMEGA_TNF`, `BB44_TON_OMEGA_TNF`, and `BB47_TON_OMEGA_STAGE3_TNF` compile the 15-port $\mathbb{N}$-Buchholz core `TON_OMEGA_15B` and halt unconditionally in $`\Pi^1_1\text{-CA}_0`$ with $\Sigma(43) > f_{\psi_0(\Omega_\omega)}(10)$, $\Sigma(44) > f_{\psi_0(\Omega_\omega)}(15)$, and $\Sigma(47) > f_{\psi_0(\Omega_\omega)}(f_{\psi_0(\Omega_5)}(10))$ via a 3-state cascading reloader. [Note](notes/ton-omega-43-47.md) · [Lean proof and verifier](proofs/binary/ton-omega-43-47/)
- **65, 66, 80, and 104 states:** Four zero-boot unary-label Buchholz Hydra machines halt unconditionally in $`\mathrm{ID}_\omega`$, $`\mathrm{ID}_{<\omega\cdot 2}`$, and $`\mathrm{ID}_{<\omega^2}`$ with exact $\Sigma = 2K_{2^b}$: `UBH65_OMEGA_INT` ($`\psi_0(\Omega_\omega \uparrow\uparrow 3)`$), `UBH66_IDW` ($`> F^4_{\psi_0(\Omega_{\omega+1})}(4) = F^4_{|\mathrm{ID}_\omega|}(4)`$), and provably-terminating bounds `UBH80_W2` ($`> F^3_{\psi_0(\Omega_{\omega\cdot 2})}(4)`$) and `UBH104_W2SQ` ($`> F^4_{\psi_0(\Omega_{\omega^2})}(4)`$) (with 80 and 104 above the 68-state position of the unproved `lim(BMS)` claim). [Note](notes/ubh-65-104.md) · [Verifier](proofs/binary/buchholz-hydras/)
- **110 and 111 states:** Three total `EBO-TRIM` machines (`107`-state core + `3`/`4` boot states) halt provably in $\Delta^1_2\text{-CA}_0 + \mathrm{BI}$ (`BB(110)` `OCOOOCOO`, `BB(111)` height-5 tower `OCOOOOOO`, and strictly disjoint `BB(111)` `OCOOOOCOOO`). Their provably terminating bounds exceed the 68-state position of the unproved `lim(BMS)` claim. [Note](notes/ebo-trim-110-111.md) · [Lean proofs and verifier](proofs/binary/ebo-trim-110-111/)
- **359, 381, and 385 states:** Blank-tape machines built on a 54-state `Delta_2_EFB` evaluator halt unconditionally by Strong Normalization for `System F_ω`, `System F_4`, and `CoC` ($\lambda C$, `(*, Box)`): `BB359_LIMBOX_FW` (16-order `LimBox`), `BB381_METABOX_F4` (kind-order-3 `MetaBox`), `BB385_METABOX_COC` (dependent `Eq` transport + `MetaBox`), plus direct witness `BB389_SLIM_OMW_PROBE0` (`0^∞ -> HALT` in `219,711,615` steps). [Note](notes/delta2-fw-359-385.md) · [Verifier](proofs/binary/delta2-fw-359-385/)

<a name="blank-tape-move-counts-bb8bb21"></a>

## Blank-tape move counts (BB(8) to BB(21))

Separate from the productivity (`Σ`) comparisons above, [Blank-tape move counts for binary machines](papers/running-times/move-counts.pdf) collects 13 pairwise first-halt runtime comparisons (sizes 8 to 12 and 14 to 21, counting the final write and move once, against [Champions revision 12384](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12384)). [Claim/evidence table and portable verifiers](proofs/running-times/) · [A-start machine list](proofs/running-times/runtime-rows.tsv)

## Machine families

| Paper | Result |
|---|---|
| [Blank running time with one left instruction](papers/families/one-left.pdf) | With $n$ states and at most one left-moving nonhalting instruction, a binary machine that halts from blank takes at most $2^{O(n^2\log(n+2))}$ steps. |
| [Two-state machines on finite input](papers/families/two-state-tail.pdf) | On a two-way tape with a halt instruction, one transition pattern attains quadratic time in the input width, up to reflection and renaming. Every other table takes linear time or less on halting inputs. |
| [Longest halting times on a one-sided tape](papers/families/two-state-halting-times.pdf) | Start at the edge and count the move off the tape as the final step. For binary inputs of width $n\ge5$, the maximum over halting runs of the 4,096 two-state tables is $2^{n+2}-3$ steps. Only rules 378 and 1351 attain it, both on the all-ones input. [Certificates and independent replay](proofs/families/two-state-halting-times/) |

[How to reproduce the checks](notes/verification.md) · [Markdown sources](notes/)

## License

© 2026 maxilism. Original material in this repository is licensed under the [Creative Commons Attribution 4.0 International license (CC BY 4.0)](LICENSE).
