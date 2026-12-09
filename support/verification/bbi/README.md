# Instruction-limited machines

An instruction is a defined state and symbol pair. Reading an undefined pair halts the run immediately. The 40-instruction result counts nonblank symbols at halt. The 95- and 96-instruction results measure the first positive-time return to a blank tape.

| Defined instructions | Result |
|---:|---|
| 40 | Both runtime and final nonblank count exceed $`F_{\varphi_\omega(0)}(52)+100`$. The symbol-renamed table gives the same bound on consecutive final ones. [Tables and verifier](sparse-40-milestone/) |
| 95 and 96 | Both halting time and time to first positive-time blank exceed $`F_{B_7}(6)`$ and $`F_{B_9}(8)`$, respectively. [Tables and verifier](sparse-95-96-milestones/) |
| 30 to 34 | Seven `F28` sparse `FOREST` machines prove $`\mathrm{BB}_i`$, $`\Sigma_i`$, $`\mathrm{num}_i`$, $`\mathrm{BLB}_i`$, and $`\mathrm{BB}_{\mathrm{clean},i}`$ lower bounds above $`F_\alpha(10 \uparrow\uparrow 9)`$ and $`F_{\varepsilon_0}(M_2 - 1)`$. [Tables, proof, and verifier](sparse-f28-30-34-milestones/) |
| 32 to 39 | Seven `NO-S1` sparse ULPrSS machines prove $`\mathrm{BB}_i`$, $`\Sigma_i`$, $`\mathrm{num}_i`$, $`\mathrm{BLB}_i`$, and $`\mathrm{BB}_{\mathrm{clean},i}`$ lower bounds up to $`F_{\varphi_\omega(0)}^4(F_{\zeta_0}(10^{10})) + 100`$. [Tables, proof, and verifier](sparse-ulprss-32-39-milestones/) |
| 70 | Blank-halting sparse short-BM4 machine (`12×15`) with `first_blank == halt_steps` proving $`\mathrm{BB}_i(70)`$, $`\mathrm{BLB}_i(70)`$, and $`\mathrm{BB}_{\mathrm{clean},i}(70) > F_{B_7}(6)`$. [Table, proof, and verifier](sparse-bm4-70-milestone/) |
| 89 and 93 | Sparse Laver Table Yarn machines under `ZFC + I_2`: `89` instructions (`20×5`) halt on pure $`1^{F_1(2)}`$ and `93` instructions (`21×6`) halt blank (`first_blank == halt`), both above $`F_{\varepsilon_{\Lambda+1}}(6)`$. [Tables, proof, and verifier](sparse-lty-89-93-milestones/) |

© 2026 maxilism. This index is licensed under [CC BY 4.0](../../../LICENSE).
