# Nine binary lambda calculus witnesses

The 1,494-bit closed term has a larger full β-normal form than the published 1,508-bit CoC term. It uses the same diagonal function and iterates it 65,536 times from 2. A separate 6,455-bit term combines the CoC and ZFC constructions and, under the ZFC hypotheses below, exceeds the full normal-form sizes of both published CoC witnesses. [Readable 1,494-bit source](coc-1494.lam) · [Published CoC witnesses](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/lambda-ski/loader-milestones/README.md)

The convention for $`\mathrm{BB}_{\lambda}(n)`$ fixes the source length at exactly $`n`$ Tromp BLC bits. Each row gives the size of this particular witness’s full β-normal form and hence a lower bound at its indicated length. The score counts bits of the final syntax tree. The terms are weakly normalizing under the stated hypotheses. Each contains a fixed-point combinator that also admits infinite reductions. [Definition and scoring convention](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=12466)

## CoC witnesses

Write $`C_a=\lambda f.\lambda x.f^a(x)`$ for the Church numeral. Let $`\delta`$ be the strict Calculus of Constructions stage diagonal, which sums leaf counts of subjects emitted in the empty context. A superscript on a function denotes iteration. Put $`I_1=2`$ and $`I_{j+1}=2^{I_j}`$. For the larger clock put $`u(a)=a^a`$, $`g(a)=u^{a}(a)`$ and $`B'=g^4(2)`$. The last witness below uses that clock. [Stage rules and leaf counts](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/diagonal-milestones/README.md) · [Clock and growth proof](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/diagonal-milestones/CLOCK.md)

| Input in bits | Iterations from 2 | Full normal form | BLC bits in that form |
|---:|---|---|---|
| [1,490](coc-1490.blc) | $`I_3=16`$ | $`C_{\delta^{16}(2)}`$ | $`5\delta^{16}(2)+6`$ |
| [1,494](coc-1494.blc) | $`I_4=65{,}536`$ | $`C_{\delta^{65{,}536}(2)}`$ | $`5\delta^{65{,}536}(2)+6`$ |
| [1,506](coc-1506.blc) | $`I_7=2\uparrow\uparrow7`$ | $`C_{\delta^{I_7}(2)}`$ | $`5\delta^{I_7}(2)+6`$ |
| [1,510](coc-1510.blc) | $`B'`$ | $`C_{\delta^{B'}(2)}`$ | $`5\delta^{B'}(2)+6`$ |

For positive Church numerals, $`C_a C_b =_{\beta} C_{b^a}`$. A left-associated chain of three copies of $`C_2`$ therefore yields $`C_{16}`$, four copies yield $`C_{65{,}536}`$, and seven copies yield $`C_{I_7}`$. The five certified β conversions within the diagonal worker reduce its representation from 1,472 bits to 1,454 bits. The four-copy driver occupies 40 more bits. The 1,510-bit variant also shares a copy of $`C_2`$ across the boosted construction. Its seven conversions give the same normal form as the published 1,542-bit term. [Conversion certificates](beta-certificates.json)

The published translation from Loader's program and the growth of the CoC orbit give $`D_{\rm Loader}^5(99)<\delta^{16}(2)`$ and $`\delta(x)\ge x+1`$ for $`x\ge2`$. The 1,490-bit term matches the full normal form of the published 1,508-bit term. Both the 1,494-bit and 1,506-bit terms strictly exceed it. The Church numeral $`C_a`$ has two abstractions and a final index-zero variable, plus one application and one index-one variable per iteration. Its exact score is $`5a+6`$. [Finite Loader comparison](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/diagonal-milestones/loader-accumulator.md)

## ZFC witnesses

Let $`D`$ be the cumulative ZF-4 diagonal for the two-counter machine used in the published ZFC construction. These five rows assume arithmetic 1-consistency of ZFC, the stated interpretation of ZF-4 on the set universe, and the correctness of the arithmetic halting targets. Define $`B=2^{65{,}536}`$, $`N=D^B(0)`$, $`N'=D^{B'}(0)`$, and $`L=\delta^{B'}(2)`$. The Scott numerals are $`S_0=\lambda s.\lambda z.z`$ and $`S_{m+1}=\lambda s.\lambda z.s\,S_m`$. For $`a\ge2`$ put $`f_0(a)=a^a`$ and $`f_{m+1}(a)=f_m^{a}(a)`$. [ZF-4 semantics and finite trace argument](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/proof.md) · [Named source](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/worker.lam)

| Input in bits | Construction | Full normal form | BLC bits in that form |
|---:|---|---|---|
| [4,911](zfc-4911.blc) | Scott numeral, clock $`B`$ | $`S_N`$ | $`9N+6`$ |
| [4,927](zfc-4927.blc) | Scott numeral, clock $`B'`$ | $`S_{N'}`$ | $`9N'+6`$ |
| [4,975](zfc-4975.blc) | Rank fold, clock $`B`$ | $`C_{f_N(2)}`$ | $`5f_N(2)+6`$ |
| [4,991](zfc-4991.blc) | Rank fold, clock $`B'`$ | $`C_{f_{N'}(2)}`$ | $`5f_{N'}(2)+6`$ |
| [6,455](zfc-coc-6455.blc) | CoC-seeded Scott numeral, $`M=D^{L^B}(0)`$ | $`S_M`$ | $`9M+6`$ |

**Scott outputs.** Removing the observer from the published BLC inputs exposes the operand that applies a Church iteration count to $`D`$ and $`S_0`$. For a finite canonical input, the proof generators and the program generator produce finite folds. A failed formula comparison discards its simulation branch. A matching halting target has a genuine finite trace by the hypotheses. The two-counter simulator prepends one Scott successor per transition and returns its accumulator at label zero. Induction along each trace, then over the finite fold and the Church iteration, gives a full canonical Scott numeral, including its predecessor beneath each pair of binders. Zero costs six bits. Adding a successor costs nine bits, from two abstractions, one application and the outer branch variable. [Published simulator and count definitions](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/worker.lam)

**Rank folds.** With $`U=\lambda x.x\,x`$ and $`G=\lambda r.\lambda n.n\,(\lambda p.\lambda x.x\,(r\,p)\,x)\,U`$, put $`R_m=(Y\,G)\,S_m`$. The fold shares the closed fixed point with the worker. $`R_0`$ reduces to $`U`$, and $`R_{m+1}`$ reduces to $`\lambda x.x\,R_m\,x`$. Thus every finite rank has a full normal form even under its binder. For $`a\ge2`$, the base case gives $`U\,C_a =_{\beta} C_{a^a}`$. The successor iterates the previous operator exactly $`a`$ times from $`C_a`$. Induction on rank and then on the finite iterator yields $`R_m C_a =_{\beta} C_{f_m(a)}`$. Since $`f_m(a)\ge2^a`$, we obtain $`f_{m+1}(2)\ge2^{f_m(2)}`$. Starting with $`f_0(2)=4`$ gives $`f_m(2)\ge2\uparrow\uparrow(m+2)`$.

**Joint witness.** The 6,455-bit term replaces the unique count in the 4,911-bit witness by its application to the published 1,542-bit CoC term. This costs $`2+1{,}542`$ extra bits and changes the count from $`B`$ to $`L^B`$. Since $`D(x)\ge x+1`$ and $`B,L\ge2`$, its value satisfies $`M\ge L^B>L`$ and $`M>D^B(0)`$. Its score therefore exceeds both published CoC scores and the 4,911-bit Scott score. A finite comparison of the unseeded Scott scores with Loader’s number remains open. [CoC and ZFC sources](sources.json)

## Verification and attribution

Run the following command with Python 3.9 or later. The directory contains its own source inputs and uses only the Python standard library.

```sh
./verify.sh
```

To compile the named listing with John Tromp’s tool, run `blc blc coc-1494.lam`. With `blc` on your path, `BLC=blc sh verify.sh` also compares its output against all 1,494 archived bits. [Tested AIT revision](https://github.com/tromp/AIT/tree/c134cf1a737b4711ea515e2500d9bcac54ea5d3e)

The nine BLC files contain one ASCII digit per bit, without a trailing newline. The checker verifies every SHA-256 digest, complete parse, closure and re-encoding. It compiles the named 1,494-bit listing directly to the literal bitstream, including its 1,454-bit worker. The worker gives Church numerals 0, 1, 7 and 97 on stages 0 through 3. The rank fold gives Church 4 and Church 256 on Scott inputs 0 and 1. [Offline verifier](verify.py) · [Named listing](coc-1494.lam)

The CoC source inputs regenerate the pinned 1,508-bit and 1,542-bit terms. The ZFC inputs preserve the named definitions and the BLC source fields of the two published machine records. The verifier extracts each operand and compares it against the named source by full β-normalization with the common closed fixed point and count held as distinct atoms. Restoring those atoms gives the source conversion, also after substituting a new closed count. The certificates record local contractions, expansions or two-sided joins under binders. Each replay checks capture-avoiding β contraction and literal de Bruijn equality. The common five-step CoC certificate is shared by the three ordinary clocks. The joint witness reuses the 32-step Scott certificate under its count substitution. The inductions above establish the large full normal forms. [Source revision](https://github.com/maxilism/busy-beaver-research/tree/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification) · [Certificates](beta-certificates.json) · [Term syntax and β reduction](terms.py)

The CoC and ZF-4 programs, certificates, original proofs and verification code are by maxilism. The binary encoding and the short fixed-point combinator in the CoC worker are due to John Tromp. Loader’s number is due to Ralph Loader. © 2026 maxilism. Original material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
