# A 40-instruction ULPrSS machine

The original machine starts on blank tape and halts on one contiguous block of $`N>F_{\varphi_\omega(0)}(52)+100`$ copies of symbol 3. This proves the same strict lower bound for $\mathrm{BB}_i(40)$ and $\Sigma_i(40)$. The symbol-renamed machine leaves $N$ consecutive copies of literal 1, giving the bound for $\mathrm{num}_i(40)$. The ordinal inequality uses the paper's shifted hierarchy, its uniform termination theorem and its amplification estimate for every $d\ge24$. [Proof](PROOF.md) · [Pinned hierarchy and reference estimates](https://github.com/maxilism/busy-beaver-research/blob/fb59005e04c77ae5b1491cbac586f091b55e9b5f/support/markdown/ulprss-32-33.md)

| Initial instruction | Tape at halt | Transition table | SHA-256 of compact ASCII JSON |
|---|---|---|---|
| `1RB` | $3^N$ | [Original](original.json) | `0ef5ad4ced40cdfd8ea4bee69669f3d3587ae3d4b1d873e74e19016cd66316f3` |
| `3RB` | $1^N$ | [Consecutive ones](consecutive-ones.json) | `1159f222706586f92fbaa9a6139e7166b12875ad22b01351ebbb33096b5c154e` |

Both tables use 12 states and 7 symbols. Rows and columns start at zero. An instruction is a triple of write symbol, head direction and next state. A null slot halts immediately and contributes zero instructions to the running time. The second table swaps read and write symbols 1 and 3 throughout, preserving blank 0, every state, all 40 defined instructions, and every head position.

## Verification

Run `./verify.sh` with Python 3.10 or later. It checks the file digests in [SHA256SUMS](SHA256SUMS) before starting the replay. The local checker verifies the two table identities, all 84 slots against the Lean representation of the original, the symbol conjugacy, and the correspondence to the published 34 core windows. From a blank tape it replays the full 227-step launch and the next 48 actual turn boundaries through step 14,477. The span there is 57. The all-turn scanner argument and the use of the uniform numerical theorem appear in the [proof](PROOF.md).

The original [Lean certificate](BBi40_ULPRSS_PhiOmega.lean) supplies universal reflector and clean-halt identities. Its source is pinned by the Python checker. To check it with the Lean 4.36.0 kernel, run the following command from this directory.

```sh
lean -j1 -M 3072 -DwarningAsError=true BBi40_ULPRSS_PhiOmega.lean
```

## Provenance

Nine one-cell ULPrSS reference actions within the `M/F/B` parser correspond to actions within hzyhhzy’s BB(20) `S/P/B` parser after recoding its two-bit blocks. The sparse table adapts eight of them, using a distinct anchor `$` and merging the parser’s return scan with another left scan. The ninth reference action, `M/# → # R F`, corresponds to BB(20) `S/2 → 2 R P`. That native slot is undefined because the sparse `M` scan meets only ordinary symbols or the blank sentinel. The blank launch, pass counter, reflector, clean halt and literal-ones conversion belong to this 40-instruction construction. [BB(20) parser actions](https://github.com/hzyhhzy/busy-beaver-results/blob/d1ef5dd0e17511c39a0509f4379deb69af901632/bb20/verify.py#L7-L21) · [Reference and native parser transitions](PROOF.md#parser-transitions)

The [original table](original.json) is serialized in state and symbol order as the 12 rows of transitions in the [Lean definition](BBi40_ULPRSS_PhiOmega.lean). The table hashes above use compact ASCII JSON without a trailing newline. The file manifest hashes the exact distributed bytes. The Lean header uses “Original” for the table before the symbol swap.

The four functions in [reference.py](reference.py) are verbatim excerpts from maxilism's [ULPrSS reference verifier](https://github.com/maxilism/busy-beaver-research/blob/fb59005e04c77ae5b1491cbac586f091b55e9b5f/support/verification/bb-x-2/ulprss-32-33/verify_ulprss.py) at commit `fb59005e04c77ae5b1491cbac586f091b55e9b5f`. The complete reference file hashes to `53c18865fc67be7997180d8df5e30d8018c41d1149fc276551484748a82f0902`.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers maxilism’s original proofs, controller adaptations, transition tables and verification code. The underlying parser actions are credited to hzyhhzy. [Pinned BB(20) source](https://github.com/hzyhhzy/busy-beaver-results/tree/d1ef5dd0e17511c39a0509f4379deb69af901632/bb20)
