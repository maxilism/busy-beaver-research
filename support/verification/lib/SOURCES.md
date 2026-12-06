# Sources for the W2, G45 and 5D checks

**Credit by file type.** The three proof notes are by **maxilism**. Their original exposition and the separately authored proof contributions (for example the G45 residue certificate and the theorems joining blank runs) use [CC BY 4.0](../../../LICENSE). The sources below credit the machines and earlier proofs.

The `.v.in` templates and the `.v` files assembled from them are **mixed-source**. They have no whole-file maxilism byline or CC BY 4.0 designation. Pinned upstream files are read unchanged and retain their own credits and terms. The original-material license covers only the authors' own contributions.

| Source | What is used |
|---|---|
| [BusyCoq, `bd2e36f`](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e) | meithecatte and contributors' machine semantics and verification library, including LibTactics. The build reads the original Git objects. |
| [busy-beaver, `830ef24`](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f) | The public machine proofs, state interfaces and hierarchy bounds. Paths in `build.txt` and in source includes are relative to this **specific commit**. |

- **W2:** the four-loop [M14_fw3x4](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB14) (Neon), [J15_fw13](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB15) (Argon on Jacobzheng's engine), and `JZ_UB`. The W2 sweep proof adapts Argon's J16 proof. The comparisons use the exact blank runs.
- **G45:** [J16_w2](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB16) and [J17_champ](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB17) are Argon's machines on Jacobzheng's two-list engine. The historical G6/G12 and G45 proofs reuse material from the pinned engine proofs. The 17-state G45 table is a recovered construction. The G45 proof establishes its score and comparisons.
- **5D:** the [machine credited to roromachine14 and Gemini in the Champions runtime table](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12372) and [R18c](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB18/verify_r18c) are separate machines. The upstream project found R18c and Argon proved its blank run. Its upper bound is in the [19-state comparison library](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB19/verify_j19sq/multifile).

## Reading a proof template

A `.v` is ordinary Coq. A `.v.in` is a module template. The checker reads the named source passages at build time. Other portions of the engine proofs adapt the cited work. Each `(*%include path first:last ... *)` reads those lines (1-based, inclusive) from `jeff87654/busy-beaver` at the pin above. Optional `old=new` pairs qualify or rename identifiers in that range. The template's first line pins the SHA-256 of the **complete reconstructed source**. The driver checks the digest before handing any reconstructed module to Coq. The ordinary local proofs, including the G45 residue, physical-score comparison and final joins, remain directly readable.

Run `sh verify.sh --export-sources NEW_DIRECTORY` in any of the three packages for a local, inspectable copy of the exact `.v` inputs. Use a new directory. The checker compiles every source and runs `coqchk`. The export includes upstream text under its original attribution and terms.
