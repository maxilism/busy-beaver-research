# Stage-154 finite Hilbert witness

maxilism

Run `python3 -IB check.py` with Python 3.10 or later. The checker uses `kernel.py`, `proof.json.gz` and the [canonical limit club Berkeley formula](../../source/axiom/axiom.ast). They use only the Python standard library. The expected output verifies the height-54 closed target for the one-step program `[INC_SWAP(0)]` at theorem stage 154, then prints the K-schema stages 55 and 92 and the labelled extra branch at 156. The check reads a 116,510-byte compressed proof and recomputes all premises, conclusions and theorem stages.

## What is checked

`proof.json.gz` contains a topologically ordered de Bruijn formula dictionary and an instruction vector. Every modus ponens step references earlier derived lines with structurally identical antecedents. Universal generalization, substitutions under binders, K, S, double-negation elimination, universal distribution, vacuous generalization and the checked axiom schemas construct literal output formulas. The closed extensional-congruence axiom uses the free stage-zero callback plus three generalizations. The closed Glazer schema costs one schema application at admissible formula height and two generalizations. These are the only set-theoretic rules the supplied witness uses.

The [additional formula](../../source/axiom/axiom.ast) is the packet's literal limit club Berkeley formula, pinned by SHA-256 over the canonical syntax without its trailing newline (`6d5d827ac8242c8f8fcff981aae4428bbddfb1c792549d30f20e5568c5e427c4`). Its height is 91 and it is closed. Applying K with $`H,H`$ and with $`H,A`$ to the checked root yields $`H\to H`$ and $`A\to H`$ at stage 155. At stage 156 direct carry, MP using $`H\to H`$, and MP using $`A\to H`$ with the labelled stage-zero $`A`$ each yield $`H`$. Keeping the parent positions and rule names distinct supplies the extra occurrence used in the finite-tower bound.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
