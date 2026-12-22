# A 186-state machine above Loader's number

maxilism

The binary Turing machine [free-return-186.tm](free-return-186.tm) has 186 states and two symbols. From a blank tape it halts after more than $D^5(99)$ transitions, where $D^5(99)$ is Loader's number. Hence $S(186)>D^5(99)$, where $S(n)$ is the largest number of transitions of a halting $n$-state machine.

The machine runs hzyhhzy's Free Return evaluator on the [519-bit lambda term](../../lambda/loader-519/). States 0 to 110 expand a grammar with 111 rules and write the term on the tape, applied to two markers. States 111 to 185 are states 133 to 207 of hzyhhzy's [208-state machine](https://github.com/hzyhhzy/busy-beaver-results/tree/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208) with destinations shifted by 22. They contain the evaluator and the routines that the writer shares with it. After 2,262,637 transitions the head is at cell 7 in state 135, the entry of the evaluator, and the tape holds exactly the encoded term.

## Proof

Three results give the bound.

1. The [Lean theorem](../../lambda/loader-519/lean/Main.lean) of the 519-bit package states that the term has exactly one β-normal form, the Church numeral of some $d>D^5(99)$.
2. Sections 3 and 4 of hzyhhzy's [machine proof](https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/machine.md), and Section 5 up to its blank-tape startup, apply to any closed term $t$ whose normal form is the Church numeral of $d$. Started at the entry with $t$ and the two markers on the tape, the evaluator passes exactly $d$ successor markers and then halts. Each pass takes at least one transition.
3. The finite checks below connect the table to that proof. They cover the grammar, the shared states, the 68 windows of the evaluator certificate and the blank-tape run to the entry. This run takes the place of the startup subsection of the machine proof, which concerns the original program.

So the machine halts after at least $2{,}262{,}637+d$ transitions. Lean checks the value of the term. The run of the evaluator after the entry rests on the written machine proof and on the finite checks.

Before this package, the smallest machine in this repository with a stated bound above Loader's number had 320 states ([coc-320](../coc-320/)). The 208-state machine runs hzyhhzy's own Free Return program on the same evaluator.

## Verify

Run `sh verify.sh` with Python 3.10 or later. The script uses only the standard library and takes a few seconds. It checks the following.

- The digests of the six data files. The three `bb208` files equal `machine.tm`, `certificate/ports.txt` and `certificate/windows.txt` of the 208-state machine at the pinned commit.
- The table has one halt instruction and equals the grammar states followed by the relocated shared states.
- The grammar expands to the tape word of the 519-bit term with two markers. The script parses the bits and checks that the term is closed.
- The 68 windows of the evaluator certificate run on the shared states. They use 124 instructions.
- From a blank tape, after 2,262,637 transitions the head is at cell 7 in state 135, and the tape holds exactly the 2,080 cells of the encoded term.
- From the entry, eleven small terms halt after passing exactly as many successor markers as their numerals. They are the Church numerals 0 to 5, and terms that compute 2+1, 2+3, 2·3, 3² and 2³ by β-reduction.
- Negative controls. The term $\Omega$ runs for 1,000,000 transitions without halting or leaving the tape. A different bit written by state 135 on reading 1 fails the window that passes a successor. Swapping bits 84 and 85 of the term gives another closed term, and its tape differs from the replayed one. Flipping bit 301 gives no term.

The script runs the 519-bit term only up to the entry. Its normal form is far too large for a direct run.

## Format

The table is one line. Rows are joined by `_`, and each row gives the actions on 0 and 1. A state is `A` to `Y` for 0 to 24, `a` to `z` for 25 to 50, `[n]` for larger $n$, and `Z` for halt. State 0 is the start state. The numbering is not tree normal form.

On the tape an application is `11100`, an abstraction `1100`, and the de Bruijn index $j$ is $`(10)^j100`$. The suffix `000` gives the empty environment and the two markers. The letters `0` and `1` use the cells `11` and `10`. A grammar row `i a b` makes rule `i` the word of `a` followed by the word of `b`, with terminals `0` and `1`. The last rule expands to a word $W$ of 1,040 bits. The writer drops the final bit of $W$, puts `0` in front, and writes the two cells `1b` for each resulting bit $b$. This gives the 2,080 cells of the encoded term.

## Files

| File | Content |
|---|---|
| [free-return-186.tm](free-return-186.tm) | The table |
| [free-return-186.grammar](free-return-186.grammar) | The 111 grammar rules |
| [loader-519.blc](loader-519.blc) | The 519 bits, equal to those of the [lambda package](../../lambda/loader-519/) |
| [bb208-machine.txt](bb208-machine.txt), [bb208-ports.txt](bb208-ports.txt), [bb208-windows.txt](bb208-windows.txt) | Table, entry map and window certificate of the 208-state machine |
| [verify.py](verify.py), [verify.sh](verify.sh) | The checks |

## Sources

The evaluator, the shared routines, the window certificate and the machine proof are hzyhhzy's. They come from the 208-state machine at commit `a133094`, shared under CC BY 4.0 as stated in its [attribution](https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/ATTRIBUTION.md). That attribution notes that its writer and several routines adapt the [SRPD-228 packet](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/srpd-rpd-ard2-228-272-298-milestones/srpd-228) of this repository. The construction and the calculus behind the term are also hzyhhzy's. The grammar for the 519-bit term is new.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
