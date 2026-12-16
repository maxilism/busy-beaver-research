# Play the four-entry 1-Y game

Write a stack of jobs left to right. Start with the single job U and clock n. On every turn use the current clock k, replace the rightmost job according to the following rules, and advance the clock by one. Stop when the stack is empty. Job U stands for (1,3,2,3). Job Sⱼ stands for (1,3) followed by j twos.

| Rightmost job | Its replacement in one turn |
|---|---|
| U | One Sₖ₊₁ |
| Sⱼ with j positive | k+1 copies of Sⱼ₋₁ |
| S₀ | A forest with columns 0 through k. Column 0 is empty. Column i contains i copies of the parent address i−1. |
| A forest | Make the parent-list move below. If this empties the forest, discard the job on this same turn. |

**The forest move.** A column lists its parents from lowest to highest row. Number columns starting at zero. Remove the final column. If it was empty, or k is zero, the turn ends. Otherwise let r be its final parent address, h its length minus one, and w the number of remaining columns starting at r. Append k blocks of width w. In appended block b, numbered from 1, form the first column by taking the first h parents of the removed column and shifting them by (b−1)w, then appending the parents of original column r from height h upward unchanged. Form the rest of the block by copying the original columns strictly after r, shifting their parents by bw. In both shifts, move only parent addresses at least r. Always read from the original columns. [Original BM4 copy law](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/laver_table_lower_bounds/lean/LaverLowerBounds/ParentBMS.lean)

**Reading the word.** Give each forest column a 1 just above its highest parent row. Below that, each entry is the sum of the entry immediately above it and the entry at its parent address in that row. Reading the bottom entries from left to right gives the job's word. Concatenating all the job words gives the full 1-Y word. This decoding is optional during play.

## Two examples

Starting at U and clock 2, the first turn produces S₃. At clock 3 that splits into four S₂ jobs. At clock 4 only the final S₂ splits, so the next stack has three S₂ jobs followed by five S₁ jobs.

Starting at S₀ and clock 1 gives a short complete game. The first move creates two columns, an empty column and a column pointing to address 0. At clock 2 the forest move creates three empty columns. The next three moves erase them one at a time. The decoded words are

```text
(1,3) → (1,2) → (1,1,1) → (1,1) → (1) → ()
```

[play.py](play.py) uses Python 3.10 or later with arbitrary-precision entries. The default invocation shows just the first two moves. Run the following from this directory.

```sh
python3 -IB play.py
python3 -IB play.py --seed S0 --clock 1 --moves 5
python3 -IB check.py
```

The check uses Node and the bundled full-block implementation. It compares 1,671 literal moves against that 1-Y evaluator, covering mixed stacks, 165 distinct reachable forests, and a word with an entry of 2⁶⁰. This tests the standalone Python transcription. The universal seed equations, initial forest, parent-copy correspondence, and preservation of an inactive prefix have separate Lean proofs. [Seed rules](../components.md#seeds) · [Triangle initialization](../components.md#trianglelaunch) · [Forest cuts](../components.md#dyad) · [Prefix separation](../components.md#separatorresult)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
