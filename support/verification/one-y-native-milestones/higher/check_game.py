"""Compare the graphical machine's physical token operations to literal 1-Y cuts."""

import json
import subprocess

from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from play import Arrow, Bar, Hatch, Mark, PROJECT, literal_word, move, setup


def main():
    cases = []
    for n in range(6):
        board = setup(n)
        cases.append(([1, 3, 2, 4, 3], n, literal_word(board)))
        for k in range(n + 1, n + 13):
            before = literal_word(board)
            if not board or len(before) > 100:
                break
            board = move(board, k)
            cases.append((before, k, literal_word(board)))

    # The main copied interval contains an interior mark whose hatch is also
    # cloned. A waiting card and its mark must retain their old links.
    for k in range(6):
        waiting = Hatch()
        root = Hatch()
        left = (waiting, Mark(waiting))
        live = (root, Mark(root), Arrow(root))
        after = move(left + live, k)
        assert after[:2] == left
        for i in range(k + 1):
            hatch, mark = after[2 + 2*i:4 + 2*i]
            assert isinstance(hatch, Hatch) and mark.target is hatch
        cases.append((literal_word(left + live), k, literal_word(after)))
        # Deleting the empty rightmost forest neither opens the waiting mark
        # on the same turn nor trims its hatch link.
        forest = left + (Bar(),)
        assert move(forest, k) == left
        cases.append((literal_word(forest), k, literal_word(left)))

    source = r"""
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {expand} = require('./one-y.cjs');
const cases = JSON.parse(fs.readFileSync(0, 'utf8'));
for (const [before, k, after] of cases)
    assert.deepEqual(expand(before.map(BigInt), k).result, after.map(BigInt));
console.log(cases.length + ' graphical moves agree with the full-block 1-Y evaluator.');
"""
    # Use decimal strings so the Javascript JSON parser never rounds an entry.
    wire = [([str(x) for x in before], k, [str(x) for x in after]) for before, k, after in cases]
    subprocess.run(["node", "-e", source], cwd=PROJECT, input=json.dumps(wire), text=True, check=True)


if __name__ == "__main__":
    main()
