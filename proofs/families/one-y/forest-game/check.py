"""Compare the standalone implementation with the full-block 1-Y evaluator on finite inputs."""

import json
import subprocess
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from play import Game, triangle, word

ENGINE = Path(__file__).resolve().parents[1] / "one-y.cjs"

# Transfer entries as decimal strings so JSON never rounds a large word entry.
ORACLE = """
const fs = require('node:fs');
const assert = require('node:assert/strict');
const engine = require(process.argv[1]);
for (const [source, clock, target] of JSON.parse(fs.readFileSync(0, 'utf8'))) {
    const computed = engine.expand(source.map(BigInt), clock).result.map(String);
    assert.deepEqual(computed, target, 'clock=' + clock + ', source=' + source);
}
"""


def main() -> None:
    cases = []

    def record(game):
        after = game.move()
        assert after.clock == game.clock + 1
        cases.append((list(map(str, word(game))), game.clock, list(map(str, word(after)))))
        return after

    for clock in range(11):
        for job in ["U", *range(9)]:
            record(Game(clock, (job,)))
            record(Game(clock, (3, 1, job)))
    assert max(word(record(Game(60, (0,))))) == 2**60

    # Walk the independent clock schedule and observe actual changes of active job.
    for job in ["U", 0, 1, 2]:
        for clock in range(4):
            game = Game(clock, (job,))
            for _ in range(9):
                if not game.jobs:
                    break
                game = record(game)

    # Compare zero, one, and several copies for descendants with varied parent rows.
    current = {triangle(k) for k in range(6)}
    visited = set()
    for _ in range(4):
        children = set()
        for forest in current - visited:
            for clock in range(4):
                child = record(Game(clock, (forest,)))
                record(Game(clock, (1, 2, forest)))
                if child.jobs and len(child.jobs[0]) <= 23:
                    children.add(child.jobs[0])
        visited.update(current)
        current = children

    subprocess.run(["node", "-e", ORACLE, str(ENGINE)], input=json.dumps(cases), text=True, check=True)
    print(f"{len(cases)} moves matched the full-block implementation, including cuts on {len(visited)} distinct forests.")


if __name__ == "__main__":
    main()
