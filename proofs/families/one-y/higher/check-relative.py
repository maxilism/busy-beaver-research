"""Boundary checks for using a live clock to fund the relative forest evaluator."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "forest-game"))
from play import cut_forest, triangle


def covers(source, target, positions):
    if len(positions) != len(source) or positions[-1] != len(target) - 1:
        return False
    if any(a >= b for a, b in zip(positions, positions[1:])):
        return False
    for i, column in enumerate(source):
        for row, parent in enumerate(column):
            j = positions[i]
            while j > positions[parent] and row < len(target[j]):
                j = target[j][row]
            if j != positions[parent]:
                return False
    return True


for n in range(1, 41):
    source = ((), (0,), (1,) * (n + 1))
    start = triangle(n + 1)
    assert covers(source, start, [0, n, n + 1])
    first = cut_forest(source, n)
    target = cut_forest(start, n)
    assert covers(first, target, [0] + list(range(n, 2*n + 1)))
    actual = cut_forest(start, n + 1)
    assert actual[:-1] == target and len(actual[-1]) == n
    next_actual = cut_forest(actual, n + 2)
    assert len(next_actual) - len(target) == n + 2
    assert len(next_actual[-1]) == n
    fourth = cut_forest(next_actual, n + 3)
    assert fourth[:len(target)] == target
    assert len(fourth) - len(target) >= 2*n + 4
    assert n + 4 + len(fourth) - len(target) >= 2*n + 6

print("Both ancestor covers and the same-input clock reserve passed for n=1..40.")
