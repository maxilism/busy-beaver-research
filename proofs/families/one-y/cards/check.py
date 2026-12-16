"""Compare card play to a separately written recursive evaluation and graphical cuts."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from play import Game, cut, seed

project = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(project / 'drawing'))
from simple_game import encode, decode, cut as graphical_cut


def graphic(m, x):
    return decode(graphical_cut(encode(m), x))


class Limit(Exception):
    pass


def evaluate(card, x, budget):
    if budget[0] <= 0 or x > 50 or sum(map(len, card)) > 80:
        raise Limit()
    budget[0] -= 1
    j = next((j for j, f in reversed(tuple(enumerate(card))) if f), None)
    if j is None:
        return x + 1
    f = card[j]
    p = card[:j]
    z = card[j + 1:]
    if f[-1]:
        return evaluate(p + (graphic(f, x),) + z, x, budget)
    cropped = p + (f[:-1],)
    if z:
        return evaluate(cropped + (seed(x + 1),) + z[1:], x, budget)
    y = x
    for _ in range(x + 1):
        y = evaluate(cropped, y, budget)
    return y


def finish(card, x, max_turns):
    state = Game(x, (card,))
    for t in range(max_turns + 1):
        if not state.stack:
            return state.beads, t
        state = state.move()
    raise AssertionError('reference returned but the graphical game ran too long')


def first_path(x):
    state = Game(x).move()
    slots = x + 1
    seen = set()
    # Follow a branch down to the first carry, then run short prefixes of
    # subsequent visits. High inputs can blow up before even the first carry.
    for _ in range(12):
        card = state.stack[-1]
        assert len(card) == slots
        if sum(map(len, card)) > 1000 or not any(card):
            break
        j = max(i for i, f in enumerate(card) if f)
        seen.add(j)
        nxt = state.move()
        if nxt.beads != x:
            break
        state = nxt
    return seen


def main():
    matrices = {(), ((),), ((), ()), seed(1), seed(2), seed(3)}
    for _ in range(3):
        matrices |= {cut(m, x) for m in matrices if m for x in range(3) if len(m) < 12}
    positive = sorted(m for m in matrices if m)
    cuts = 0
    for m in positive:
        for x in range(4):
            assert cut(m, x) == graphic(m, x)
            cuts += 1
    small = ((), ((),), ((), ()), seed(1), seed(2))
    completed = limited = 0
    for size in (1, 2, 3):
        for card in product(small, repeat=size):
            for x in (0, 1):
                budget = [180]
                try:
                    value = evaluate(card, x, budget)
                except Limit:
                    limited += 1
                    continue
                got, turns = finish(card, x, 180)
                assert (got, turns) == (value, 180 - budget[0]), (card, x)
                completed += 1
    assert Game(0).move() == Game(0, ((seed(1),),))
    assert finish((seed(1),), 0, 8) == (1, 3)
    for x in range(7):
        assert 0 in first_path(x)
        assert Game(x).move().stack[0] == (seed(x + 1),) + ((),) * x
    print(f'{cuts} forest cuts, {completed} complete card evaluations, {limited} bounded out, and 7 opening prefixes passed.')


if __name__ == '__main__':
    main()
