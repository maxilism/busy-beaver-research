"""Play with a stack of cards, each divided into slots holding arrow forests."""
from __future__ import annotations

import argparse
from dataclasses import dataclass

Forest = tuple[tuple[int, ...], ...]
Card = tuple[Forest, ...]


def seed(height: int) -> Forest:
    return ((), (0,) * height)


def cut(forest: Forest, count: int) -> Forest:
    """Short BM4. Each column lists earlier parents from bottom to top."""
    stem, tip = forest[:-1], forest[-1]
    if not tip:
        return stem
    root, lower = tip[-1], tip[:-1]
    width = len(stem) - root

    def shift(pointers: tuple[int, ...], blocks: int) -> tuple[int, ...]:
        return tuple(p if p < root else p + blocks * width for p in pointers)

    result = list(stem)
    for b in range(count):
        result.append(shift(lower, b) + stem[root][len(lower):])
        result.extend(shift(col, b + 1) for col in stem[root + 1:])
    return tuple(result)


@dataclass(frozen=True)
class Game:
    beads: int
    # None is the single opening tile; () is the finished stack.
    stack: tuple[Card, ...] | None = None

    def move(self) -> Game:
        x = self.beads
        if x < 0:
            raise ValueError('negative bead count')
        if self.stack is None:
            return Game(x, ((seed(x + 1),) + ((),) * x,))
        if not self.stack:
            raise StopIteration
        rest, card = self.stack[:-1], self.stack[-1]
        j = len(card) - 1
        while j >= 0 and not card[j]:
            j -= 1
        if j < 0:
            return Game(x + 1, rest)
        forest = card[j]
        prefix = card[:j]
        blanks = card[j + 1:]
        if forest[-1]:
            child = prefix + (cut(forest, x),) + blanks
            return Game(x, rest + (child,))
        cropped = prefix + (forest[:-1],)
        if blanks:
            return Game(x, rest + (cropped + (seed(x + 1),) + blanks[1:],))
        return Game(x, rest + (cropped,) * (x + 1))


def sides(state: Game) -> str:
    if state.stack is None:
        return 'opening tile'
    if not state.stack:
        return 'finished'
    def forest_label(forest: Forest) -> str:
        if not forest:
            return '·'
        return ''.join('[' + ','.join(map(str, col)) + ']' for col in forest)
    return ' '.join('(' + ' | '.join(map(forest_label, card)) + ')' for card in state.stack)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=int, nargs='?', default=0)
    parser.add_argument('--turns', type=int, default=4)
    args = parser.parse_args()
    if args.input < 0 or args.turns < 0:
        parser.error('input and turns must be natural numbers')
    state = Game(args.input)
    for turn in range(args.turns + 1):
        print(f'{turn}  beads={state.beads}  {sides(state)}')
        if state.stack == () or turn == args.turns:
            break
        state = state.move()
