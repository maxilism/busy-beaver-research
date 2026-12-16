"""One move per full-block 1-Y expansion on the four-entry seed's fragment."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from typing import Literal

Column = tuple[int, ...]  # Parent indices from the lowest to the highest row.
Forest = tuple[Column, ...]
Job = Literal["U"] | int | Forest  # An integer j stands for (1,3) followed by j twos.


def triangle(index: int) -> Forest:
    return tuple((j - 1,) * j for j in range(index + 1))


def cut_forest(forest: Forest, index: int) -> Forest:
    """Apply the short BM4 cut to a nonempty unit-top parent forest."""
    stem, last = forest[:-1], forest[-1]
    if not last or index == 0:
        return stem

    root = last[-1]
    row = len(last) - 1
    width = len(stem) - root

    def shifted(column: Column, offset: int) -> Column:
        return tuple(p if p < root else p + offset for p in column)

    result = list(stem)
    for b in range(index):
        result.append(shifted(last[:row], b * width) + stem[root][row:])
        for column in stem[root + 1 :]:
            result.append(shifted(column, (b + 1) * width))
    return tuple(result)


@dataclass(frozen=True)
class Game:
    clock: int
    jobs: tuple[Job, ...]

    def move(self) -> Game:
        """Advance one expansion. The empty word has no move."""
        if not self.jobs:
            raise StopIteration("the word is empty")
        if self.clock < 0:
            raise ValueError("the copy count must be nonnegative")
        job = self.jobs[-1]
        if job == "U":
            replacement = (self.clock + 1,)
        elif isinstance(job, int):
            if job < 0:
                raise ValueError("the number of twos must be nonnegative")
            if job == 0:
                replacement = (triangle(self.clock),)
            else:
                replacement = (job - 1,) * (self.clock + 1)
        else:
            forest = cut_forest(job, self.clock)
            replacement = (forest,) if forest else ()
        return Game(self.clock + 1, self.jobs[:-1] + replacement)


def forest_word(forest: Forest) -> list[int]:
    """Read the bottom row, using one at the top of every column."""
    values: list[list[int]] = []
    for parents in forest:
        column = [1] * (len(parents) + 1)
        for row in reversed(range(len(parents))):
            column[row] = column[row + 1] + values[parents[row]][row]
        values.append(column)
    return [column[0] for column in values]


def word(game: Game) -> list[int]:
    result = []
    for job in game.jobs:
        if job == "U":
            result.extend([1, 3, 2, 3])
        elif isinstance(job, int):
            result.extend([1, 3] + [2] * job)
        else:
            result.extend(forest_word(job))
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", choices=["U", "S1", "S0"], default="U")
    parser.add_argument("--clock", type=int, default=2)
    parser.add_argument("--moves", type=int, default=2)
    args = parser.parse_args()
    if args.clock < 0 or args.moves < 0:
        parser.error("clock and moves must be nonnegative")

    seed: Job = {"U": "U", "S1": 1, "S0": 0}[args.seed]
    game = Game(args.clock, (seed,))
    for turn in range(args.moves + 1):
        print(f"move {turn}  clock {game.clock}  {word(game)}")
        if not game.jobs or turn == args.moves:
            break
        game = game.move()


if __name__ == "__main__":
    main()
