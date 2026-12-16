"""Play the marked-token game for the five-entry 1-Y seed (1,3,2,4,3)."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT / "drawing"))
from simple_game import Arrow, Bar, Board, Hatch, Token, cut, decode, row_arrow, triangle


class Mark(Arrow):
    """A ramp linked to the hatch of its own card."""

    __slots__ = ()


def setup(k: int) -> Board:
    """The first move from the fixed seed, at starting clock k."""
    if k < 0:
        raise ValueError("the clock must be nonnegative")
    hatch = Hatch()
    return (hatch,) + tuple(Mark(hatch) for _ in range(k + 1))


def move(board: Board, k: int) -> Board:
    if k < 0 or not board:
        raise ValueError("a move needs a nonempty board and a natural clock")
    active = board[-1]
    if isinstance(active, Bar):
        return cut(board, k)
    before = board[:-1]
    if isinstance(active, Hatch):
        return before + triangle(k)
    if isinstance(active, Mark):
        target = active.target
        chain = []
        for _ in range(k + 1):
            target = Arrow(target)
            chain.append(target)
        return before + tuple(chain)
    suffix = before[before.index(active.target):]
    result = list(before)
    for _ in range(k):
        fresh: dict[Token, Token] = {}
        for token in suffix:
            if isinstance(token, Arrow):
                fresh[token] = type(token)(fresh.get(token.target, token.target))
            else:
                fresh[token] = type(token)()
        result.extend(fresh.values())
    return tuple(result)


def literal_word(board: Board) -> list[int]:
    """Decode for comparison with 1-Y. Forest work is confined to the right edge."""
    depths: dict[Token, int] = {}
    word = []
    for index, token in enumerate(board):
        if isinstance(token, Bar) or row_arrow(token):
            columns = decode(board[index:])
            values: list[list[int]] = []
            for parents in columns:
                cells = [0] * len(parents) + [1]
                for row in range(len(parents) - 1, -1, -1):
                    cells[row] = cells[row + 1] + values[parents[row]][row]
                values.append(cells)
            word.extend(v[0] for v in values)
            break
        if isinstance(token, Hatch):
            word.extend((1, 3))
            depths[token] = 1
        elif isinstance(token, Mark):
            assert isinstance(token.target, Hatch) and token.target in depths
            word.extend((2, 4))
        else:
            depth = depths[token.target] + 1
            depths[token] = depth
            word.append(depth)
    return word


def picture(board: Board) -> str:
    positions = {token: i for i, token in enumerate(board, 1)}
    labels = []
    for token in board:
        if isinstance(token, Arrow):
            glyph = "M" if isinstance(token, Mark) else "→"
            labels.append(f"{glyph}{positions[token.target]}")
        else:
            labels.append("H" if isinstance(token, Hatch) else "|")
    return " ".join(labels) or "∅"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clock", type=int, default=1)
    parser.add_argument("--moves", type=int, default=3)
    args = parser.parse_args()
    if min(args.clock, args.moves) < 0:
        parser.error("clock and moves must be nonnegative")
    print(f"k={args.clock}  (1,3,2,4,3)")
    if args.moves:
        board = setup(args.clock)
        for t in range(args.clock + 1, args.clock + args.moves + 1):
            print(f"k={t}  {picture(board)}")
            if not board or t == args.clock + args.moves:
                break
            board = move(board, t)
