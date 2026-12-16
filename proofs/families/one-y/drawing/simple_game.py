"""Play the three-token game with the rightmost token active and clock k."""

from __future__ import annotations

import argparse
from dataclasses import dataclass


class Bar:
    __slots__ = ()


class Hatch:
    __slots__ = ()


@dataclass(eq=False, frozen=True, slots=True)
class Arrow:
    target: Token


Token = Bar | Hatch | Arrow
Board = tuple[Token, ...]
Forest = tuple[tuple[int, ...], ...]


def initial() -> Board:
    hatch = Hatch()
    first = Arrow(hatch)
    return hatch, first, Arrow(first)


def row_arrow(token: Token) -> bool:
    return isinstance(token, Arrow) and isinstance(token.target, Bar)


def row_start(board: Board, end: int) -> int:
    """The beginning of the run of row arrows ending just before end."""
    while end and row_arrow(board[end - 1]):
        end -= 1
    return end


def clone(suffix: Board) -> Board:
    fresh: dict[Token, Token] = {}
    for token in suffix:
        if isinstance(token, Arrow):
            fresh[token] = Arrow(fresh.get(token.target, token.target))
        else:
            fresh[token] = type(token)()
    return tuple(fresh.values())


def repeat_suffix(board: Board, start: int, k: int) -> Board:
    suffix = board[start:]
    return board + tuple(t for _ in range(k) for t in clone(suffix))


def triangle(k: int) -> Board:
    previous = Bar()
    board: list[Token] = [previous]
    for height in range(1, k + 1):
        board.extend(Arrow(previous) for _ in range(height))
        previous = Bar()
        board.append(previous)
    return tuple(board)


def cut(board: Board, k: int) -> Board:
    """One bar move. The board may begin with earlier waiting cards."""
    if k < 0 or not board or not isinstance(board[-1], Bar):
        raise ValueError("a bar move requires a final bar and a nonnegative clock")
    open_board = board[:-1]
    if not open_board or not row_arrow(open_board[-1]):
        return open_board
    tip = open_board[-1]
    assert isinstance(tip, Arrow)
    stem = open_board[:-1]
    height = len(stem) - row_start(stem, len(stem))
    root = stem.index(tip.target)
    start = min(row_start(stem, root) + height, root)
    pasted = repeat_suffix(stem, start, k)
    return pasted[:row_start(pasted, len(pasted))]


def move(board: Board, k: int) -> Board:
    """One complete game move. The caller advances k by one after it."""
    if k < 0 or not board:
        raise ValueError("a move requires a nonempty board and a nonnegative clock")
    last = board[-1]
    if isinstance(last, Bar):
        return cut(board, k)
    if isinstance(last, Hatch):
        return board[:-1] + triangle(k)
    before = board[:-1]
    return repeat_suffix(before, before.index(last.target), k)


def encode(forest: Forest) -> Board:
    bars: list[Bar] = []
    board: list[Token] = []
    for parents in forest:
        for parent in parents:
            if not 0 <= parent < len(bars):
                raise ValueError("an arrow must target an earlier bar")
            board.append(Arrow(bars[parent]))
        bar = Bar()
        bars.append(bar)
        board.append(bar)
    return tuple(board)


def decode(strip: Board) -> Forest:
    bars: dict[Bar, int] = {}
    columns: list[tuple[int, ...]] = []
    pending: list[int] = []
    for token in strip:
        if isinstance(token, Bar):
            bars[token] = len(columns)
            columns.append(tuple(pending))
            pending.clear()
        elif isinstance(token, Arrow) and isinstance(token.target, Bar) and token.target in bars:
            pending.append(bars[token.target])
        else:
            raise ValueError("expected a forest with arrows to earlier bars")
    if pending:
        raise ValueError("the final column needs a closing bar")
    return tuple(columns)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clock", type=int, default=2)
    parser.add_argument("--moves", type=int, default=3)
    args = parser.parse_args()
    if args.clock < 0 or args.moves < 0:
        parser.error("clock and moves must be nonnegative")
    board = initial()
    for turn in range(args.moves + 1):
        addresses = {t: i for i, t in enumerate(board, start=1)}
        labels = []
        for token in board:
            if isinstance(token, Arrow):
                labels.append(f"→{addresses[token.target]}")
            else:
                labels.append("|" if isinstance(token, Bar) else "H")
        print(f"k={args.clock + turn}  {' '.join(labels) or '∅'}")
        if not board or turn == args.moves:
            break
        board = move(board, args.clock + turn)


if __name__ == "__main__":
    main()
