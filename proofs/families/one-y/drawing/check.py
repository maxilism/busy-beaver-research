"""Independent finite checks of the graphical cut against the published parent-copy convention."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "forest-game"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from play import Game, cut_forest, triangle
from simple_game import Arrow, Bar, Hatch, cut, decode, encode, initial, move


def graphical_move(forest, k):
    strip = encode(forest)
    assert decode(strip) == forest
    after = decode(cut(strip, k))
    assert after == cut_forest(forest, k), (forest, k, after)
    return after


def small_inputs():
    for size in range(1, 6):
        options = []
        for col in range(size):
            options.append([p for h in range(3) for p in product(range(col), repeat=h)])
        yield from product(*options)


def actual_state(n, turns):
    state = Game(n, ("U",))
    for _ in range(turns):
        state = state.move()
    return state


def graph_signature(board):
    addresses = {}
    kinds = []
    for slot, token in enumerate(board):
        assert token not in addresses, "one token occupies two slots"
        if isinstance(token, Arrow):
            kinds.append(("arrow", addresses[token.target]))
        else:
            assert isinstance(token, (Bar, Hatch))
            kinds.append("bar" if isinstance(token, Bar) else "hatch")
        addresses[token] = slot
    return kinds


def expected_signature(jobs):
    kinds = []
    for job in jobs:
        start = len(kinds)
        if job == "U":
            kinds.extend(["hatch", ("arrow", start), ("arrow", start + 1)])
        elif isinstance(job, int):
            kinds.extend(["hatch"] + [("arrow", start)] * job)
        else:
            bar_slots = []
            for parents in job:
                kinds.extend(("arrow", bar_slots[p]) for p in parents)
                bar_slots.append(len(kinds))
                kinds.append("bar")
    return kinds


def compare_play(board, game, steps):
    for offset in range(steps + 1):
        assert graph_signature(board) == expected_signature(game.jobs), (offset, game.clock)
        if offset == steps or not game.jobs:
            break
        board = move(board, game.clock)
        game = game.move()
    return board, offset


def launch_stack(jobs):
    board = []
    for job in jobs:
        if job == "U":
            board.extend(initial())
        else:
            hatch = Hatch()
            board.append(hatch)
            board.extend(Arrow(hatch) for _ in range(job))
    return tuple(board)


def main():
    checks = 0
    for forest in small_inputs():
        for k in range(4):
            graphical_move(forest, k)
            checks += 1

    # This is the actual clock k=3, after precisely three moves from U at n=0.
    # The marked bar is both the last lower arrow's target and the source of the next clone.
    first = actual_state(0, 3)
    assert first.clock == 3 and first.jobs == (0, triangle(2))
    assert graphical_move(first.jobs[-1], 3) == ((), (0,), (1,), (2,), (3,))
    second = actual_state(0, 4)
    assert graphical_move(second.jobs[-1], 4) == ((), (0,), (1,), (2,)) + ((2,),) * 4

    # Same cut has a proper interior mark in the root, a long suffix, and a non-root lower target.
    wide = actual_state(1, 6)
    f = wide.jobs[-1]
    assert wide.clock == 7 and wide.jobs[:-1] == (1, 1, 0, 0, 0)
    assert (f[-1], f[6], len(f) - 1 - 6) == ((12, 12, 6), (5, 5, 5), 7)
    out = graphical_move(f, wide.clock)
    assert out[13] == (12, 12, 5) and out[20] == (19, 19, 5)
    assert out[14] == (13, 13, 13) and out[21] == (20, 20, 20)

    # The proof in review.md embeds these nine small prescribed cuts into an actual U run.
    f = triangle(3)
    for k in (1, 2, 1, 0, 0, 1, 1, 0, 0):
        f = graphical_move(f, k)
    assert f == ((), (0,), (1, 1), (2, 1), (2,))
    assert graphical_move(f, 2) == f[:-1] + ((1, 1), (4, 1), (1, 1), (6, 1))

    # The following noncanonical lists test the saturated mark and an exterior lower pointer.
    assert graphical_move(((), (0, 0, 0)), 2) == ((), (0, 0), (1, 1))
    assert graphical_move(((), (0,), (0, 1)), 2) == ((), (0,), (0,), (0,))
    assert graphical_move(triangle(3), 0) == triangle(2)
    assert graphical_move(((),), 5) == ()
    board_checks = 0
    for jobs in (("U",), (0,), (1,), (2,), (1, 0, 0), (2, 1, "U")):
        for n in range(5):
            _, checked = compare_play(launch_stack(jobs), Game(n, jobs), 11)
            board_checks += checked
    assert compare_play((Hatch(),), Game(1, (0,)), 5) == ((), 5)
    waiting = Hatch()
    waiting_card = (waiting, Arrow(waiting))
    # The active hatch launches a single bar at k=0. The bar's erasure at k=1
    # exposes the waiting arrow; it may only execute on the *next* turn.
    assert compare_play(waiting_card + (Hatch(),), Game(0, (1, 0)), 2) == (waiting_card, 2)
    compare_play(waiting_card + (Hatch(),), Game(0, (1, 0)), 3)
    print(f"{checks} exhaustive forest cuts, {board_checks} full-board moves, and all targeted checks passed.")


if __name__ == "__main__":
    main()
