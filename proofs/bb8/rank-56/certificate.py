# Copyright 2026 maxilism
# SPDX-License-Identifier: CC-BY-4.0

"""Cut-and-paste certificates for finite windows of the supplied M3."""
from itertools import product
from typing import NamedTuple

from lean.literal import M3 as encoding
assert encoding == "1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB"
TABLE = {(state, bit): (entry[0], 1 if entry[1] == "R" else -1, entry[2])
         for state, pair in zip("ABCDEFG", encoding.split("_"))
         for bit, entry in zip("01", (pair[:3], pair[3:]))}
U, V, K = "01", "11", "011"
D, T = U * 4, V * 2


class Row(NamedTuple):
    name: str
    floor: tuple
    before: object
    after: object
    steps: object
    returns: int = 1


# Vertical bar denotes the head in state F. Every parameter occurs once
# per word in an exponent of a two-letter block, with coefficient one.
ROWS = (
    Row("shift", (), lambda: K + "|" + U, lambda: V + K + "|", lambda: 18),
    Row("reflect", (1, 0),
        lambda b, j: U + V*b + K + "|0" + U*j + "00",
        lambda b, j: V + U*b + "1|0" + U*(j+2),
        lambda b, j: 20 + 6*b + 6*j),
    Row("turn", (0,),
        lambda j: U*2 + "1|0" + U*j + "00",
        lambda j: "1" + K + "|" + U*(j+2),
        lambda j: 17 + 6*j),
    Row("skip", (0,),
        lambda m: U*2 + "1" + V*m + K + "|000",
        lambda m: "1" + K + "|" + U*m + "000" + U*2,
        lambda m: 20 + 4*m),
    Row("spill", (0,),
        lambda m: U + V + U + "1" + V*m + K + "|000",
        lambda m: V + K + "|0" + U*m + "000" + U*2,
        lambda m: 29 + 4*m),
    Row("close", (0,),
        lambda j: V + K + "|0" + U*j + "1",
        lambda j: V*2 + U*j + K + "|",
        lambda j: 18 + 8*j),
    Row("reset", (1,),
        lambda m: "0"*7 + V*2 + U + "1" + V*m + K + "|000",
        lambda m: V + U*5 + K + "|" + U*(m-1) + "000" + U*2,
        lambda m: 128 + 4*m, 4),
)


class Film(NamedTuple):
    before: str
    after: str
    visits: list
    f_returns: list
    cuts: list


def film(row, args):
    before = row.before(*args)
    head = before.index("|")
    tape = list(before.replace("|", ""))
    cuts = [[] for _ in range(len(tape)+1)]
    visits = [0] * len(tape)
    f_returns = [0] * len(tape)
    state = "F"
    returns = row.returns
    for _ in range(row.steps(*args)):
        assert 0 <= head < len(tape), (row.name, args, head)
        visits[head] += 1
        write, move, state = TABLE[state, tape[head]]
        tape[head] = write
        f_returns[head] += int(state == "F")
        head += move
        cuts[head + int(move < 0)].append((move, state))
        assert state != "Z"
        returns -= int(state == "F")
    assert 0 <= head <= len(tape) and head == row.after(*args).index("|")
    after = "".join(tape[:head]) + "|" + "".join(tape[head:])
    assert (state, returns, after) == ("F", 0, row.after(*args)), (row.name, args, after, returns, state)
    return Film(before, after, visits, f_returns, cuts)


def pump(word, cuts, copies):
    """Replace each marked two-cell interval by the given number of copies."""
    out = ""
    pos = 0
    head = word.index("|")
    for cut, n in zip(cuts, copies):
        # The head may be just past either end of an interval.
        i = cut + int(head <= cut)
        assert i >= pos
        block = word[i:i+2]
        assert len(block) == 2 and "|" not in block
        out += word[pos:i] + block*n
        pos = i+2
    return out + word[pos:]


def rectangle(row, fixed, free):
    """Return witness cuts, or None when this literal film cannot pump."""
    base = list(fixed)
    for p in free:
        base[p] += 1
    run = film(row, base)
    if not free:
        return ()
    options = []
    for p in free:
        below = list(base)
        below[p] -= 1
        cost = row.steps(*base) - row.steps(*below)
        possible = []
        for cut in range(len(run.visits)-1):
            if run.cuts[cut] != run.cuts[cut+2] or sum(run.visits[cut:cut+2]) != cost:
                continue
            if any(run.f_returns[cut:cut+2]):
                continue
            # Exclude either endpoint head in the cells being duplicated.
            if any(cut <= word.index("|") < cut+2 for word in (run.before, run.after)):
                continue
            if (pump(run.before, [cut], [0]), pump(run.after, [cut], [0])) != (
                    row.before(*below), row.after(*below)):
                continue
            possible.append(cut)
        options.append(possible)
    for cuts in product(*options):
        if any(left+2 > right for left, right in zip(cuts, cuts[1:])):
            continue
        for copies in product((0, 1), repeat=len(cuts)):
            args = list(fixed)
            for p, n in zip(free, copies):
                args[p] += n
            if (pump(run.before, cuts, copies), pump(run.after, cuts, copies)) != (
                    row.before(*args), row.after(*args)):
                break
        else:
            return cuts
    return None


def certify():
    """Cover all parameter values by singletons and an unbounded orthant."""
    for row in ROWS:
        # Some two-cell pump sites need a fixed end cell or a full fixed pair.
        for padding in range(5):
            domains = [list(range(b, b+padding+1)) for b in row.floor]
            witnesses = []
            for fixed in product(*domains):
                free = [i for i, (x, b) in enumerate(zip(fixed, row.floor)) if x == b+padding]
                cuts = rectangle(row, fixed, free)
                if cuts is None:
                    break
                witnesses.append((fixed, tuple(free), cuts))
            else:
                print(row.name, "(floor or fixed values, free parameter indices, cuts)", witnesses)
                break
        else:
            raise AssertionError(("unproved row", row.name))


if __name__ == "__main__":
    certify()
