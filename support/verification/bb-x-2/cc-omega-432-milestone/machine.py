"""Exact first-entry replay on a binary tape with blank exterior."""
from functools import lru_cache


def replay(table, stops, limit, level=7):
    """Run to the first stopping state, returning its exact entry and visited tape.

    A block result gives the written integer, the head offset after the last
    step (either outside the block or in the stopping configuration), and cost.
    Bit zero is its leftmost cell. Empty exterior blocks read as zero.
    """
    if not 0 <= level <= 16:
        raise ValueError("block level out of range")
    @lru_cache(maxsize=262144)
    def visit(k, bits, q, direction):
        if not k:
            w, d, q = table[q][bits]
            return w, q, d, 1
        half = 1 << (k - 1)
        mask = (1 << half) - 1
        parts = [bits & mask, bits >> half]
        side = int(direction == -1)
        count = 0
        while True:
            parts[side], q, h, t = visit(k - 1, parts[side], q, direction)
            count += t
            if count > limit:
                raise ValueError(f"block exceeds {limit} transitions")
            head = side * half + h
            if q in stops or head < 0 or head >= 2 * half:
                return parts[0] | (parts[1] << half), q, head, count
            direction = 1 if h == half else -1
            side = 1 - side

    width = 1 << level
    q, block, direction, steps = 0, 0, 1, 0
    tape = {}
    if q in stops:
        raise ValueError("start state is already a stopping state")
    while True:
        bits, q, h, t = visit(level, tape.get(block, 0), q, direction)
        if bits:
            tape[block] = bits
        else:
            tape.pop(block, None)
        steps += t
        if steps > limit:
            raise ValueError(f"run exceeds {limit} transitions")
        if q in stops:
            visit.cache_clear()
            return q, steps, block * width + h, tape
        direction = 1 if h == width else -1
        block += direction
