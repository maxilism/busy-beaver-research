# maxilism | CC BY 4.0
"""Verify reflected turns and repeated words for the 1RB machine.

An upper-case machine direction L moves to the right in this display.
The cursor cannot read beyond the right edge during a turn.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from operator import index

import phase

table = "1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ"


def decode(slot):
    bit, d, q = slot
    if bit not in "01" or d not in "LR" or q not in "ABCDEFGHZ":
        raise ValueError("Malformed transition")
    return q, bit, 1 if d == "L" else -1


rows = table.split("_")
assert all(len(row) == 6 for row in rows)
rules = {
    (q, str(b)): decode(row[3*b:3*b+3])
    for q, row in zip("ABCDEFGH", rows, strict=True) for b in range(2)
}
X, Y, Z = "10", "00", "110"
P, W = X + Z, Z * 2
units = {"p": P, "x": X * 2, "y": Y * 2}
edges = {**units, "u": "1010", "v": "01110", "w": "1111"}
cross = {}
stats = Counter()
events = []


def isolated(q, word, i):
    """Stop at the first exit from this finite block."""
    trace = []
    tape = list(word)
    while 0 <= i < len(tape):
        assert q != "Z" and len(trace) < 4096
        trace.append(q + tape[i])
        q, tape[i], direction = rules[q, tape[i]]
        i += direction
    return q, "".join(tape), i, trace


def blank_entry():
    """Literal blank A simulation to the normalized G12 entry with level two."""
    q, pos, ones = "A", 0, set()
    seen = {}
    for t in range(2019):
        seen.setdefault(q, t)
        b = "1" if pos in ones else "0"
        assert q+b not in ("E0", "H1")
        q, bit, direction = rules[q, b]
        if bit == "1":
            ones.add(pos)
        else:
            ones.discard(pos)
        pos += direction
    word = P*3 + X + Y*2 + X*2 + (Y + X*4)*5 + Y*2 + X*12
    assert "".join(seen) == "ABCDEFGH" and tuple(seen.values()) == (0, 1, 2, 3, 13, 14, 15, 17)
    assert q == "C"
    assert {i-pos for i in ones} == {j-len(word) for j, b in enumerate(word) if b == "1"}
    print("Blank A at step 2019 matched the full reflected G12 entry")


def local_checks():
    assert table == phase.table
    assert [key for key, value in rules.items() if value[0] == "Z"] == [("H", "1")]
    try:
        decode("1QZ")
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid direction accepted")
    blank_entry()
    # An opaque single unit exits at the far edge in the starting state.
    for q, a, b in [
        ("F", "x", "u"), ("F", "p", "v"), ("G", "x", "w"),
        ("C", "u", "x"), ("C", "v", "p"), ("B", "u", "x"), ("B", "w", "y")
    ]:
        direction = -1 if a in "xp" else 1
        word = edges[a]
        p, image, end, trace = isolated(q, word, len(word)-1 if direction < 0 else 0)
        assert (p, image, end) == (q, edges[b], -1 if direction < 0 else len(word))
        assert not set(trace) & {"E0", "H1"}
        cross[q, a, direction] = b

    # The patch at the first E0 ends exactly where the common sweep resumes.
    q, image, end, trace = isolated("E", "100001101110", 4)
    assert (q, image, end, len(trace)) == ("C", X * 6, 12, 16)
    assert walk(P * 13 + "100000110110") == (P * 13 + image, ("E0",))

    # For the terminal word, (XX)^b Z = X^(2b-1) P when b > 0.
    assert isolated("F", X, 1)[:3] == ("F", X, -1)
    assert isolated("F", P, 4)[:3] == ("F", "01110", -1)
    q, image, end, trace = isolated("F", "11101", 4)
    assert (q, image, end) == ("Z", "11011", -1)
    assert trace == ["F1", "H0", "E1", "F1", "H1"]
    assert rules["H", "1"] == ("Z", "1", -1)
    # The ordinary cursor must reject the same halting window.
    try:
        walk("11101")
    except AssertionError:
        pass
    else:
        raise AssertionError("Terminal trigger accepted as a completed turn")
    print("Checked seven marker crossings, the 16-step restart and final H1")


@lru_cache(2048)
def walk(word):
    tape = list(word)
    q, direction, i = "F", -1, len(tape) - 1
    cuts = []
    for _ in range(65000):
        if i == len(tape):
            assert q == "C" and direction == 1
            result = "".join(tape).lstrip("0")
            assert set(result) <= set("01xyp")
            return result, tuple(cuts)
        if i < 0:
            assert i == -1
            tape[:0] = ["0"] * 16
            i = 15
        b = tape[i]
        if b in "01":
            if q + b == "E0":
                cuts.append(q + b)
            assert q + b != "H1"
            q, tape[i], direction = rules[q, b]
        else:
            tape[i] = cross[q, b, direction]
        i += direction
    raise AssertionError("turn length exceeded")


@dataclass(frozen=True)
class Free:
    """Count with an independent arbitrary nonnegative excess above lo."""
    tag: int
    lo: int

    def __add__(self, v):
        assert type(v) is int and self.lo + v >= 0
        return Free(self.tag, self.lo + v)


@dataclass(frozen=True)
class Tokens:
    ids: tuple
    fixed: int = 0

    def __add__(self, v):
        if type(v) is int:
            return Tokens(self.ids, self.fixed + v)
        return Tokens(self.ids + v.ids, self.fixed + v.fixed)

    __radd__ = __add__


@lru_cache(2048)
def layout(expanded):
    """Check the proposed grouping by consuming every bit and residual in order."""
    count = sum(c in units for c in expanded)
    tags = [Tokens((j,)) for j in range(count)]
    out, parts = phase.r.sym.norm(expanded, tags)
    cursor = slot = 0
    it = iter(parts)
    for c in out:
        if c in "01":
            assert expanded[cursor] == c
            cursor += 1
            continue
        unit = units[c]
        p = next(it)
        if type(p) is int:
            p = Tokens((), p)
        assert p.ids == tuple(range(slot, slot + len(p.ids))) and p.fixed >= 0
        remain, literal = len(p.ids), p.fixed
        while remain or literal:
            if remain and expanded.startswith(c, cursor):
                remain -= 1
                slot += 1
                cursor += 1
            else:
                assert literal and expanded.startswith(unit, cursor)
                cursor += len(unit)
                literal -= 1
    assert next(it, None) is None and cursor == len(expanded) and slot == count
    return out, parts


def turn(i, w, counts, fn, loop=False):
    it = iter(counts)
    pieces, residual = [], []
    for c in w:
        if c in "01":
            pieces.append(c)
            continue
        v = next(it)
        if type(v) is not Free and v <= 15:
            assert 0 <= index(v) <= 15
            pieces.append(units[c] * index(v))
            continue
        if type(v) is Free:
            assert v.lo > 6
        residual.append(v + (-6))
        pieces.extend([units[c] * 3, c, units[c] * 3])
    assert next(it, None) is None
    result, cuts = walk("".join(pieces))
    if cuts:
        assert not loop
        events.extend([i] * len(cuts))
    if fn == "oz":
        result += Y
    else:
        op, n = fn.split()
        assert op in ("op1", "ov") and result.endswith(X * int(n))
        result = result[:len(result) - 2 * int(n)]
    assert sum(c in units for c in result) == len(residual)
    out, parts = layout(result)
    values = []
    for p in parts:
        if type(p) is int:
            values.append(p)
        else:
            assert len(p.ids) == 1
            values.append(residual[p.ids[0]] + p.fixed)
    stats["body" if loop else "direct"] += 1
    return out, values


def spell(word, values):
    it = iter(values)
    bits, positions = [], []
    for c in word:
        if c in "01":
            bits.append(c)
        else:
            v = next(it)
            assert type(v) is Free
            start = len(bits)
            bits.extend(units[c] * v.lo)
            positions.append((v.tag, c, start, len(bits)))
    assert next(it, None) is None
    return "".join(bits), positions


def same(lhs, rhs):
    """Excess copies can be inserted at ordered common cuts of the same phase."""
    if lhs[0] != rhs[0]:
        return False
    for (u, c, i, j), (v, d, k, end) in zip(lhs[1], rhs[1], strict=True):
        if u != v or c != d or (i-k) % len(units[c]) or max(i, k) > min(j, end):
            return False
    return True


def guard(i, w, counts, seq, n, changes):
    # Both affine endpoint minima suffice for every copy in the jump.
    values = []
    for tag, (v, d) in enumerate(zip(counts, changes, strict=True)):
        floor = 24 - d if d < 0 else 15
        assert floor <= min(v, v + (n-1)*d)
        values.append(Free(tag, floor))
    target = [v+d for v, d in zip(values, changes, strict=True)]
    word = w
    for fn in seq:
        assert fn != "ow"
        word, values = turn(i, word, values, fn, loop=True)
    assert same(spell(word, values), spell(w, target))
    stats["jumps"] += 1
