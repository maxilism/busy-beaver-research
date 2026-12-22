# maxilism | CC BY 4.0
"""Finite checks for the 186-state Free Return machine. Run sh verify.sh with Python 3.10 or later.

The table is checked against its grammar and the 75 shared states of hzyhhzy's 208-state machine.
The blank-tape run is replayed to the evaluator entry, where the tape must hold exactly the 519-bit
term applied to two markers. The evaluator is tested on its windows, on small terms and on two
negative controls. The halting time bound after the entry rests on the proofs cited in README.md.
"""
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")

DIGEST = {  # the three bb208 files are machine.tm and certificate/{ports,windows}.txt at a133094
    "bb208-machine.txt": "42a1f3b3e35442bb5a4df304f636231e1952393ee124cde3ada910bc74759b11",
    "bb208-ports.txt": "cfe56e9c23d41253d8c1bb5268659adb82bbc4dae7199b7625730ee3912270f4",
    "bb208-windows.txt": "fb1bb8b9835977f404c9dc45b7c84d0ed2b891ea01e926d6fc6a17cb3e5909d5",
    "free-return-186.grammar": "cd6669ccddb3ada692a8b08be0b5a7b22e2a149d0146256fde9befc3856fa19d",
    "free-return-186.tm": "3abd3f6b1cf149a681eaae2a949024fd2b9718660cd90d9bdef9d840d54d1da4",
    "loader-519.blc": "bc6c1d5da835a5665a66561e735f0165136dd061b04599e421d6691dfe1f3c6a",
}
STATES, RULES, BOOT_STEPS, ENTRY, CELLS = 186, 111, 2_262_637, 135, 2080
SHARED = 75  # states 133 to 207 of the 208-state machine


def lines(name):
    return [row.split() for row in (ROOT / name).read_text().splitlines()]


def parse_upstream():
    """The 208-state table: one row 'q a b' per state, actions like 1R134, H for halt."""
    out = []
    for i, (q, *pair) in enumerate(lines("bb208-machine.txt")):
        assert i == int(q) and len(pair) == 2
        row = []
        for s in pair:
            assert re.fullmatch(r"[01][LR](H|[0-9]+)", s)
            row.append((int(s[0]), 1 if s[1] == "R" else -1, -1 if s[2:] == "H" else int(s[2:])))
        out.append(row)
    return out


def parse_tnf(name):
    """A one-line table: rows joined by _, states A-Y = 0-24, a-z = 25-50, [n] = n, Z = halt."""
    text = (ROOT / name).read_text()
    assert text.endswith("\n") and text.count("\n") == 1 and " " not in text and "\t" not in text
    out = []
    for row in text.strip().split("_"):
        acts = re.findall(r"([01])([LR])([A-Za-z]|\[[0-9]+\])", row)
        assert "".join(map("".join, acts)) == row and len(acts) == 2, row
        pair = []
        for bit, move, st in acts:
            if st == "Z":
                q = -1
            elif st.startswith("["):
                q = int(st[1:-1]); assert q >= 51
            else:
                q = ord(st) - 65 if st.isupper() else ord(st) - 97 + 25
            pair.append((int(bit), 1 if move == "R" else -1, q))
        out.append(pair)
    assert all(q < len(out) for row in out for _, _, q in row)
    return out


def grammar():
    """Rule i concatenates two earlier words, terminals 0 and 1. Returns the rules and the tape word."""
    rules, words = [], ["0", "1"]
    for i, a, b in lines("free-return-186.grammar"):
        a, b = int(a), int(b)
        assert int(i) == len(words) and 0 <= a < len(words) and 1 <= b < len(words)
        words.append(words[a] + words[b])
        rules.append((a, b))
    assert rules[:2] == [(1, 1), (0, 1)] and words[-1][-1] == "1"
    return rules, "".join("1" + c for c in "0" + words[-1][:-1])


def relocate(action, delta):
    bit, move, q = action
    return bit, move, q + delta if q >= 0 else -1


def build(ref, rules):
    """One state per rule, followed by the shared states of the 208-state machine."""
    def state(i):
        return {2: 1, 3: 0}.get(i, i - 2)
    r = len(rules)
    rows = [None] * r
    for i, (a, b) in enumerate(rules, 2):
        left = (1, 1, r + (6 if a else 1)) if a < 2 else (0, -1, state(a))
        right = (0, 1, 1) if b == 1 else (1, -1, state(b))
        rows[state(i)] = [left, right]
    return rows + [[relocate(x, r - 133) for x in row] for row in ref[133:]]


def code(word):
    return "".join({".": "00", "0": "11", "1": "10", "#": "01"}[c] for c in word)


def image(bits):
    """Tape word of a closed BLC term applied to two markers: application 11100, abstraction 1100,
    index j as (10)^j 100, then 000 for the empty environment and the two markers."""
    assert set(bits) <= {"0", "1"}
    stream = iter(bits)
    def parse(depth):
        a, b = next(stream), next(stream)
        if a == "1":
            n = 1
            while b == "1":
                b = next(stream)
                n += 1
            assert n <= depth, "free variable"
            return "10" * (n - 1) + "100"
        if b == "0":
            return "1100" + parse(depth + 1)
        return "11100" + parse(depth) + parse(depth)
    word = parse(0) + "000"
    assert next(stream, None) is None, "trailing bits"
    return code(word)


def windows(table, ref, exact=True):
    """Run the 68 windows of the 208-state certificate on the shared states of a table. With exact,
    every executed instruction must also equal the relocated instruction of the 208-state table."""
    delta = len(table) - len(ref)
    ports = {name: int(q) + delta for name, q in lines("bb208-ports.txt")}
    used, counts = set(), []
    for start, before, offset, after, direction, target in lines("bb208-windows.txt"):
        tape = bytearray(map(int, code(before)))
        q, x = ports[start], int(offset)
        for count in range(1, 19):
            assert q - delta >= 133  # the run stays in the shared states
            bit = tape[x]
            used.add((q - delta, bit))
            action = table[q][bit]
            if exact:
                assert action == relocate(ref[q - delta][bit], delta)
            tape[x], move, q = action
            x += move
            if q < 0 or not 0 <= x < len(tape):
                break
        if target == "HALT":
            assert q == -1, (start, before)
        else:
            assert tape == bytes(map(int, code(after))) and q == ports[target], (start, before)
            assert x == {"L": -1, "R": len(tape)}[direction], (start, before)
        counts.append(count)
    assert (len(counts), len(used), max(counts)) == (68, 124, 18)
    return ports["D0"], used, counts


def boot(table, steps, goal):
    """Blank tape, head at 0, state 0. After `steps` moves the head must be at 7 in the entry state
    and the tape must hold exactly the goal word starting there."""
    origin = 8192
    tape = bytearray(32768)
    q, x = 0, origin
    for _ in range(steps):
        assert q >= 0 and 0 <= x < len(tape)
        tape[x], move, q = table[q][tape[x]]
        x += move
    expected = bytearray(len(tape))
    expected[x:x + len(goal)] = bytes(map(int, goal))
    return q, x - origin, tape == expected


def evaluate(table, entry, bits, limit):
    """Start the evaluator on a term with two markers. Count the dispatches that pass a successor
    marker (letters 001 at D0, and 000. at the final halt). Returns (halted, successors, steps)."""
    s = image(bits)
    size = 1 << 20
    tape = bytearray(size)
    x = size // 4
    tape[x:x + len(s)] = bytes(map(int, s))
    q, seen = entry, 0
    succ, last = tuple(map(int, code("001"))), tuple(map(int, code("000.")))
    for step in range(limit):
        if q == entry and tuple(tape[x:x + 6]) == succ:
            seen += 1
        if q == entry and tuple(tape[x:x + 8]) == last:
            seen += 1
        if not 0 <= x < size:
            return False, seen, step
        tape[x], move, q = table[q][tape[x]]
        x += move
        if q < 0:
            return True, seen, step + 1
    return False, seen, limit


def blc(t):
    """BLC bits of a de Bruijn term given as an int (index), ('l', body) or (f, a)."""
    if isinstance(t, int):
        return "1" * (t + 1) + "0"
    if t[0] == "l":
        return "00" + blc(t[1])
    return "01" + blc(t[0]) + blc(t[1])


def church(n):
    body = 0
    for _ in range(n):
        body = (1, body)
    return ("l", ("l", body))


SUCC = ("l", ("l", ("l", (1, ((2, 1), 0)))))
PLUS = ("l", ("l", ("l", ("l", ((3, 1), ((2, 1), 0))))))
TIMES = ("l", ("l", ("l", (2, (1, 0)))))
OMEGA = (("l", (0, 0)), ("l", (0, 0)))
PROBES = [(church(k), k) for k in range(6)] + [
    ((SUCC, church(2)), 3), (((PLUS, church(2)), church(3)), 5),
    (((TIMES, church(2)), church(3)), 6), ((church(2), church(3)), 9), ((church(3), church(2)), 8)]


def main():
    for name, digest in DIGEST.items():
        assert sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    print("pinned digests of the six data files agree")

    ref = parse_upstream()
    assert len(ref) == 208 and sum(q == -1 for row in ref for _, _, q in row) == 1
    table = parse_tnf("free-return-186.tm")
    rules, goal = grammar()
    assert len(table) == STATES == len(rules) + SHARED and len(rules) == RULES
    assert sum(q == -1 for row in table for _, _, q in row) == 1
    assert table == build(ref, rules)
    print(f"free-return-186.tm: {STATES} states, one halt instruction, {RULES} grammar states and the "
          f"{SHARED} shared states of the 208-state machine")

    bits = (ROOT / "loader-519.blc").read_text().strip()
    lam = ROOT.parent.parent / "lambda" / "loader-519" / "loader-519.blc"
    if lam.exists():
        assert lam.read_text().strip() == bits
    assert len(bits) == 519 and image(bits) == goal and len(goal) == CELLS
    print(f"the grammar writes the 519-bit term applied to two markers ({CELLS} cells)")

    base = windows(ref, ref)
    entry, used, counts = windows(table, ref)
    assert entry == ENTRY and (used, counts) == base[1:]
    print("the 68 windows of the 208-state certificate pass on the shared states (124 instructions)")

    q, head, exact = boot(table, BOOT_STEPS, goal)
    assert (q, head, exact) == (ENTRY, 7, True)
    print(f"blank tape: after {BOOT_STEPS:,} moves the head is at 7 in state {ENTRY}, "
          "and the tape holds exactly the encoded term")

    for term, value in PROBES:
        halted, seen, steps = evaluate(table, entry, blc(term), 10_000_000)
        assert halted and seen == value, (term, halted, seen)
    print(f"evaluator from state {ENTRY}: {len(PROBES)} small terms halt after passing exactly "
          "their numeral's count of successor markers (Church 0-5, 2+1, 2+3, 2*3, 3^2, 2^3)")

    limit = 1_000_000
    halted, seen, steps = evaluate(table, entry, blc(OMEGA), limit)
    assert not halted and steps == limit  # the budget ran out, the head stayed on the tape
    tampered = [row[:] for row in table]
    bit, move, dest = tampered[ENTRY][1]
    tampered[ENTRY][1] = (1 - bit, move, dest)  # state 135 on 1 writes the other bit
    try:
        windows(tampered, ref, exact=False)
    except AssertionError as failure:
        assert failure.args == (("D0", "001"),), failure.args
    else:
        raise AssertionError("changed instruction passed the windows")
    assert bits[83:85] == "10"
    swapped = bits[:83] + "01" + bits[85:]  # still one closed term
    other = image(swapped)
    assert len(other) == CELLS and other != goal
    assert boot(table, BOOT_STEPS, other) == (ENTRY, 7, False)
    flipped = bits[:300] + str(1 - int(bits[300])) + bits[301:]
    try:
        image(flipped)
    except (AssertionError, StopIteration):
        pass
    else:
        raise AssertionError("flipped bits gave a closed term")
    print(f"negative controls: Omega runs {limit:,} moves without halting or leaving the tape, a changed "
          "bit written by state 135 fails the successor window D0 001, swapping bits 84 and 85 of the "
          "term gives a closed term whose tape differs from the replayed one, and flipping bit 301 "
          "gives no term")
    print("All finite checks passed. Halting and the bound after the entry rest on the cited proofs.")


if __name__ == "__main__":
    main()
