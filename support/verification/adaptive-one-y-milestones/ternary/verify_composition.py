"""Verify the two ULPrSS/BM4 machines in their frozen numerical state order."""
from hashlib import sha256
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
PREFIX_HASH = "e6aa5c0bcb4cc3180cdca5ca35f318db935850bd503916fb1ff1abc7b19f0ea0"
MACHINES = (
    (7, 52, "157dfb4c4247e40889498a3e2ecaa77fe082d411af9b2ea5ffc6ceb955faeba2",
     "2e9b3c8eb257dac98ce89be69b17847e43be55364c315ae72dac26b2ee6beffb"),
    (13, 53, "6b6b1339567429b809b33208681e0ecc3dbc12bcb329a2adb1ce82e0b6002306",
     "ffae0d13fdc563544c3a138c36904c952bd7dfd7b8c8acb663746c3390fe3a1f"),
)


def read_table(path, states, digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest, path
    table = {}
    for q, line in enumerate(raw.decode("ascii").splitlines(), 1):
        number, *entries = line.split()
        assert number == str(q) and len(entries) == 3, (q, line)
        row = []
        for item in entries:
            m = re.fullmatch(r"([012])([LR])([0-9]+)", item)
            assert m and 0 <= int(m[3]) <= states, (q, item)
            row.append((int(m[1]), m[2], int(m[3])))
        table[q] = row
    assert len(table) == states
    return table


def table_digest(table):
    rows = (str(q) + " " + " ".join(f"{w}{d}{t}" for w, d, t in row)
            for q, row in table.items())
    return sha256(("\n".join(rows) + "\n").encode("ascii")).hexdigest()


def run(table, state, head, initial, moves):
    tape = dict(initial)
    for _ in range(moves):
        write, direction, state = table[state][tape.get(head, 0)]
        if write:
            tape[head] = write
        else:
            tape.pop(head, None)
        head += 1 if direction == "R" else -1
    return state, head, tape


def check(x, states, suffix_hash, composite_hash):
    composite = read_table(HERE / f"ulprss-bm4-x{x}-{states + 26}.txt", states + 26, composite_hash)
    suffix = read_table(HERE / f"fixed{x}-{states}.txt", states, suffix_hash)
    prefix = {q: list(composite[q]) for q in range(1, 25)}
    assert prefix[21][2] == (0, "R", 25)
    prefix[21][2] = (0, "R", 0)
    assert table_digest(prefix) == PREFIX_HASH, "ULPrSS prefix differs from the pinned 24-state table"
    assert composite[25] == [(0, "R", 25), (0, "R", 26), (0, "R", 26)]
    assert composite[26] == [(0, "R", 27), (0, "R", 26), (0, "R", 26)]
    for q, row in suffix.items():
        assert composite[q + 26] == [(w, d, t + 26 if t else 0) for w, d, t in row]

    # Launch from blank and compare the full surviving word, head and state.
    digits = [1, 2, 0, 0, 1, 1, 1, 0] + [1, 1] * 10 + [1, 2]
    assert run(composite, 1, 0, {}, 668) == (7, 26, {i - 1: v for i, v in enumerate(digits) if v})
    for count in (1, 2, 3, 7, 32, 257, 4096):
        initial = {-2: 2, -1: 2, 1: 2}
        initial.update({4 + i: 1 + i % 2 for i in range(2 * count)})
        stop, head, tape = run(prefix, 10, 0, initial, 14)
        assert stop == 0 and tape == {head + 2 + i: 1 + i % 2 for i in range(2 * count)}
        assert run(composite, 10, 0, initial, 14) == (25, head, tape)
        shift = head + 2 * count + 3
        assert run(composite, 25, head, tape, 2 * count + 3) == (27, shift, {})
        if count == 1:
            q, h, cells = run(suffix, 1, 0, {}, 1_136_974)
            assert run(composite, 27, shift, {}, 1_136_974) == (
                q + 26, h + shift, {i + shift: v for i, v in cells.items()})
    print(f"{states + 26} ternary states: 72 prefix, 6 cleanup and {3 * states} suffix instructions verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for machine in MACHINES:
        check(*machine)
