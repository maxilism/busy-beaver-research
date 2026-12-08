#!/usr/bin/env python3
"""Check the 24-state ternary table against the 34 published ULPrSS contracts."""

import json
import re
from pathlib import Path


HERE = Path(__file__).resolve().parent
# The ULPrSS reference reads the first cell block, at the digit given by
# the entry port. The columns are entry, input, output, exit side and exit port.
REFERENCE_CONTRACTS = """
S0:1 C # L S0:1
S0:1 O . L S1:1
S0:1 # . L S1:1
S1:1 C # L M:1
S1:1 O. O# L SKP:1
S1:1 #. O# L SKP:1
M:1 . . R P:0
M:1 C # L M:1
M:1 O # R F:0
M:1 # # R F:0
F:0 O O R F:0
F:0 C C R F:0
F:0 # C L B:1
F:0 .. C. L B:1
F:0 .# CO L RET:1
B:1 . C R G:0
B:1 O O L B:1
B:1 C C L B:1
B:1 # O L M:1
RET:1 O O L RET:1
RET:1 C C L RET:1
RET:1 # O L SKP:1
G:0 O # R P:0
G:0 C . R F:0
P:0 . # L S0:1
P:0 O O R P:0
P:0 C C R P:0
P:0 # O L R:1
R:1 O O L R:1
R:1 C C L R:1
R:1 # O R G:0
SKP:1 O O L SKP:1
SKP:1 # O L SKP:1
SKP:1 C . R F:0
""".strip().splitlines()
CODES = {".": (0, 0), "O": (1, 1), "C": (1, 0), "#": (1, 2)}
PORT = {"S0:1": 6, "S1:1": 7, "M:1": 12, "SKP:1": 19, "P:0": 11,
        "F:0": 4, "B:1": 14, "RET:1": 18, "G:0": 20, "R:1": 23}


def encoded(word):
    return [digit for symbol in word for digit in CODES[symbol]]


def check_representations(record):
    rows = record["full_table"]
    assert len(rows) == 24 and all(len(row) == 3 for row in rows)
    assert rows[0][0] == [1, "R", 1]
    assert [(q, s) for q, row in enumerate(rows) for s, (_, _, dest) in enumerate(row)
            if dest == "HALT"] == [(20, 2)]
    tnf = "_".join("".join(f"{w}{d}{'Z' if dest == 'HALT' else chr(65 + dest)}"
                           for w, d, dest in row) for row in rows)
    assert record["tnf_bracketed"] == tnf
    lean = (HERE / "BB24_3_ULPRSS_PhiOmega.lean").read_text()
    arms = re.findall(r"\| (\d+), (\d+) => some \((\d+), Dir\.([LR]), (some \d+|none)\)", lean)
    parsed = {(int(q), int(s)): [int(w), d, "HALT" if dest == "none" else int(dest.split()[1])]
              for q, s, w, d, dest in arms}
    assert len(arms) == len(parsed) == 72
    assert all(parsed[q, s] == arm for q, row in enumerate(rows) for s, arm in enumerate(row))


def check_window(rows, contract):
    start, input_word, output_word, direction, end = contract.split()
    tape = encoded(input_word)
    q = PORT[start]
    head = int(start[-1])
    for _ in range(24):
        w, d, q = rows[q][tape[head]]
        tape[head] = w
        head += 1 if d == "R" else -1
        if head < 0 or head >= len(tape):
            break
    assert head == (-1 if direction == "L" else len(tape)), contract
    assert q == PORT[end] and tape == encoded(output_word), contract


def step(rows, q, head, tape):
    w, direction, dest = rows[q][tape.get(head, 0)]
    if w:
        tape[head] = w
    else:
        tape.pop(head, None)
    return dest, head + (1 if direction == "R" else -1)


def launch_tape(left, right, count):
    # Layout from the first counter digit: two digits, sentinel, O C O^count, then fuel.
    cells = [left, right, 0, 0, *encoded("OC" + "O" * count + "#")]
    return {i: v for i, v in enumerate(cells) if v}


def check_boot(rows):
    tape = {}
    q, head = 0, 0
    for _ in range(668):
        q, head = step(rows, q, head, tape)
    assert (q, head) == (PORT["S0:1"], 26)
    assert tape == {pos - 1: v for pos, v in launch_tape(1, 2, 10).items()}


def check_reflectors(rows):
    for count in range(1, 33):
        for digits, successor in [((1, 2), (2, 1)), ((2, 1), (2, 2)), ((2, 2), None)]:
            # The returning reference core presents its left sentinel to S1.
            cells = [*digits, 0, 0, 0, 0, *encoded("#" * count)]
            tape = {i: v for i, v in enumerate(cells) if v}
            q, head = PORT["S1:1"], 3
            moves = {(1, 2): 2 * count + 22, (2, 1): 2 * count + 20, (2, 2): 15}
            for _ in range(moves[digits]):
                q, head = step(rows, q, head, tape)
            if successor is None:
                assert q == "HALT"
                assert tape == {i: v for i, v in enumerate(cells) if v and i >= 6}
            else:
                assert (q, head) == (PORT["S0:1"], 2 * count + 7)
                assert tape == launch_tape(*successor, count)


def main():
    record, = json.loads((HERE / "champions.json").read_text())
    rows = record["full_table"]
    check_representations(record)
    assert len(REFERENCE_CONTRACTS) == len(set(REFERENCE_CONTRACTS)) == 34
    for contract in REFERENCE_CONTRACTS:
        check_window(rows, contract)
    check_boot(rows)
    check_reflectors(rows)
    print("Verified the 72 transitions, all 34 reference contracts, the 668-move launch, "
          "and 96 return configurations.")


if __name__ == "__main__":
    main()
