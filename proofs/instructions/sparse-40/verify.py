# maxilism | CC BY 4.0
# In the sparse adaptation of hzyhhzy’s BB(20) parser, M writes the $ anchor
# and LSCAN serves both return scans. The ninth reference row M/# is omitted.
"""Check the two frozen tables, Lean source, reference contracts, and blank prefix."""
import hashlib
import json
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
SYMBOLS = (".", "C", "%", "#", "O", "@", "$")
STATES = ("F", "G", "LSCAN", "P", "RET", "S0", "SKP", "S1", "CTR", "W1", "W2", "M")


def check_lean(rows):
    source = (HERE / "BBi40_ULPRSS_PhiOmega.lean").read_bytes()
    assert hashlib.sha256(source).hexdigest() == "3788e1e31e2699f5a042e4c7d63117c961a74cf45620ef89b7c7a6e6831058a3"
    body = source.decode().split("def tmStep ", 1)[1].split("def isCore ", 1)[0]
    parsed = [[None] * 7 for _ in range(12)]
    state = None
    for line in body.splitlines():
        state_case = re.fullmatch(r"  \| (\d+) =>", line)
        arm = re.fullmatch(r"    \| (\d+) => some \((\d+), Dir\.([LR]), (\d+)\)", line)
        if state_case:
            state = int(state_case[1])
        if arm:
            assert state is not None
            symbol = int(arm[1])
            assert parsed[state][symbol] is None
            parsed[state][symbol] = [int(arm[2]), arm[3], int(arm[4])]
    assert parsed == rows and body.count("| _ => none") == 13


def read_table():
    raw = json.loads((HERE / "original.json").read_bytes())
    ones = json.loads((HERE / "consecutive-ones.json").read_bytes())
    for table, expected in ((raw, "0ef5ad4ced40cdfd8ea4bee69669f3d3587ae3d4b1d873e74e19016cd66316f3"),
                            (ones, "1159f222706586f92fbaa9a6139e7166b12875ad22b01351ebbb33096b5c154e")):
        data = json.dumps(table, separators=(",", ":")).encode("ascii")
        assert hashlib.sha256(data).hexdigest() == expected
        assert len(table) == 12 and all(len(row) == 7 for row in table)
        assert sum(arm is not None for row in table for arm in row) == 40
    check_lean(raw)
    swap = (0, 3, 2, 1, 4, 5, 6)
    named = {}
    for q, row in enumerate(raw):
        for s, arm in enumerate(row):
            if arm is None:
                assert ones[q][swap[s]] is None
            else:
                write, direction, dest = arm
                assert ones[q][swap[s]] == [swap[write], direction, dest]
                named[STATES[q], SYMBOLS[s]] = SYMBOLS[write], direction, STATES[dest]
    return named


def check_contracts(table, reference):
    assert ("M", "#") not in table
    for start, _, left, _, right, direction, end in reference["build_core_windows_34"]():
        q = start.split(":")[0]
        nq = end.split(":")[0]
        if (q, left) in {("F", ".."), ("F", ".#")}:
            # Both implementations perform the same lookahead. The reference
            # expresses it as a confined two-cell contract, G is intermediate.
            assert table["F", "."] == ("C", "R", "G")
            scan = "LSCAN" if nq == "B" else nq
            assert table["G", left[1]] == (right[1], "L", scan)
            assert table[scan, "C"] == ("C", "L", scan)
        elif q == "S1" and len(left) == 2:
            assert left in ("O.", "#.") and right == "O#" and nq == "SKP"
            assert table["S1", "O"] == ("O", "R", "S0")
            assert table["S0", "."] == ("#", "L", "SKP")
            assert table["SKP", "O"] == ("O", "L", "SKP")
        elif len(left) == 1:
            # A clean S0 boundary has no dormant #. The tags determine which
            # scanner transition realizes the reference, as in PROOF.md.
            if q in ("S0", "S1", "M", "SKP") and left == "#":
                continue
            if q == "P" and left == ".":
                assert table["P", "."] == ("%", "L", "RET")
                assert table["P", "%"] == ("#", "L", "S0")
                continue
            tag_in = {("B", "#"): "$", ("B", "."): "@", ("RET", "#"): "$"}
            tag_out = {("M", "O"): "$", ("G", "C"): "@", ("SKP", "C"): "@"}
            state = "LSCAN" if q in ("B", "R") else q
            dest = "LSCAN" if nq in ("B", "R") else nq
            assert table[state, tag_in.get((q, left), left)] == (
                tag_out.get((q, left), right), direction, dest)
        else:
            raise AssertionError((q, left, right))
    assert table["RET", "."] == (".", "R", "P")
    assert table["RET", "#"] == ("O", "R", "P")


def check_from_blank(table, reference):
    q, head, tape = "F", 0, {}
    def advance():
        nonlocal q, head
        w, direction, q = table[q, tape.get(head, ".")]
        if w == ".":
            tape.pop(head, None)
        else:
            tape[head] = w
        head += 1 if direction == "R" else -1

    for _ in range(227):
        advance()
    w, fuel = reference["lprss_encode"]([0, 5]), 1
    wall = head - len(w) + 1
    assert tape == {wall - 2: "#", **{wall + i: c for i, c in enumerate(w + "#")}}
    assert q == "S0"
    steps = 227
    for _ in range(48):
        tag, w, fuel = reference["ulprss_expected_turn"](w, fuel)
        assert tag == "TURN"
        while True:
            before = q
            advance()
            steps += 1
            assert steps <= 500_000
            if before == "P" and q == "S0":
                break
        assert head == wall + len(w) - 1
        expected = w + "#" * fuel
        assert tape == {wall - 2: "#", **{wall + i: c for i, c in enumerate(expected)}}
    assert (steps, len(w), fuel) == (14477, 56, 1)
    print("48 literal turns; blank-tape move", steps, "span", len(w) + fuel)


if __name__ == "__main__":
    source = HERE / "reference.py"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == "1ca3cf301ac1d853891d410ff7ec7d9806359349190729504a420191c62f1968"
    reference = runpy.run_path(str(source))
    table = read_table()
    check_contracts(table, reference)
    check_from_blank(table, reference)
