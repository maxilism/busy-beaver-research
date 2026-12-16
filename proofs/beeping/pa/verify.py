#!/usr/bin/env python3
"""Check both PA observer tables and their forest interface. Python 3.10+."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = {
    20: "451e5dee7c08cb0e33dd5d136981295f38c45833a85b1815fe0d29ef838b249e",
    21: "367edfc4ace03ff0d3f441c55e465a158ce2bf67197cf632ddff7436508aeae5",
}
# hzyhhzy, busy-beaver-results d1ef5dd0, bb20/verify.py, MACRO.
# In each row the initial letter is the entry direction.
FOREST = {
    "S": "L 0RK 2RP 2RP 2LS", "P": "R 3RF 3RP 1LB 1RP",
    "B": "L 3RK 3LB 3LS 1LB", "R": "L - 3LR 2RK 1LR",
    "K": "R - 0RP - 2RA", "A": "R 2LT 3RA 3LR 1RA",
    "F": "R 0LB - 3LR -", "T": "L - 0LS 0LB 2LT",
}
ROLES = {"E": "S", "G": "K", "P": "A", "F": "P",
         "B": "B", "M": "F", "R": "R", "S": "T"}


def logical_step(tape, role, head):
    read = tape.get(head, 0)
    action = "3LK" if (role, read) == ("K", 0) else FOREST[role].split()[read + 1]
    write, move, next_role = action
    if write == "0":
        tape.pop(head, None)
    else:
        tape[head] = int(write)
    return next_role, head + (1 if move == "R" else -1)


def check_table(record, lean, name):
    table = record["full_table"]
    count = record["states"]
    raw = json.dumps(table, separators=(",", ":")).encode("ascii")
    assert len(table) == count and hashlib.sha256(raw).hexdigest() == PINS[count]
    assert record["symbols"] == 2 and record["start_state"] == 0
    rows = []
    for row in table:
        assert len(row) == 2
        for write, move, dest in row:
            assert write in (0, 1) and move in "LR" and 0 <= dest < count
        rows.append("".join(f"{w}{d}{chr(65 + q)}" for w, d, q in row))
    assert "_".join(rows) == record["tnf_bracketed"]
    block = lean.split(f"def {name} : StepFn", 1)[1].split("| _, _ => none", 1)[0]
    arms = re.findall(r"\|\s*(\d+), (false|true) => some \((false|true), Dir\.([LR]), some (\d+)\)", block)
    assert len(arms) == count * 2
    for i, (q, read, write, move, dest) in enumerate(arms):
        assert (int(q), int(read == "true")) == divmod(i, 2)
        assert table[i // 2][i % 2] == [int(write == "true"), move, int(dest)]


def check_windows(base):
    windows, ports, codes = base["windows"], base["ports"], base["codes"]
    assert base["mirrored"] and codes == {"0": "00", "1": "10", "2": "01", "3": "11"}
    assert len(ports) == len(set(ports.values())) == 8
    expected = {}
    for role, (entry, *actions) in ((role, row.split()) for role, row in FOREST.items()):
        for symbol, action in enumerate(actions):
            if action != "-":
                expected[role, str(symbol)] = (entry, action)
    seen = {}
    assert len(windows) == 27 and base["beep_window_index"] == 26
    for i, win in enumerate(windows):
        bits = [int(b) for s in win["tape"] for b in codes[s]]
        head = 2 * win["head"] + int(win["entry"] == "right")
        q = ports[win["start"]]
        marks = 0
        for _ in range(win["within"]):
            read = bits[head]
            marks += (q, read) == (4, 0)
            bits[head], move, q = base["full_table"][q][read]
            head += 1 if move == "R" else -1
            if head < 0 or head >= len(bits):
                break
        assert head == (-1 if win["out"] == "left" else len(bits))
        assert q == ports[win["end"]] and marks == int(i == 26)
        assert "".join(map(str, bits)) == "".join(codes[s] for s in win["writes"])
        role = ROLES[win["start"][0]]
        target = ROLES[win["end"][0]]
        if i == 26:
            assert (role, win["tape"], win["writes"], target) == ("K", "03", "12", "A")
            assert (win["head"], win["entry"], win["out"]) == (0, "right", "left")
            # Physical pairs run from right to left in logical coordinates.
            tape = {-j: int(symbol) for j, symbol in enumerate(win["tape"])}
            logical_role, logical_head = role, 0
            for role_and_symbol in (("K", 0), ("K", 3), ("A", 3)):
                assert (logical_role, tape[logical_head]) == role_and_symbol
                logical_role, logical_head = logical_step(tape, logical_role, logical_head)
            assert (logical_role, logical_head) == (target, 1)
            assert tape == {-j: int(symbol) for j, symbol in enumerate(win["writes"])}
        else:
            assert win["head"] == 0 and len(win["tape"]) == 1
            # Mirroring swaps the sides of a pair and the direction of exit.
            entry = "R" if win["entry"] == "right" else "L"
            move = "R" if win["out"] == "left" else "L"
            seen[role, win["tape"]] = (entry, win["writes"] + move + target)
    assert len(seen) == 26 and seen == expected


def check_launch(credits):
    # Logical pairs use the upstream order, independently of the binary packing.
    tape = {-1: 3, **{pos: 2 for pos in range(1, credits + 1)}}
    role, head = "K", 0
    for t in range(5 * credits + 5):
        if (role, tape.get(head, 0)) == ("K", 0):
            assert t == 0
        role, head = logical_step(tape, role, head)
    assert (role, head) == ("S", credits - 1)
    assert tape == {**{pos: 2 for pos in range(-1, credits)}, credits + 1: 2}


def check_observers(base, companion):
    table, other = base["full_table"], companion["full_table"]
    assert base["beep_transition"] == [4, 0] and companion["beep_state"] == 20
    def project(q):
        return 5 if q == 20 else q
    for q, row in enumerate(other):
        for read, (write, move, dest) in enumerate(row):
            assert table[project(q)][read] == [write, move, project(dest)]
            assert (dest == 20) == ((project(q), read) == (4, 0))
    tape, q, head = set(), 0, 0
    marks = []
    for t in range(1459):
        if t == 73:
            assert (q, head, tape) == (3, 1, {-7, -5, -3, -1, 2, 3})
            assert q == base["ports"]["G:0"]
        if t == 132:
            assert (q, head, tape) == (11, -6, {-9, -5, -3, -1, 1, 3})
            assert q == base["ports"]["E:1"]
        read = int(head in tape)
        if (q, read) == (4, 0):
            marks.append(t)
        write, move, q = table[q][read]
        (tape.add if write else tape.discard)(head)
        head += 1 if move == "R" else -1
    assert marks == [4, 74]


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    base, companion = json.loads((HERE / "champions.json").read_text())
    lean = (HERE / "BeeperPA20.lean").read_text()
    check_table(base, lean, "step")
    check_table(companion, lean, "stepState")
    check_windows(base)
    for credits in range(1, 129):
        check_launch(credits)
    check_observers(base, companion)
    print("PASS: both tables match Lean and TNF; 26 forest windows, one renewal, 128 launches, all 42 observer arms, and the blank prefix.")


if __name__ == "__main__":
    main()
