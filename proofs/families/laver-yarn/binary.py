"""Check the binary XOR-gauge quotients and finite tape fixtures using Python 3."""
import copy
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
HALT = -1
# Source rows, one-based terminal row, admitted arms, maximum offset, occupied slots.
SPECS = {88: (114, 114, 194, 4, 176), 149: (229, 179, 346, 9, 297)}
PINS = {
    "88.txt": "a5b752637e37b4217a1437012ebbcbd1c75a6e0c98c3b10aa3fb77661599531e",
    "149.txt": "fd6e365ad50f17f52acaecab8d4c66e2d16143b5a16499bf060a33aba01de907",
    "evidence/88-source.txt": "07ce11e14e340b2cb4cea61a5147996be804010e87f3b851a44517ad3ab1cf77",
    "evidence/149-source.txt": "0088b696b7c96f1cc21a564bd0ce16faf4a1eff6b333a9a4f3f45b5995ddc5ab",
    "evidence/88-cert.json": "0280305522c6f1ae756b9f6a9fb8466ea5ad2eabfdd874c7e9fdacc62b6c1a21",
    "evidence/149-cert.json": "1e2df8087d161b99d4f177b80d2ad6519ebff2b81a4acd8404d744303a73c0bd",
    "evidence/88-labels.json": "76986e8745f9bd280e4def96e6da0e05bc753a932af2a2dffa263290b8f43a69",
}

def require(ok, message):
    if not ok:
        raise ValueError(message)


def pinned(name):
    data = (HERE / name).read_bytes()
    require(hashlib.sha256(data).hexdigest() == PINS[name], "hash mismatch in " + name)
    return data


def table(payload, size):
    rows = []
    for number, line in enumerate(payload.decode("ascii").splitlines(), 1):
        fields = line.split()
        require(len(fields) == 3 and fields[0] == str(number), "table row shape")
        row = []
        for instruction in fields[1:]:
            arm = re.fullmatch(r"([01])([LR])(0|[1-9][0-9]*)", instruction)
            require(arm is not None, "binary instruction")
            write, motion, target = arm.groups()
            require(int(target) <= size, "transfer outside table")
            row.append((int(write), 1 if motion == "R" else -1, int(target) - 1))
        rows.append(row)
    require(len(rows) == size, "working-state count")
    return rows


def quotient(size, src, dst, cert):
    count, stop, admitted, radius, occupied = SPECS[size]
    require((len(src), len(dst)) == (count, size), "wrong table sizes")
    require((cert["source_states"], cert["states"], cert["admitted"], cert["k"])
            == (count, size, admitted, radius), "certificate dimensions")
    require(cert["source"] == PINS[f"evidence/{size}-source.txt"]
            and cert["target"] == PINS[f"{size}.txt"], "subject identity")
    # Numeric source serializes all omitted arms as 0R0. The proof designates one real halt.
    masks = []
    for q, row in enumerate(src):
        for value in row:
            require(value[2] != HALT or value == (0, 1, HALT), "unexpected omitted instruction")
        masks.append(sum(1 << bit for bit, arm in enumerate(row)
                         if arm[2] != HALT or (q == stop - 1 and bit == 0)))
    require(src[stop-1][0] == (0, 1, HALT), "genuine terminal arm")
    require(all(masks) and sum(m.bit_count() for m in masks) == admitted, "source-arm count")
    require(cert["masks"] == masks and all(type(m) is int for m in cert["masks"]),
            "source mask differs from literal table")
    digest = hashlib.sha256((json.dumps(masks) + "\n").encode("ascii")).hexdigest()
    require(cert["declared_source_masks"] == digest, "source mask digest")

    image = cert["mapping"]
    require(len(image) == count and all(type(i) is int for i in image) and
            image[0] == 0 and set(image) == set(range(size)), "quotient state map")
    offsets = cert["offsets"]
    require(len(offsets) == count and offsets[0] == [], "blank-start gauge")
    for g in offsets:
        require(isinstance(g, list) and all(type(j) is int and -radius <= j <= radius for j in g)
                and g == sorted(set(g)), "malformed gauge")
    gauges = [set(g) for g in offsets]
    instructions = {}
    for q, row in enumerate(src):
        before = gauges[q]
        for bit, (write, move, next_q) in enumerate(row):
            if masks[q] & (1 << bit):
                after = set() if next_q == HALT else {move + j for j in gauges[next_q]}
                require(before - {0} == after - {0}, "off-head tape mismatch")
                slot = image[q], bit ^ (0 in before)
                target = HALT if next_q == HALT else image[next_q]
                arm = (write ^ (0 in after), move, target)
                require(instructions.setdefault(slot, arm) == arm, "quotient packing collision")
    require(len(instructions) == occupied, "wrong physical domain size")
    for q, row in enumerate(dst):
        for bit, arm in enumerate(row):
            require(arm == instructions.get((q, bit), (0, -1, HALT)), "target instruction or filler differs")
    return len(instructions)


def tamper_checks(size, src, dst, cert):
    def reject(source, target, witness):
        try:
            quotient(size, source, target, witness)
        except ValueError:
            return
        raise AssertionError("accepted an altered witness")
    empty = copy.deepcopy(cert)
    empty["masks"] = [0] * len(src)
    reject(src, dst, empty)
    counts = copy.deepcopy(cert)
    q = next(i for i, mask in enumerate(cert["masks"]) if mask in (1, 2))
    counts["masks"][q] ^= 3
    reject(src, dst, counts)
    changed = copy.deepcopy(dst)
    w, d, target = changed[0][0]
    changed[0][0] = (1 - w, d, target)
    reject(src, changed, cert)
    gauge = copy.deepcopy(cert)
    gauge["offsets"][0] = [0]
    reject(src, dst, gauge)


def word(text, start=0):
    return {cell: int(digit) for cell, digit in enumerate(text, start) if digit != "0"}


def run(table, state, head, tape, steps):
    """Execute literal steps, rejecting early halt. State indices are zero-based."""
    for _ in range(steps):
        require(state != HALT, "premature halt during fixture")
        write, direction, state = table[state][tape.get(head, 0)]
        if write:
            tape[head] = write
        else:
            tape.pop(head, None)
        head += direction
    return state, head, tape


def input_thirteen(src, dst, cert):
    # Source row 154 is the positive return. Its initial head is at 3.
    start = 153
    def marks(x, i):
        return {**word("1" * (x + 2), -x - 3), 0: 1, **word("111111", 4), **word("1" * i, 13)}

    state, head, tape = start, 3, marks(1, 1)
    for _ in range(23):
        require(-1 <= head <= 12, "variable part of terminal input read too early")
        state, head, tape = run(src, state, head, tape, 1)
    require(head == -2 and tape == {**word("111", -4), **word("1111"), **word("11", 12)},
            "terminal prefix")
    require(state != HALT and src[state][1] == (0, -1, state), "westward wipe loop")
    write, move, scan = src[state][0]
    require((write, move) == (0, 1) and scan != HALT and src[scan][0] == (0, 1, scan),
            "eastward scan loop")
    stop, head, tape = run(src, scan, 0, word("1111"), 4)
    require(stop == 178 and head == 4 and run(src, stop, head, tape, 1) == (HALT, 5, word("1111")),
            "terminal suffix")
    for table, q, flips in ((src, start, []), (dst, cert["mapping"][start], cert["offsets"][start])):
        for x in (1, 6, 13):
            for i in (1, 2, 3, 20):
                prepared = marks(x, i)
                for p in flips:
                    position = 3 + p
                    if position in prepared:
                        del prepared[position]
                    else:
                        prepared[position] = 1
                expected = {**word("1111"), **word("1" * (i + 1), 12)}
                require(run(table, q, 3, prepared, 34 + 2 * x) == (HALT, 5, expected),
                        "input-thirteen terminal fixture")
    return "terminal loops and 12 paired positive-return fixtures"


def input_two(src, dst, cert):
    names = json.loads(pinned("evidence/88-labels.json"))
    require(names["xthird"] == 114 and names["master"] == 21, "entry labels")
    require(cert["mapping"][113] + 1 == 29 and not cert["offsets"][113], "terminal state")
    trials = [(1008, 8, -42), (5884, 16, -90), (100676, 32, -186)]
    state, head, tape, prev = 0, 0, {}, 0
    for moves, width, x in trials:
        state, head, tape = run(dst, state, head, tape, moves - prev)
        fields = [width-1, width-3, 4*width-7]
        expected = word("0".join("1"*length for length in fields), x)
        expected[0] = 1
        require((state + 1, head, tape) == (62, x, expected), "blank-start arithmetic root")
        prev = moves

    master = names["master"] - 1
    require(cert["offsets"][master] == [], "master gauge")
    for table, start in ((src, master), (dst, cert["mapping"][master])):
        state, head, tape = run(table, start, 0, word("11110001"), 10904)
        require((state, head, tape) == (HALT, -72, {**word("11", -72), **word("1111", 4)}),
                "prepared input-one terminal tape")
        # Valid register sizes with a missing trial history: width 4 would already have succeeded.
        tape = word("1"*12 + "000111")
        state, head, tape = run(table, start, 0, tape, 4906)
        require(state == HALT and len(tape) == 6, "skipped-width counterexample")
    return "blank through 100,676 moves, prepared input one halts in 10,904; skipped-width fixture in 4,906"


def main():
    for size, (n, stop, admitted, rad, occupied) in SPECS.items():
        src = table(pinned(f"evidence/{size}-source.txt"), n)
        dst = table(pinned(f"{size}.txt"), size)
        cert = json.loads(pinned(f"evidence/{size}-cert.json"))
        quotient(size, src, dst, cert)
        tamper_checks(size, src, dst, cert)
        details = input_two(src, dst, cert) if size == 88 else input_thirteen(src, dst, cert)
        print(f"{size} x 2: {admitted} source arms, {occupied} mapped physical slots, "
              f"{size*2-occupied} filler arms, four tamper tests passed; {details}.")


if __name__ == "__main__":
    main()
