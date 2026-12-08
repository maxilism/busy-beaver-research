"""Check the frozen adaptive 1-Y machines against their named sources."""
import gzip
import hashlib
import json
import struct
from argparse import ArgumentParser
from functools import reduce
from operator import or_
from pathlib import Path

HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_rules(tag, width):
    data = (HERE / (tag + ".rules")).read_bytes()
    expected = {"binary": "7650f680e194533f00e2742a1a331694489343efaa8b07618464acb86176529b",
                "four": "c24f01567dd939431176337c45ce404b175284b54fd68b7438d27fbb520a41bb"}
    assert digest(data) == expected[tag]
    parsed = [line.split() for line in data.decode("ascii").splitlines()]
    names = list(dict.fromkeys(q for q, *_ in parsed))
    index = {q: i for i, q in enumerate(names)}
    index["halt"] = -1
    rows = [[None] * width for _ in names]
    for q, symbol, write, move, dest in parsed:
        symbol, write, move = int(symbol), int(write), int(move)
        assert 0 <= symbol < width and 0 <= write < width and move in (-1, 1)
        assert rows[index[q]][symbol] is None
        rows[index[q]][symbol] = (write, move, index[dest])
    return names, rows


def members(bits):
    while bits:
        lowest = bits & -bits
        yield lowest.bit_length() - 1
        bits -= lowest


def first_exits(rows, direction):
    # Leaving in the other direction can return from any neighboring symbol.
    # On return the starting cell still contains the symbol written on exit.
    ways = [[0] * len(row) for row in rows]
    changed = True
    while changed:
        changed = False
        for q, row in enumerate(rows):
            for symbol, arm in enumerate(row):
                if arm is None:
                    continue
                write, move, target = arm
                if target < 0:
                    continue
                if move == direction:
                    ends = 1 << target
                else:
                    ends = 0
                    for r in members(reduce(or_, ways[target], 0)):
                        ends |= ways[r][write]
                if ends & ~ways[q][symbol]:
                    ways[q][symbol] |= ends
                    changed = True
    return ways


def histories(rows):
    width = len(rows[0])
    blank = width * len(rows)
    exits = {side: first_exits(rows, side) for side in (-1, 1)}
    histories = [[set() for _ in row] for row in rows]
    for q, row in enumerate(rows):
        for symbol, arm in enumerate(row):
            if arm is None or arm[2] < 0:
                continue
            write, move, dest = arm
            for r in members(reduce(or_, exits[-move][dest], 0)):
                histories[r][write].add(width * q + symbol)
    for side in (-1, 1):
        worklist = [(0, 0)]
        seen = set(worklist)
        histories[0][0].add(blank)
        for q, symbol in worklist:
            arm = rows[q][symbol]
            if arm is None or arm[2] < 0:
                continue
            write, move, dest = arm
            if move == side:
                histories[dest][0].add(blank)
                cases = [(dest, 0)]
            else:
                cases = [(r, write) for r in members(reduce(or_, exits[side][dest], 0))]
            for case in cases:
                if case not in seen:
                    seen.add(case)
                    worklist.append(case)
    return histories


def upstream_kernel(path):
    raw = path.read_bytes()
    assert digest(raw) == "17802e5c0fe5afc63eb5c0ad14509925014c408275159db95bc225534ac60c88"
    arms = set()
    for line in raw.decode("ascii").splitlines():
        q, symbol, write, move, dest = line.split()
        arms.add((q, int(symbol), int(write), {"L": -1, "R": 1}[move], dest))
    assert len(arms) == 157
    return arms


def verify(tag, width, table_file, cert_file, expected_count, expected_cases, expected_pin, cert_pin,
           upstream, output_dir):
    names, source = read_rules(tag, width)
    encoded = gzip.decompress((HERE / table_file).read_bytes())
    cert_raw = gzip.decompress((HERE / cert_file).read_bytes())
    assert digest(cert_raw) == cert_pin
    cert = json.loads(cert_raw)
    domain = [sum(1 << i for i, arm in enumerate(row) if arm is not None) for row in source]
    assert cert["names"] == names and cert["domain"] == domain
    n = len(source)
    if width == 2:
        assert cert["program"] == "trimmed" and cert["split"] == ""
        table = [[(v // 2 % 2, 1 if v % 2 else -1, v // 4 - 1) for v in pair]
                 for pair in struct.iter_unpack("<II", encoded)]
        image, flips = cert["image"], cert["complement"]
        assert digest(encoded) == expected_pin == cert["sha256"]
        assert len(flips) == 3 * n and set(flips) <= {0, 1}
    else:
        assert cert["variant"] == "west"
        obj = json.loads(encoded)
        assert obj["alphabet"] == 4
        table = obj["rows"]
        assert digest(json.dumps(table, separators=(",", ":")).encode()) == expected_pin == cert["row_sha256"]
        image, codes = cert["mapping"], cert["codes"]
        assert len(codes) == 4 * n + 1 and codes[-1] == 0 and set(codes) <= set(range(4))
    assert len(table) == expected_count == cert["states"]
    assert len(image) == n and image[0] == 0 and set(image) == set(range(len(table)))
    for row in table:
        assert len(row) == width
        for write, move, dest in row:
            assert 0 <= write < width and move in (-1, 1) and -1 <= dest < len(table)
    # Reconstruct from the named source and certificate, including the fill
    # instruction on every unspecified physical arm.
    restored = [[None] * width for _ in table]
    uses = histories(source)
    inherited = set()
    cases = 0
    for q, row in enumerate(source):
        seen_reads = set()
        for symbol, arm in enumerate(row):
            if arm is None:
                continue
            write, move, dest = arm
            expected_dest = image[dest] if dest >= 0 else -1
            named_arm = (names[q], symbol, write, move, names[dest] if dest >= 0 else "halt")
            if named_arm in upstream:
                inherited.add((q, symbol))
            writers = uses[q][symbol]
            cases += len(writers)
            if width == 2:
                for k in writers:
                    assert flips[q] == (0 if k == 2*n else flips[n+k])
                physical_reads = {symbol ^ flips[q]}
                physical_write = write ^ flips[n+2*q+symbol]
            else:
                physical_reads = {codes[k] for k in writers}
                physical_write = codes[4*q+symbol]
            assert seen_reads.isdisjoint(physical_reads)
            seen_reads.update(physical_reads)
            for read in physical_reads:
                expected = (physical_write, move, expected_dest)
                assert restored[image[q]][read] in (None, expected)
                restored[image[q]][read] = expected
    assert cases == expected_cases
    fill = (0, -1 if width == 2 else 1, -1)
    assert sum(arm is None for row in restored for arm in row) == (4 if width == 2 else 37)
    for row in restored:
        for i, arm in enumerate(row):
            if arm is None:
                row[i] = fill
    if width == 2:
        rebuilt = b"".join(struct.pack("<I", 4*(dest+1) + 2*write + (move == 1))
                           for row in restored for write, move, dest in row)
        assert rebuilt == encoded
    else:
        rebuilt = json.dumps(restored, separators=(",", ":")).encode("ascii")
        assert rebuilt == json.dumps(table, separators=(",", ":")).encode("ascii")
    assert digest(rebuilt) == expected_pin
    if output_dir is not None:
        target = "binary.u32le" if width == 2 else "four.rows.json"
        (output_dir / target).write_bytes(rebuilt)
    checkpoints = ({8496: (-206, "next_field"), 185683: (-415, "root_extend")} if width == 2
                   else {2439: (-77, "next_field"), 25735: (-9, "phase_end")})
    q = logical = head = 0
    tape = {}
    logical_tape = {}
    encountered = set()
    for step in range(1, max(checkpoints) + 1):
        assert q == image[logical] and logical >= 0
        symbol = logical_tape.get(head, 0)
        if (logical, symbol) in inherited:
            encountered.add((logical, symbol))
        src_write, src_move, logical = source[logical][symbol]
        write, move, q = table[q][tape.get(head, 0)]
        assert logical >= 0 and q == image[logical] and move == src_move
        if src_write:
            logical_tape[head] = src_write
        else:
            logical_tape.pop(head, None)
        if write:
            tape[head] = write
        else:
            tape.pop(head, None)
        head += move
        if step in checkpoints:
            expected_head, name = checkpoints[step]
            assert (head, q) == (expected_head, image[names.index(name)])
    if upstream:
        assert len(inherited) == 99 and encountered == inherited
        print(f"{tag}: all {len(encountered)} identical upstream arms executed by move {max(checkpoints)}")
    print(f"{tag}: {len(table)} physical states, {sum(m.bit_count() for m in domain)} named arms, {cases} writer/blank cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so verification assertions are enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=Path, help="compare with the pinned bb68/kernel.txt")
    parser.add_argument("--emit", type=Path, help="write regenerated canonical transitions into this directory")
    args = parser.parse_args()
    upstream = upstream_kernel(args.kernel) if args.kernel else set()
    if args.emit:
        args.emit.mkdir(parents=True, exist_ok=True)
    verify("binary", 2, "trimmed-binary.bin.gz", "trimmed-binary.cert.json.gz", 182, 9280,
           "a21073df30561057b3977fc9c866faa9cff774785111b18b86bb5552e66277cc",
           "76899b2f42fd730e86e213cfea4892c2fc5818687b391cdc8cd27af38c635d75", upstream, args.emit)
    verify("four", 4, "west4-sat.json.gz", "west4-sat.cert.json.gz", 92, 2780,
           "82429a55453240b424b0dff66e41e08da7f3be8abfc998bc4f11538c048aee08",
           "831c0723b0eece2f765781c7346d159f40b3dacbccbc7ad7cb7f766679c677c4", upstream, args.emit)
