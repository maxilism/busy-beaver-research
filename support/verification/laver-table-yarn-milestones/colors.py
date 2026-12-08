"""Check the directional lift, writer colors and literal halts of two Yarn machines."""
import gzip
import hashlib
import json
import re
from copy import deepcopy
from pathlib import Path

HERE = Path(__file__).resolve().parent
HALT = -1
DIGESTS = {
    "38.txt": "d67c11e27b461ddbe004afc2c9e0af8b143fa2215759caab4d753b26e379d439",
    "48.txt": "b456ff5a3a8e715a3fb8cb3750e28a89fbd38b4ad9c5296288b2bc0e2e3ad516",
    "evidence/38-source.txt": "0c8f774b1e99d029356a7f26664f84123c09b2264b2c87bb53724cde82f19d45",
    "evidence/48-source.txt": "217de070fa70230fcc13b11bcadced2fa743800fd4fa540db3a233d6c7c2beea",
    "evidence/48-lifted.txt": "3f89c4f15937fb1deb95e9b0fa805565e876af96dc9aa36dba98fd45f48b19e2",
    "evidence/38-cert.json.gz": "055dfae0cefb882e597762787bead6aca51bd7b3072650d823d82415dd08ddec",
    "evidence/48-cert.json.gz": "18623e67f2fe2d5cbb484e237c585ecddb8ab9a4b8da2e3d75086e08df39a33a",
    "evidence/48-directions.json": "39d3a82745f67fc20e0e50e07d8fd7b529aa2c9b8f7ab76257fb0833b8c7c687",
    "evidence/38-labels.json": "05b083cd59471abf0bb3745b9bdd1d40e0e1cae1c6ccff0320330c5b69839a43",
    "evidence/48-labels.json": "926f0dc5b9f919e70231ca89bc467b6c51fa1f20dc54d3dc3e63c85950be119f",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(data):
    def unique(pairs):
        value = dict(pairs)
        require(len(value) == len(pairs), "duplicate JSON key")
        return value
    return json.loads(data, object_pairs_hook=unique)


def integer(value, lo, hi):
    return type(value) is int and lo <= value <= hi


def vector(values, count, lo, hi, name):
    require(isinstance(values, list) and len(values) == count
            and all(integer(v, lo, hi) for v in values), "invalid " + name)


def parse_table(data, n, alphabet):
    rows = []
    for i, line in enumerate(data.decode("ascii").splitlines(), 1):
        fields = line.split(" ")
        require(len(fields) == alphabet + 1 and fields[0] == str(i), "row index or arity")
        row = []
        for field in fields[1:]:
            match = re.fullmatch(r"([0-3])([LR])(0|[1-9][0-9]*)", field)
            require(match is not None, "invalid instruction")
            write, move, dest = match.groups()
            require(int(write) < alphabet and int(dest) <= n, "instruction out of range")
            row.append((int(write), 1 if move == "R" else -1, int(dest) - 1))
        rows.append(row)
    require(len(rows) == n and data.endswith(b"\n"), "table length")
    return rows


def declared_domain(src, stop_row, count):
    """Identify nonhalting source arms and the designated terminal arm on zero."""
    require(src[stop_row - 1][0] == (0, 1, HALT), "genuine source halt")
    masks = []
    for row_no, row in enumerate(src, 1):
        mask = sum(1 << symbol for symbol, arm in enumerate(row)
                   if arm[2] != HALT or (row_no == stop_row and symbol == 0))
        masks.append(mask)
    require(all(masks) and masks[0] & 1 and sum(m.bit_count() for m in masks) == count,
            "independent source domain")
    return masks


def check_mask(saved, expected, alphabet):
    vector(saved, len(expected), 0, (1 << alphabet) - 1, "declared source masks")
    require(saved == expected, "submitted mask differs from the independently derived source domain")


def halfline(src, domain, side):
    """Possible first exits toward side, plus HALT if the run can end before it exits."""
    outcomes = [[set() for _ in row] for row in src]
    while True:
        changed = False
        for q, row in enumerate(src):
            for b, (written, move, dest) in enumerate(row):
                if not domain[q] & (1 << b):
                    continue
                paths = set()
                if dest == HALT or move == side:
                    paths.add(dest)
                else:
                    for first in set().union(*outcomes[dest]):
                        if first == HALT:
                            paths.add(HALT)
                        else:
                            paths.update(outcomes[first][written])
                if not paths <= outcomes[q][b]:
                    outcomes[q][b].update(paths)
                    changed = True
        if not changed:
            return [set().union(*row) for row in outcomes]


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


def arrivals(src, domain):
    """Enumerate previous writers at the reading state, retaining arrival direction.

    A return crosses the edge opposite to the writer's departure. A first visit
    crosses an extremum of the visited interval. The origin is initially blank.
    """
    alphabet = len(src[0])
    virgin = len(src) * alphabet
    readers = [[set() for _ in row] for row in src]
    readers[0][0].add((virgin, 0))
    persists = {virgin}
    exits = {side: halfline(src, domain, side) for side in (-1, 1)}
    for q, row in enumerate(src):
        for symbol, (written, move, dest) in enumerate(row):
            if not domain[q] & (1 << symbol):
                continue
            index = q * alphabet + symbol
            returns = {HALT} if dest == HALT else exits[-move][dest]
            if HALT in returns:
                persists.add(index)
            for later in returns - {HALT}:
                readers[later][written].add((index, -move))

    for side in (-1, 1):
        pending = [(0, 0)]
        seen = set()
        while pending:
            q, symbol = pending.pop()
            if (q, symbol) in seen or not domain[q] & (1 << symbol):
                continue
            seen.add((q, symbol))
            written, move, dest = src[q][symbol]
            if dest == HALT:
                continue
            if move == side:
                readers[dest][0].add((virgin, side))
                pending.append((dest, 0))
            else:
                pending.extend((later, written) for later in exits[side][dest] - {HALT})
    return readers, persists


def binding(name):
    raw = (HERE / name).read_bytes()
    require(sha(raw) == DIGESTS[name], "SHA-256 mismatch for " + name)
    return raw


def source_domain(src, halt_row, arm_count):
    domain = declared_domain(src, halt_row, arm_count)
    for q, row in enumerate(src):
        for symbol, arm in enumerate(row):
            if not domain[q] & (1 << symbol):
                padding = symbol if len(row) == 4 else 0
                require(arm == (padding, 1, HALT), "unadmitted raw arm differs from padding")
    return domain


def direction_lift(base, base_domain, lifted, tags, terminal):
    """Bind the ternary split masks to the numerical rows and the possible arrivals."""
    require(isinstance(tags, list) and len(tags) == len(lifted) and tags[0] == [0, 0],
            "origin or tag count in directional lift")
    for pair in tags:
        require(isinstance(pair, list) and len(pair) == 2 and integer(pair[0], 0, len(base) - 1)
                and integer(pair[1], -1, 1), "invalid directional tag")
    require(len(set(map(tuple, tags))) == len(tags) and {q for q, _ in tags} == set(range(len(base))),
            "missing or repeated directional tag")
    halt_tags = [i for i, (q, _) in enumerate(tags, 1) if q == terminal - 1]
    require(len(halt_tags) == 1, "directional lift has ambiguous halt")
    domain = source_domain(lifted, halt_tags[0], 164)
    incoming, _ = arrivals(base, base_domain)
    for i, (q, side) in enumerate(tags):
        require(domain[i] & ~base_domain[q] == 0, "lift adds unsupported base read")
        for symbol, origins in enumerate(incoming[q]):
            admitted = bool(domain[i] & (1 << symbol))
            if base_domain[q] & (1 << symbol) and any(side in (0, d) for _, d in origins):
                require(admitted, "direction-specific read missing")
            if not admitted:
                continue
            w, move, dest = base[q][symbol]
            actual_w, actual_move, actual_dest = lifted[i][symbol]
            require((w, move) == (actual_w, actual_move), "lifted move differs")
            if dest == HALT:
                require(actual_dest == HALT, "lifted halt differs")
            else:
                require(actual_dest != HALT and tags[actual_dest][0] == dest
                        and tags[actual_dest][1] in (0, move), "wrong directional successor")
    return domain, halt_tags[0]


def packed_rows(size, src, dst, domain, halt_row, c):
    """Rebuild every occupied slot and every serializer filler for the physical table."""
    alphabet = len(src[0])
    require((c['algorithm'], c['alphabet'], c['source_states'], c['states']) ==
            ('writer-terminal', alphabet, len(src), size), "wrong certificate dimensions")
    check_mask(c['source_masks'], domain, alphabet)
    vector(c['decode'], alphabet, 0, alphabet - 1, 'decoder')
    require(c['decode'] == list(range(alphabet)), "terminal decoder must be identity")
    tags = c['writes']
    vector(tags, len(src) * alphabet + 1, 0, alphabet - 1, 'writer colors')
    require(tags[-1] == 0, "virgin code must be zero")
    mapping = c['mapping']
    vector(mapping, len(src), 0, size - 1, 'packed state mapping')
    require(mapping[0] == 0 and set(mapping) == set(range(size)), "incomplete state mapping")

    readers, survives = arrivals(src, domain)
    for writer in survives - {len(src) * alphabet}:
        q, symbol = divmod(writer, alphabet)
        require(tags[writer] == src[q][symbol][0], "possible final writer misencoded")

    packed = [[None] * alphabet for _ in range(size)]
    physical_masks = []
    obligations = 0
    for q, row in enumerate(src):
        mask = 0
        for symbol, (_, move, dest) in enumerate(row):
            if not domain[q] & (1 << symbol):
                continue
            colors = {tags[i] for i, _ in readers[q][symbol]}
            expected = (tags[q * alphabet + symbol], move, HALT if dest == HALT else mapping[dest])
            for color in colors:
                require(not mask & (1 << color), "physical color ambiguous at one logical control")
                mask |= 1 << color
                p = mapping[q]
                require(packed[p][color] in (None, expected), "inconsistent merged transition")
                packed[p][color] = expected
            obligations += len(colors)
        physical_masks.append(mask)

    vector(c['physical_masks'], len(src), 0, (1 << alphabet)-1, 'physical read masks')
    require(c['physical_masks'] == physical_masks, "physical read masks differ from derived colors")
    filler = (0, 1, HALT)
    fillers = 0
    for p, row in enumerate(packed):
        for color, expected in enumerate(row):
            if expected is None:
                expected = filler
                fillers += 1
            require(dst[p][color] == expected, "incorrect physical transition or filler")
    require(dst[mapping[halt_row - 1]][0] == filler, "physical halt transition differs")
    residual = [(q + 1, b) for q, row in enumerate(readers) for b, possible in enumerate(row)
                if possible and not domain[q] & (1 << b)]
    require(len(residual) == {48: 32, 38: 28}[size], "source guards changed")
    return obligations, len(survives) - 1, fillers, residual


def malformed_masks(src, dst, domain, halt_row, c):
    """Reject the empty-mask garbage-table attack and two stronger mask mutations."""
    full_filler = [[(0, 1, HALT) for _ in row] for row in dst]
    forged = deepcopy(c)
    forged['source_masks'] = [0] * len(src)
    forged['physical_masks'] = [0] * len(src)

    swapped = deepcopy(c)
    for q, mask in enumerate(domain):
        if 0 < mask < (1 << len(src[0])) - 1:
            drop = mask & -mask
            absent = ((1 << len(src[0])) - 1) ^ mask
            swapped['source_masks'][q] = (mask ^ drop) | (absent & -absent)
            break
    forged_physical = deepcopy(c)
    forged_physical['physical_masks'][0] ^= 1
    for changed, target, error in ((forged, full_filler, 'independently derived source domain'),
                                   (swapped, dst, 'independently derived source domain'),
                                   (forged_physical, dst, 'physical read masks differ')):
        try:
            packed_rows(len(dst), src, target, domain, halt_row, changed)
        except ValueError as exc:
            require(error in str(exc), "unexpected malformed-certificate failure")
        else:
            raise ValueError("malformed certificate accepted")


def verify(size):
    require(size in (48, 38), "unknown table")
    alphabet, rows, terminal, arm_count = (3, 81, 77, 162) if size == 48 else (4, 87, 33, 168)
    base = parse_table(binding(f'evidence/{size}-source.txt'), rows, alphabet)
    labels = read_json(binding(f'evidence/{size}-labels.json'))
    halt_name = 'hit.fourth' if size == 48 else 'terminalQ'
    require(labels[halt_name] == terminal, "wrong raw halt label")
    raw_dst = binding(f'{size}.txt')
    dst = parse_table(raw_dst, size, alphabet)
    base_domain = source_domain(base, terminal, arm_count)
    c = read_json(gzip.decompress(binding(f'evidence/{size}-cert.json.gz')))
    if size == 48:
        src_name = '48-lifted.txt'
        raw_src = binding('evidence/' + src_name)
        src = parse_table(raw_src, 82, alphabet)
        tags = read_json(binding('evidence/48-directions.json'))
        domain, halt_row = direction_lift(base, base_domain, src, tags, terminal)
        fixture_rows = [q for q, (base_q, _) in enumerate(tags) if base_q + 1 == labels['zero.end']]
        require(len(fixture_rows) == 1, "ambiguous ternary prepared state")
        start, head, tape = fixture_rows[0], 2, word('12')
        ticks, end_head, final = 6675, 5, word('1111011', -3)
    else:
        src_name = '38-source.txt'
        raw_src = binding('evidence/' + src_name)
        src, domain, halt_row = base, base_domain, terminal
        start, head, tape = labels['plantFence'] - 1, -2, word('11111121333')
        ticks, end_head, final = 7272, 0, word('1111', 4)
    require(c['source'] == src_name and c['source_sha256'] == sha(raw_src)
            and c['target_sha256'] == sha(raw_dst), "source or destination hash binding")
    obligations, survives, fillers, residual = packed_rows(size, src, dst, domain, halt_row, c)
    for table, state in ((src, start),(dst, c['mapping'][start])):
        require(run(table, state, head, tape.copy(), ticks) == (HALT, end_head, final),
                "prepared input-one complete tape or time differs")
    malformed_masks(src, dst, domain, halt_row, c)
    print(f"{size} x {alphabet}: {sum(m.bit_count() for m in domain)} active source arms, "
          f"{obligations} writer/color checks, {survives} literal last writers, {fillers} fillers. "
          f"{len(residual)} possible out-of-domain reads require the controller proof. "
          f"Input-one halt at {ticks:,}. Three forged masks rejected.")


if __name__ == '__main__':
    for size in (48, 38):
        verify(size)
