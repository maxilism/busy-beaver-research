"""Regenerate the three departure-colored ternary ports and replay their finite witnesses."""
from hashlib import sha256
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
histories = runpy.run_path(str(HERE.parent / 'verify.py'))['histories']

# The source digest covers the numerical array of defined and undefined
# instructions in the stated order. It is independent of the certificate domain.
# The text digest covers every byte of every packed instruction.
PINS = {
    'fixed7-52': ('aced00d4cc0f702a1399b7a515ab8448c5a016f814f9e7d4ae94f5ff2923153a',
                  '157dfb4c4247e40889498a3e2ecaa77fe082d411af9b2ea5ffc6ceb955faeba2'),
    'fixed13-53': ('7c5dc42ef5304acce51de31c86d6e1dcbecc94443b493c3f00913a8edd525610',
                   '6b6b1339567429b809b33208681e0ecc3dbc12bcb329a2adb1ce82e0b6002306'),
    'adaptive144': ('c8d0049a12af0264d446045fc2a303455030238de4a8751fa11094fc5da3460a',
                    '3517d2d19b19d7dd710f3d2aad2077158fa1fc1997c8eda42d20529cbdf4097b'),
}
BINARY_PINS = {
    'fixed7-52': (67, 'eaa2f8272a9a3951157196d525b3d365b6baed39ff056dd3cff86cb4a3d16d0d'),
    'fixed13-53': (68, 'dbbd6dc059135dda2dc00aa250f35edaf84f252628e6278a3496a48a9029a7b6'),
}
# Physical states, logical arms, writer/virgin cases, distinct color obligations, dead fillers.
COUNTS = {'fixed7-52': (52, 153, 1973, 162, 22),
          'fixed13-53': (53, 157, 1614, 168, 14),
          'adaptive144': (144, 405, 7800, 474, 35)}


def compact(data):
    return json.dumps(data, separators=(',', ':')).encode('ascii')


def load_rules(path):
    rules = {}
    for line in path.read_text(encoding='ascii').splitlines():
        q, b, *data = line.split()
        key = q, int(b)
        assert key not in rules
        if data == ['-']:
            rules[key] = None
        else:
            w, d, t = data
            rules[key] = int(w), int(d), t
    return rules


def source_program(stem):
    if stem == 'adaptive144':
        width, start = 3, 'base_boot'
        rules = load_rules(HERE.parent / 'binary.rules')
        for key, arm in load_rules(HERE / 'adaptive144.changes').items():
            if arm is None:
                del rules[key]
            else:
                rules[key] = arm
    else:
        width, start = 2, 'literal_3'
        rules = load_rules(HERE / (stem + '.rules'))
    names = [start]
    seen = {start, 'halt'}
    for q in names:
        for b in range(width):
            if (q, b) in rules:
                dest = rules[q, b][2]
                if dest not in seen:
                    names.append(dest)
                    seen.add(dest)
    if stem == 'adaptive144':
        names = [start] + sorted(names[1:])
    else:
        assert set(q for q, _ in rules) == set(names)
    ids = {q: i for i, q in enumerate(names)}
    ids['halt'] = -1
    source = [[None] * width for _ in names]
    for (q, b), (w, d, t) in rules.items():
        if q in ids:
            assert q != 'halt' and 0 <= b < width and 0 <= w < width and d in (-1, 1)
            source[ids[q]][b] = (w, d, ids[t])
    assert sha256(compact(source)).hexdigest() == PINS[stem][0]
    return names, source


def fixed_binary(stem, names, source):
    count, expected = BINARY_PINS[stem]
    gauge = json.loads((HERE / 'fixed-gauges.json').read_bytes())[stem]
    image = gauge['binary_image']
    assert len(image) == len(names) and image[0] == 0 and set(image) == set(range(count))
    offsets = {name: set() for name in [*names, 'halt']}
    for name, offset in gauge['binary_flips']:
        offsets[name].add(offset)
    assert not offsets[names[0]] and not offsets['halt']
    binary = [[None, None] for _ in range(count)]
    for q, row in enumerate(source):
        for b, arm in enumerate(row):
            if arm is None:
                continue
            w, d, t = arm
            # The published binary tables use the reflected orientation.
            move = -d
            old = offsets[names[q]]
            new = {k + move for k in offsets[names[t] if t >= 0 else 'halt']}
            assert old ^ new <= {0}
            read = b ^ (0 in old)
            step = (w ^ (0 in new), 'R' if move == 1 else 'L', image[t] if t >= 0 else 'Z')
            assert binary[image[q]][read] in (None, step)
            binary[image[q]][read] = step
    assert all(arm is not None for row in binary for arm in row)
    assert sha256(compact(binary)).hexdigest() == expected
    return binary


def regenerate(stem, names, source, cert):
    width = len(source[0])
    count = COUNTS[stem][0]
    image, colors = cert['mapping'], cert['codes']
    domain = [sum(1 << b for b, arm in enumerate(row) if arm is not None) for row in source]
    assert cert['states'] == count and cert['names'] == names and cert['domain'] == domain
    assert len(image) == len(names) and image[0] == 0 and set(image) == set(range(count))
    assert len(colors) == width * len(names) + 1 and colors[-1] == 0
    assert all(type(k) is int and k in range(3) for k in colors)
    uses = histories(source)
    rebuilt = [[None] * 3 for _ in range(count)]
    cases = obligations = arms = 0
    for q, row in enumerate(source):
        seen = set()
        for b, arm in enumerate(row):
            if arm is None:
                continue
            arms += 1
            w, d, t = arm
            writes = uses[q][b]
            readings = {colors[k] for k in writes}
            assert readings and not seen.intersection(readings)
            seen.update(readings)
            cases += len(writes)
            obligations += len(readings)
            step = (colors[width*q+b], d, image[t] if t >= 0 else -1)
            for symbol in readings:
                assert rebuilt[image[q]][symbol] in (None, step)
                rebuilt[image[q]][symbol] = step
    empty = sum(arm is None for row in rebuilt for arm in row)
    assert (count, arms, cases, obligations, empty) == COUNTS[stem]
    for row in rebuilt:
        for i, arm in enumerate(row):
            if arm is None:
                row[i] = (0, 1, -1)
    assert sha256(compact(rebuilt)).hexdigest() == cert['row_sha256']
    # Re-emit the complete numbered exchange file including each filler arm.
    lines = []
    for i, row in enumerate(rebuilt, 1):
        lines.append(' '.join([str(i)] + [f"{w}{'R' if d == 1 else 'L'}{t+1}" for w, d, t in row]))
    literal = (HERE / (stem + '.txt')).read_bytes()
    assert sha256(literal).hexdigest() == PINS[stem][1]
    assert ('\n'.join(lines) + '\n').encode('ascii') == literal
    return rebuilt


def word(fields):
    return '0'.join('1'*v for v in fields)


def cells(word_text, head):
    return {head+i: int(symbol) for i, symbol in enumerate(word_text) if symbol != '0'}


def triangle_two():
    stride = 12
    return [3]*(stride-2) + [16]*2 + [3]*(stride-1) + [16] + [3]*(stride+1)


def expected_blank(stem):
    if stem == 'adaptive144':
        f = triangle_two()
        tail = f[11:]
        # Ten nulls precede the first positive at T2, whose span is 12.
        after = [v + (12 if v >= 17-i else 0) for i, v in enumerate(tail[1:12])] + tail
        return {8396: ('next_field', -206, word(f)+'00'+'1'*16+'001'),
                27463: ('next_field', -233, word(after)+'0'*42+'1'*16+'001'),
                158593: ('root_extend', -415, '0'+'1'*412)}
    height, steps, heads = ((10, (5634, 252000), (-290, -538)) if stem == 'fixed7-52'
                            else (16, (16554, 1136974), (-656, -1252)))
    stride = 2*height+2
    f = [stride+5]*height
    tail = f[1:] + [3]*(stride+1-(height-1))
    after = [tail[i] + (stride if tail[i] >= height+7+stride-1-i else 0)
             for i in range(1,stride)] + tail
    return {n: ('next_field', h, word(v)) for n,h,v in zip(steps,heads,(f,after))}


def update(tape, head, value):
    if value:
        tape[head] = value
    else:
        tape.pop(head, None)


def replay(stem, names, source, cert, physical, terminal=False):
    image = cert['mapping']
    width = len(source[0])
    logical_tape = {}
    physical_tape = {}
    logical = head = 0
    checkpoints = expected_blank(stem) if not terminal else {}
    limit = max(checkpoints) if not terminal else 149781
    if terminal:
        fixture = (HERE / 'terminal144.json').read_bytes()
        assert sha256(fixture).hexdigest() == '2897074afc48ba93eeb6637162780f55cfe9fc9a9164257a93066183dd4141c9'
        physical_tape = dict(json.loads(fixture))
        logical_tape = cells(word(triangle_two())+'00'+'1'*16+'0011', 0)
        logical = names.index('next_field')
    q = image[logical]
    visits = nulls = 0
    for n in range(1, limit+1):
        assert logical >= 0 and q == image[logical]
        if stem == 'adaptive144' and names[logical] == 'next_field':
            visits += 1
            nulls += logical_tape.get(head+3, 0) == 0
        b = logical_tape.get(head, 0)
        a = physical_tape.get(head, 0)
        w, d, t = source[logical][b]
        write, move, dest = physical[q][a]
        assert (write, move, dest) == (cert['codes'][width*logical+b], d, image[t] if t >= 0 else -1)
        if t < 0:
            assert terminal and n == limit and q+1 == 38 and a == 0 and write == 0 and move == 1
        update(logical_tape, head, w)
        update(physical_tape, head, write)
        head += move
        q, logical = dest, t
        if n in checkpoints:
            name, position, whole_word = checkpoints[n]
            assert logical == names.index(name) and head == position
            assert logical_tape == cells(whole_word, head)
    if stem == 'adaptive144':
        assert (visits, nulls) == (104, 99)
    if terminal:
        assert logical == q == -1 and head == 209
    return limit


def main():
    if not __debug__:
        raise SystemExit('Verification requires Python without optimization.')
    for stem in PINS:
        names, source = source_program(stem)
        if stem in BINARY_PINS:
            fixed_binary(stem, names, source)
        cert = json.loads((HERE / (stem + '.cert.json')).read_bytes())
        table = regenerate(stem, names, source, cert)
        steps = replay(stem, names, source, cert, table)
        _, arms, cases, checks, fill = COUNTS[stem]
        print(f'{stem}: {arms} source instructions, {cases} writer/blank cases, {checks} color checks, '
              f'{fill} filler arms, literal blank through {steps:,} moves')
        if stem == 'adaptive144':
            steps = replay(stem, names, source, cert, table, terminal=True)
            print(f'{stem}: prepared terminal triangle halted in {steps:,} moves at head +209')


if __name__ == '__main__':
    main()
