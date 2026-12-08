# maxilism | CC BY 4.0
"""Compare the native proof alphabet with the published numeric sparse tables."""

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path


# State, scanned symbol, written symbol, move, next state. A group before a
# slash contains symbols that stay unchanged and take the same branch.
NATIVE = """
NEXT       S . R NEXT     1 a R P1_S0
P1_S0      1a/= R P1_S0    S y R P1_ADV    B 1 L SH_B
P1_ADV     1 1 R P1_ADV   S M L COPY1
P1_PICK    1 a R P1_GO    y Y L P1_HEAL
P1_GO      1Sy/= R P1_GO   M S R P1_ADV
P1_HEAL    a 1 L P1_HEAL  . E L PR_0     e E R R_TO_M
R_TO_M     1SQBED/= R R_TO_M    e e R P1_S0    Y Q L SH_B_EOF     cM/= L SRC_PICK
SRC_PICK   1 c L COPY1    S M R EOF_HEAL    Q S R EOF_HEAL
COPY1      1SQy/= L COPY1   B 1 L SH_B    a a R P1_PICK
SH_B       1 B L L_MAIN    a a R BON_RESTB
BON_RESTB  1 B L P1_HEAL
L_MAIN     1SMaD/= L L_MAIN    Q Q L L_EOF    B S L WIPE_L     E 1 L SH_E    e a L SH_e    . 1 R R_TO_M
SH_E       1 E L L_MAIN    D e L L_MAIN
SH_e       1 e L L_MAIN
EOF_HEAL   c 1 R EOF_HEAL    M S L L_MAIN
L_EOF      1S/= L L_EOF   B S L SH_B_EOF   E 1 L SH_E_EOF   D 1 L L_EOF    . 1 L PUT_D
SH_B_EOF   1 B L L_EOF
SH_E_EOF   1 E L L_EOF    D E L L_EOF
PUT_D      . D R R_TO_M
WIPE_L     1 S L WIPE_L    E S L WIPE_L    D S L WIPE_L    . . R NEXT
"""


def core_rules():
    out = {}
    for line in NATIVE.strip().splitlines():
        state, *terms = line.split()
        while terms:
            inputs = terms.pop(0)
            if inputs.endswith('/='):
                symbols = inputs[:-2]
                written = None
            else:
                symbols = inputs
                assert len(symbols) == 1
                written = terms.pop(0)
            direction, target = terms[:2]
            del terms[:2]
            for symbol in symbols:
                k = state, symbol
                assert k not in out
                out[k] = (written or symbol, direction, target)
    assert len(out) == 68
    return out


def printer(stride):
    rules = {('PR_0', '.'): ('.', 'L', 'PR_1'), ('PR_0', '1'): ('1', 'L', 'PR_0')}
    for i in range(1, stride - 1):
        rules[f'PR_{i}', '.'] = ('.', 'L', f'PR_{i+1}')
    last = f'PR_{stride - 1}'
    for src, out in {
        '.': ('1', 'R', last), '1': ('1', 'L', 'L_EOF'), 'E': ('E', 'L', 'PR_0')
    }.items():
        rules[last, src] = out
    return rules


def named_rules(d, slots):
    state = {v: k for k, v in d['state_to_idx'].items()}
    sym = {v: k for k, v in d['sym_to_int'].items()}
    assert d['mirrored']
    out = {}
    for q, s in slots:
        w, physical, nxt = d['full_table'][q][s]
        out[state[q], sym[s]] = sym[w], {'L': 'R', 'R': 'L'}[physical], state[nxt]
    return out


def tick(rules, tape, q, head):
    w, direction, nq = rules[q, tape.get(head, '.')]
    if w == '.':
        tape.pop(head, None)
    else:
        tape[head] = w
    return nq, head + (1 if direction == 'R' else -1)


def encode(fields):
    return ''.join('1' * v + 'S' for v in fields)


def check_cover(hgt, k, m, x, n, image):
    # Recompute the known finite witness using the proven native field recurrence.
    fields = [k] * hgt + [0] * k
    for _ in range(n):
        while fields and fields[0] == 0:
            fields.pop(0)
        d, *tail = fields
        assert d <= len(tail)
        copied = [tail[i] + d * (tail[i] >= m + d - 1 - i) for i in range(d)]
        fields = copied + tail
    while fields and fields[0] == 0:
        fields.pop(0)
    parents = [[] for _ in range((len(fields) + k - 1) // k)]
    for slot, v in enumerate(reversed(fields)):
        col, row = divmod(slot, k)
        if v:
            assert v <= slot and v % k == 0 and len(parents[col]) == row
            parents[col].append(col - v // k)
    source = [(), (0,), (1, 1), (2,) * (x + 2)]
    source.extend((j - 1,) for j in range(4, x + 4))
    assert len(source) == len(image) and image[-1] == len(parents) - 1
    assert all(a < b for a, b in zip(image, image[1:]))
    edges = 0
    for j, src in enumerate(source):
        for row, pred in enumerate(src):
            col = image[j]
            while col > image[pred]:
                assert row < len(parents[col])
                col = parents[col][row]
            assert col == image[pred]
            edges += 1
    return edges


def check_lean_rows(d, source_file):
    body = source_file.read_text().split('def tmStep (q s : Nat) : Option (Nat × Dir × Nat) :=\n', 1)[1].split('\n\n', 1)[0]
    lines = ['  match q with']
    for q, row in enumerate(d['full_table']):
        lines.extend([f'  | {q} =>', '    match s with'])
        for sym, cell in enumerate(row):
            if cell is not None:
                w, move, nq = cell
                lines.append(f'    | {sym} => some ({w}, Dir.{move}, {nq})')
        lines.append('    | _ => none')
    lines.append('  | _ => none')
    assert '\n'.join(lines) == body, f'Lean table differs for {source_file.name}'


def check(d, package_root):
    p = d['bm4_params']
    hgt, k, m = p['H'], p['K'], p['margin']
    expected = {95: (9, 19, 11, '75a78dca80e1698c8ccccd91c73bd5eb475d1d6c76a1ef267e12751cfbe199a7'),
                96: (11, 23, 13, '42361673e3ce7bac7550f69c528e875e5d57dab6ce756446ce02bc7ca1762d4a')}
    height, stride, margin, sha = expected[d['defined_instructions']]
    assert (height, stride, margin) == (hgt, k, m)
    assert d['state_to_idx']['P1_HEAL'] == 0 and d['sym_to_int']['.'] == 0
    assert (p['cover_x'], p['cover_cut'], p['boot_step']) == ((6, 10, 4643) if hgt == 9 else (8, 12, 7827))
    assert hashlib.sha256(d['bbi_table'].encode()).hexdigest() == sha
    # Bind the textual serialization to every cell of the numeric table.
    alphabet = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz'
    assert len(d['full_table']) == d['states']
    assert all(len(row) == d['symbols'] for row in d['full_table'])
    assert sum(c is not None for row in d['full_table'] for c in row) == d['defined_instructions']
    rows = [''.join('---' if c is None else f'{c[0]:X}{c[1]}{alphabet[c[2]]}' for c in row)
            for row in d['full_table']]
    assert '_'.join(rows) == d['bbi_table']
    check_lean_rows(d, package_root / d['lean_file'])
    core = named_rules(d, d['core_slots'])
    aux = named_rules(d, d['aux_slots'])
    assert core == core_rules() and aux == printer((hgt - 1) // 2)
    after_boot = core | aux
    all_rules = after_boot | named_rules(d, d['boot_slots'])
    assert len(all_rules) == d['defined_instructions'] and ('NEXT', '.') not in all_rules
    assert hgt <= m <= k - hgt + 1 and m == hgt + 2

    tape = {}
    q, pos = 'P1_HEAL', 0
    for _ in range(p['boot_step']):
        q, pos = tick(all_rules, tape, q, pos)
        assert tape
    assert q == 'NEXT'
    assert tape == {pos + i: a for i, a in enumerate(encode([k] * hgt + [0] * k))}

    # Deliberately small probes distinguish t-1, t, t+1, empty sources,
    # different d, an exact final tail delimiter and a nonempty untouched suffix.
    passed = 0
    for tip in (1, 2, 3):
        for delta in (-1, 0, 1):
            vals = [m + tip - 1 - i + delta for i in range(tip)]
            for tail in (vals, vals + [0, 1], [0] * tip):
                out = [tail[i] + tip * (tail[i] >= m + tip - 1 - i) for i in range(tip)] + tail
                tape = dict(enumerate(encode([tip, *tail])))
                q, pos = 'NEXT', 0
                for steps in range(100_000):
                    q, pos = tick(after_boot, tape, q, pos)
                    if q == 'NEXT' and (not tape or tape.get(pos) == '1'):
                        break
                else:
                    raise AssertionError('small cut failed to reach its boundary')
                while out and out[0] == 0:
                    out.pop(0)
                assert tape == {pos + i: a for i, a in enumerate(encode(out))}
                passed += 1
    image = ([0, 1, 9, 10, 11, 12, 13, 14, 15, 18] if hgt == 9 else
             [0, 1, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22])
    edges = check_cover(hgt, k, m, p['cover_x'], p['cover_cut'], image)
    print(f"{d['name']}: {len(core)} core + {len(aux)} printer arms, blank launch {p['boot_step']}, "
          f"{passed} selected small cuts including equality and final null suffix, "
          f"{edges} ancestor edges at cut {p['cover_cut']}")


EXPECTED_THEOREMS = (
    'exact_instruction_count', 'canonical_1RB', 'halt_slot_undefined',
    'strict_tnf_prefix_400', 'slot_partition_disjoint', 'core_rules_exact',
    'blank_boot_exact_no_blanking', 'core_cut_bonus_and_threshold_edge_no_boot',
    'core_terminating_seed_to_last_S_no_boot_no_blanking', 'clean_blank_halt_all_n',
)


def run_lean(data, root):
    lean = os.environ.get('LEAN', 'lean')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if not version.startswith('Lean (version 4.36.0,'):
        raise ValueError(f'Expected Lean 4.36.0, found {version}')
    for row in data:
        src = root / row['lean_file']
        stdout = subprocess.check_output([lean, '-M', '3072', '-j1', '-DwarningAsError=true', str(src)], text=True)
        found = set()
        for line in stdout.splitlines():
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line.strip())
            if m is None:
                continue
            theorem, axioms = m.groups()
            structural = set(EXPECTED_THEOREMS[-4:])
            allowed = {'propext', 'Quot.sound', 'Classical.choice'} if theorem.rsplit('.', 1)[-1] in structural else set()
            actual = set(axioms.split(', ')) if axioms else set()
            assert actual <= allowed, (theorem, actual)
            found.add(theorem)
        required = {f'{src.stem}.{t}' for t in EXPECTED_THEOREMS}
        assert required <= found, (src.name, required - found)
        print(f'{src.name}: {len(required)} theorem axiom reports checked')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='Also compile both certificates with Lean 4.36.0')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    data = json.loads((root / 'champions.json').read_text())
    assert [(d['defined_instructions'], d['lean_file']) for d in data] == [
        (95, 'BBi95_BM4_x6.lean'), (96, 'BBi96_BM4_x8.lean')]
    for row in data:
        check(row, root)
    if args.lean:
        run_lean(data, root)
