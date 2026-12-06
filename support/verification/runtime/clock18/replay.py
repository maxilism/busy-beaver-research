"""Finite part of the 18-state roromachine14 upper-clock proof: literals, boots,
open-tape detours, and source accounting on the reconstructed published BB18_R4_5D.v.
Original work by maxilism, CC BY 4.0.
"""
import argparse
import hashlib
from pathlib import Path
import re

R45D_SHA256 = '3eae36b7cc27f63afc7155fe4cf160a76974e305432372fd9aa03e7f7bc269d1'
INDIVIDUAL_SHA256 = '4c1a1b2abbe1d73396a71f103fbb1bcf9a5aa9d3f617a505dd276a06d0ef06c4'
WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'


def pinned(p, digest):
    data = p.read_bytes()
    got = hashlib.sha256(data).hexdigest()
    assert got == digest, (p, got, digest)
    return data


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--r45d-v', type=Path, required=True, help='reconstructed BB18_R4_5D.v')
    parser.add_argument('--individual-v', type=Path, required=True, help='pinned BusyCoq verify/Individual.v')
    parser.add_argument('--champions', type=Path, required=True, help='pinned Champions rev. 12384 snapshot')
    args = parser.parse_args()

    s = pinned(args.r45d_v, R45D_SHA256).decode('utf-8')
    pinned(args.individual_v, INDIVIDUAL_SHA256)
    wiki = pinned(args.champions, WIKI_SHA256).decode('utf-8')
    header_doc = s.split('From ', 1)[0]
    states = 'ABCDEFGHIJKLMNOPQR'

    def get(name):
        block = s.split('Definition ' + name + ' : TM :=')[1].split('end.')[0].replace('New18.BB182.', '')
        t = {}
        for q, i, v, o, d, j in re.findall(r'\|\s*([A-R]),\s*([01])\s*=>\s*(None|Some\s*\(([01]),\s*TM\.([LR]),\s*([A-R])\))', block):
            t[q, int(i)] = o + d + j if v != 'None' else '1RZ'
        assert len(t) == 36 and [k for k, v in t.items() if v == '1RZ'] == [('K', 0)], (name, len(t))
        literal = '_'.join(t[q, 0] + t[q, 1] for q in states)
        assert literal in header_doc, (name, literal)
        if name == 'BB18_roro':
            assert '{{TM|' + literal + '|halt}}' in wiki
        return t

    roro, aligned, canonical, twin = map(get, ['BB18_roro', 'tm_R18', 'tm', 'tm_0RB'])

    def action(tape, h, q, bit, t):
        w, d, j = t[q, bit]
        tape[h] = int(w)
        return h + (1 if d == 'R' else -1), j

    def boot(t, q, n, ds):
        tape, h = {}, 0
        for _ in range(n):
            h, q = action(tape, h, q, tape.get(h, 0), t)
        right = '00' + '1' * 11 + '0' + ''.join('1' * d + '0' for d in ds)
        assert q == 'G' and {i - h for i, v in tape.items() if v} == {i for i, v in enumerate(right) if v == '1'}

    boot(roro, 'A', 338, [2] * 4 + [0, 1, 0, 2])
    boot(aligned, 'E', 969, [2] * 12 + [1, 2])

    for p, t in [('MOHIABCGFJKLNPQRDE', canonical), ('MOIABCDHGJKLNPQREF', twin)]:
        assert sorted(p) == list(states)
        m = dict(zip(states, p))
        for (q, i), (w, d, j) in aligned.items():
            assert t[m[q], i] == (w + ('L' if d == 'R' else 'R') + m[j] if j != 'Z' else '1RZ')
    assert aligned['D', 0] == '0LE'

    def detour(q, left, right, n, j, newleft, newright):
        def cells(l, r, h):
            return {i + h - len(l): int(v) for i, v in enumerate(l[::-1] + r)}
        tape = cells(left, right, 0)
        h = 0
        for _ in range(n):
            h, q = action(tape, h, q, tape[h], roro)
        assert q == j and tape == cells(newleft, newright, h)

    detour('B', '00', '01', 1, 'C', '100', '1')
    for x in '01':
        detour('F', x, '11', 1, 'E', '', x + '11')
    detour('G', '0', '00', 1, 'H', '10', '0')
    detour('P', '1', '0', 1, 'A', '', '10')
    detour('O', '0110', '0', 6, 'E', '', '01110')
    print('Literals, mirrors, two boots and five open-context detours: OK')

    scans = 'walkC walkR walkM walkE pairMA pairEF triMA triEF triNOP triJKL'.split()
    fixed = {
        **dict.fromkeys('C_step_01 C_step_00 C_step_1_0 C_step_1_unfold G0_to_SWC SWC_pass M_close G1_R5'.split(), ''),
        'G0_H_B1': 'G0_to_SWC',
        'G0_exit': 'G0_to_SWC SWC_pass_iter',
        'G0_push': 'G0_to_SWC SWC_pass_iter',
        'G0_H_3k': 'G0_H_B1 C_step_101_iter C_step_00',
        'G0_H_3k1': 'G0_H_B1 C_step_101_iter C_step_1 C_step_00',
        'G0_H_3k2': 'G0_H_B1',
        'G1_mod0': 'M_close',
        'G1_R3': 'G1_mod0',
        'G1_R4': 'G1_mod0',
    }

    def body(name):
        return s.split('Lemma ' + name + ' :', 1)[1].split('Proof.', 1)[1].split('Qed.', 1)[0]

    maxima = [0] * 3
    for name, expected in fixed.items():
        text = body(name)
        calls = re.findall(r'\bfollow \((\w+)', text)
        assert [x for x in calls if x not in scans] == expected.split(), name
        assert 'induction' not in text and 'execute' not in text
        counts = [
            len(re.findall(r'\bexecM\b', text)),
            sum(int(n or 1) for n in re.findall(r'(?:do (\d+) )?\bstepM\b', text)) + text.count('apply HG0_const'),
            sum(x in scans for x in calls),
        ]
        maxima = list(map(max, zip(maxima, counts)))
    assert max(maxima) <= 16
    print('Fixed bodies: maxima (#execM, #explicit atoms, #scan calls) =', maxima)
    assert 'Ltac execM := simpl_tape; execM_n 96%nat.' in s
    assert re.findall(r'apply (?:\(Roro_|Roro_)(\w+)', body('run_BB18_roro_gen')) == [
        'G0_Uc', 'G0_exit', 'G1_R3', 'G0_Uc', 'G0_U', 'G0_exit', 'G1_R4', 'G0_Uc', 'G0_U', 'G0_exit', 'G1_R5',
    ]
    print('Stage schedule: OK')


if __name__ == '__main__':
    main()
