"""Audit direct primitive K1 edges in a freshly compiled BB14_M14_fw3x4 derivation.
The path-composition argument is in bb12-14/NOTE.md. Never print or store proof bodies.
Original work: maxilism, CC BY 4.0.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

M14_SHA256 = 'dcc4514cf5a7516804434a43f9bca6dbb9fbefa45c30133da04db385edc1d1f1'


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--busycoq-dir', type=Path, required=True, help='freshly built BusyCoq directory')
    parser.add_argument('--bb14-dir', type=Path, required=True, help='freshly built BB14 directory containing BB14_M14_fw3x4.{v,vo}')
    parser.add_argument('--coqtop', default='coqtop', help='coqtop 8.20.1 executable')
    args = parser.parse_args()

    stem = 'BB14_M14_fw3x4'
    text = (args.bb14_dir / (stem + '.v')).read_bytes()
    assert hashlib.sha256(text).hexdigest() == M14_SHA256
    assert (args.bb14_dir / (stem + '.vo')).is_file(), 'BB14_M14_fw3x4.vo must be freshly built first'

    lems = re.findall(r'^Lemma (\w+)\s*:(.*?)(?=\bProof\.)', text.decode().split('Lemma run_to_end')[0], re.S | re.M)
    names = [n for n, stmt in lems if '-->' in stmt and n != 'Boot_240'] + ['run_to_end']
    assert 'cr_LN_11_01' in names
    heavy = {'Boot_0011_to_Loop1': 1, 'Trans1_empty_even': 1, 'Trans2_011_reload': 2, 'Trans3_0100011_reload': 2}
    children = {
        'Boot_to_Loop1': ['Boot_240', 'Boot_0011_to_Loop1'],
        'Trans1_exec': ['Trans1_empty_even'],
        'Trans2_exec': ['Trans2_011_reload'],
        'Trans3_exec': ['Trans3_0100011_reload'],
        'run_to_end': ['Boot_to_Loop1', 'Trans1_exec', 'Trans2_exec', 'Trans3_exec'],
    }
    colored = set(heavy) | set(children) | {'Boot_240'}
    for i in range(0, len(names), 8):
        batch = names[i:i + 8]
        stmt = 'From BB8 Require Import BB14_M14_fw3x4. Set Printing Width 1000000. Set Printing Depth 1000000. Set Printing Implicit.\n'
        out = subprocess.run(
            [args.coqtop, '-q', '-quiet', '-Q', str(args.busycoq_dir), 'BusyCoq', '-Q', str(args.bb14_dir), 'BB8'],
            input=stmt + ''.join(f'Print {n}.\n' for n in batch),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=True,
        )
        assert 'Error:' not in out.stderr, out.stderr[-2000:]
        parts = re.split(r'(?m)^(' + '|'.join(batch) + r')\s*=\s*', out.stdout)
        assert parts[1::2] == batch
        for n, body in zip(parts[1::2], parts[2::2]):
            terms = re.findall(r'TM\.step_(?:left|right)\s+tm\s+BB142\.([A-N])\s+BB142\.([A-N])', body)
            assert len(terms) == len(re.findall(r'TM\.step_(?:left|right)\b', body))
            assert '...' not in body
            k = sum(q == 'K' for q, r in terms)
            assert k == heavy.get(n, 0), (n, k)
            assert all(r == 'L' for q, r in terms if q == 'K')
            links = [x for x in re.findall(r'\b\w+\b', body) if x in colored and x != n]
            assert sorted(links) == sorted(children.get(n, [])), (n, links)
            if k or links:
                print(n, 'direct K1:', k, 'colored subpaths:', links)
    print('checked', len(names), 'symbolic proof bodies; one boot K1 plus six bridge K1s')


if __name__ == '__main__':
    main()
