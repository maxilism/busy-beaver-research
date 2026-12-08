# © 2026 maxilism. CC BY 4.0.
"""Compare literal blank-start execution with recorded complete physical tapes."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CHECKPOINTS_SHA256 = '31bf2481572646bf6a8e382cc7664389e4c0ae86bb448c610623d922f9a19eaa'
TABLES = {
    88: (2, 'a5b752637e37b4217a1437012ebbcbd1c75a6e0c98c3b10aa3fb77661599531e'),
    48: (3, 'b456ff5a3a8e715a3fb8cb3750e28a89fbd38b4ad9c5296288b2bc0e2e3ad516'),
    38: (4, 'd67c11e27b461ddbe004afc2c9e0af8b143fa2215759caab4d753b26e379d439'),
    149: (2, 'fd6e365ad50f17f52acaecab8d4c66e2d16143b5a16499bf060a33aba01de907'),
}


def pinned_bytes(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'Unexpected SHA-256 for {path.name}')
    return data


def tape_hash(spans):
    """FNV-1a over the nonzero cells in increasing coordinate order.

    Each cell contributes eight little-endian bytes representing
    (8 * coordinate + symbol) modulo 2**64.
    """
    mask = 2**64 - 1
    digest = 14695981039346656037
    for left, right, color in spans:
        for pos in range(left, right + 1):
            encoded = ((pos << 3) | color) & mask
            for byte in encoded.to_bytes(8, 'little'):
                digest = ((digest ^ byte) * 1099511628211) & mask
    return f'{digest:016x}'


def replay(executable, states, stops):
    colors, expected_digest = TABLES[states]
    path = ROOT / f'{states}.txt'
    pinned_bytes(path, expected_digest)
    times = ''.join(f'{row[0]}\n' for row in stops)
    output = subprocess.check_output([executable, str(states), str(colors), path],
                                     input=times, text=True)
    for expected, line in zip(stops, output.splitlines(), strict=True):
        steps, q, head, digest, spans = expected
        cells = line.split()
        observed = [list(map(int, word.split(':'))) for word in cells[3:]]
        if list(map(int, cells[:3])) != [steps, q, head] or observed != spans:
            raise ValueError(f'{states} states: checkpoint mismatch at move {steps}')
        if tape_hash(observed) != digest:
            raise ValueError(f'{states} states: unexpected tape hash at move {steps}')
    steps, q, head, _, spans = stops[-1]
    ones = sum(right - left + 1 for left, right, color in spans if color == 1)
    print(f'{states} states: {len(stops)} full tapes, {steps:,} moves, '
          f'state {q}, head {head:,}, {ones:,} ones.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true',
                        help='check all recorded stops through move 110,000')
    parser.add_argument('states', nargs='*', type=int, help='state counts to replay')
    args = parser.parse_args()
    sizes = args.states or list(TABLES)
    if any(n not in TABLES for n in sizes):
        parser.error('choose among 88, 48, 38 and 149')
    checkpoints = json.loads(pinned_bytes(ROOT / 'checkpoints.json', CHECKPOINTS_SHA256))
    with tempfile.TemporaryDirectory() as scratch:
        executable = Path(scratch) / 'replay'
        subprocess.run(['cc', '-std=c99', '-O3', '-Wall', '-Wextra', '-Werror',
                        ROOT / 'replay.c', '-o', executable], check=True)
        for n in sizes:
            stops = checkpoints[str(n)]
            if args.quick:
                stops = [row for row in stops if row[0] <= 110_000]
            replay(executable, n, stops)


if __name__ == '__main__':
    main()
