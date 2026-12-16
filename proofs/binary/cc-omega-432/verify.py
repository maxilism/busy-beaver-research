"""Verify the exact CCω-432 source, table construction and first evaluator entry."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from embedding import run as check_embedding
from machine import replay
from program import source_tape
from receiver import check_receiver, table_hash
from writer import rebuild


def load(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))


def check_entry(rows, bits):
    table = [[(write, 1 if move == 'R' else -1, -1 if dest == 'Z' else dest)
              for write, move, dest in row] for row in rows]
    level = 11
    limit = 24666266408
    q, steps, head, tape = replay(table, {-1, *range(381, 432)}, limit, level)
    assert (q, steps, head) == (387, limit, -221982)
    expected = {}
    for i, bit in enumerate(bits, head):
        if bit == '1':
            block, cell = divmod(i, 1 << level)
            expected[block] = expected.get(block, 0) | (1 << cell)
    assert tape == expected, 'handoff tape or blank exterior differs'
    print(f'First evaluator entry at q{q}, head {head:,}, after {steps:,} moves.')


def main():
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit-word', type=Path, metavar='FILE',
                        help='write the reconstructed logical handoff word as one ASCII line')
    args = parser.parse_args()
    check_embedding()
    word, bits = source_tape(load('worker-source.json'), (ROOT / 'worker.v01a0').read_text().strip(),
                             (ROOT / 'sixteen.blc').read_text().strip(), load('operators.json'))
    receiver = load('receiver.json')
    check_receiver(receiver)
    built = rebuild(load('writer.json'), word, receiver['full_table'])
    assert len(built) == 432 and built[0][0] == [1, 'R', 1]
    assert table_hash(built) == '018df148af77cd13354495a8e6e4b71aaa027ba832fa6d6fb990730c6a488290'
    assert built == load('table.json'), 'reconstructed table differs from the archive'
    print(f'Rebuilt all {len(built)} states from the grammar and evaluator. Source yields {len(word):,} symbols.')
    check_entry(built, bits)
    if args.emit_word:
        args.emit_word.write_text(word + '\n', encoding='ascii')


if __name__ == '__main__':
    main()
