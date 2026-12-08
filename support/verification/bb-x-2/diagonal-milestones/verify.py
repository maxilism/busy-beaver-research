"""Verify the source-derived input, every receiver window and the blank-tape handoff."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from machine import replay
from syntax import check_recursion_equation, derive_tape

EXPECTED = {
    'COC-382': '7f8166762b0b4409d3d7565b2f5efdbe8b9ab908a3badbfb5b2dd98dc308f921',
    'COC-384': '20c3833d999bb120996da3391a35e6be4c17a8e5477329febfe0bc3a91e87650',
    'Z2-314': '76d0ef922e3d2f0aec40e81998bd08953e15c8eb8aa8d175ce2bce875e641fab',
    'Z2-317': 'bda8d48bd52ee4cdb251484661d12d54b9384aaee2ea631c9364dcd0b1bd6b48',
}


def load(name):
    return json.loads((ROOT / name).read_text())


def digest(text):
    return hashlib.sha256(text.encode('ascii')).hexdigest()


def table_hash(rows):
    return digest(json.dumps(rows, separators=(',', ':')))


def check_receiver(receiver):
    table = receiver['full_table']
    assert len(table) == 51
    assert table_hash(table) == '480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a'
    cmap = receiver['code_map']
    ports = receiver['ports']
    assert ports['D0:0'] == 6
    assert len(receiver['windows']) == 70
    symbols = {'.': '0', '0': '1', '1': '2', '#': '3'}
    assert cmap == {'0': '00', '1': '10', '2': '11', '3': '01'}
    aliases = receiver['raw_v8_merge_map']
    windows = {}
    for w in receiver['windows']:
        window_key = (w['start'].split(':')[0], w['tape'])
        end = 'HALT' if w['out'] == 'halt' else w['end'].split(':')[0]
        direction = {'halt': 'Z', 'left': 'L', 'right': 'R'}[w['out']]
        windows[window_key] = (w['writes'], direction, end)
        bits = [int(b) for ch in w['tape'] for b in cmap[ch]]
        head = 2 * w['head'] + (w['entry'] != 'left')
        state = ports[w['start']]
        for _ in range(w['within']):
            assert 0 <= head < len(bits)
            write, move, state = table[state][bits[head]]
            bits[head] = write
            head += 1 if move == 'R' else -1
            if state == 'Z' or not 0 <= head < len(bits):
                break
        else:
            raise ValueError('receiver window timed out')
        assert ''.join(map(str, bits)) == ''.join(cmap[ch] for ch in w['writes'])
        if w['out'] == 'halt':
            assert state == 'Z'
        else:
            assert state == ports[w['end']]
            assert (head == -1) if w['out'] == 'left' else (head == len(bits))
    images = {}
    assert receiver['raw_v8_start'] == 'D0' and len(receiver['raw_v8_rules']) == 74
    for key, (out, move, dest) in receiver['raw_v8_rules'].items():
        state, symbol = key.split()
        wkey = (aliases.get(state, state), symbols[symbol])
        value = (symbols[out], 'Z' if dest == 'HALT' else move, aliases.get(dest, dest))
        assert windows[wkey] == value
        images[wkey] = value
    assert len(windows) == 70 and images == windows


def verify(record, programs, receiver):
    name = record['name']
    rows = record['full_table']
    assert len(rows) == record['states'] and rows[0][0] == [1, 'R', 1]
    assert table_hash(rows) == record['table_sha256'] == EXPECTED[name]
    offset = len(rows) - 51
    for q, row in enumerate(receiver['full_table']):
        for b, (write, move, dest) in enumerate(row):
            assert rows[q + offset][b] == [write, move, 'Z' if dest == 'Z' else offset + dest]
    table = []
    for row in rows:
        assert len(row) == 2
        pair = []
        for write, move, dest in row:
            assert type(write) is int and write in {0, 1} and move in {'L', 'R'}
            assert dest == 'Z' or (type(dest) is int and 0 <= dest < len(rows))
            pair.append((write, 1 if move == 'R' else -1, -1 if dest == 'Z' else dest))
        table.append(pair)
    family = record['family']
    _, bits = derive_tape(family, record['driver'], programs[family], load(family + '-source.json'))
    assert digest(bits) == record['physical_bits_sha256']
    limit = record['handoff_steps']
    level = 11
    width = 1 << level
    state, steps, head, tape = replay(table, {-1, *range(offset, len(rows))}, limit, level)
    assert state == record['handoff_state'] == offset + 6
    assert steps == limit and head == record['handoff_head']
    expected = {}
    for i, bit in enumerate(bits, head):
        if bit == '1':
            block, cell = divmod(i, width)
            expected[block] = expected.get(block, 0) | (1 << cell)
    assert tape == expected, 'handoff tape or exterior differs'
    print(f'{name}: {steps:,} moves, q{state}, head {head:,}, {len(bits):,} physical bits')


def main():
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', choices=EXPECTED)
    args = parser.parse_args()
    receiver = load('receiver.json')
    check_receiver(receiver)
    records = load('champions.json')
    assert len(records) == len(EXPECTED) and {r['name'] for r in records} == EXPECTED.keys()
    programs = load('certificates.json')
    if not args.only or args.only.startswith('Z2'):
        check_recursion_equation(load('z2-source.json'))
    for record in records:
        if not args.only or record['name'] == args.only:
            verify(record, programs, receiver)


if __name__ == '__main__':
    main()
