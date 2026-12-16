"""Replay the 70 physical windows and match the raw specification.

The E/F/B subtree parser adapts eight hzyhhzy BB20 instructions. README.md
gives the upstream revision, the reflection and the two stack encodings.
"""
import hashlib
import json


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
