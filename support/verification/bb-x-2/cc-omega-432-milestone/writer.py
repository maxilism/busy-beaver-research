"""Construct the binary tape writer for the supplied straight-line grammar."""


def rebuild(grammar, expected, receiver):
    root, rules = grammar
    expansions = ['0', '1']
    left_depth = [0, 0]
    for index, (left, right) in enumerate(rules, 2):
        assert 0 <= left < index and 0 <= right < index
        expansions.append(expansions[left] + expansions[right])
        left_depth.append(left_depth[left] + 1)
    assert len(rules) == 345 and root == len(rules) + 1
    assert expansions[root][::-1] == expected
    depth = max(left_depth)
    assert depth == 8
    first = int(expected[0])
    # Assign physical state numbers at first mention in the construction.
    ids = {}
    arms = {}

    def add(src, read, write, direction, dest):
        ids.setdefault(src, len(ids))
        if dest != 'EXT':
            ids.setdefault(dest, len(ids))
        assert (src, read) not in arms
        arms[src, read] = (write, direction, dest)

    add('INIT', 0, 1, 'R', f'N_{root}')
    for node, (left, right) in enumerate(rules, 2):
        state = f'N_{node}'
        if left < 2:
            add(state, 0, 1, 'L', f'Z0_{left}')
        else:
            add(state, 0, 0, 'R', f'N_{left}')
        if right < 2:
            add(state, 1, 0, 'L', f'INC_{right}')
        else:
            add(state, 1, 1, 'R', f'N_{right}')

    for bit in (0, 1):
        add(f'INC_{bit}', 1, 0, 'L', f'INC_{bit}')
        add(f'INC_{bit}', 0, 1, 'L', f'Z0_{bit}')
        for j in range(depth):
            add(f'Z{j}_{bit}', 1, 1, 'L', f'Z0_{bit}')
            add(f'Z{j}_{bit}', 0, 0, 'L', f'Z{j + 1}_{bit}')
        add(f'Z{depth}_{bit}', 0, 0, 'L', f'SL_G_{bit}')
        if bit == first:
            add(f'Z{depth}_{bit}', 1, 1, 'R', 'FIN_ER')
        for read in (0, 1):
            add(f'SL_G_{bit}', read, 1, 'L', f'SL_LSB_{bit}')
        for read in (0, 1):
            add(f'SL_LSB_{bit}', read, read, 'L', f'SL_MSB_{bit}')
        add(f'SL_MSB_{bit}', 1, 1, 'L', f'SL_LSB_{bit}')
        add(f'SL_MSB_{bit}', 0, 1, 'R', 'W_LSB1' if bit else 'SR_LSB')

    add('W_LSB1', 0, 1, 'R', 'SR_MSB')
    for read in (0, 1):
        add('SR_LSB', read, read, 'R', 'SR_MSB')
    add('SR_MSB', 1, 1, 'R', 'SR_LSB')
    add('SR_MSB', 0, 0, 'R', 'SR_GAP')
    add('SR_GAP', 0, 0, 'R', 'SR_GAP')
    add('SR_GAP', 1, 1, 'R', f'N_{root}')
    add('FIN_ER', 0, 0, 'R', 'FIN_ER')
    add('FIN_ER', 1, 0, 'L', 'FIN_BG')
    add('FIN_BG', 0, 0, 'L', 'FIN_BG')
    add('FIN_BG', 1, 0, 'L', 'FIN_LSB')
    for read in (0, 1):
        add('FIN_LSB', read, read, 'L', 'FIN_MSB')
    add('FIN_MSB', 1, 1, 'L', 'FIN_LSB')
    assert first == 0
    add('FIN_MSB', 0, 1, 'L', 'FIN_BACK')
    add('FIN_BACK', 0, 0, 'R', 'EXT')

    writer_states = len(ids)
    assert writer_states == 381 and ids['INIT'] == 0 and ids[f'N_{root}'] == 1
    rows = [[[0, 'R', 'Z'], [0, 'R', 'Z']] for _ in ids]
    for (src, read), (write, direction, dest) in arms.items():
        target = writer_states + 6 if dest == 'EXT' else ids[dest]
        rows[ids[src]][read] = [write, direction, target]
    for row in receiver:
        rows.append([[write, direction, dest if dest == 'Z' else writer_states + dest]
                     for write, direction, dest in row])
    return rows
