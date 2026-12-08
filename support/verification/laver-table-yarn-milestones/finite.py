# maxilism | CC BY 4.0
"""Finite forward-table calculations used in the detector comparison."""


def periods(order):
    width = 1 << order
    rows = {width: list(range(1, width + 1))}
    for left in range(width - 1, 0, -1):
        row = [left + 1]
        while row[-1] != width:
            higher = rows[row[-1]]
            entry = higher[left % len(higher)]
            assert entry > row[-1]
            row.append(entry)
        assert len(row) & (len(row) - 1) == 0
        rows[left] = row
    return rows


def main():
    if not __debug__:
        raise ValueError('run with assertions enabled')
    tables = [periods(z) for z in range(10)]
    first = [next(z for z, rows in enumerate(tables) if len(rows[1]) == 2**p)
             for p in range(1, 5)]
    assert first == [2, 3, 5, 9]
    print('First orders for periods 2, 4, 8, 16:', first)
    for i, y, final_order, expected in ((1, 2, 5, [0, 0, 0, 16]), (2, 3, 7, [0, 0, 0, 0, 64])):
        residues = []
        for z in range(y, final_order + 1):
            table = tables[z]
            row = 1
            for _ in range(i - 1):
                row = table[1][(row - 1) % len(table[1])]
            period = table[row]
            residues.append(period[(2**y - 1) % len(period)] % (2**z))
        assert residues == expected
        print(f'Round {i}, orders {y} to {final_order}:', residues)


if __name__ == '__main__':
    main()
