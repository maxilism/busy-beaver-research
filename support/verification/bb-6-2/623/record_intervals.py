"""Finite checks for At most one halting test per record in BB(6) #623.
Copyright 2026 maxilism. SPDX-License-Identifier: CC-BY-4.0
Run with Python 3. The literal evaluator follows the published evalA/drainB map.
Source: Dos Santos et al., google-deepmind/cryptids, commit 3647718b5df22e1a61462dec0376bd204526285a,
BusyBeaver/BB6/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean.
"""


def evaluate(budget, index, height):
    """The three outputs of evalA, or None for a halt."""
    while True:
        quotient, digit = divmod(index, 3)
        if digit == 2:
            return budget + 1, quotient, height
        if budget == 0:
            return (0, quotient, height) if digit == 1 else None
        budget -= 1
        if digit == 0:
            return budget, quotient, height + 2
        index = quotient
        height += 2 * quotient + 3


def drain(budget, block, height):
    while block > 0:
        result = evaluate(budget, block - 1, height + 2 * block + 3)
        if result is None:
            return None
        budget, next_block, height = result
        assert next_block < block
        block = next_block
    return budget, height


def literal(point):
    """Original branch order, retaining the separate even seam and evalA launch."""
    a, d = point
    if a == 0:
        return drain(d + 1, 2, 2) if d % 2 else (d, 7)
    if d % 2 and a >= d + 5:
        return drain(a - d - 5, d + 3, 5)
    if d % 2 == 0 and a >= d + 3:
        return drain(a - d - 2, d + 2, 2)
    if a % 2:
        return None
    if a == d + 2:
        return drain(0, a, 2)
    if d % 2:
        return drain(d + 4 - a, a - 1, 3)
    result = evaluate(d + 1 - a, a, 2 * a + 5)
    return None if result is None else drain(*result)


def row(point):
    """Return the launch type, budget (or direct score), block and height offset."""
    a, d = point
    parity = d % 2
    if not a:
        return "direct", d, 0, 0
    if a >= d + 2 + 3 * parity:
        return "upper", a-d-2-3*parity, d+2+parity, 2+3*parity
    return "lower", d-a+1+3*parity, a+1-2*parity, 3*parity


def ordinary_output(point):
    """Evaluate a launch known to fund its whole word."""
    kind, budget, block, height = row(point)
    if kind == "direct":
        return (budget-1, 14) if budget % 2 else (budget, 7)
    height += 3 * block
    while block:
        digit = (3, 1, -1)[block % 3]
        block = (block-digit) // 3
        if digit == 3:
            budget += 1
        else:
            assert budget > 0
            budget -= 1
            height += 4 if digit == 1 else 2
    return budget, height


def threshold(score):
    n = 4 * score + 2
    length = 0
    while n:
        n //= 3
        length += 1
    return length


def candidate(record):
    score = row(record)[1]
    limit = threshold(score)
    point = ordinary_output(record)
    while True:
        kind, budget, _, _ = row(point)
        if kind != "upper":
            return point if kind == "lower" and budget <= limit else None
        if budget <= limit:
            return point
        point = ordinary_output(point)


def compare(record):
    """Count *all* small entrances by literal execution to the next record or halt."""
    score = row(record)[1]
    assert row(record)[0] != "upper" and score >= 323
    limit = threshold(score)
    predicted = candidate(record)
    point = literal(record)
    assert point == ordinary_output(record)
    small = []
    while True:
        kind, budget, _, _ = row(point)
        if kind != "upper" and budget > score:
            break
        if kind != "direct" and budget <= limit:
            small.append(point)
        result = literal(point)
        if result is None:
            assert point == predicted
            point = None
            break
        assert 2*result[0]+result[1] > 2*point[0]+point[1]
        point = result
    assert small == ([] if predicted is None else [predicted])
    return point


def main():
    point = (0, 7)
    maximum = -1
    for i in range(10):
        kind, score, _, _ = row(point)
        if i == 9:
            assert point == (2, 321) and score == 323 > maximum
            record = point
        if kind != "upper":
            maximum = max(maximum, score)
        point = literal(point)
    assert point == (322, 10) and maximum == 323
    for _ in range(100):
        record = compare(record)
        assert record is not None
    print("Blank initialization and 100 successive record intervals verified.")

    assert literal((222, 221)) == (0, 676)
    assert candidate((0, 676)) == (464, 461)
    assert compare((0, 676)) is None
    for budget, expected in [(4678870, (3119304, 3119307)),
                             (14036838, (9357960, 9357955)),
                             (6340389, (4226986, 4226986)),
                             (6340391, (4226988, 4226986))]:
        record = (0, budget)
        assert candidate(record) == expected
        assert compare(record) is None
    print("Parented lower halt and all four ordinary halting row types verified.")

    assert 16 < 3**5 and 66**2 < 3**12
    assert 16*45**2 < 3**11 and 69**2 < 4*3**7
    assert all((2*d+6)**4 <= 3**(d+9) for d in range(4))
    print("Integer bounds used in the weight estimate verified.")


if __name__ == "__main__":
    main()
