"""Finite, offline checks of the row-17, column-32 Laver machine."""
from hashlib import sha256
from pathlib import Path
import re

CANDIDATE = "547183fd7a90a7bc683c7fe94a056221d78282f7b321f0db8d63a9f6c1d733d8"
TNF = "77d469aeea4e2065027bebb683d102dcab7c75ef8d6aa97c06e6c01dcf7140b1"
PUBLISHED = "247787da52474e0a9242085de39623b4718eb5a92de29ea80da0bb8f607cd7ba"


def read_table():
    data = Path(__file__).with_name("transitions.txt").read_bytes()
    assert sha256(data).hexdigest() == CANDIDATE
    rows = [None]
    for number, line in enumerate(data.decode("ascii").splitlines(), 1):
        name, *arms = line.split()
        assert int(name) == number and len(arms) == 2
        pair = []
        for arm in arms:
            m = re.fullmatch(r"([01])([RL])(0|[1-9][0-9]*)", arm)
            assert m and 0 <= int(m[3]) <= 33
            pair.append((int(m[1]), m[2], int(m[3])))
        rows.append(pair)
    assert len(rows) == 34 and rows[1][0] == (1, "L", 30)
    assert [(s, b) for s in range(1, 34) for b in (0, 1) if rows[s][b][2] == 0] == [
        (22, 0), (32, 0), (33, 0)
    ]
    canonical = Path(__file__).with_name("machine.tm").read_bytes()
    assert sha256(canonical).hexdigest() == TNF
    encoded_rows = []
    for row in rows[1:]:
        encoded = []
        for ink, move, dest in row:
            label = "Z" if dest == 0 else f"[{dest - 1}]"
            encoded.append(f"{ink}{move}{label}")
        encoded_rows.append("".join(encoded))
    assert canonical == ("_".join(encoded_rows) + "\n").encode("ascii")
    return rows


def check_inherited_arms(rows):
    def swap(s):
        return {1: 29, 29: 1}.get(s, s)
    published_changes = {(1, 0): (1, "R", 3), (25, 0): (1, "L", 21)}
    lines = []
    for s in range(1, 27):
        fields = [str(s)]
        for bit, (ink, move, dest) in enumerate(rows[swap(s)]):
            arm = (ink, move, swap(dest))
            if (s, bit) in published_changes:
                assert arm == (1, "R", 27)
                arm = published_changes[s, bit]
            fields.append("".join(map(str, arm)))
        lines.append(" ".join(fields))
    data = ("\n".join(lines) + "\n").encode("ascii")
    assert sha256(data).hexdigest() == PUBLISHED


class Simulation:
    def __init__(self, rows, state=1, head=0, ones=()):
        self.rows = rows
        self.state = state
        self.head = head
        self.ones = set(ones)
        self.moves = 0

    def step(self):
        assert self.state
        ink, move, self.state = self.rows[self.state][self.head in self.ones]
        if ink:
            self.ones.add(self.head)
        else:
            self.ones.discard(self.head)
        self.head += 1 if move == "R" else -1
        self.moves += 1

    def advance_to(self, count):
        for _ in range(count - self.moves):
            self.step()


def separated_runs(left, sizes, gap=1):
    ones = set()
    for size in sizes:
        ones.update(range(left, left + size))
        left += size + gap
    return ones


def root_cells(width, head, pending=0):
    # The left block, the right operand, pending copies of p, and the spare.
    sizes = [width - 16, width - 32 + pending] + [width - 17] * pending + [width - 16]
    return separated_runs(head - (width - 16), sizes)


def check_replay(table):
    run = Simulation(table)
    for width, moves in [(64, 12184), (128, 87544)]:
        run.advance_to(moves)
        assert run.state == 3 and run.ones == root_cells(width, run.head)
        print(f"blank tape: width {width}, move {moves}, head {run.head}, {len(run.ones)} ones")

    nested = Simulation(table, 3, 0, root_cells(128, 0))
    nested.advance_to(885856)
    assert nested.state == 3 and nested.ones == root_cells(128, nested.head, pending=16)
    print("width 128: all 16 saved operands and the spare match at move 885856")

    for width in (64, 128, 256, 512):
        x, spare = width // 2, width - 16
        run = Simulation(table, 18, 0, separated_runs(0, [x, spare]))
        while run.state and run.moves < 1_000_000:
            if run.state == 22 and run.head not in run.ones:
                assert run.head == x + spare + 2
                assert run.ones == separated_runs(0, [x + 1, width - 33], gap=17)
                break
            run.step()
        assert run.state == 22 and run.head not in run.ones
        run.step()
        assert run.state == 0 and len(run.ones) == 3 * width // 2 - 32
        print(f"injected positive root: width {width}, {len(run.ones)} terminal ones")


def check_small_periods():
    # Positive representatives are 1..width. The last row acts as an identity.
    for width, period in [(32, 4), (64, 8), (128, 8)]:
        rows = [None] * (width + 1)
        rows[width] = list(range(width + 1))
        for a in range(width - 1, 0, -1):
            row = [None, a + 1]
            for _ in range(2, width + 1):
                row.append(rows[row[-1]][a + 1])
            rows[a] = row
        assert rows[17].index(width) == period and rows[17][32] == width
    print("row 17 periods: 4, 8, 8 at widths 32, 64, 128")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    machine = read_table()
    check_inherited_arms(machine)
    print("33-state table and reconstructed 26-state comparator match their pinned SHA-256 digests")
    check_replay(machine)
    check_small_periods()
