# Copyright 2026 maxilism
# SPDX-License-Identifier: CC-BY-4.0

"""Two unbounded binary half-tapes. At every step right bit zero is scanned."""
from dataclasses import dataclass
import re

M3 = "1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB"
SIX = "1LH0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB_0LB1RG"
M8 = "1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LH0LC_1RG1LD_0RG0RF_1RG---"
OLD = "1RB0RA_1LC1LF_1RD0LB_1RA1LE_1RZ0LC_1RG1LD_1LC0RH_1RG1LF"
C04 = "1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LH0LC_0RG1LD_0LH1LH_1RI---_0RI0RF"
U, V, K, D, T = "01", "11", "011", "01010101", "1111"


def parse(code):
    rows = code.split("_")
    states = "ABCDEFGHIJKLMNOPQRSTUVWXY"[:len(rows)]
    assert len(states) == len(rows)
    table = {}
    for state, row in zip(states, rows):
        assert len(row) == 6
        for read, slot in enumerate((row[:3], row[3:])):
            if slot == "---":
                table[state, read] = None
            else:
                assert re.fullmatch(f"[01][LR][{states}Z]", slot), slot
                table[state, read] = (int(slot[0]), slot[1], slot[2])
    return table


@dataclass
class Tape:
    q: str = "A"
    h: int = 0
    left: int = 0
    right: int = 0

    @classmethod
    def from_marks(cls, q, h, marks):
        marks = set(marks)
        return cls(q, h, sum(1 << (h - 1 - x) for x in marks if x < h),
                   sum(1 << (x - h) for x in marks if x >= h))

    @classmethod
    def word(cls, q, left, before, after=""):
        return cls.from_marks(q, left + len(before),
                              [left+i for i, bit in enumerate(before+after) if bit == "1"])

    def clone(self):
        return Tape(self.q, self.h, self.left, self.right)

    def step(self, table):
        action = table[self.q, self.right & 1]
        if action is None:
            raise ValueError(f"undefined slot at {self.q}{self.right & 1}")
        bit, direction, self.q = action
        if direction == "R":
            self.left = self.left * 2 + bit
            self.right >>= 1
            self.h += 1
        else:
            self.right = ((self.right >> 1) << 2) + 2*bit + (self.left & 1)
            self.left >>= 1
            self.h -= 1

    def run(self, table, n):
        for _ in range(n):
            self.step(table)
        return self

    def marks(self):
        return ({self.h - 1 - i for i in range(self.left.bit_length()) if self.left >> i & 1}
                | {self.h + i for i in range(self.right.bit_length()) if self.right >> i & 1})

    def ones(self):
        return self.left.bit_count() + self.right.bit_count()


def seed(p, k, head):
    w = V+U+D*p+T*k+V+K
    return Tape.word("F", head-len(w), w)
