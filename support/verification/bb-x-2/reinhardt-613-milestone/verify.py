#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Self-contained, offline, read-only verifier for the 613-state choiceless
ZF(j) + Reinhardt binary Turing machine.

Requires only Python 3.10+ (standard library) and a local C99 compiler
(configured via CC, or auto-detected cc / gcc / clang).

Default invocation (`python3 -IB verify.py`) runs in ~2 seconds and verifies:
  1. Frozen source `reinhardt-4266.blc` (exact SHA-256, BLC parse, max_free == 0),
     embedded 961-symbol f3=0 parity reader (exact SHA-256 and 5-tree spine),
     `table.json` (file & compact-rows SHA-256, 613 = 562 + 51 structure, canonical
     writer BFS order, unique global halt (596, 0) -> 0LZ, 0 escapes, unique
     crossing (40, 1) -> 568, 613/613 reachable), and row-for-row `table.tm` match.
  2. Exact 102/102 Delta_2_EFB v8 c3 evaluator arms and 70/70 two-cell macro
     windows directly on `table[562:]`.
  3. Strict pure-beta (eta=False, Y & C661 opaque, zero fixed-point rewrites,
     with negative self-tests rejecting eta-equality and F F =_beta Y I),
     unused outer dummy binders, preorder P3 round-trip decode, and handoff
     tape SHA-256.
  4. Open-walk Scott demand lower bound (35 K + 32 S -> 597 moves/demand),
     poisoned-trap [TRAP_0..TRAP_3, H] trailer soundness across wrapped I,
     Scott_0..2, clock_0..2, and 500,000 live full-clock safe contractions
     (plus negative TRAP_4 control), and abstract contract() returns 0..150.
  5. Clean-room embedded C99 51-state literal 1-step evaluator checks (compiled
     in the system temp directory) on H, K H H, I H, and independently
     bracket-abstracted bare safe SKI->H Scott_0..2 (16,087,499 / 74,628,069 /
     224,431,043 moves to (596, 0) -> Z with final_ones = 0 and max_d1_loop = 1).
  6. Exact read-only equality against `verification.json`.

Optional flags:
  --replay           Also run the embedded C99 full-table blank-tape replay
                     through HANDOFF_D0 (2,892,906,725), Return #132
                     (7,919,678,407), and Return #150 (9,926,580,023).
  --replay-identity  Also run the embedded C99 evaluator replay on full-reader
                     wrapped I to (596, 0) -> Z (47,367,718,425 moves).
"""
from __future__ import annotations

import argparse
from collections import deque
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.setrecursionlimit(200000)

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent

SOURCE_HASH = "615e8b9cdecc3779ff70985b42f69c5a003183a00c3984ce03722491771669bd"
READER_HASH = "38af4b04af860499749dcce818c39a8a91cb374b17d4e1698fd8614dab7308ba"
TABLE_FILE_HASH = "9f3b65db449e3930b52274d696d220f98b875f16447d6e02080aeb66ce0d1365"
TABLE_COMPACT_HASH = "b2ab090ba9d7378594cd36ded5ba080d729255384b743e5d30a0ba3d5bb84769"
HANDOFF_HASH = "1483f53baedf4ca919694c62a3ee7c6f5fa348dbe7a7775d3df2f0bc4bd7fe51"
RECEIVER_TABLE_SHA256 = "480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a"

# Exact 961-symbol f3=0 parity reader (5-tree flat EFB spine, lengths [1, 11, 9, 937, 3]).
READER_961 = (
    "01011010100011010100011010110011010110010101101011100110011010110000100110101100"
    "10100110101100100111010110101000101011001101011001010110101100110101100001101011"
    "00101001101011001001101011010110011010110000100110011010110100110011010110101000"
    "11001001100110101101010001100110011010110101000110010011010110010101100100110101"
    "10101100110101100001001100110101101011001101011000010011001110101101011001101011"
    "00001001101010001101011001010110101000110101100100100110101101010001101010001101"
    "01100101011001001101011010110011010110000110101100100111001101011001101011000010"
    "00110101100101011010110011010110000110101100101001101011001001101011010110011010"
    "11000010011001101011010110011010110000110101100100110101100110101100001001100110"
    "10110010101101011001101011000011010110010101101010001001101011001001001101011001"
    "01011001001111001101011010100011010110010011010110101000110011001101011000001010"
    "11010110011010110000110101100100110101100110101100001001101011010100011010100010"
    "0"
)

# Exact 51-state Delta_2_EFB v8 c3 evaluator specification.
RECEIVER_PORTS = {
    "B:0": 0, "CZ_C0:1": 1, "CZ_C1:1": 2, "CZ_FIND:0": 3, "CZ_RD:0": 4,
    "CZ_W0:1": 5, "D0:0": 6, "D1:0": 34, "DISP:1": 8, "E:0": 9, "F:1": 10,
    "KY_FIND:0": 42, "KZ_WIPE:0": 43, "REW:1": 44, "SHL0:1": 45, "SHL1:1": 46,
    "SHL_AFTER:0": 47, "SHL_CHK:1": 48, "SHL_H:1": 49, "SHL_RET:0": 50,
    "WRITE1:1": 38,
}

RECEIVER_CODE_MAP = {"0": "00", "1": "10", "2": "11", "3": "01"}

RECEIVER_FULL_TABLE = [
    [[1, "R", 19], [1, "R", 31]], [[0, "L", 12], [1, "L", 23]], [[0, "L", 13], [1, "L", 24]],
    [[0, "R", 32], [1, "R", 33]], [[0, "L", 5], [0, "R", 19]], [[0, "L", 25], [0, "L", 26]],
    [[0, "R", 34], [0, "R", 6]], [[1, "R", 6], [0, "L", 49]], [[0, "L", 12], [1, "L", 14]],
    [[0, "L", 38], [0, "R", 21]], [[0, "L", 27], [1, "L", 15]], [[0, "R", 41], [1, "L", 44]],
    [[0, "R", 35], [1, "L", 1]], [[1, "R", 21], [1, "L", 2]], [[1, "R", 49], [1, "R", 35]],
    [[1, "R", 48], [1, "L", 10]], [[0, "R", 39], [0, "R", 35]], [[1, "R", 38], [1, "R", 26]],
    [[0, "L", 2], [1, "R", 20]], [[0, "L", 4], [0, "L", 18]], [[0, "R", 9], [0, "L", 7]],
    [[1, "L", 40], [1, "R", 9]], [[0, "L", 16], [0, "L", 7]], [[0, "L", 45], [1, "L", 1]],
    [[0, "L", 46], [1, "L", 2]], [[1, "L", 1], [0, "L", 45]], [[0, "L", 44], [0, "R", 47]],
    [[0, "L", 8], [1, "L", 10]], [[0, "L", 48], [0, "R", 1]], [[1, "L", 48], [1, "L", 45]],
    [[1, "L", 44], [1, "L", 46]], [[0, "R", 0], [1, "R", 0]], [[0, "R", 4], [1, "R", 0]],
    [[0, "R", 3], [1, "R", 3]], [[0, "L", "Z"], [0, "R", 20]], [[0, "R", 42], [1, "R", 42]],
    [[1, "R", 43], [1, "L", 3]], [[1, "R", 43], [1, "R", 43]], [[1, "L", 17], [1, "R", 47]],
    [[0, "R", 50], [1, "R", 50]], [[0, "L", 10], [1, "R", 2]], [[0, "R", 6], [1, "L", 3]],
    [[1, "R", 22], [1, "R", 35]], [[0, "R", 36], [0, "R", 37]], [[0, "L", 11], [1, "L", 11]],
    [[0, "L", 29], [0, "L", 30]], [[1, "L", 29], [1, "L", 30]], [[0, "R", 20], [1, "R", 36]],
    [[0, "L", 16], [1, "L", 0]], [[1, "L", 28], [0, "R", 43]], [[0, "R", 38], [1, "R", 39]],
]

RECEIVER_WINDOWS = (
    ("B:0", "left", "3", 6, "right", "E:0", "1"),
    ("B:0", "left", "0", 6, "left", "CZ_W0:1", "0"),
    ("B:0", "left", "1", 6, "right", "B:0", "1"),
    ("B:0", "left", "2", 6, "right", "B:0", "2"),
    ("CZ_C0:1", "right", "3", 6, "left", "SHL0:1", "3"),
    ("CZ_C0:1", "right", "0", 6, "right", "KY_FIND:0", "0"),
    ("CZ_C0:1", "right", "1", 6, "left", "CZ_C0:1", "1"),
    ("CZ_C0:1", "right", "2", 6, "left", "CZ_C0:1", "2"),
    ("CZ_C1:1", "right", "3", 6, "left", "SHL1:1", "3"),
    ("CZ_C1:1", "right", "0", 6, "left", "CZ_C1:1", "2"),
    ("CZ_C1:1", "right", "1", 6, "left", "CZ_C1:1", "1"),
    ("CZ_C1:1", "right", "2", 6, "left", "CZ_C1:1", "2"),
    ("CZ_FIND:0", "left", "3", 6, "right", "B:0", "3"),
    ("CZ_FIND:0", "left", "0", 6, "right", "CZ_RD:0", "0"),
    ("CZ_FIND:0", "left", "1", 6, "right", "CZ_FIND:0", "1"),
    ("CZ_FIND:0", "left", "2", 6, "right", "CZ_FIND:0", "2"),
    ("CZ_RD:0", "left", "3", 6, "left", "CZ_W0:1", "3"),
    ("CZ_RD:0", "left", "1", 6, "left", "CZ_W0:1", "0"),
    ("CZ_RD:0", "left", "2", 6, "left", "CZ_C1:1", "0"),
    ("CZ_W0:1", "right", "3", 6, "left", "REW:1", "0"),
    ("CZ_W0:1", "right", "0", 6, "left", "CZ_C0:1", "1"),
    ("CZ_W0:1", "right", "1", 6, "left", "SHL0:1", "0"),
    ("D0:0", "left", "1", 6, "right", "D1:0", "0"),
    ("D0:0", "left", "2", 6, "right", "D0:0", "0"),
    ("D1:0", "left", "0", 6, "halt", None, "0"),
    ("D1:0", "left", "1", 6, "right", "E:0", "0"),
    ("D1:0", "left", "2", 6, "right", "D1:0", "1"),
    ("DISP:1", "right", "3", 6, "right", "KZ_WIPE:0", "1"),
    ("DISP:1", "right", "0", 6, "right", "KY_FIND:0", "0"),
    ("DISP:1", "right", "1", 6, "left", "CZ_C0:1", "1"),
    ("DISP:1", "right", "2", 6, "right", "KY_FIND:0", "2"),
    ("E:0", "left", "0", 6, "left", "WRITE1:1", "0"),
    ("E:0", "left", "1", 6, "left", "F:1", "3"),
    ("E:0", "left", "2", 6, "right", "E:0", "3"),
    ("F:1", "right", "3", 6, "right", "B:0", "2"),
    ("F:1", "right", "0", 6, "left", "DISP:1", "0"),
    ("F:1", "right", "1", 6, "left", "F:1", "1"),
    ("F:1", "right", "2", 6, "left", "F:1", "2"),
    ("KY_FIND:0", "left", "3", 6, "left", "SHL_H:1", "0"),
    ("KY_FIND:0", "left", "0", 6, "right", "KY_FIND:0", "0"),
    ("KY_FIND:0", "left", "1", 6, "right", "KY_FIND:0", "1"),
    ("KY_FIND:0", "left", "2", 6, "right", "KY_FIND:0", "2"),
    ("KZ_WIPE:0", "left", "3", 6, "right", "B:0", "3"),
    ("KZ_WIPE:0", "left", "0", 6, "right", "KZ_WIPE:0", "3"),
    ("KZ_WIPE:0", "left", "1", 6, "right", "KZ_WIPE:0", "3"),
    ("KZ_WIPE:0", "left", "2", 6, "right", "KZ_WIPE:0", "3"),
    ("REW:1", "right", "3", 6, "right", "B:0", "3"),
    ("REW:1", "right", "0", 6, "right", "D0:0", "0"),
    ("REW:1", "right", "1", 6, "left", "REW:1", "1"),
    ("REW:1", "right", "2", 6, "left", "REW:1", "2"),
    ("SHL0:1", "right", "3", 6, "left", "REW:1", "1"),
    ("SHL0:1", "right", "0", 6, "left", "SHL_CHK:1", "1"),
    ("SHL0:1", "right", "1", 6, "left", "SHL0:1", "1"),
    ("SHL0:1", "right", "2", 6, "left", "SHL1:1", "1"),
    ("SHL1:1", "right", "3", 6, "left", "REW:1", "2"),
    ("SHL1:1", "right", "0", 6, "left", "SHL_CHK:1", "2"),
    ("SHL1:1", "right", "1", 6, "left", "SHL0:1", "2"),
    ("SHL1:1", "right", "2", 6, "left", "SHL1:1", "2"),
    ("SHL_AFTER:0", "left", "0", 6, "right", "E:0", "0"),
    ("SHL_AFTER:0", "left", "2", 6, "right", "CZ_FIND:0", "2"),
    ("SHL_CHK:1", "right", "0", 6, "right", "SHL_RET:0", "0"),
    ("SHL_CHK:1", "right", "1", 6, "right", "KY_FIND:0", "0"),
    ("SHL_CHK:1", "right", "2", 6, "right", "B:0", "2"),
    ("SHL_H:1", "right", "0", 6, "left", "SHL_CHK:1", "3"),
    ("SHL_H:1", "right", "1", 6, "left", "SHL0:1", "3"),
    ("SHL_RET:0", "left", "3", 6, "right", "SHL_AFTER:0", "3"),
    ("SHL_RET:0", "left", "1", 6, "right", "SHL_RET:0", "1"),
    ("SHL_RET:0", "left", "2", 6, "right", "SHL_RET:0", "2"),
    ("WRITE1:1", "right", "0", 6, "right", "SHL_AFTER:0", "2"),
    ("WRITE1:1", "right", "1", 6, "right", "SHL_AFTER:0", "1"),
)

# Pinned physical replay records verified independently in C99 (re-verified live under --replay).
PINNED_FIRST_PORT = [0, 2892906725, 568, 7617, 27606]
PINNED_LAST_PORT = [132, 7919678407, 568, -137625, 39552]
PINNED_PORT_150 = [150, 9926580023, 568, -187955, 56790]
PINNED_IDENTITY_HALT = 47367718425

# Clean-room literal 1-step 51-state C99 evaluator runner (no block memoization).
EVAL_C99_SRC = r"""
/* maxilism | CC BY 4.0 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXT 4000000
static unsigned char tape[MAXT];

int main(void) {
    int W[51][2], D[51][2], N[51][2];
    for (int q = 0; q < 51; q++) {
        for (int b = 0; b < 2; b++) {
            if (scanf("%d %d %d", &W[q][b], &D[q][b], &N[q][b]) != 3) {
                return 2;
            }
        }
    }
    static char buf[200000];
    while (scanf("%199999s", buf) == 1) {
        memset(tape, 0, sizeof(tape));
        int base = 2000000;
        int len = (int)strlen(buf);
        for (int i = 0; i < len; i++) {
            tape[base + i] = (unsigned char)(buf[i] - '0');
        }
        int pos = base;
        int lo = base;
        int hi = base + len - 1;
        int q = 6;
        int ret = 0;
        int cur_d1 = 0;
        int max_d1 = 0;
        long long mv = 0;
        for (mv = 1; mv <= 500000000LL; mv++) {
            if (pos < lo) lo = pos;
            if (pos > hi) hi = pos;
            int s = tape[pos];
            int old_q = q;
            tape[pos] = (unsigned char)W[q][s];
            pos += D[q][s];
            q = N[q][s];
            if (old_q == 7 && s == 0 && q == 6) {
                cur_d1++;
                if (cur_d1 > max_d1) max_d1 = cur_d1;
            } else if (old_q == 41 && s == 0 && q == 6) {
                ret++;
                cur_d1 = 0;
            }
            if (q == -1) {
                long long ones = 0;
                for (int i = lo; i <= hi; i++) ones += tape[i];
                printf("HALT_Z moves=%lld ret=%d old_q=%d sym=%d final_ones=%lld max_d1=%d\n",
                       mv, ret, old_q, s, ones, max_d1);
                break;
            }
            if (pos < 10 || pos >= MAXT - 10) {
                printf("OOB moves=%lld\n", mv);
                break;
            }
        }
        if (q != -1 && pos >= 10 && pos < MAXT - 10) {
            printf("TIMEOUT q=%d\n", q);
        }
    }
    return 0;
}
"""

# Clean-room exact 8-cell memoized full-table checkpoint checker (used under --replay).
REPLAY_C99_SRC = r"""
/* maxilism | CC BY 4.0 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int bit, dir, next; } Arm;
typedef struct { int state, head; unsigned word, steps, port; } Block;

int main(void) {
    int rows, reset, boot_last, return_last, start, count;
    if (scanf("%d%d%d%d%d%d", &rows, &reset, &boot_last, &return_last, &start, &count) != 6) return 2;
    Arm (*table)[2] = calloc((size_t)rows, sizeof(*table));
    if (!table) return 2;
    for (int q = 0; q < rows; q++) {
        for (int b = 0; b < 2; b++) {
            Arm *a = &table[q][b];
            if (scanf("%d%d%d", &a->bit, &a->dir, &a->next) != 3) return 2;
        }
    }
    enum { capacity = 1 << 22 };
    unsigned char *tape = calloc(capacity, 1);
    Block *memo = calloc((size_t)rows * 512u, sizeof(*memo));
    if (!tape || !memo) return 2;
    int pos = capacity / 2, off = 0, q = start, lo = pos, hi = pos;
    int ninitial;
    if (scanf("%d", &ninitial) != 1 || ninitial < 0 || ninitial >= capacity * 4) return 2;
    for (int i = 0; i < ninitial; ++i) {
        char b;
        if (scanf(" %c", &b) != 1 || (b != '0' && b != '1')) return 2;
        tape[pos + i / 8] |= (unsigned char)((b - '0') << (i % 8));
    }
    hi = pos + ninitial / 8;
    uint64_t moves = 0;
    for (int port = 0; port < count; ++port) {
        int n;
        if (scanf("%d", &n) != 1 || n < 0 || n >= capacity * 4) return 2;
        char *expected = calloc((size_t)n + 1u, 1);
        if (!expected) return 2;
        for (int i = 0; i < n; ++i) {
            if (scanf(" %c", expected + i) != 1 || (expected[i] != '0' && expected[i] != '1')) return 2;
        }
        for (;;) {
            if (q < 0 || q >= rows || pos < 1 || pos >= capacity - 1 || off < 0 || off > 7) return 3;
            unsigned in = tape[pos];
            Block scratch = {0, 0, 0u, 0u, 0u};
            Block *m = (off == 0 || off == 7) ? &memo[(q * 2 + (off == 7)) * 256 + (int)in] : &scratch;
            if (!m->steps) {
                m->state = q;
                m->head = off;
                m->word = in;
                do {
                    int old = m->state;
                    int bit = (int)((m->word >> m->head) & 1u);
                    Arm a = table[old][bit];
                    if ((a.dir != 1 && a.dir != -1) || a.next < -1 || a.next >= rows) return 4;
                    m->word = (m->word & ~(1u << m->head)) | ((unsigned)a.bit << m->head);
                    m->head += a.dir;
                    m->state = a.next;
                    m->port = (unsigned)((a.next == reset && (old == boot_last || old == return_last)) || a.next < 0);
                    if (++m->steps > 5000000u) return 5;
                } while (!m->port && m->head >= 0 && m->head < 8);
            }
            moves += m->steps;
            tape[pos] = (unsigned char)m->word;
            q = m->state;
            off = m->head;
            if (off < 0) { off = 7; --pos; }
            if (off > 7) { off = 0; ++pos; }
            if (pos < lo) lo = pos;
            if (pos > hi) hi = pos;
            if (m->port) break;
        }
        if ((q < 0) != (n == 0)) return 6;
        long head = (long)pos * 8L + off;
        for (long i = 8L * lo; i < 8L * (hi + 1L); ++i) {
            int bit = (tape[i / 8] >> (i % 8)) & 1;
            int want = (i >= head && i < head + n && expected[i - head] == '1');
            if (bit != want) {
                fprintf(stderr, "port %d q%d move %" PRIu64 " rel %ld expected %d got %d\n",
                        port, q, moves, i - head, want, bit);
                return 7;
            }
        }
        if (head + n > 8L * (hi + 1L)) return 8;
        free(expected);
        printf("%d %" PRIu64 " %d %ld %d\n", port, moves, q, head - (long)capacity * 4L, n);
        fflush(stdout);
    }
    free(memo);
    free(tape);
    free(table);
    return 0;
}
"""

TNF_TOKEN_RE = re.compile(r"[0-9][LR](?:[A-Za-z]|\[[0-9]+\])")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_str(text: str) -> str:
    return sha256_bytes(text.encode("ascii"))


def parse_tnf(tnf: str) -> list[list[list[int | str]]]:
    assert tnf and not any(c in tnf for c in (" ", "\t", "\r", "\n"))
    rows_out: list[list[list[int | str]]] = []
    for row in tnf.split("_"):
        toks = TNF_TOKEN_RE.findall(row)
        assert "".join(toks) == row and len(toks) == 2
        parsed_row: list[list[int | str]] = []
        for tok in toks:
            w = int(tok[0])
            d = tok[1]
            qtok = tok[2:]
            if qtok == "Z":
                nxt: int | str = "Z"
            elif len(qtok) == 1 and "A" <= qtok <= "Y":
                nxt = ord(qtok) - ord("A")
            elif len(qtok) == 1 and "a" <= qtok <= "z":
                nxt = 25 + (ord(qtok) - ord("a"))
            elif qtok.startswith("[") and qtok.endswith("]"):
                nxt = int(qtok[1:-1])
            else:
                raise ValueError(f"Bad TNF state token: {qtok!r}")
            parsed_row.append([w, d, nxt])
        rows_out.append(parsed_row)
    return rows_out


def parse_bits(bits: str, depth: int = 0):
    if not bits or not set(bits) <= {"0", "1"}:
        raise ValueError("Expected bare ASCII bits")
    pos = 0
    n = len(bits)

    def read(scope: int):
        nonlocal pos
        if pos >= n:
            raise ValueError("Truncated BLC term")
        if bits[pos] == "1":
            stop = bits.index("0", pos)
            idx = stop - pos - 1
            pos = stop + 1
            if idx >= scope:
                raise ValueError(f"Free de Bruijn variable {idx} at scope {scope}")
            return ("v", idx)
        tag = bits[pos:pos + 2]
        pos += 2
        if tag == "00":
            return ("l", read(scope + 1))
        if tag == "01":
            return ("a", read(scope), read(scope))
        raise ValueError(f"Invalid BLC tag at {pos - 2}")

    term = read(depth)
    if pos != n:
        raise ValueError(f"Trailing BLC bits: {n - pos}")
    return term


def encode_blc(term) -> str:
    out: list[str] = []

    def go(t):
        tag = t[0]
        if tag == "v":
            out.append("1" * (t[1] + 1) + "0")
        elif tag == "l":
            out.append("00")
            go(t[1])
        elif tag == "a":
            out.append("01")
            go(t[1])
            go(t[2])
        else:
            raise ValueError(f"Cannot encode tag {tag!r}")

    go(term)
    return "".join(out)


def max_free(term, depth: int = 0) -> int:
    """Return 0 for closed terms, or max(idx - depth + 1) over free occurrences."""
    tag = term[0]
    if tag == "v":
        return max(0, term[1] - depth + 1)
    if tag == "l":
        return max_free(term[1], depth + 1)
    return max(max_free(term[1], depth), max_free(term[2], depth))


def has_free_var(term, target_idx: int, depth: int = 0) -> bool:
    tag = term[0]
    if tag == "v":
        return term[1] == target_idx + depth
    if tag == "l":
        return has_free_var(term[1], target_idx, depth + 1)
    return has_free_var(term[1], target_idx, depth) or has_free_var(term[2], target_idx, depth)


def map_vars(term, fn, depth: int = 0):
    tag = term[0]
    if tag == "v":
        return fn(term[1], depth)
    if tag == "l":
        return ("l", map_vars(term[1], fn, depth + 1))
    return ("a", map_vars(term[1], fn, depth), map_vars(term[2], fn, depth))


def shift(term, amount: int, cutoff: int = 0):
    return map_vars(term, lambda k, dep: ("v", k + amount) if k >= cutoff + dep else ("v", k))


def replace_closed(term, target, repl, depth: int = 0):
    if term == target:
        return shift(repl, depth) if depth > 0 else repl
    if term[0] == "l":
        return ("l", replace_closed(term[1], target, repl, depth + 1))
    if term[0] == "a":
        return (
            "a",
            replace_closed(term[1], target, repl, depth),
            replace_closed(term[2], target, repl, depth),
        )
    return term


def count_exact(term, target) -> int:
    if term == target:
        return 1
    if term[0] == "l":
        return count_exact(term[1], target)
    if term[0] == "a":
        return count_exact(term[1], target) + count_exact(term[2], target)
    return 0


def wrap_dummy(term, n_dummy: int):
    out = term
    for _ in range(n_dummy):
        out = ("l", shift(out, 1))
    return out


def named_lam(text: str):
    lexer = re.compile(r"--[^\n]*|[\\().=]|[a-zA-Z_][a-zA-Z_0-9']*|\s+")
    tokens: list[str] = []
    pos = 0
    while pos < len(text):
        m = lexer.match(text, pos)
        if m is None:
            raise ValueError(f"Invalid character at {pos}: {text[pos:pos + 20]!r}")
        w = m[0]
        if not w.isspace() and not w.startswith("--"):
            tokens.append(w)
        pos = m.end()
    i = 0

    def peek():
        return tokens[i] if i < len(tokens) else None

    def take(expected=None):
        nonlocal i
        tok = peek()
        if tok is None or (expected is not None and tok != expected):
            raise ValueError(f"Expected {expected}, found {tok}")
        i += 1
        return tok

    def ident():
        tok = take()
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9']*", tok) or tok in ("let", "in"):
            raise ValueError(f"Expected identifier, found {tok}")
        return tok

    def atom():
        if peek() == "(":
            take("(")
            r = expr()
            take(")")
            return r
        return ident()

    def expr():
        if peek() == "\\":
            take("\\")
            names = [ident()]
            while peek() != ".":
                names.append(ident())
            take(".")
            body = expr()
            for nm in reversed(names):
                body = ("l", nm, body)
            return body
        if peek() == "let":
            take("let")
            nm = ident()
            take("=")
            val = expr()
            take("in")
            return ("a", ("l", nm, expr()), val)
        t = atom()
        while peek() not in (None, ")", "in"):
            if peek() in ("\\", "let"):
                return ("a", t, expr())
            t = ("a", t, atom())
        return t

    res = expr()
    if peek() is not None:
        raise ValueError(f"Trailing token {peek()!r}")
    return res


def lower(term, env=()):
    if isinstance(term, str):
        if term == "_" or term not in env:
            raise ValueError(f"Unbound variable {term!r}")
        return ("v", env.index(term))
    if term[0] == "l":
        return ("l", lower(term[2], (term[1],) + env))
    return ("a", lower(term[1], env), lower(term[2], env))


def compile_lam(text: str):
    db = lower(named_lam(text))
    bits = encode_blc(db)
    assert parse_bits(bits) == db
    return db, bits


def encode_p3(term, f3: int = 0) -> str:
    parts: list[str] = []
    pending = [term]
    while pending:
        node = pending.pop()
        tag = node[0]
        if tag == "a":
            parts.append("11")
            pending.extend((node[2], node[1]))
        elif tag == "l":
            parts.append("10")
            pending.append(node[1])
        else:
            assert tag == "v"
            prefix, low = divmod(node[1], 2)
            parts.append("0" + "1" * prefix + "0" + str(low ^ f3))
    return "".join(parts)


def decode_p3(bits: str, f3: int = 0):
    pos = 0
    n = len(bits)

    def read():
        nonlocal pos
        if pos >= n:
            raise ValueError("Truncated P3 packet")
        if bits[pos] == "0":
            pos += 1
            ones = 0
            while pos < n and bits[pos] == "1":
                ones += 1
                pos += 1
            if pos + 1 >= n or bits[pos] != "0":
                raise ValueError("Malformed P3 variable")
            low = int(bits[pos + 1]) ^ f3
            pos += 2
            return ("v", 2 * ones + low)
        tag = bits[pos:pos + 2]
        pos += 2
        if tag == "10":
            return ("l", read())
        if tag == "11":
            return ("a", read(), read())
        raise ValueError(f"Invalid P3 tag {tag!r}")

    term = read()
    return term, bits[pos:]


def expand_bits(bits: str) -> str:
    return "".join("0" if b == "0" else "10100" for b in bits)


def handoff_prefix(term, reader: str = READER_961) -> tuple[str, str]:
    framed = wrap_dummy(term, 2)
    body_bits = encode_p3(framed, 0)
    return "1" + reader + expand_bits(body_bits), body_bits


def handoff(term, reader: str = READER_961) -> tuple[str, int]:
    prefix, body_bits = handoff_prefix(term, reader)
    packet_bits = body_bits + "00000"
    return prefix + "00000", len(packet_bits)


def cells(word: str) -> str:
    return "".join("1" + b for b in word)


class Conversion:
    """Strict pure-beta (eta=False) capture-avoiding de Bruijn normalizer.

    Never applies eta-conversion when eta=False, and never applies any
    non-beta fixed-point rewrite rule (such as F F =_beta Y I).
    """

    def __init__(self, *, eta: bool = False):
        self.nodes: list[tuple] = []
        self.index: dict[tuple, int] = {}
        self.eta = eta

    def node(self, *shape):
        known = self.index.get(shape)
        if known is not None:
            return known
        ident = len(self.nodes)
        self.nodes.append(shape)
        self.index[shape] = ident
        return ident

    def read(self, bits: str):
        pos = 0

        def parse(depth: int):
            nonlocal pos
            if bits[pos] == "1":
                start = pos
                pos = bits.index("0", pos) + 1
                idx = pos - start - 2
                assert 0 <= idx < depth
                return self.node("v", idx)
            tag = bits[pos:pos + 2]
            pos += 2
            if tag == "00":
                return self.node("l", parse(depth + 1))
            assert tag == "01"
            return self.node("a", parse(depth), parse(depth))

        result = parse(0)
        assert pos == len(bits)
        return result

    @cache
    def shift(self, ident: int, amount: int, cutoff: int = 0):
        shape = self.nodes[ident]
        tag = shape[0]
        if tag == "v":
            return self.node("v", shape[1] + amount) if shape[1] >= cutoff else ident
        if tag == "l":
            return self.node("l", self.shift(shape[1], amount, cutoff + 1))
        return self.node(
            "a",
            self.shift(shape[1], amount, cutoff),
            self.shift(shape[2], amount, cutoff),
        )

    @cache
    def substitute(self, ident: int, value: int, depth: int = 0):
        shape = self.nodes[ident]
        tag = shape[0]
        if tag == "v":
            idx = shape[1]
            if idx == depth:
                return self.shift(value, depth)
            return self.node("v", idx - 1) if idx > depth else ident
        if tag == "l":
            return self.node("l", self.substitute(shape[1], value, depth + 1))
        return self.node(
            "a",
            self.substitute(shape[1], value, depth),
            self.substitute(shape[2], value, depth),
        )

    @cache
    def uses(self, ident: int, idx: int):
        shape = self.nodes[ident]
        if shape[0] == "v":
            return shape[1] == idx
        if shape[0] == "l":
            return self.uses(shape[1], idx + 1)
        return self.uses(shape[1], idx) or self.uses(shape[2], idx)

    @cache
    def head(self, ident: int):
        shape = self.nodes[ident]
        if shape[0] != "a":
            return ident
        fn = self.head(shape[1])
        top = self.nodes[fn]
        if top[0] == "l":
            return self.head(self.substitute(top[1], shape[2]))
        return self.node("a", fn, shape[2])

    @cache
    def normal(self, ident: int):
        root = self.head(ident)
        shape = self.nodes[root]
        if shape[0] == "v":
            return root
        if shape[0] == "a":
            return self.node("a", self.normal(shape[1]), self.normal(shape[2]))
        body = self.normal(shape[1])
        top = self.nodes[body]
        if self.eta and top[0] == "a" and self.nodes[top[2]] == ("v", 0) and not self.uses(top[1], 0):
            return self.shift(top[1], -1)
        return self.node("l", body)

    def equal(self, left: str, right: str, opaque: list[str]) -> bool:
        atoms = {self.read(bits): self.node("v", -1 - i) for i, bits in enumerate(opaque)}

        @cache
        def freeze(ident: int):
            if ident in atoms:
                return atoms[ident]
            tag, *children = self.nodes[ident]
            return ident if tag == "v" else self.node(tag, *(freeze(c) for c in children))

        return self.normal(freeze(self.read(left))) == self.normal(freeze(self.read(right)))


def check_pure_beta_self_tests(y_bits: str) -> None:
    """Negative controls verifying strict eta=False and zero faulty fixed-point rules."""
    conv = Conversion(eta=False)
    # 1. Reject eta-equality: (\x. F x) != F for opaque F.
    f_bits = compile_lam(r"\a b. a")[1]
    eta_f_bits = compile_lam(r"\x. (\a b. a) x")[1]
    assert not conv.equal(eta_f_bits, f_bits, [f_bits]), "eta=False must reject eta-expansion"
    assert Conversion(eta=True).equal(eta_f_bits, f_bits, [f_bits])

    # 2. Reject faulty F F =_beta Y I rewrite: F = \x. (\z. x)(x x) normalizes F F -> I, not Y I.
    ff_bits = compile_lam(r"(\x. (\z. x)(x x)) (\x. (\z. x)(x x))")[1]
    id_bits = compile_lam(r"\x. x")[1]
    yi_bits = encode_blc(("a", parse_bits(y_bits), parse_bits(id_bits)))
    assert conv.equal(ff_bits, id_bits, []), "F F must beta-normalize to I"
    assert not conv.equal(ff_bits, yi_bits, [y_bits]), "F F must NOT equate to Y I"


def check_receiver(table, off: int) -> None:
    assert sha256_str(json.dumps(RECEIVER_FULL_TABLE, separators=(",", ":"))) == RECEIVER_TABLE_SHA256
    assert len(table) - off == len(RECEIVER_FULL_TABLE) == 51
    for i, row in enumerate(RECEIVER_FULL_TABLE):
        for b, (w, d, q) in enumerate(row):
            assert table[off + i][b] == [w, d, "Z" if q == "Z" else off + q]
    costs = {}
    for start, entry, tape_sym, within, out_dir, end_port, writes in RECEIVER_WINDOWS:
        pair = list(map(int, RECEIVER_CODE_MAP[tape_sym]))
        h = int(entry == "right")
        q = off + RECEIVER_PORTS[start]
        for moves in range(1, within + 1):
            w, d, q = table[q][pair[h]]
            pair[h] = w
            h += 1 if d == "R" else -1
            if q == "Z" or h not in (0, 1):
                break
        else:
            raise AssertionError((start, tape_sym))
        assert pair == list(map(int, RECEIVER_CODE_MAP[writes]))
        if out_dir == "halt":
            assert q == "Z"
        else:
            assert h == (2 if out_dir == "right" else -1)
            assert q == off + RECEIVER_PORTS[end_port]
        costs[start, tape_sym] = moves
    assert len(costs) == 70
    assert [costs[k] for k in [("D0:0", "1"), ("D1:0", "1"), ("D1:0", "2"), ("REW:1", "0")]] == [2, 2, 4, 3]


def take(word: str) -> tuple[str, str]:
    slots = 1
    for end, char in enumerate(word, 1):
        slots += 1 if char == "1" else -1
        if slots == 0:
            return word[:end], word[end:]
    raise ValueError("Incomplete Polish combinator tree")


def forest_tree_lengths(word: str) -> list[int]:
    pos = 0
    n = len(word)
    lengths: list[int] = []
    while pos < n:
        start = pos
        slots = 1
        while slots > 0:
            assert pos < n
            slots += 1 if word[pos] == "1" else -1
            pos += 1
        lengths.append(pos - start)
    return lengths


def contract(word: str) -> str:
    word = word.lstrip("1")
    if word.startswith("00"):
        a, rest = take(word[2:])
        _, rest = take(rest)
        return a + rest
    assert word.startswith("010"), f"Unsafe head selector: {word[:16]!r}"
    a, rest = take(word[3:])
    b, rest = take(rest)
    c, rest = take(rest)
    return a + c + "1" + b + c + rest


class TrapEvaluatedError(RuntimeError):
    def __init__(self, trap_name: str, step: int):
        super().__init__(f"Poisoned trap {trap_name!r} evaluated at contraction {step}")
        self.trap_name = trap_name
        self.step = step


def parse_polish_forest(word: str) -> list:
    w = word.lstrip("1")
    pos = 0
    n = len(w)

    def one():
        nonlocal pos
        if w[pos] == "0":
            pos += 1
            return 0
        pos += 1
        a = one()
        b = one()
        return (a, b)

    forest = []
    while pos < n:
        forest.append(one())
    return forest


def run_spine(forest: list, max_steps: int = 5000000):
    stack = list(reversed(forest))
    k_cnt = 0
    s_cnt = 0
    for step in range(max_steps):
        head = stack.pop()
        while isinstance(head, tuple) and len(head) == 2 and not isinstance(head[0], str):
            stack.append(head[1])
            head = head[0]
        if isinstance(head, tuple) and head[0] == "TRAP":
            raise TrapEvaluatedError(head[1], step)
        if isinstance(head, tuple) and head[0] == "VAR":
            return ("VAR", head[1], k_cnt, s_cnt, step, list(reversed(stack)))
        assert head == 0
        if not stack:
            return ("HALT_0", None, k_cnt, s_cnt, step, [])
        x = stack.pop()
        if x == 0:
            if len(stack) < 2:
                return (f"UF0@{step}", None, k_cnt, s_cnt, step, [0, 0] + list(reversed(stack)))
            a = stack.pop()
            stack.pop()
            stack.append(a)
            k_cnt += 1
        elif isinstance(x, tuple) and len(x) == 2 and x[0] == 0:
            if len(stack) < 2:
                return (f"UF1@{step}", None, k_cnt, s_cnt, step, [0, x] + list(reversed(stack)))
            a = x[1]
            b = stack.pop()
            c = stack.pop()
            stack.append((b, c))
            stack.append(c)
            stack.append(a)
            s_cnt += 1
        else:
            return (f"UNSAFE@{step}", None, k_cnt, s_cnt, step, [])
    return (f"ALIVE@{max_steps}", None, k_cnt, s_cnt, max_steps, [])


def build_bare_safe_ski_scott_words() -> dict[str, str]:
    """Independently bracket-abstract ((Y walk) S_k) H into safe H-trees."""
    h_sym = "0"

    def app(a: str, b: str) -> str:
        return "1" + a + b

    k_c = app(h_sym, h_sym)
    s_c = app(app(h_sym, app(h_sym, app(k_c, h_sym))), h_sym)
    i_c = app(app(h_sym, app(h_sym, k_c)), k_c)

    def free_vars(e):
        if isinstance(e, str):
            return {e}
        if e[0] == "l":
            return free_vars(e[2]) - {e[1]}
        return free_vars(e[1]) | free_vars(e[2])

    def abs_x(x: str, body):
        if body == x:
            return "I"
        if x not in free_vars(body):
            return ("a", "K", body)
        if isinstance(body, tuple) and body[0] == "a":
            return ("a", ("a", "S", abs_x(x, body[1])), abs_x(x, body[2]))
        return ("a", "K", body)

    def ski(e):
        if isinstance(e, str):
            return e
        if e[0] == "a":
            return ("a", ski(e[1]), ski(e[2]))
        return abs_x(e[1], ski(e[2]))

    def to_h(e) -> str:
        if e == "K":
            return k_c
        if e == "S":
            return s_c
        if e == "I":
            return i_c
        return app(to_h(e[1]), to_h(e[2]))

    y_named = named_lam(r"\f. (\x. x x) (\x. f (x x))")
    walk_named = named_lam(r"\w n. n w (\x. x)")
    s0 = named_lam(r"\s z. z")
    s1 = ("l", "s", ("l", "z", ("a", "s", s0)))
    s2 = ("l", "s", ("l", "z", ("a", "s", s1)))
    out = {}
    for name, sn in (("Scott_0", s0), ("Scott_1", s1), ("Scott_2", s2)):
        term = ("a", ("a", y_named, walk_named), sn)
        out[name] = to_h(ski(term)) + h_sym
    return out


def find_cc() -> str:
    cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No C99 compiler found (set CC or install cc/gcc/clang)")
    return cc


def run_c99_eval_checks(eval_rows, bare_scott_words: dict[str, str]) -> dict[str, int]:
    cc = find_cc()
    tbl_lines = [
        f"{w} {1 if d == 'R' else -1} {-1 if q == 'Z' else q - 562}"
        for row in eval_rows
        for w, d, q in row
    ]
    cases = [
        ("H", "0", 3, 0, 0),
        ("K H H", "1110000", 75, 1, 0),
        ("I H", "1110101001000", 483, 2, 1),
        ("Scott_0", bare_scott_words["Scott_0"], 16087499, 52, 1),
        ("Scott_1", bare_scott_words["Scott_1"], 74628069, 114, 1),
        ("Scott_2", bare_scott_words["Scott_2"], 224431043, 178, 1),
    ]
    inp = "\n".join(tbl_lines + [cells(w) for _, w, _, _, _ in cases]) + "\n"
    with tempfile.TemporaryDirectory(prefix="reinhardt613_eval_") as tmp:
        src = Path(tmp) / "eval51.c"
        exe = Path(tmp) / "eval51"
        src.write_text(EVAL_C99_SRC, encoding="ascii")
        subprocess.run(
            [cc, "-std=c99", "-O3", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
            check=True,
        )
        proc = subprocess.run([str(exe)], input=inp, text=True, capture_output=True, check=True, timeout=60)
    lines = proc.stdout.strip().splitlines()
    assert len(lines) == len(cases), lines
    scott_moves: dict[str, int] = {}
    for (name, _, exp_moves, exp_ret, exp_d1), line in zip(cases, lines):
        m = re.fullmatch(
            r"HALT_Z moves=(\d+) ret=(\d+) old_q=(\d+) sym=(\d+) final_ones=(\d+) max_d1=(\d+)",
            line.strip(),
        )
        assert m is not None, f"Unexpected C99 output for {name}: {line!r}"
        moves, ret, old_q, sym, ones, max_d1 = map(int, m.groups())
        assert (moves, ret, old_q, sym, ones, max_d1) == (exp_moves, exp_ret, 34, 0, 0, exp_d1), (
            name, (moves, ret, old_q, sym, ones, max_d1)
        )
        if name.startswith("Scott_"):
            scott_moves[name] = moves
    return scott_moves


def run_c99_replay(table, off: int, incoming_state: int, words_150: list[str], replay_identity: bool):
    cc = find_cc()
    n = len(table)
    tbl_lines = [
        f"{bit} {1 if d == 'R' else -1} {-1 if nxt == 'Z' else nxt}"
        for row in table
        for bit, d, nxt in row
    ]
    queries = [f"{n} {off + 6} {incoming_state} {off + 41} 0 {len(words_150)}", *tbl_lines, "0"]
    for w in words_150:
        phys = cells(w)
        queries.append(f"{len(phys)} {phys}")
    with tempfile.TemporaryDirectory(prefix="reinhardt613_replay_") as tmp:
        src = Path(tmp) / "replay.c"
        exe = Path(tmp) / "replay"
        src.write_text(REPLAY_C99_SRC, encoding="ascii")
        subprocess.run(
            [cc, "-std=c99", "-O3", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
            check=True,
        )
        print("Running C99 full-table blank-tape replay through handoff and 150 returns...", flush=True)
        out = subprocess.run(
            [str(exe)],
            input="\n".join(queries) + "\n",
            text=True,
            capture_output=True,
            check=True,
            timeout=300,
        ).stdout
        ports = [list(map(int, line.split())) for line in out.splitlines()]
        assert len(ports) == 151
        for i, (port, steps, state, _head, length) in enumerate(ports):
            assert (port, state, length) == (i, off + 6, 2 * len(words_150[i]))
            assert i == 0 or steps > ports[i - 1][1]
        assert ports[0] == PINNED_FIRST_PORT
        assert ports[132] == PINNED_LAST_PORT
        assert ports[150] == PINNED_PORT_150
        print(
            f"  [PASS REPLAY] 151/151 blank-tape ports verified: "
            f"port 0 @ {ports[0][1]:,}, port 132 @ {ports[132][1]:,}, port 150 @ {ports[150][1]:,}",
            flush=True,
        )
        id_moves = PINNED_IDENTITY_HALT
        if replay_identity:
            print("Running C99 evaluator replay on full-reader wrapped I...", flush=True)
            id_ctrl = cells(handoff(compile_lam(r"\x. x")[0], READER_961)[0])
            probe = [f"{n} {off + 6} -1 -1 {off + 6} 1", *tbl_lines, f"{len(id_ctrl)} {id_ctrl}", "0"]
            line = subprocess.run(
                [str(exe)],
                input="\n".join(probe) + "\n",
                text=True,
                capture_output=True,
                check=True,
                timeout=300,
            ).stdout.strip()
            p_idx, id_moves, state, _head, length = map(int, line.split())
            assert (p_idx, state, length) == (0, -1, 0)
            assert id_moves == PINNED_IDENTITY_HALT
            print(f"  [PASS IDENTITY] Full-reader wrapped I -> HALT_Z in {id_moves:,} moves (final_ones=0)", flush=True)
    return ports[0], ports[132], ports[150], id_moves


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(
        description="Self-contained offline read-only verifier for the 613-state Reinhardt TM."
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="Run embedded C99 full-table blank-tape replay through handoff and 150 evaluator returns.",
    )
    parser.add_argument(
        "--replay-identity",
        action="store_true",
        help="With --replay, also run embedded C99 full-reader wrapped I halt (47,367,718,425 moves).",
    )
    args = parser.parse_args(argv)

    # 1. Frozen source, embedded reader, table.json, build.json, and table.tm cross-check.
    frozen = (HERE / "reinhardt-4266.blc").read_bytes()
    assert len(frozen) == 4266 and sha256_bytes(frozen) == SOURCE_HASH
    source_bits = frozen.decode("ascii")
    source = parse_bits(source_bits)
    assert encode_blc(source) == source_bits
    assert max_free(source) == 0

    assert len(READER_961) == 961 and sha256_str(READER_961) == READER_HASH
    assert forest_tree_lengths(READER_961) == [1, 11, 9, 937, 3]

    meta = json.loads((HERE / "build.json").read_text(encoding="utf-8"))
    raw = (HERE / "table.json").read_bytes()
    assert len(raw) == 15666 and raw.endswith(b"\n")
    assert sha256_bytes(raw) == TABLE_FILE_HASH == meta["table_file_sha256"]
    assert sha256_bytes(raw[:-1]) == TABLE_COMPACT_HASH == meta["rows_compact_sha256"]
    table = json.loads(raw)
    n = len(table)
    off = n - 51
    assert n == 613 == meta["states"] and off == 562 == meta["writer_states"]

    tm_bytes = (HERE / "table.tm").read_bytes()
    assert b"\r" not in tm_bytes and b"\t" not in tm_bytes and tm_bytes.endswith(b"\n")
    tm_lines = tm_bytes.decode("ascii").splitlines()
    assert len(tm_lines) == 1
    assert parse_tnf(tm_lines[0]) == table

    assert all(len(row) == 2 for row in table)
    for row in table:
        for bit, direction, nxt in row:
            assert bit in (0, 1) and direction in ("L", "R")
            assert nxt == "Z" or (isinstance(nxt, int) and 0 <= nxt < n)
    assert table[0][0] == [1, "R", 1] and table[0][1] == [1, "R", 2]

    # Canonical writer BFS numbering [0..561] and full 613/613 graph reachability.
    bfs_writer: list[int] = [0]
    seen_writer = {0}
    queue = deque([0])
    while queue:
        for _, _, q in table[queue.popleft()]:
            if isinstance(q, int) and q < off and q not in seen_writer:
                seen_writer.add(q)
                bfs_writer.append(q)
                queue.append(q)
    assert bfs_writer == list(range(off))

    halt_arms = [[q, b] for q, row in enumerate(table) for b, arm in enumerate(row) if arm[2] == "Z"]
    assert halt_arms == [[off + 34, 0]] == [[596, 0]]
    escapes = [[q, b, arm] for q, row in enumerate(table[off:], off) for b, arm in enumerate(row)
               if isinstance(arm[2], int) and arm[2] < off]
    assert len(escapes) == 0
    incoming = [[q, arm[2]] for q, row in enumerate(table[:off]) for arm in row if arm[2] >= off]
    assert incoming == [[40, 568]]

    seen = {0}
    todo = [0]
    while todo:
        for _, _, q in table[todo.pop()]:
            if q != "Z" and q not in seen:
                seen.add(q)
                todo.append(q)
    assert len(seen) == n
    print("[PASS 1/6] Frozen source, 961-sym reader, table.json & table.tm (613 = 562 + 51, unique Z=(596,0))", flush=True)

    # 2. Exact 51-state Delta_2_EFB v8 c3 evaluator arms + 70/70 macro windows.
    check_receiver(table, off)
    print("[PASS 2/6] Exact 102/102 Delta_2_EFB v8 c3 arms & 70/70 two-cell macro windows", flush=True)

    # 3. Packet reconstruction, static scope, strict pure-beta (eta=False) + negative self-tests.
    y_db, y_bits = compile_lam(r"\f. (\x. x x) (\x. f (x x))")
    walk_db, _ = compile_lam(r"\w n. n w (\x. x)")
    c661_db, c661_bits = compile_lam(r"(\c. c c c c c) (\f x. f (f x))")
    assert count_exact(source, c661_db) == 1
    observer = ("a", y_db, walk_db)
    observed = ("a", observer, source)
    assert max_free(observed) == 0

    framed = wrap_dummy(observed, 2)
    assert framed == ("l", ("l", observed))
    assert not has_free_var(framed[1], 0) and not has_free_var(framed[1][1], 0)

    prefix_live, body_bits = handoff_prefix(observed, READER_961)
    word, packet_length = handoff(observed, READER_961)
    assert packet_length == 3809 == meta["packet_bits"]
    assert len(word) == 13803 and len(cells(word)) == 27606 == meta["handoff_cells"]
    assert sha256_str(cells(word)) == HANDOFF_HASH == meta["handoff_sha256"]

    decoded_framed, trailer = decode_p3(body_bits + "00000", 0)
    assert trailer == "00000" and decoded_framed == framed
    decoded_observed = decoded_framed[1][1]
    assert max_free(decoded_observed) == 0 and decoded_observed == observed

    check_pure_beta_self_tests(y_bits)
    conv = Conversion(eta=False)
    assert conv.equal(encode_blc(decoded_observed), encode_blc(observed), [y_bits, c661_bits])
    print("[PASS 3/6] Strict pure-beta (eta=False) + negative controls, max_free=0 & handoff SHA-256", flush=True)

    # 4. Open-walk 597 lower bound, poisoned-trap [TRAP_0..TRAP_3, H] soundness & abstract contractions.
    w_walk = "1" + READER_961 + expand_bits(encode_p3(walk_db, 0))
    st_w, _, _, _, _, rem_w = run_spine(parse_polish_forest(w_walk), max_steps=10000)
    assert st_w.startswith("UF0@") and len(rem_w) == 3 and rem_w[:2] == [0, 0]
    compiled_walk = rem_w[2]
    st_d, var_d, k_d, s_d, n_d, _ = run_spine(
        [compiled_walk, ("TRAP", "ENV"), ("VAR", "W"), ("VAR", "N"), 0], max_steps=10000
    )
    assert (st_d, var_d, k_d, s_d, n_d) == ("VAR", "N", 35, 32, 67)
    walk_lb = 7 * k_d + 11 * s_d
    assert walk_lb == 597

    traps = [("TRAP", "T0"), ("TRAP", "T1"), ("TRAP", "T2"), ("TRAP", "T3"), 0]

    # Wrapped I poisoned-trap check.
    id_prefix, _ = handoff_prefix(compile_lam(r"\x. x")[0], READER_961)
    st_i, _, k_i, s_i, n_i, _ = run_spine(parse_polish_forest(id_prefix) + traps, max_steps=10000)
    assert (st_i, k_i, s_i, n_i) == ("HALT_0", 154, 169, 323)

    # Finite controls: clock_0..2 and Scott_0..2 under poisoned traps [TRAP_0..TRAP_3, H].
    tests = {}
    for name, clk in (("clock_0", r"\d z. z"), ("clock_1", r"\d z. d z"), ("clock_2", r"\d z. d (d z)")):
        sub = replace_closed(source, c661_db, compile_lam(clk)[0])
        tests[name] = ("a", observer, sub)
    num = compile_lam(r"\s z. z")[0]
    for i in range(3):
        tests[f"Scott_{i}"] = ("a", observer, num)
        num = ("l", ("l", ("a", ("v", 1), num)))

    halts: dict[str, int] = {}
    for name, term in tests.items():
        tp, _ = handoff_prefix(term, READER_961)
        status, _, _, _, steps, _ = run_spine(parse_polish_forest(tp) + traps, max_steps=5000000)
        assert status == "HALT_0", (name, status, steps)
        halts[name] = steps
    assert halts == {
        "clock_0": 242943, "clock_1": 268889, "clock_2": 445737,
        "Scott_0": 2520, "Scott_1": 3174, "Scott_2": 3877,
    }

    # Negative trap test: replacing T4 with TRAP_4 on Scott_0 must trigger at step 2520.
    s0_prefix, _ = handoff_prefix(tests["Scott_0"], READER_961)
    try:
        run_spine(parse_polish_forest(s0_prefix) + traps[:4] + [("TRAP", "T4")], max_steps=10000)
    except TrapEvaluatedError as exc:
        assert (exc.trap_name, exc.step) == ("T4", 2520)
    else:
        raise AssertionError("Expected TRAP_4 to trigger on Scott_0")

    # 500,000 live full-clock safe contractions with poisoned [TRAP_0..TRAP_3, H].
    st_live, _, _, _, n_live, _ = run_spine(parse_polish_forest(prefix_live) + traps, max_steps=500000)
    assert (st_live, n_live) == ("ALIVE@500000", 500000)

    # Abstract contract() replay across returns 0..150.
    words_150 = [word]
    for _ in range(150):
        words_150.append(contract(words_150[-1]))
    assert 2 * len(words_150[0]) == PINNED_FIRST_PORT[4] == 27606
    assert 2 * len(words_150[132]) == PINNED_LAST_PORT[4] == 39552
    assert 2 * len(words_150[150]) == PINNED_PORT_150[4] == 56790
    print("[PASS 4/6] Open-walk lb=597, poisoned traps, clock_0..2/Scott_0..2/500k ALIVE & 150 contracts", flush=True)

    # 5. Clean-room embedded C99 51-state evaluator HALT_Z checks (< 2s).
    bare_scott_words = build_bare_safe_ski_scott_words()
    scott_moves = run_c99_eval_checks(table[off:], bare_scott_words)
    print(
        f"[PASS 5/6] C99 51-state literal HALT_Z on H/KHH/IH & bare SKI->H Scott_0..2 "
        f"({scott_moves['Scott_0']:,} / {scott_moves['Scott_1']:,} / {scott_moves['Scott_2']:,}, final_ones=0)",
        flush=True,
    )

    # Optional full blank-tape + 150-return (+ optional wrapped I) C99 replay.
    if args.replay:
        first_port, last_port, port_150, id_moves = run_c99_replay(
            table, off, incoming[0][0], words_150, args.replay_identity
        )
    else:
        first_port, last_port, port_150, id_moves = (
            PINNED_FIRST_PORT, PINNED_LAST_PORT, PINNED_PORT_150, PINNED_IDENTITY_HALT
        )

    # 6. Read-only exact equality check against verification.json.
    receipt = {
        "table_file_sha256": sha256_bytes(raw),
        "states": n,
        "graph_reachable_states": len(seen),
        "unique_halt_arm": halt_arms[0],
        "writer_to_receiver_arm": incoming[0],
        "receiver_arms_checked": 102,
        "receiver_windows_checked": 70,
        "checkpoints": 133,
        "port_record_fields": ["return", "steps", "state", "head", "cells"],
        "first_port": first_port,
        "last_port": last_port,
        "port_150": port_150,
        "open_walk_demand_moves_lower_bound": walk_lb,
        "full_clock_safe_abstract_contractions": n_live,
        "finite_control_halt_contractions": halts,
        "physical_bare_scott_halts_from_evaluator_entry": scott_moves,
        "physical_identity_halt_from_evaluator_entry": id_moves,
    }
    recorded = json.loads((HERE / "verification.json").read_text(encoding="utf-8"))
    assert recorded == receipt, f"verification.json mismatch:\nrecorded={recorded}\nreceipt={receipt}"
    print("[PASS 6/6] Exact read-only match against verification.json", flush=True)


if __name__ == "__main__":
    main()
