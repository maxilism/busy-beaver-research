#!/usr/bin/env python3
"""Self-contained, offline verification script for the sealed ZFC binary Turing machines.

Supports all 4 archived champions (522, 523, 529, 645 states) with zero external
repository paths or precompiled binaries. Requires Python 3.10+ (stdlib only) and
a C99 compiler (cc, gcc, or clang, configurable via the CC environment variable).

Verifies all 6 soundness layers from scratch:
  1. Table structure (N = boot + 51), compact full_table SHA-256, global HALT 'Z'
     arm audit (requiring 1 unique global Z arm for 522, 523, 645 and transparently
     verifying unhit_dead_boot_z = [(427, 1), (434, 1)] for 529), 0 eval->boot
     escapes, and unique boot->eval crossing to off + 6 (D0:0).
  2. Exact 102/102 Delta_2_EFB v8 evaluator arms and 70/70 two-cell macro windows.
  3. Strict pure-beta (eta=False) Conversion().equal equivalence of blc_std against
     its embedded textbook reference:
       - ZF-2 (Sep' + GC, Delta_0 over HF**) for 522 and 523,
       - ZF-3 (Ext + Sep' + GC, Delta_0 over HF**) for 529,
       - Classic 2CM ZF-4 (audited BB(661) worker.lam count661) for 645,
     holding Y and the church clock C661 = 2^{65536} opaque.
  4. Exact P3 parity packet reconstruction, dummy-lambda wrapper soundness, tail
     validity, and exact handoff tape match against want_2bit.
  5. Small-clock literal halting (D^1 and D^2 for ZF-2/ZF-3, D^0 and D^1 for
     Classic 2CM ZF-4), dummy-tail invariance check, Scott walk S_0..S_2 halting,
     literal 51-state C99 Delta_2_EFB HALT_Z on wrapped I (compiled in a temporary
     directory that is deleted automatically), and 500,000 K/S returns ALIVE on
     the real C661 handoff word with 0 unsafe arities.
  6. Exact contract() replay across returns 0..150, matching recorded physical cell
     counts in checkpoints_summary or trace_boot with 0 unsafe words.
"""
from __future__ import annotations

from functools import cache
import gc
import gzip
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

DEFAULT_CHAMPIONS = (
    "champion_522_zf2.json.gz",
    "champion_523_zf2.json.gz",
    "champion_529.json.gz",
    "champion_645_classic_2cm_zf4.json.gz",
)

RECEIVER_TABLE_SHA256 = "480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a"
CHAMPION_529_TABLE_SHA256 = "ffc976c32048181ee9684b545459f13c04511877c6cd3ba45f1b0e17fca31572"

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

# Audited Classic 2CM ZF-4 reference definitions (identical to published BB(661) worker.lam).
WORKER_LAM_661 = {
    "Y": "(lam f ((lam x (f (x x))) (lam x (f (x x)))))",
    "eq": "((lam q ((lam ep ((lam f1 ((lam f2 (Y (lam e (lam x (lam y (x (y (lam a (lam b a)) f2 f1 f2) (lam i1 (lam j1 (y (lam a (lam b b)) (ep q i1 j1) f1 f2))) (lam a1 (y (lam a (lam b b)) f2 (e a1) f2)) (lam a1 (lam b1 (y (lam a (lam b b)) f2 f1 (ep e a1 b1)))))))))) (lam _ f1))) (lam _ (lam a (lam b b))))) (lam c (lam a1 (lam b1 (lam a2 (lam b2 (c a1 a2 (c b1 b2) (lam a (lam b b)))))))))) (Y (lam e (lam a (lam b (a (lam ap (b (e ap) (lam a (lam b b)))) (b (lam _ (lam a (lam b b))) (lam a (lam b a)))))))))",
    "gN": "(Y (lam g (lam n (lam c (n (lam p (lam a (g p (lam k (c (lam _s (lam _z (_s k))))) (c (lam a (lam b b)) a)))) (c (lam a (lam b b))))))))",
    "g2": "((lam exact (lam n (lam c (gN n (lam k (exact k c)))))) (lam n ((lam N ((lam gn (Y (lam gl (lam m (lam cl (m (lam mp (lam a ((lam go_tl (gn (lam q1 (go_tl (lam _i (lam _d (_i q1))))) (gn (lam qz (gn (lam qnz (go_tl (lam _i (lam _d (_d qz qnz))))))) a))) (lam ins (gl mp (lam tl (cl (lam _c (lam _n (_c ins tl)))))))))) (cl (lam a (lam b b))))))) N)) (gN N))) (lam _s (lam _z (_s n))))))",
    "e2": "((lam nt (lam P (Y (lam e (lam q (lam a (lam b (lam ac (q (lam k ((lam e1 (nt P k (lam q1 (e1 q1 (lam _s (lam _z (_s a))))) (lam qz (lam qnz (a (e1 qnz) (e1 qz (lam a (lam b b)))))))) (lam nq (lam nb (e nq b nb (lam _s (lam _z (_s ac)))))))) ac)))))) (lam _s (lam _z (_s (lam a (lam b b))))) (lam a (lam b b)) (lam a (lam b b))))) (Y (lam nt (lam xs (lam k (xs (lam h (lam t (k (nt t) h))) (lam x x)))))))",
    "D": "((lam In ((lam Bt ((lam Al ((lam Im ((lam I0 ((lam Ng ((lam BA ((lam Sb ((lam Ex ((lam An ((lam gT ((lam hF (lam n (lam _s (lam _z (_s (gT n (lam th (g2 n (lam P (eq th (hF P) (e2 P) (lam x x))))) n)))))) ((lam s ((lam s2 ((lam n1 ((lam n3 ((lam n5 ((lam n7 ((lam Eq ((lam Zr ((lam Up ((lam DP ((lam HD ((lam ST ((lam st0 ((lam mtr (lam P (Y (lam go (lam xs (lam q (lam acc (xs (lam ins (lam tl (Ex (go tl (s q) (An acc (BA (s q) (mtr ins))))))) acc))))) P (lam a (lam b b)) st0))) (lam ins (DP (DP (ins (lam q1 (ST q1 (Up n1 n7 n7))) (lam qz (lam qnz ((lam z3 (An (Im z3 (ST qz (Zr n1))) (Im (Ng z3) (ST qnz (Up n7 n1 n1))))) (Zr n3)))))))))) (Ex (HD n1 (An (Zr n3) (Zr n1)))))) (lam tgt (lam cb (tgt (lam k (HD (s (s2 (s2 k))) (An (Eq n3 n5) cb))) (Ng Bt)))))) (lam d (lam bd (An (I0 d) (DP (DP bd))))))) (lam bd (Ex (Ex (An (Ex (An (Up (lam a (lam b b)) (s n1) n1) (Up n3 (s n1) (lam a (lam b b))))) bd)))))) (lam u (lam a (lam b (An (In a u) (An (In b u) (BA (s u) (Im (Ng (Eq (lam a (lam b b)) (s a))) (Eq (lam a (lam b b)) (s b))))))))))) (lam x (Al (Ng (I0 (s x))))))) (lam x (lam y (An (Sb x y) (Sb y x)))))) (s2 n5))) (s2 n3))) (s2 n1))) (s (lam a (lam b b))))) (lam u (s (s u))))) (lam n (lam _s (lam _z (_s n))))))) ((lam s ((lam n1 ((lam ef ((lam emX ((lam emUI ((lam emXY ((lam emXYZ ((lam mV ((lam gF (Y (lam g (lam n (lam c (n (lam p (lam a (gF p (lam x (lam a1 (emX mV c x (gN p (emUI mV c x) (gF p (lam y (lam a2 (emXY c x y (gF p (emXYZ c x y) a2)))) a1))))) (g p (lam t1 (lam a3 (c t1 (c (Al t1) (t1 a3 (lam _ (lam _ a3)) (lam _ a3) (lam fa (lam fb (g p (lam t2 (eq fa t2 (c fb) (lam x x))) a3)))))))) a)))) (ef c))))))) (Y (lam g (lam n (lam c (n (lam p (lam a (gN p (lam i (gN p (lam j (c (In i j))))) (g p (lam x (lam a1 (g p (lam y (c (Im x y))) (c (Al x) (c x a1))))) a)))) (c Bt)))))))) (Y (lam mv (lam m (lam f (f Bt (lam i (lam j (In (m i) (m j)))) (lam a (Al (mv (lam n (n (lam p (lam _s (lam _z (_s (m p))))) (lam a (lam b b)))) a))) (lam a (lam b (Im (mv m a) (mv m b))))))))))) (lam c (lam x (lam y (lam z (c (Im (Im x (Im y z)) (Im (Im x y) (Im x z)))))))))) (lam c (lam x (lam y (lam a (c (Im x (Im y x)) (c (Im (Al (Im x y)) (Im (Al x) (Al y))) a)))))))) (lam mV (lam c (lam x (lam k (c (Im (Al x) (mV (lam j (j (lam x x) k)) x))))))))) (lam mV (lam c (lam x (lam a ((lam s3 ((lam m2 ((lam sx ((lam rh ((lam f6 (c (Ex (Al (An (Im (I0 n1) rh) (Im rh (I0 n1))))) (c (Ex (An (Im sx (In n1 (lam a (lam b b)))) (BA n1 (An (Ex (m2 n1 (lam a (lam b b)) (lam r (s (s (s3 r)))))) (Al (Im (Sb (lam a (lam b b)) n1) (Im (Ex f6) (Ex (An (I0 (s (s n1))) f6))))))))) (c (Im (Ng (Ng x)) x) (c (Im x (Al sx)) a))))) (m2 (lam a (lam b b)) n1 (lam r (s3 (s3 r)))))) (An (I0 (s n1)) (mV (lam n (n s3 (lam a (lam b b)))) x)))) (mV s x))) (lam v0 (lam v1 (lam fr (mV (lam n (n (lam p (p fr v1)) v0)) x)))))) (lam u (s (s (s u))))))))))) (lam c (lam a (c (Im (Sb (s n1) n1) (Im (Sb n1 (s n1)) (Im (In (s n1) (lam a (lam b b))) (In n1 (lam a (lam b b)))))) (c (Im (BA n1 (Ng (BA n1 (Ng (I0 (s n1)))))) (Al (Ng (I0 n1)))) a)))))) (s (lam a (lam b b))))) (lam n (lam _s (lam _z (_s n))))))) (lam a (lam b (Ng (Im a (Ng b))))))) (lam a (Ng (Al (Ng a)))))) (lam p (lam u (BA (lam _s (lam _z (_s p))) (I0 (lam _s (lam _z (_s u))))))))) (lam u (lam b (Al (Im (I0 u) b)))))) (lam a (Im a Bt)))) (lam y (In (lam a (lam b b)) y)))) (lam x (lam y (lam _b (lam _i (lam _a (lam _p (_p x y))))))))) (lam x (lam _b (lam _i (lam _a (lam _p (_a x)))))))) (lam _b (lam _i (lam _a (lam _p _b)))))) (lam x (lam y (lam _b (lam _i (lam _a (lam _p (_i x y))))))))",
    "zero": "(lam a (lam b b))",
    "count661": "((lam c (c c c c c)) (lam f (lam x (f (f x)))))",
}

# Clean-room 51-state C99 evaluator runner compiled into a temporary directory.
HALT_C99_SRC = r"""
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
        int base = 500000;
        int len = (int)strlen(buf);
        for (int i = 0; i < len; i++) {
            tape[base + i] = (unsigned char)(buf[i] - '0');
        }
        int pos = base;
        int lo = base;
        int hi = base + len - 1;
        int q = 6;
        long long mv = 0;
        for (mv = 1; mv <= 2000000000LL; mv++) {
            if (pos < lo) lo = pos;
            if (pos > hi) hi = pos;
            int s = tape[pos];
            int old_q = q;
            tape[pos] = (unsigned char)W[q][s];
            pos += D[q][s];
            q = N[q][s];
            if (q == -1) {
                long long ones = 0;
                for (int i = lo; i <= hi; i++) ones += tape[i];
                printf("HALT_Z moves=%lld old_q=%d sym=%d final_ones=%lld\n", mv, old_q, s, ones);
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


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("ascii")).hexdigest()


def parse_bits(bits: str, depth: int = 0):
    if not bits or not set(bits) <= {"0", "1"}:
        raise ValueError("Expected bare ASCII bits")
    pos = 0
    n = len(bits)

    def read(scope: int):
        nonlocal pos
        if pos >= n:
            raise ValueError("Truncated term")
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
        raise ValueError(f"Invalid tag at {pos - 2}")

    term = read(depth)
    if pos != n:
        raise ValueError(f"Trailing bits: {n - pos}")
    return term


def encode(term) -> str:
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
            raise ValueError(f"Cannot encode {tag}")

    go(term)
    return "".join(out)


def map_vars(term, fn, depth: int = 0):
    tag = term[0]
    if tag == "v":
        return fn(term[1], depth)
    if tag == "l":
        return ("l", map_vars(term[1], fn, depth + 1))
    return ("a", map_vars(term[1], fn, depth), map_vars(term[2], fn, depth))


def shift(term, d: int, cutoff: int = 0):
    return map_vars(term, lambda k, dep: ("v", k + d) if k >= cutoff + dep else ("v", k))


def named_lam(text: str):
    lexer = re.compile(r"--[^\n]*|[\\().=]|[a-zA-Z_][a-zA-Z_0-9']*|\s+")
    tokens: list[str] = []
    pos = 0
    while pos < len(text):
        m = lexer.match(text, pos)
        if m is None:
            raise ValueError(f"Invalid character at offset {pos}: {text[pos:pos + 20]!r}")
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
            raise ValueError(f"Expected {expected}, found {tok} near {tokens[max(0, i - 3):i + 3]}")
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
        raise ValueError(f"Trailing token {peek()}")
    return res


def lower(term, env=()):
    if isinstance(term, str):
        if term == "_":
            raise ValueError("Cannot reference anonymous binder '_'")
        if term not in env:
            raise ValueError(f"Unbound variable {term!r}")
        return ("v", env.index(term))
    if term[0] == "l":
        return ("l", lower(term[2], (term[1],) + env))
    return ("a", lower(term[1], env), lower(term[2], env))


def compile_lam(text: str):
    db = lower(named_lam(text))
    bits = encode(db)
    assert parse_bits(bits) == db
    return db, bits


def named_sexp(expression: str):
    tokens = iter(re.findall(r"[()]|[^\s()]+", expression))

    def parse(token):
        if token != "(":
            assert token != ")"
            return token
        tag = next(tokens)
        if tag == "lam":
            var = next(tokens)
            result = ("l", var, parse(next(tokens)))
            assert next(tokens) == ")"
            return result
        result = parse(tag)
        for token in tokens:
            if token == ")":
                return result
            result = ("a", result, parse(token))
        raise ValueError("Unclosed application")

    tree = parse(next(tokens))
    assert next(tokens, None) is None
    return tree


def debruijn_sexp(node, env=()):
    if isinstance(node, str):
        return ("v", env.index(node))
    if node[0] == "l":
        return ("l", debruijn_sexp(node[2], (node[1],) + env))
    return ("a", debruijn_sexp(node[1], env), debruijn_sexp(node[2], env))


class Conversion:
    """Explicit de Bruijn pure-beta (eta=False) normalizer with opaque subterm freezing."""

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


def build_zfc_hf(with_ext: bool, cons_first: bool, clock_expr: str = r"((\c. c c c c c) (\f x. f (f x)))") -> str:
    """Textbook ZF-2 (with_ext=False) or ZF-3 (with_ext=True) Delta_0-over-HF** Scott numeral."""
    if cons_first:
        L = r"(\a b. b)"
        N_def = r"(\a b n l. n a b)"

        def M(t, oc, on):
            return rf"({t} {oc} {on})"

        eq_def = r"Y (\e x t y. x (\a b. y (\c. e b (e a t c)) (\z. z)) (y (\_ _ z. z) t))"
    else:
        L = r"(\a b. a)"
        N_def = r"(\a b l n. n a b)"

        def M(t, oc, on):
            return rf"({t} {on} {oc})"

        eq_def = r"Y (\e x t y. x (y t (\_ _ z. z)) (\a b. y (\z. z) (\c. e b (e a t c))))"

    Z0 = r"(\a b. b)"
    un_h_body = M("h", r"(\_ _ _. ac0)", "ok")
    un_z_body = M("z", r"(\h. " + un_h_body + ")", "ac0")
    un_xs_body = M("xs", r"(\v t. ev (N v env) xb (bl t kt2) (bl t kf))", "kt2")
    un_local = (
        r"((\un. un (un (un (\up. le up (\vu. Y (\bl xs kt2. "
        + un_xs_body
        + r") vu kt)))) xa) "
        + r"(\ok z. " + un_z_body + "))"
    )
    lk_i_body = M("i", r"(\_ p. lk t p ok)", r"(ok h)")
    lk_def = r"Y (\lk e i ok. " + M("e", r"(\h t. " + lk_i_body + ")", "ac0") + ")"
    ev_ys_body = M("ys", r"(\h t. eq vi (\_. kt) h (m t))", "kf")
    ev_in_b = r"(\i j. le i (\vi. le j (\vj. Y (\m ys. " + ev_ys_body + r") vj)))"
    ev_in = "(" + M("b", ev_in_b, "kf") + ")"
    ev_im = r"((\eb. ev env a (eb kt kf) (eb kt kt)) (ev env b))"
    ev_b_body = M("b", r"(\_ _. " + ev_im + ")", un_local)
    ev_a_body = M("a", r"(\xa xb. " + ev_b_body + ")", ev_in)
    ev_f_body = M("f", r"(\a b. " + ev_a_body + ")", "ac0")
    ev_def = (
        "(let lk = " + lk_def + r" in Y (\ev env. let le = lk env in \f kt kf. "
        + ev_f_body + "))"
    )
    search_def = rf"""(\phi ac0.
      let ev = {ev_def} in
      Y (\sr cur ac.
        cur (\t nx. ev (N t {L}) phi nx ac)
            (sr (cur (\h r c2. r (\s a. c2 s (c2 (N h s) a))) (\c2. c2 {L})) (\s z. s ac)))
        (\c. c {L}) ac0)"""
    mth_a2 = M("a2", r"(\hf1 phi. eq (N (N b2 b1) hf1) (search phi) HF2)", r"(\z. z)")
    mth_a1 = M("a1", r"(\a2 b2. " + mth_a2 + ")", r"(\z. z)")
    mth_th = M("th", r"(\a1 b1. " + mth_a1 + ")", "th")
    mth_def = r"(\HF2 th. " + mth_th + ")"
    branch_B = rf"(let search = {search_def} in let mth = {mth_def} in \gt_of HF2. let m = mth HF2 in {clock_expr} (\n s0 z. s0 (gt_of n m n)) {Z0})"

    lift_def = r"(\m n. " + M("n", r"(\_ p. s (m p))", L) + ")"
    mv_in = "(" + M("b", r"(\i j. In (m i) (m j))", "f") + ")"
    mv_al_im = r"(\_ _. " + M("b", r"(\_ _. N (mv m a) (mv m b))", r"(Al (mv (lift m) a))") + ")"
    mv_a_body = M("a", mv_al_im, mv_in)
    mV_def = r"Y (\mv m f. " + M("f", r"(\a b. " + mv_a_body + ")", "n1") + ")"

    if with_ext:
        ext_ax = r"(N S01 (N (B2 (I0 n1)) (N (I0 n2) (In n1 n2))))"
        gt0 = rf"(\G c a. c {ext_ax} (G c a))"
    else:
        gt0 = r"(\z. z)"

    sep_gc = rf"""(
      let sx = mV (lift s) x in
      let nf = mV (lift (lift I0)) x in
      c (N (Ng (Ng x)) x)
        (c (Ng (Al (N (B1 sx) (Ng (B2 (N sx (I0 n1)))))))
          (c (Ng (Al (N (s (Al n1)) (Ng (B1 (Al (N S01 (N (BA (I0 n1) nf) (Al nf)))))))))
            (gt (\c2 w2. c2 x (G c2 w2)) (\b. c (N x b)) a1))))"""

    ui_sub = M("j", r"(\a b. b)", "k")
    al_e = rf"(gn (\k. c (mV (\j. {ui_sub}) fa)))"
    mp_fb = M("fb", r"(\_ _. rG (eq fa (c fb)))", al_e)
    mp_al = "(" + M("t1", r"(\fa fb. " + mp_fb + ")", "t1") + " a3)"

    gn0 = rf"(\c. c {L})"
    gf0 = r"(\c. c n1)"
    gn_next = rf"(\c a. c {L} (gn (\j. c (s j)) a))"
    gf_next = rf"(\c a. gn (\i. gn (\j. c (In i j))) (gf (\x a1. gf (\y. c (N x y)) (c (Al x) (c x a1))) a))"
    gt_next = rf"""(\G c a.
      let rG = gt G in
      gf (\x a1. {sep_gc})
        (gt (\c2. G (\f. c2 (mV s f))) (\b. c (Al b))
          (rG (\t1 a3. c t1 {mp_al}) a)))"""

    gt_of = rf"(let lift = {lift_def} in let mV = {mV_def} in Y (\s0 gf gn gt n. n (\p. s0 {gf_next} {gn_next} {gt_next} p) (gt (\c w. w))) {gf0} {gn0} {gt0})"
    HF2_def = r"(N n2 (Al (N (Al (B2 (N (B2 S01) (In n1 n2)))) (B1 (In n2 n1)))))"

    return rf"""
let Y = \f. (\x. x x) (\x. f (x x)) in
(\N eq.
  (\run.
    let s = N {L} in
    let n1 = s {L} in
    let n2 = s n1 in
    let In = \i j. s (N i j) in
    let Al = \x. N x {L} in
    let I0 = \x. s (s x) in
    let Ng = \a. N a n1 in
    let BA = \u b. Al (N (I0 u) b) in
    let B1 = BA n1 in
    let B2 = BA n2 in
    let S01 = B1 (I0 n2) in
    run {gt_of} {HF2_def}
  )
  {branch_B}
)
({N_def})
({eq_def})
"""


def build_classic_2cm_zf4():
    """Rebuild the audited Classic 2CM ZF-4 BB(661) numeral and its standard Y/C661 terms."""
    defs = {k: named_sexp(v) for k, v in WORKER_LAM_661.items()}
    num = ("a", ("a", defs["count661"], "D"), defs["zero"])
    for var in reversed(("Y", "eq", "gN", "g2", "e2", "D")):
        num = ("a", ("l", var, num), defs[var])
    return debruijn_sexp(num), debruijn_sexp(defs["Y"]), debruijn_sexp(defs["count661"])


def check_receiver(table, off: int):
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


def take(word: str):
    slots = 1
    for end, char in enumerate(word, 1):
        slots += 1 if char == "1" else -1
        if slots == 0:
            return word[:end], word[end:]
    raise ValueError("Incomplete Polish combinator tree")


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


def encode_p3(tree, f3: int) -> str:
    tag = tree[0]
    if tag == "v":
        n = tree[1]
        return "0" + "1" * (n // 2) + "0" + str((n % 2) ^ f3)
    if tag == "l":
        return "10" + encode_p3(tree[1], f3)
    return "11" + encode_p3(tree[1], f3) + encode_p3(tree[2], f3)


def strict_run(w: str, max_steps: int = 5000000):
    w = w.lstrip("1")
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
    stack = list(reversed(forest))
    for step in range(max_steps):
        head = stack.pop()
        while head != 0:
            stack.append(head[1])
            head = head[0]
        if not stack:
            return "HALT_0", step
        x = stack.pop()
        if x == 0:
            if len(stack) < 2:
                return f"UF0@{step}", step
            a = stack.pop()
            stack.pop()
            stack.append(a)
        elif isinstance(x, tuple) and x[0] == 0:
            if len(stack) < 2:
                return f"UF1@{step}", step
            a = x[1]
            b = stack.pop()
            c = stack.pop()
            stack.append((b, c))
            stack.append(c)
            stack.append(a)
        else:
            return f"UNSAFE@{step}", step
    return f"ALIVE@{max_steps}", max_steps


def replace_closed(term, target, repl, depth: int = 0):
    if term == target:
        return shift(repl, depth) if depth > 0 else repl
    if term[0] == "l":
        return ("l", replace_closed(term[1], target, repl, depth + 1))
    if term[0] == "a":
        return ("a", replace_closed(term[1], target, repl, depth), replace_closed(term[2], target, repl, depth))
    return term


def count_exact(term, target) -> int:
    if term == target:
        return 1
    if term[0] == "l":
        return count_exact(term[1], target)
    if term[0] == "a":
        return count_exact(term[1], target) + count_exact(term[2], target)
    return 0


def has_free_var(term, target_idx: int, depth: int = 0) -> bool:
    tag = term[0]
    if tag == "v":
        return term[1] == target_idx + depth
    if tag == "l":
        return has_free_var(term[1], target_idx, depth + 1)
    return has_free_var(term[1], target_idx, depth) or has_free_var(term[2], target_idx, depth)


def wrap_dummy(t, n_dummy: int):
    out = t
    for _ in range(n_dummy):
        out = ("l", shift(out, 1))
    return out


def wrap_term(t, wrap_mode: str, n_dummy: int):
    if wrap_mode == "raw":
        assert n_dummy == 0
        return t
    w = wrap_dummy(t, n_dummy)
    if wrap_mode == "dummy":
        return w
    if wrap_mode == "app_id":
        return ("a", ("l", ("v", 0)), w)
    raise ValueError(f"Unknown wrap_mode: {wrap_mode}")


def compile_halt_runner(tmpdir: Path) -> Path:
    cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No C99 compiler found (set CC or install cc/gcc/clang)")
    src = tmpdir / "run_d2_halt.c"
    exe = tmpdir / "run_d2_halt"
    src.write_text(HALT_C99_SRC, encoding="ascii")
    subprocess.run(
        [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
        check=True,
    )
    return exe


def verify_champion(champ_path: Path, halt_exe: Path):
    raw_bytes = champ_path.read_bytes()
    data = json.loads(gzip.decompress(raw_bytes) if champ_path.suffix == ".gz" else raw_bytes)
    w = data["winner"] if "winner" in data else data
    meta = w.get("meta", {})
    rows = w["full_table"]
    n = w["states"]
    off = w["boot_states"]
    theory_str = str(meta.get("theory", ""))
    is_classic_2cm = ("Classic 2CM" in theory_str) or ("ZF-4" in theory_str)
    is_zf2 = "ZF-2" in theory_str

    print(f"=== VERIFYING {n}-STATE ZFC CHAMPION ({champ_path.name}) ===", flush=True)

    # 1. Table structure, SHA-256, global Z-arm audit, crossings, and 0 escapes
    assert n == len(rows) == off + 51, (n, len(rows), off)
    t_sha = sha256_str(json.dumps(rows, separators=(",", ":")))
    assert t_sha == w["table_sha256"], (t_sha, w["table_sha256"])
    assert all(
        len(row) == 2
        and all(
            b in (0, 1) and d in ("L", "R") and (q == "Z" or (isinstance(q, int) and 0 <= q < n))
            for b, d, q in row
        )
        for row in rows
    )
    z_arms = [(i, s) for i, row in enumerate(rows) for s, arm in enumerate(row) if arm[2] == "Z"]
    boot_z = [(i, s) for i, s in z_arms if i < off]
    eval_z = [(i, s) for i, s in z_arms if i >= off]
    escapes = [
        (i, s, arm)
        for i, row in enumerate(rows[off:], start=off)
        for s, arm in enumerate(row)
        if isinstance(arm[2], int) and arm[2] < off
    ]
    assert len(escapes) == 0, f"Unexpected eval->boot escapes: {escapes}"
    assert eval_z == [(off + 34, 0)] and rows[off + 34][0] == [0, "L", "Z"], f"Bad eval Z arms: {eval_z}"
    if n == 529 and t_sha == CHAMPION_529_TABLE_SHA256:
        assert boot_z == [(427, 1), (434, 1)], f"Unexpected boot Z arms on 529: {boot_z}"
        z_summary = f"1 eval Z arm ({eval_z[0]}) + 2 dead boot Z arms: unhit_dead_boot_z={boot_z}"
    else:
        assert len(boot_z) == 0 and len(z_arms) == 1, f"Expected 1 global Z arm, got global={z_arms}"
        z_summary = f"1 unique global Z arm ({eval_z[0]})"

    entry = off + 6
    crossings = [
        (i, s, arm)
        for i, row in enumerate(rows[:off])
        for s, arm in enumerate(row)
        if isinstance(arm[2], int) and arm[2] >= off
    ]
    assert len(crossings) == 1 and crossings[0][2] == [0, "R", entry], f"Bad crossings: {crossings}"
    assert rows[off + 41][0] == [0, "R", entry]
    print(
        f"  [PASS 1/6] Table ({n} = {off} boot + 51 eval, sha256={t_sha[:16]}...), "
        f"{z_summary}, 1 crossing, 0 escapes",
        flush=True,
    )

    # 2. Exact 102/102 Delta_2_EFB v8 evaluator arms + 70/70 macro windows
    check_receiver(rows, off)
    print("  [PASS 2/6] Exact 102/102 Delta_2_EFB v8 evaluator arms + 70/70 macro windows", flush=True)

    # 3. Strict pure-beta (eta=False) Conversion().equal against embedded textbook reference
    walk_db = compile_lam(r"\w n. n w (\x. x)")[0]
    cand_db = parse_bits(w["blc_std"])
    if is_classic_2cm:
        ref_num, Y_db, C661_db = build_classic_2cm_zf4()
        ref_walked = ("a", ("a", Y_db, walk_db), ref_num)
        th_label = "Classic 2CM ZF-4 (worker.lam count661)"
    else:
        Y_db = compile_lam(r"\f. (\x. x x) (\x. f (x x))")[0]
        C661_db = compile_lam(r"(\c. c c c c c) (\f x. f (f x))")[0]
        cf = bool(meta["cf"])
        ref_num = compile_lam(build_zfc_hf(with_ext=(not is_zf2), cons_first=cf))[0]
        ref_walked = ("a", ("a", Y_db, walk_db), ref_num)
        th_name = "ZF-2 (Sep'+GC)" if is_zf2 else "ZF-3 (Ext+Sep'+GC)"
        th_label = f"{th_name} Delta_0 over HF** (cf={cf})"

    gc.collect()
    conv = Conversion(eta=False)
    assert conv.equal(encode(ref_walked), w["blc_std"], [encode(Y_db), encode(C661_db)])
    del conv
    gc.collect()
    assert count_exact(cand_db, C661_db) == 1
    print(f"  [PASS 3/6] Strict pure-beta (eta=False) Conversion().equal to ((Y walk) {th_label})", flush=True)

    # 4. Exact P3 packet reconstruction, dummy-binder check, and handoff tape match
    f3 = int(meta.get("f3", 0))
    n_dummy = int(meta.get("n_dummy", 0))
    wrap_mode = str(meta.get("wrap_mode", "raw" if (is_classic_2cm and "n_dummy" not in meta) else "dummy"))
    tail = str(meta.get("tail", "0" * (3 + n_dummy)))
    assert len(tail) == 3 + n_dummy and tail[-1] == "0" and set(tail) <= {"0", "1"}, f"Bad tail: {tail!r}"
    wrapped_db = wrap_term(cand_db, wrap_mode, n_dummy)
    # Confirm every outer dummy lambda binder is strictly unused
    inner = wrapped_db
    for k in range(n_dummy):
        assert inner[0] == "l"
        assert not has_free_var(inner[1], 0), f"Dummy binder {k} is unexpectedly referenced"
        inner = inner[1]
    pkt_expected = encode_p3(wrapped_db, f3) + tail
    assert pkt_expected == w["pkt"], f"Packet mismatch: len {len(pkt_expected)} vs {len(w['pkt'])}"
    exp_pay = "".join("0" if c == "0" else "10100" for c in pkt_expected)
    want_2bit = w["want_2bit"]
    assert len(want_2bit) % 2 == 0 and all(want_2bit[i] == "1" and want_2bit[i + 1] in ("0", "1") for i in range(0, len(want_2bit), 2))
    handoff_word = "".join(want_2bit[i + 1] for i in range(0, len(want_2bit), 2))
    assert handoff_word.endswith(w["reader"] + exp_pay)
    lead_ones = handoff_word[: len(handoff_word) - len(w["reader"] + exp_pay)]
    assert set(lead_ones) <= {"1"} and len(lead_ones) >= 1, f"Bad lead_ones: {lead_ones!r}"
    print(
        f"  [PASS 4/6] Exact packet ({len(pkt_expected)}b, wrap={wrap_mode}:{n_dummy}, tail={tail}, f3={f3}) "
        f"& handoff word ({len(handoff_word)} syms, {len(want_2bit)} cells, lead_ones={len(lead_ones)})",
        flush=True,
    )

    # 5. Small-clock halting, dummy-tail invariance, Scott walk S_0..S_2, C99 HALT_Z, and 500k real C661 ALIVE
    d0_db = compile_lam(r"\d z. z")[0]
    d1_db = compile_lam(r"\d z. d z")[0]
    d2_db = compile_lam(r"\d z. d (d z)")[0]
    small_clocks = [("D0", d0_db), ("D1", d1_db)] if is_classic_2cm else [("D1", d1_db), ("D2", d2_db)]
    for nm, clk in small_clocks:
        sub_w = wrap_term(replace_closed(cand_db, C661_db, clk), wrap_mode, n_dummy)
        spkt = encode_p3(sub_w, f3) + tail
        sword = lead_ones + w["reader"] + "".join("0" if c == "0" else "10100" for c in spkt)
        res, st = strict_run(sword, max_steps=5000000)
        assert res == "HALT_0", f"{nm} failed: {res}@{st}"
        if nm == "D1" and tail != "0" * len(tail):
            zero_pkt = encode_p3(sub_w, f3) + ("0" * len(tail))
            zero_word = lead_ones + w["reader"] + "".join("0" if c == "0" else "10100" for c in zero_pkt)
            res0, st0 = strict_run(zero_word, max_steps=5000000)
            assert (res0, st0) == (res, st), f"Tail invariance failed: {res0}@{st0} vs {res}@{st}"
            print(f"    [SOUND] {nm} strict_run -> {res}@{st} (exact match to all-zero tail, 0 unsafe arities)", flush=True)
        else:
            print(f"    [SOUND] {nm} strict_run -> {res}@{st} (0 unsafe arities)", flush=True)

    s_terms = [
        compile_lam(r"\a b. b")[0],
        compile_lam(r"\s z. s (\a b. b)")[0],
        compile_lam(r"\s z. s (\s2 z2. s2 (\a b. b))")[0],
    ]
    w_steps = []
    for k_i, sn in enumerate(s_terms):
        t_k = wrap_term(("a", ("a", Y_db, walk_db), sn), wrap_mode, n_dummy)
        pk_k = encode_p3(t_k, f3) + tail
        wd_k = lead_ones + w["reader"] + "".join("0" if c == "0" else "10100" for c in pk_k)
        res_k, st_k = strict_run(wd_k, max_steps=500000)
        assert res_k == "HALT_0", (k_i, res_k, st_k)
        w_steps.append(st_k)
    print(
        f"    [SOUND] ((Y walk) S_0..S_2) HALT_0 returns: {w_steps} "
        f"(diffs={[w_steps[i + 1] - w_steps[i] for i in range(2)]})",
        flush=True,
    )

    # Literal 51-state C99 Delta_2_EFB HALT_Z on wrapped I
    tiny_t = wrap_term(("l", ("v", 0)), wrap_mode, n_dummy)
    tiny_pkt = encode_p3(tiny_t, f3) + tail
    wt = lead_ones + w["reader"] + "".join("0" if c == "0" else "10100" for c in tiny_pkt)
    hist = [wt]
    for _ in range(600):
        if wt.lstrip("1") == "0":
            break
        wt = contract(wt)
        hist.append(wt)
    assert hist[-1] == "0"
    tbl_lines = [
        f"{w0} {1 if d == 'R' else -1} {-1 if nxt == 'Z' else nxt}"
        for row in RECEIVER_FULL_TABLE
        for w0, d, nxt in row
    ]
    pick = next(h for h in hist[max(0, len(hist) - 3):] if 2 * len(h) < 180000)
    cells = "".join("1" + c for c in pick)
    r_c = subprocess.run(
        [str(halt_exe)],
        input="\n".join(tbl_lines) + "\n" + cells + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    c99_out = r_c.stdout.strip()
    assert c99_out.startswith("HALT_Z ") and "old_q=34 sym=0 final_ones=0" in c99_out, f"Bad C99 halt: {c99_out!r}"
    print(
        f"    [SOUND] contract() -> literal '0'@{len(hist) - 1} & 51-state C99 Delta_2_EFB -> {c99_out}",
        flush=True,
    )

    res_real, _ = strict_run(handoff_word, max_steps=500000)
    assert res_real == "ALIVE@500000"
    print(f"  [PASS 5/6] Real C661 ZFC strict_run -> {res_real} (0 unsafe arities)", flush=True)

    # 6. Exact contract() returns 0..150 and cross-check against recorded physical checkpoints
    cur_w = handoff_word
    cells_by_ret = {0: 2 * len(cur_w)}
    for step in range(1, 151):
        cur_w = contract(cur_w)
        if step in (24, 132, 135, 150):
            cells_by_ret[step] = 2 * len(cur_w)

    if "checkpoints_summary" in w:
        for line in w["checkpoints_summary"]:
            parts = list(map(int, line.split()))
            ret_idx, _, _, _, rec_cells = parts
            if ret_idx in cells_by_ret:
                assert cells_by_ret[ret_idx] == rec_cells, (ret_idx, cells_by_ret[ret_idx], rec_cells)
    if "trace_boot" in w:
        _, rec_boot_cells = map(int, str(w["trace_boot"]).split())
        assert cells_by_ret[0] == rec_boot_cells, (cells_by_ret[0], rec_boot_cells)

    print(
        f"  [PASS 6/6] Exact contract() returns 0..150 clean "
        f"(cells@0={cells_by_ret[0]}, @24={cells_by_ret[24]}, @132={cells_by_ret[132]}, @150={cells_by_ret[150]})",
        flush=True,
    )
    if "checkpoints_summary" in w:
        for line in w["checkpoints_summary"]:
            print(f"    recorded checkpoint: {line}", flush=True)
    elif "trace_boot" in w:
        print(f"    recorded trace_boot: {w['trace_boot']}", flush=True)
    print(f"*** ALL 6/6 VERIFICATION CHECKS PASSED FOR {n}-STATE ZFC CHAMPION ***\n", flush=True)


def main(argv: list[str]):
    base = Path(__file__).resolve().parent
    targets = [Path(a) for a in argv[1:]] if len(argv) > 1 else [base / name for name in DEFAULT_CHAMPIONS]
    with tempfile.TemporaryDirectory(prefix="zfc_verify_") as td:
        halt_exe = compile_halt_runner(Path(td))
        for p in targets:
            verify_champion(p, halt_exe)


if __name__ == "__main__":
    main(sys.argv)
