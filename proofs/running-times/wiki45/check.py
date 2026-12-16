"""Finite checks for the two 16/17 wiki predecessor clocks; run with python3 -IB.
Original work by maxilism, CC BY 4.0.
"""
import hashlib
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(here.parent / 'clock15'))
import rules as r  # noqa: E402

WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'
PRED_PINS = {
    16: ('BB16_J16_w2.v', '7e1d6b442af925febb313b516bac906a3911928af73c19158965bfe95e754024'),
    17: ('BB17_J17_w2_champ.v', '45bd9604a1a164eba393553bbde75b44e88a1423181378178e35f2ec419a9970'),
}
PRED_DIR = None
WIKI_TEXT = None


def configure(champions_path, pred_dir):
    global PRED_DIR, WIKI_TEXT
    raw = Path(champions_path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == WIKI_SHA256, champions_path
    WIKI_TEXT = raw.decode('utf-8')
    PRED_DIR = Path(pred_dir)


def machine(n):
    if WIKI_TEXT is None or PRED_DIR is None:
        raise RuntimeError('wiki45.check.configure() must be called first')
    lit = re.search(r'\|BB\(' + str(n) + r'\).*?\{\{TM\|(.*?)\|', WIKI_TEXT, re.S)[1]
    rows = lit.split('_')
    assert len(rows) == n
    M = {(chr(65 + i), str(s)): row[s * 3:s * 3 + 3] for i, row in enumerate(rows) for s in (0, 1)}
    fname, digest = PRED_PINS[n]
    raw = (PRED_DIR / fname).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest, fname
    src = raw.decode('utf-8').split('Definition tm : TM :=')[1].split('end.')[0]
    old = {(q[0], s): w + d + t[0] for q, s, w, d, t in re.findall(r'\|\s*(\w+),\s*([01])\s*=>\s*Some\s*\(([01]),\s*TM\.([LR]),\s*(\w+)\)', src)}
    assert len(old) == 2 * n - 1 and re.search(r'\| O,\s*0\s*=> None', src)
    old['O', '0'] = '1RZ'
    assert old == M
    return M


def tape(l, rr):
    return {-1 - i for i, b in enumerate(l) if b == '1'} | {i for i, b in enumerate(rr) if b == '1'}


def sim(n, l, q, rr, end, maxcost):
    M = machine(n)
    h = 0
    t = tape(l, rr)
    seq = []
    eq, et = end
    for _ in range(maxcost + 1):
        if eq == q and {i - h for i in t} == et:
            return h, seq
        s = str(int(h in t))
        seq.append(q + s)
        w, d, q = M[q, s]
        (t.add if w == '1' else t.discard)(h)
        h += 1 if d == 'R' else -1
    raise AssertionError
