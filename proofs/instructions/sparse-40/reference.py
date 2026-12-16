# maxilism | CC BY 4.0
# Nine internal one-cell M/F/B actions recode hzyhhzy’s BB(20) S/P/B parser.
# The sparse table adapts eight of them. Its M/# slot is undefined. See PROOF.md.
"""ULPrSS core and turn equations extracted verbatim from the source pinned in README.md."""
from typing import List


def build_core_windows_34():
    wins = []

    def w1(q, side, sym, wr, d, nxt):
        wins.append((f"{q}:{side}", side, sym, 0, wr, d, f"{nxt}:{int(d == 'L')}"))

    def w2(q, side, syms, head, wrs, d, nxt):
        wins.append((f"{q}:{side}", side, syms, head, wrs, d, f"{nxt}:{int(d == 'L')}"))

    w1("S0", 1, "C", "#", "L", "S0")
    w1("S0", 1, "O", ".", "L", "S1")
    w1("S0", 1, "#", ".", "L", "S1")
    w1("S1", 1, "C", "#", "L", "M")
    w2("S1", 1, "O.", 0, "O#", "L", "SKP")
    w2("S1", 1, "#.", 0, "O#", "L", "SKP")
    w1("M", 1, ".", ".", "R", "P")
    w1("M", 1, "C", "#", "L", "M")
    w1("M", 1, "O", "#", "R", "F")
    w1("M", 1, "#", "#", "R", "F")
    w1("F", 0, "O", "O", "R", "F")
    w1("F", 0, "C", "C", "R", "F")
    w1("F", 0, "#", "C", "L", "B")
    w2("F", 0, "..", 0, "C.", "L", "B")
    w2("F", 0, ".#", 0, "CO", "L", "RET")
    w1("B", 1, ".", "C", "R", "G")
    w1("B", 1, "O", "O", "L", "B")
    w1("B", 1, "C", "C", "L", "B")
    w1("B", 1, "#", "O", "L", "M")
    w1("RET", 1, "O", "O", "L", "RET")
    w1("RET", 1, "C", "C", "L", "RET")
    w1("RET", 1, "#", "O", "L", "SKP")
    w1("G", 0, "O", "#", "R", "P")
    w1("G", 0, "C", ".", "R", "F")
    w1("P", 0, ".", "#", "L", "S0")
    w1("P", 0, "O", "O", "R", "P")
    w1("P", 0, "C", "C", "R", "P")
    w1("P", 0, "#", "O", "L", "R")
    w1("R", 1, "O", "O", "L", "R")
    w1("R", 1, "C", "C", "L", "R")
    w1("R", 1, "#", "O", "R", "G")
    w1("SKP", 1, "O", "O", "L", "SKP")
    w1("SKP", 1, "#", "O", "L", "SKP")
    w1("SKP", 1, "C", ".", "R", "F")
    return wins


def lprss_decode(w: str) -> List[int]:
    w = w.rstrip("C")
    assert w and w[0] == "O"
    seq = [0]
    i, n = 1, len(w)
    while i < n:
        assert w[i] == "C"
        cc = 0
        while i < n and w[i] == "C":
            cc += 1
            i += 1
        assert i < n and w[i] == "O"
        oc = 0
        while i < n and w[i] == "O":
            oc += 1
            i += 1
        assert cc == 1 or oc == 1
        nxt = seq[-1] + oc - cc
        assert nxt >= 0
        seq.append(nxt)
    return seq


def lprss_encode(seq: List[int]) -> str:
    parts = ["O"]
    for i in range(1, len(seq)):
        d = seq[i] - seq[i - 1]
        parts.append(("C" + "O" * (d + 1)) if d >= 0 else ("C" * (-d + 1) + "O"))
    return "".join(parts)


def ulprss_expected_turn(w: str, n: int):
    w_core = w.rstrip("C")
    e = len(w) - len(w_core)
    k = n + e
    seq = lprss_decode(w_core)
    if len(seq) == 1:
        return "HALT", None, k
    a_last = seq[-1]
    if a_last == 0:
        return "TURN", w_core[:-1], k + 1
    p = max(i for i in range(len(seq) - 1) if seq[i] < a_last)
    starts = [0]
    idx = 1
    for _ in range(1, len(seq)):
        starts.append(idx)
        while idx < len(w_core) and w_core[idx] == "C":
            idx += 1
        while idx < len(w_core) and w_core[idx] == "O":
            idx += 1
    v_start = starts[p + 1]
    A0 = w_core[:v_start]
    if p == len(seq) - 2:
        P = w_core[v_start:-1]
        m_copy = k
    else:
        P = w_core[v_start:-1] + "CO"
        m_copy = max(k - 2, 0)
    M = len(P)
    s = m_copy + 1
    while P[s % M] != "O":
        s += 1
    out = A0 + "".join(P[i % M] for i in range(s + M))
    return "TURN", out, 1
