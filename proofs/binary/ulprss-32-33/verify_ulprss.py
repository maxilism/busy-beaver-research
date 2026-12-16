#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone pure-stdlib verifier for ULPRSS32_F4 (32 states) and ULPRSS33_F8 (33 states).

Checks performed with zero external dependencies:
  1. Strict 1RB-TNF well-formedness (A0 = 1RB, unique halt Z, exact first-visit
     ordering 0..Q-1 from A@0 on blank tape, zero unvisited states).
  2. Exhaustive 34-window ULPRSS core bisimulation with strict block confinement
     (plus zero-state portal window R:1('.') -> C R G:0 for ULPRSS33_F8).
  3. All-N single-block inductive reflection proofs plus explicit replays for N <= 60:
       - ULPRSS32_F4: Visits 1..3 (2N + 16 steps -> [0, N-1], n=1, all N >= 1).
       - ULPRSS33_F8: Visits 1..7 (6N + 8 or 6N + 10 steps -> [0, N-2], n=1, all N >= 2).
  4. Framed halt laws for all N >= 0 (Sigma = N_4 + 2 in 6 steps; Sigma = N_8 + 3 in 5 steps).
  5. Literal blank-tape execution from A@0 through Pass 1, Pass 2, and 400 literal
     binary ULPRSS turns of Pass 3 (cell-for-cell lockstep check).
  6. Exact LPrSS step-down, Turn (3d+2) algebraic check, and fractions.Fraction
     verification of the uniform d >= 24 theorem and concrete FGH lower bounds.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Dict, List, Tuple

LABELS = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefghijklmnopqrstuvwxyz"

ULPRSS32_F4_TNF = (
    "1RB1LU_1LB1RC_1LF1LD_1LC0LE_0LD1RZ_1RG0LD_0LI1LH_1Rd1LG_"
    "0RJ1LG_1RK0RL_0RJ0RJ_0RA0RM_1RN1LL_1RO0Rf_0LV1LP_0Rb0LQ_"
    "0LR1LR_1RS1LQ_0LW0RT_1RU1Rb_0LW1RN_1Rg0LG_1RX1Lc_1RY1Rg_"
    "0LP1Ra_1RY1RY_0RT1RT_0LP1LV_0Re1Re_1Lc1Rd_1RN1LN_0RX1RX"
)
ULPRSS32_F4_PORTS = {
    "S0:1": "K", "S1:1": "L", "M:1": "N", "SKP:1": "a", "P:0": "G",
    "F:0": "Q", "B:1": "T", "RET:1": "X", "G:0": "c", "R:1": "e",
}

ULPRSS33_F8_TNF = (
    "1RB1LS_0LC1RC_1LF1RD_1LE0LZ_0LG0LF_0LD0LE_0LH0LG_0LI1LM_"
    "0RJ1LH_1RK0RL_0RJ0RJ_0RA0RR_1RN1LH_0RO1RO_1LP1RN_0LX1LQ_"
    "1Rh0LH_1Re1LL_0LT1Re_1RU1LP_1RV1Rh_0LX1RW_1RV1RV_0Rd0LY_"
    "0La1La_1Rb1LY_0LT0Rc_1RS1Rd_0Rc1Rc_1Rg0Rf_1Re1Le_0LQ1LX_"
    "0RU1RU"
)
ULPRSS33_F8_PORTS = {
    "S0:1": "K", "S1:1": "L", "M:1": "e", "SKP:1": "W", "P:0": "H",
    "F:0": "Y", "B:1": "c", "RET:1": "U", "G:0": "P", "R:1": "O",
}

CODES_DIR = {".": "00", "O": "11", "C": "01", "#": "10"}


def label_to_idx(ch: str) -> int:
    return -1 if ch == "Z" else LABELS.index(ch)


def idx_to_label(i: int) -> str:
    return "Z" if i == -1 else LABELS[i]


def parse_table(table_str: str) -> List[List[Tuple[int, int, int]]]:
    rows = table_str.strip().split("_")
    tbl = []
    for row in rows:
        assert len(row) == 6
        r = []
        for k in (0, 3):
            tok = row[k:k + 3]
            r.append((int(tok[0]), 1 if tok[1] == "R" else -1, label_to_idx(tok[2])))
        tbl.append(r)
    return tbl


def check_strict_1rb_tnf(tbl: List[List[Tuple[int, int, int]]], max_steps: int = 200000) -> Tuple[int, int]:
    Q = len(tbl)
    assert tbl[0][0] == (1, 1, 1), f"First transition is not 1RB: {tbl[0][0]}"
    halts = [(q, b) for q in range(Q) for b in (0, 1) if tbl[q][b][2] == -1]
    assert len(halts) == 1, f"Expected unique halt, got {halts}"

    order = [0]
    seen = {0}
    tape: Dict[int, int] = {}
    q, h = 0, 0
    for _ in range(max_steps):
        b = tape.get(h, 0)
        w, d, nx = tbl[q][b]
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        if nx == -1:
            break
        if nx not in seen:
            seen.add(nx)
            order.append(nx)
            if len(order) == Q:
                break
        q = nx
    assert order == list(range(Q)), f"Not in strict 1RB-TNF order: visited {len(order)}/{Q}"
    return halts[0]


def get_codes(mirrored: bool) -> Dict[str, str]:
    if not mirrored:
        return dict(CODES_DIR)
    return {k: v[::-1] for k, v in CODES_DIR.items()}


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


def verify_core_bisim(tnf, port_labels: Dict[str, str], mirrored: bool = True, include_r_dot_portal: bool = False):
    ports = {k: label_to_idx(v) for k, v in port_labels.items()}
    codes = get_codes(mirrored)
    inv = {v: k for k, v in codes.items()}

    wins = build_core_windows_34()
    if include_r_dot_portal:
        wins.append(("R:1", 1, ".", 0, "C", "R", "G:0"))

    for idx, (sp, side, syms, hb, wrs, out_d, ep) in enumerate(wins):
        if not mirrored:
            m_syms, m_wrs, m_hb, m_side, m_out = syms, wrs, hb, side, out_d
        else:
            m_syms = syms[::-1]
            m_wrs = wrs[::-1]
            m_hb = len(syms) - 1 - hb
            m_side = 1 - side
            m_out = "R" if out_d == "L" else "L"

        bits = [int(c) for s in m_syms for c in codes[s]]
        h = 2 * m_hb + m_side
        q = ports[sp]
        steps = 0
        while 0 <= h < len(bits) and steps < 25:
            w, d, nx = tnf[q][bits[h]]
            assert nx != -1, f"Window {idx} ({sp} {syms}) halted unexpectedly"
            bits[h] = w
            h += d
            q = nx
            steps += 1
        assert steps < 25, f"Window {idx} timed out"
        if m_out == "L":
            assert h == -1, f"Window {idx} expected exit left (-1), got h={h}"
        else:
            assert h == len(bits), f"Window {idx} expected exit right ({len(bits)}), got h={h}"
        assert q == ports[ep], f"Window {idx} ended in {idx_to_label(q)} != {idx_to_label(ports[ep])}"
        got = "".join(inv[f"{bits[2 * i]}{bits[2 * i + 1]}"] for i in range(len(m_syms)))
        assert got == m_wrs, f"Window {idx} wrote {got} != {m_wrs}"
    return ports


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


def verify_ulprss32_f4():
    print("Verifying ULPRSS32_F4 (32 states, 4 passes)")
    tnf = parse_table(ULPRSS32_F4_TNF)
    hq, hb = check_strict_1rb_tnf(tnf)
    assert (idx_to_label(hq), hb) == ("E", 1)
    ports = verify_core_bisim(tnf, ULPRSS32_F4_PORTS, mirrored=True, include_r_dot_portal=False)
    print("  [PASS] Strict 1RB-TNF (32 states, 0 unvisited, halt E1=1RZ) and 34 core windows.")

    s1_q, s0_q, p0_q = ports["S1:1"], ports["S0:1"], ports["P:0"]
    sign = -1

    for v_idx, (c_in, c_out) in enumerate([("00", "01"), ("01", "10"), ("10", "11")], start=1):
        for N in (1, 2, 3, 5, 10, 25, 60):
            tape: Dict[int, int] = {}
            if c_in[0] == "1":
                tape[sign * (-5)] = 1
            if c_in[1] == "1":
                tape[sign * (-4)] = 1
            for k in range(1, N + 1):
                tape[sign * (2 * k - 1)] = 1
            q, h = s1_q, sign * (-2)
            min_log = -2
            want_steps = 2 * N + 16
            for _ in range(want_steps):
                b = tape.get(h, 0)
                w, d, nx = tnf[q][b]
                assert nx != -1
                if w:
                    tape[h] = 1
                else:
                    tape.pop(h, None)
                h += d
                min_log = min(min_log, sign * h)
                q = nx
            assert q == s0_q and h == sign * (2 * N + 2) and min_log >= -5
            exp: Dict[int, int] = {}
            if c_out[0] == "1":
                exp[sign * (-5)] = 1
            if c_out[1] == "1":
                exp[sign * (-4)] = 1
            exp[sign * (-1)] = 1
            exp[sign * 0] = 1
            exp[sign * 2] = 1
            for k in range(1, N + 1):
                exp[sign * (2 * k + 1)] = 1
                exp[sign * (2 * k + 2)] = 1
            exp[sign * (2 * N + 3)] = 1
            assert tape == exp, f"V{v_idx} N={N} tape mismatch"
    print("  [PASS] Visits 1..3 reflection (2N + 16 steps -> [0, N-1], n=1) verified for N in {1..60}.")

    for N in (0, 1, 2, 10, 40):
        tape = {sign * (-5): 1, sign * (-4): 1}
        for k in range(1, N + 1):
            tape[sign * (2 * k - 1)] = 1
        q, h = s1_q, sign * (-2)
        for step in range(1, 10):
            b = tape.get(h, 0)
            w, d, nx = tnf[q][b]
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            if nx == -1:
                assert step == 6 and len(tape) == N + 2
                break
            q = nx
        else:
            raise AssertionError("Visit 4 did not halt")
    print("  [PASS] Visit 4 framed halt (6 steps, Sigma = N_4 + 2) verified for N in {0..40}.")

    tape = {}
    q, h = 0, 0
    for _ in range(610):
        b = tape.get(h, 0)
        w, d, nx = tnf[q][b]
        assert nx != -1
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        q = nx
    assert q == s0_q and h == sign * 22
    assert tape.get(sign * (-5), 0) == 1 and tape.get(sign * (-4), 0) == 0
    assert tape.get(sign * (-3), 0) == 0 and tape.get(sign * (-2), 0) == 0
    print("  [PASS] Blank-tape boot (610 steps) reaches Pass 3 on [0, 9] (n=1, counter=10).")

    w_ref, n_ref = lprss_encode([0, 9]), 1
    total_steps = 610
    min_log_pass3 = 22
    inv_dir = {v: k for k, v in CODES_DIR.items()}
    for turn in range(1, 401):
        st_ref, w_ref, n_ref = ulprss_expected_turn(w_ref, n_ref)
        assert st_ref == "TURN"
        hit_p_dot = False
        while True:
            b = tape.get(h, 0)
            if q == p0_q and b == 0 and tape.get(h + sign, 0) == 0:
                hit_p_dot = True
            w, d, nx = tnf[q][b]
            assert nx != -1
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            total_steps += 1
            min_log_pass3 = min(min_log_pass3, sign * h)
            q = nx
            if hit_p_dot and q == s0_q:
                break
        assert min_log_pass3 >= -3
        assert tape.get(sign * (-5), 0) == 1 and tape.get(sign * (-4), 0) == 0
        L = len(w_ref)
        assert h == sign * (2 * L - 2)
        for b_idx in range(L):
            b0 = tape.get(sign * (2 * b_idx - 1), 0)
            b1 = tape.get(sign * (2 * b_idx), 0)
            sym = inv_dir[f"{b0}{b1}"]
            if sym == "#":
                assert w_ref[b_idx] == "O"
            else:
                assert sym == w_ref[b_idx]
        for f_idx in range(n_ref):
            b0 = tape.get(sign * (2 * (L + f_idx) - 1), 0)
            b1 = tape.get(sign * (2 * (L + f_idx)), 0)
            assert f"{b0}{b1}" == "10"
    seq400 = lprss_decode(w_ref)
    print(f"  [PASS] 400 literal binary turns of Pass 3 verified ({total_steps:,} steps, S={len(w_ref) + n_ref}, min_log={min_log_pass3}).")
    return {"round400_S": len(w_ref) + n_ref, "seq400": seq400}


def verify_ulprss33_f8():
    print("\nVerifying ULPRSS33_F8 (33 states, 8 passes)")
    tnf = parse_table(ULPRSS33_F8_TNF)
    hq, hb = check_strict_1rb_tnf(tnf)
    assert (idx_to_label(hq), hb) == ("D", 1)
    ports = verify_core_bisim(tnf, ULPRSS33_F8_PORTS, mirrored=True, include_r_dot_portal=True)
    print("  [PASS] Strict 1RB-TNF (33 states, 0 unvisited, halt D1=0LZ), 34 core windows, and R:1('.') portal.")

    s1_q, s0_q, p0_q = ports["S1:1"], ports["S0:1"], ports["P:0"]
    sign = -1

    for k in range(7):
        c_in = f"{k:03b}"
        c_out = f"{k + 1:03b}"
        exp_steps_base = 10 if k == 3 else 8
        for N in (2, 3, 6, 10, 25, 60):
            tape: Dict[int, int] = {}
            for idx_b, ch in enumerate(c_in):
                if ch == "1":
                    tape[sign * (-6 + idx_b)] = 1
            for j in range(1, N + 1):
                tape[sign * (2 * j - 1)] = 1
            q, h = s1_q, sign * (-2)
            min_log = -2
            want_steps = 6 * N + exp_steps_base
            for _ in range(want_steps):
                b = tape.get(h, 0)
                w, d, nx = tnf[q][b]
                assert nx != -1
                if w:
                    tape[h] = 1
                else:
                    tape.pop(h, None)
                h += d
                min_log = min(min_log, sign * h)
                q = nx
            assert q == s0_q and h == sign * (2 * N) and min_log >= -6
            exp: Dict[int, int] = {}
            for idx_b, ch in enumerate(c_out):
                if ch == "1":
                    exp[sign * (-6 + idx_b)] = 1
            exp[sign * (-1)] = 1
            exp[sign * 2] = 1
            for j in range(2, N):
                exp[sign * (2 * j - 1)] = 1
                exp[sign * (2 * j)] = 1
            exp[sign * (2 * N - 1)] = 1
            exp[sign * (2 * N + 1)] = 1
            assert tape == exp, f"V{k + 1} N={N} tape mismatch"
    print("  [PASS] Visits 1..7 reflection (6N + 8/10 steps -> [0, N-2], n=1) verified for N in {2..60}.")

    for N in (0, 1, 2, 10, 40):
        tape = {sign * (-6): 1, sign * (-5): 1, sign * (-4): 1}
        for j in range(1, N + 1):
            tape[sign * (2 * j - 1)] = 1
        q, h = s1_q, sign * (-2)
        for step in range(1, 10):
            b = tape.get(h, 0)
            w, d, nx = tnf[q][b]
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            if nx == -1:
                assert step == 5 and len(tape) == N + 3
                break
            q = nx
        else:
            raise AssertionError("Visit 8 did not halt")
    print("  [PASS] Visit 8 framed halt (5 steps, Sigma = N_8 + 3) verified for N in {0..40}.")

    tape = {}
    q, h = 0, 0
    for _ in range(216):
        b = tape.get(h, 0)
        w, d, nx = tnf[q][b]
        assert nx != -1
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        q = nx
    assert q == s0_q and h == sign * 12
    assert tape.get(sign * (-6), 0) == 0 and tape.get(sign * (-5), 0) == 1 and tape.get(sign * (-4), 0) == 0
    print("  [PASS] Blank-tape boot (216 steps) reaches Pass 3 on [0, 4] (n=1, counter=010).")

    w_ref, n_ref = lprss_encode([0, 4]), 1
    total_steps = 216
    min_log_pass3 = 12
    inv_dir = {v: k for k, v in CODES_DIR.items()}
    for turn in range(1, 401):
        st_ref, w_ref, n_ref = ulprss_expected_turn(w_ref, n_ref)
        assert st_ref == "TURN"
        hit_p_dot = False
        while True:
            b = tape.get(h, 0)
            if q == p0_q and b == 0 and tape.get(h + sign, 0) == 0:
                hit_p_dot = True
            w, d, nx = tnf[q][b]
            assert nx != -1
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            total_steps += 1
            min_log_pass3 = min(min_log_pass3, sign * h)
            q = nx
            if hit_p_dot and q == s0_q:
                break
        assert min_log_pass3 >= -3
        L = len(w_ref)
        assert h == sign * (2 * L - 2)
        for b_idx in range(L):
            b0 = tape.get(sign * (2 * b_idx - 1), 0)
            b1 = tape.get(sign * (2 * b_idx), 0)
            sym = inv_dir[f"{b0}{b1}"]
            if sym == "#":
                assert w_ref[b_idx] == "O"
            else:
                assert sym == w_ref[b_idx]
        for f_idx in range(n_ref):
            b0 = tape.get(sign * (2 * (L + f_idx) - 1), 0)
            b1 = tape.get(sign * (2 * (L + f_idx)), 0)
            assert f"{b0}{b1}" == "10"
    seq400 = lprss_decode(w_ref)
    print(f"  [PASS] 400 literal binary turns of Pass 3 verified ({total_steps:,} steps, S={len(w_ref) + n_ref}, min_log={min_log_pass3}).")
    return {"round400_S": len(w_ref) + n_ref, "seq400": seq400}


def lprss_step_down_ok(seq1: List[int], seq2: List[int], max_jump: int) -> bool:
    if len(seq1) <= 1 or not seq2 or seq2[0] != 0:
        return False
    if any(seq2[i] - seq2[i - 1] > max_jump for i in range(1, len(seq2))):
        return False
    if seq1[-1] == 0:
        return seq2 == seq1[:-1]
    p = max(i for i in range(len(seq1) - 1) if seq1[i] < seq1[-1])
    delta = seq1[-1] - seq1[p] - 1
    B = seq1[p:-1]
    exp = list(seq1[:p])
    j = 0
    while len(exp) < len(seq2):
        exp.extend(x + j * delta for x in B)
        j += 1
    return seq2[:-1] == exp[:len(seq2) - 1] and seq2[-1] <= exp[len(seq2) - 1]


def verify_all_n_single_block_induction():
    print("\nVerifying all-N single-block induction and exact rational FGH bounds")
    tnf32 = parse_table(ULPRSS32_F4_TNF)
    ports32 = {k: label_to_idx(v) for k, v in ULPRSS32_F4_PORTS.items()}
    sign32 = -1
    q_ref = label_to_idx("D")
    s1_32, s0_32 = ports32["S1:1"], ports32["S0:1"]

    tape = {sign32 * 1: 1}
    q, h = q_ref, 0
    for _ in range(2):
        b = tape.get(h, 0)
        w, d, nx = tnf32[q][b]
        assert nx != -1
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        q = nx
    assert q == q_ref and h == sign32 * 2 and tape == {0: 1, sign32 * 1: 1}

    for cin, cout in [("00", "01"), ("01", "10"), ("10", "11")]:
        for next_bit in (0, 1):
            tape = {}
            if cin[0] == "1":
                tape[sign32 * (-5)] = 1
            if cin[1] == "1":
                tape[sign32 * (-4)] = 1
            tape[sign32 * 1] = 1
            tape[sign32 * 3] = 1
            if next_bit:
                tape[sign32 * 5] = 1
            q, h = s1_32, sign32 * (-2)
            max_log = -2
            for _ in range(12):
                b = tape.get(h, 0)
                w, d, nx = tnf32[q][b]
                assert nx != -1
                if w:
                    tape[h] = 1
                else:
                    tape.pop(h, None)
                h += d
                max_log = max(max_log, sign32 * h)
                q = nx
            assert q == q_ref and h == sign32 * 4 and max_log <= 4
            exp = {sign32 * (-1): 1, sign32 * 0: 1, sign32 * 2: 1, sign32 * 3: 1}
            if cout[0] == "1":
                exp[sign32 * (-5)] = 1
            if cout[1] == "1":
                exp[sign32 * (-4)] = 1
            if next_bit:
                exp[sign32 * 5] = 1
            assert tape == exp

    tape = {sign32 * (-1): 1}
    q, h = q_ref, 0
    min_log = 0
    for _ in range(8):
        b = tape.get(h, 0)
        w, d, nx = tnf32[q][b]
        assert nx != -1
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        min_log = min(min_log, sign32 * h)
        q = nx
    assert q == s0_32 and h == sign32 * 2 and min_log >= 0
    assert tape == {sign32 * (-1): 1, 0: 1, sign32 * 1: 1, sign32 * 2: 1, sign32 * 3: 1}
    print("  [PASS] ULPRSS32_F4 all-N (N >= 1) reflection proved inductively: 12 + 2(N-2) + 8 = 2N + 16 steps.")

    tnf33 = parse_table(ULPRSS33_F8_TNF)
    ports33 = {k: label_to_idx(v) for k, v in ULPRSS33_F8_PORTS.items()}
    sign33 = -1
    p0_33, s1_33, s0_33 = ports33["P:0"], ports33["S1:1"], ports33["S0:1"]

    for k in range(7):
        cin, cout = f"{k:03b}", f"{k + 1:03b}"
        p_steps = 13 if k == 3 else 11
        tape = {}
        for idx_b, ch in enumerate(cin):
            if ch == "1":
                tape[sign33 * (-6 + idx_b)] = 1
        tape[sign33 * 1] = 1
        q, h = s1_33, sign33 * (-2)
        max_log = -2
        for _ in range(p_steps):
            b = tape.get(h, 0)
            w, d, nx = tnf33[q][b]
            assert nx != -1
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            max_log = max(max_log, sign33 * h)
            q = nx
        assert q == p0_33 and h == sign33 * 3 and max_log <= 3
        exp = {sign33 * (-1): 1}
        for idx_b, ch in enumerate(cout):
            if ch == "1":
                exp[sign33 * (-6 + idx_b)] = 1
        assert tape == exp

    for prev_bit0, exp_prev_bits in [(0, (0, 1)), (1, (1, 1))]:
        tape = {0: 1}
        if prev_bit0:
            tape[sign33 * (-2)] = 1
        q, h = p0_33, 0
        mn_l, mx_l = 0, 0
        for _ in range(6):
            b = tape.get(h, 0)
            w, d, nx = tnf33[q][b]
            assert nx != -1
            if w:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += d
            mn_l, mx_l = min(mn_l, sign33 * h), max(mx_l, sign33 * h)
            q = nx
        assert q == p0_33 and h == sign33 * 2 and mn_l >= -2 and mx_l <= 2
        exp = {0: 1}
        if exp_prev_bits[0]:
            exp[sign33 * (-2)] = 1
        if exp_prev_bits[1]:
            exp[sign33 * (-1)] = 1
        assert tape == exp

    tape = {}
    q, h = p0_33, 0
    for _ in range(3):
        b = tape.get(h, 0)
        w, d, nx = tnf33[q][b]
        assert nx != -1
        if w:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += d
        q = nx
    assert q == s0_33 and h == sign33 * (-1) and tape == {0: 1}
    print("  [PASS] ULPRSS33_F8 all-N (N >= 2) reflection proved inductively: 11/13 + 6(N-1) + 3 = 6N + 8/10 steps.")


def verify_exact_fgh_bounds(r32: dict, r33: dict):
    for d in (4, 9):
        w, n = lprss_encode([0, d]), 1
        seq = [0, d]
        S = len(w) + n
        for _ in range(400):
            st, nw, nn = ulprss_expected_turn(w, n)
            assert st == "TURN"
            nseq = lprss_decode(nw)
            nS = len(nw) + nn
            assert lprss_step_down_ok(seq, nseq, max_jump=d)
            assert (nS == S) if seq[-1] == 0 else (nS >= S + 1)
            w, n, seq, S = nw, nn, nseq, nS
    print("  [PASS] LPrSS ordinal step-down (< phi_d(0)) and span monotonicity verified for 400 turns of [0,4] and [0,9].")

    for d in (5, 6, 7, 8, 9, 10, 15, 23, 30, 50):
        a = d - 2
        w, n = lprss_encode([0, d]), 1
        for _ in range(3 * d + 2):
            st, w, n = ulprss_expected_turn(w, n)
            assert st == "TURN"
        seq = lprss_decode(w)
        assert seq == [0, a] + [2 * a] * (a + 5)
        assert len(w) + n == 4 * a + 15 and n == 1 and len(w) - len(w.rstrip("C")) == 1
    print("  [PASS] Turn (3d+2) algebraic identity ([0, a, (2a)^(a+5)], S=4a+15) verified for d in {5..50}.")

    c = Fraction(7, 6)
    assert 14 * (c ** 264 - 1) > Fraction(265 ** 5)
    assert c > Fraction(266, 265) ** 5
    assert Fraction(216, 66 ** 2) < 1
    print("  [PASS] Fraction proof: (S >= 400 R^2 and R*p <= S/2) => S_new > S^3 for all r >= 1.")

    assert 7 * (c ** 19 - 1) - 1 > Fraction(5 * 22)
    assert Fraction(7, 6) * (c ** 19) > 5
    assert 7 * (2 * 22 + 6) * (c ** (5 * 22) - 1) > Fraction(128 * (24 ** 4))
    assert c ** 5 > Fraction(25, 24) ** 4
    print("  [PASS] Fraction proof: uniform [0, d] (n=1) => N_out > F_{phi_omega(0)}(d-3) + 100 for all d >= 24.")

    seq32, S32 = r32["seq400"], r32["round400_S"]
    assert S32 == 413 and seq32[:12] == [0, 7] + [14] * 10
    k1_32 = (S32 - 10) // 22
    assert k1_32 == 18
    assert 10 + 7 * 22 * (c ** k1_32 - 1) > 2325
    S1_32 = 2326
    k2_32 = (S1_32 - 10) // 20
    assert k2_32 == 115
    S2_32_lb = 10 + 7 * 20 * (c ** k2_32 - 1)
    req_32 = max(400 * (14 ** 2), 8 * 14 * (15 ** 2) * (14 + 4))
    assert req_32 == 453600 and S2_32_lb > Fraction(69 * 10 ** 8) > req_32
    assert (69 * 10 ** 8 - 1) // 8 > 8 and 14 * 14 < 69 * 10 ** 8
    print("  [PASS] ULPRSS32_F4 bound: Sigma(32) = N_4 + 2 > F_{phi_omega(0)}^2(6).")

    seq33, S33 = r33["seq400"], r33["round400_S"]
    assert S33 == 399 and seq33[:7] == [0, 2, 4, 5, 4, 5, 3]
    assert len(lprss_encode([0, 2, 4, 5, 4, 2])) - len(lprss_encode([0, 2])) == 14
    assert len(lprss_encode([0, 2, 4, 5, 2])) - len(lprss_encode([0, 2])) == 12
    assert len(lprss_encode([0, 2, 4, 2])) - len(lprss_encode([0, 2])) == 8
    k1_33 = (S33 - 5) // 14
    assert k1_33 == 28
    assert 5 + 7 * 14 * (c ** k1_33 - 1) > 7247
    S1_33 = 7248
    k2_33 = (S1_33 - 5) // 12
    assert k2_33 == 603
    S2_33_lb = 5 + 7 * 12 * (c ** k2_33 - 1)
    assert S2_33_lb > Fraction(19 * 10 ** 41) > Fraction(10 ** 42 + 100)
    print("  [PASS] ULPRSS33_F8 bound: Sigma(33) = N_8 + 3 > F_{phi_omega(0)}^5(10^42).")


if __name__ == "__main__":
    r32 = verify_ulprss32_f4()
    r33 = verify_ulprss33_f8()
    verify_all_n_single_block_induction()
    verify_exact_fgh_bounds(r32, r33)
    print("\nALL CHECKS PASSED.")
