#!/usr/bin/env python3
"""Standalone, 100% READ-ONLY independent verifier for all 4 Pi^1_1-CA+BI UBH_OMEGA_TRUE champions:
  1. champions/bin_pi11cabi_true_Q58.{tm,json}       (58x2 binary trans- & state-beeper WR)
  2. champions/ms_pi11cabi_true_22x5_75arm.{tbl,json} (22x5 / 75-arm multi-symbol overall WR)
  3. champions/ms_pi11cabi_true_22x4_80arm.{tbl,json} (22x4 / 80-arm, Q*Sigma=88 4-symbol WR)
  4. champions/bin_pi11cabi_true_Q59.{tm,json}       (59x2 archived secondary backup)

Zero writes to champions/ or anywhere on disk; zero external repo imports; zero absolute home paths.
Run: ulimit -v 2097152 && python3 -IB verify_champions_readonly.py
"""
from __future__ import annotations

import hashlib
import json
import random
import re
import time
from collections import deque
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so all verification assertions execute.")

HERE = Path(__file__).resolve().parent
CHAMP = HERE / "champions"
PACKED = HERE / "packed"

B2S = {"00": ".", "01": "O", "10": "C", "11": "#"}
S2B = {".": "00", "O": "01", "C": "10", "#": "11"}
D2S = {"0": ".", "1": "O", "2": "C", "3": "#"}
REFL_KS = list(range(1, 67)) + [97, 129]
MASK_STRESS_SEQS: list[list[tuple[int, int | str]]] = [
    [(0, 0)],
    [(0, 0), (0, 0)],
    [(0, 0), (1, 0)],
    [(0, 0), (1, 0), (1, 0)],
    [(0, 0), (1, 1)],
    [(0, 0), (1, 2)],
    [(0, 0), (1, "w")],
    [(0, 0), (1, "w"), (2, 0)],
    [(0, 0), (1, "w"), (2, 2)],
    [(0, 0), (1, 1), (2, "w"), (3, 1)],
    [(0, 0), (1, "w"), (2, 0), (3, "w"), (3, 2), (2, 2)],
]


# ==============================================================================
# 1. Self-contained UBH_OMEGA_TRUE reference decoder & turn map phi_ubh_true
# ==============================================================================
def enc_lab_true(b: int | str) -> str:
    return "OCO" if b == "w" else "O" * (b + 1)


def enc_true(seq: list[tuple[int, int | str]]) -> str:
    assert seq and seq[0] == (0, 0)
    out = ["O"]
    for i in range(1, len(seq)):
        ap = seq[i - 1][0]
        a, b = seq[i]
        assert 0 <= a <= ap + 1
        if a == 0:
            assert b == 0
        u = ap + 1 - a
        out.append("C" * (u + 2))
        out.append(enc_lab_true(b))
    return "".join(out)


def decode_true(w: str) -> tuple[list[tuple[int, int | str]], int]:
    w_core = w.rstrip("C")
    e = len(w) - len(w_core)
    assert w_core and w_core[0] == "O", f"Bad word: {w!r}"
    seq: list[tuple[int, int | str]] = [(0, 0)]
    i = 1
    n = len(w_core)
    while i < n:
        cc = 0
        while i < n and w_core[i] == "C":
            cc += 1
            i += 1
        assert cc >= 2, f"Expected >=2 C separator at {i} in {w_core}"
        o1 = 0
        while i < n and w_core[i] == "O":
            o1 += 1
            i += 1
        assert o1 >= 1
        if i + 1 < n and w_core[i] == "C" and w_core[i + 1] == "O":
            assert o1 == 1
            i += 1
            o2 = 0
            while i < n and w_core[i] == "O":
                o2 += 1
                i += 1
            assert o2 == 1
            b: int | str = "w"
        else:
            b = o1 - 1
        u = cc - 2
        a = seq[-1][0] + 1 - u
        assert a >= 0 and (a > 0 or b == 0)
        seq.append((a, b))
    return seq, e


def node_positions_true(seq: list[tuple[int, int | str]]) -> list[tuple[int, int]]:
    pos = [(0, 1)]
    idx = 1
    for i in range(1, len(seq)):
        u = seq[i - 1][0] + 1 - seq[i][0]
        idx += u + 2
        L = 3 if seq[i][1] == "w" else (int(seq[i][1]) + 1)
        pos.append((idx, idx + L))
        idx += L
    return pos


def phi_ubh_true(w: str, n: int) -> tuple[str, int]:
    seq, e = decode_true(w)
    k = n + e
    assert k >= 1
    w_core = w[:-e] if e else w
    r = len(seq) - 1
    if r == 0:
        return ("HALT", k)
    a_r, b_r = seq[r]
    pos = node_positions_true(seq)
    if a_r == 0:
        return (w_core[:-1], k + 1)
    if b_r == "w":
        return (w_core[:-3] + "O" * (k + 3), 1)
    if b_r == 0:
        p = max(i for i in range(r) if seq[i][0] == a_r - 1)
        v = pos[p][0]
        A0 = w_core[:v]
        P = w_core[v:-1] + "C"
        M = len(P)
        s = k
        while P[s % M] != "O":
            s += 1
        return (A0 + "".join(P[j % M] for j in range(s + M)), 1)
    # Case 2: finite b_r >= 1
    cur = r
    while True:
        p = max(i for i in range(cur) if seq[i][0] == seq[cur][0] - 1)
        bp = seq[p][1]
        if bp != "w" and bp < b_r:
            q = p
            break
        cur = p
    v = pos[q][1]
    A0 = w_core[:v]
    P = w_core[v:-1]
    M = len(P)
    s = k + 1
    while P[s % M] != "O":
        s += 1
    return (A0 + "".join(P[j % M] for j in range(s + M)), 1)


def enumerate_n4_forests() -> list[list[tuple[int, int | str]]]:
    seqs: list[list[tuple[int, int | str]]] = []

    def dfs(seq):
        seqs.append(list(seq))
        if len(seq) == 4:
            return
        ap = seq[-1][0]
        for a in range(0, ap + 2):
            if a == 0:
                seq.append((0, 0))
                dfs(seq)
                seq.pop()
            else:
                for b in (0, 1, 2, "w"):
                    seq.append((a, b))
                    dfs(seq)
                    seq.pop()

    dfs([(0, 0)])
    return seqs


# ==============================================================================
# 2. Independent .tm Parsers & Utilities
# ==============================================================================
def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_state_label(tok: str) -> int:
    if len(tok) == 1:
        c = tok
        if "A" <= c <= "Y":
            return ord(c) - ord("A")
        if "a" <= c <= "z":
            return 25 + (ord(c) - ord("a"))
        raise ValueError(f"Unexpected state char: {tok!r}")
    m = re.fullmatch(r"\[(\d+)\]", tok)
    if m:
        return int(m.group(1))
    raise ValueError(f"Bad state token: {tok!r}")


def parse_std_binary_tm(tm_text: str) -> list[list[list[int]]]:
    rows = []
    pat = re.compile(r"([01])([LR])([A-Ya-z]|\[\d+\])")
    for part in tm_text.strip().split("_"):
        ms = list(pat.finditer(part))
        assert len(ms) == 2 and "".join(m.group(0) for m in ms) == part, f"Bad row: {part!r}"
        row = []
        for m in ms:
            w = int(m.group(1))
            d = 1 if m.group(2) == "R" else -1
            nq = parse_state_label(m.group(3))
            row.append([w, d, nq])
        rows.append(row)
    return rows


def parse_ms_tm(tm_text: str, n_syms: int) -> tuple[list[list[list[int] | None]], tuple[int, int]]:
    table: list[list[list[int] | None]] = []
    beeps = []
    for qi, line in enumerate(ln.strip() for ln in tm_text.strip().splitlines() if ln.strip()):
        head, body = line.split(":", 1)
        assert head == f"q{qi:02d}", f"Expected q{qi:02d}, got {head}"
        toks = body.split()
        assert len(toks) == n_syms, f"Row {qi}: expected {n_syms} cols, got {len(toks)}"
        row: list[list[int] | None] = []
        for si, tok in enumerate(toks):
            if tok == "---":
                row.append(None)
            else:
                star = tok.endswith("*")
                core = tok[:-1] if star else tok
                m = re.fullmatch(r"(\d+)([LR])(\d+)", core)
                assert m, f"Bad cell token {tok!r}"
                row.append([int(m.group(1)), 1 if m.group(2) == "R" else -1, int(m.group(3))])
                if star:
                    beeps.append((qi, si))
        table.append(row)
    assert len(beeps) == 1, f"Expected 1 marked beep transition, found {beeps}"
    return table, beeps[0]


def check_reachability(table, q0: int = 0) -> list[int]:
    order = [q0]
    seen = {q0}
    dq = deque([q0])
    while dq:
        u = dq.popleft()
        for act in table[u]:
            if act is None:
                continue
            nq = act[2]
            if nq not in seen:
                seen.add(nq)
                order.append(nq)
                dq.append(nq)
    return order


# ==============================================================================
# 3. Champion Verifiers (100% Read-Only)
# ==============================================================================
def verify_bin_q58(seqs_n4) -> None:
    tm_p = CHAMP / "bin_pi11cabi_true_Q58.tm"
    js_p = CHAMP / "bin_pi11cabi_true_Q58.json"
    cert_p = PACKED / "sf1_beeper_Q58_cert.json"

    meta = json.loads(js_p.read_text())
    tbl_tm = parse_std_binary_tm(tm_p.read_text())
    tbl_js = meta["table_rows"]
    assert tbl_tm == tbl_js, "Q58 .tm != .json!"
    Q = len(tbl_tm)
    assert Q == 58 and tbl_tm[0][0] == [1, 1, 1]
    order = check_reachability(tbl_tm, 0)
    assert order == list(range(Q)), f"Q58 not static-BFS 0..57: {order[:10]}"

    beep_tr = tuple(meta["beep_transition"])
    beep_state = meta["beep_state_reflector_only"]
    refl_states = set(meta["reflector_only_states"])
    assert beep_tr == (44, 0) and beep_state == 56 and refl_states == {52, 54, 56}

    # Verify all 60 F15+reflector windows directly from sf1_beeper_Q58_cert.json
    cert = json.loads(cert_p.read_text())
    assert parse_std_binary_tm(cert["table"]) == tbl_tm
    ports = {p: parse_state_label(v) for p, v in cert["ports"].items()}
    c2 = cert["profile"]["fix_codes"]
    bwins = cert["profile"]["windows"]
    assert len(bwins) == 60
    core_ok = refl_ok = 0
    for wi, w in enumerate(bwins):
        tbits = "".join(c2[c] for c in w["tape"])
        wbits = "".join(c2[c] for c in w["writes"])
        tape = [int(c) for c in tbits]
        head = 2 * w["head"] + (1 if w["entry"] == "right" else 0)
        q = ports[w["start"]]
        end_q = ports[w["end"]]
        is_refl = (w["start"] == "S1:1" and w["tape"] == "00003")
        beeps = 0
        g_vis = 0
        bstate_hits = []
        for st in range(1, w["within"] + 1):
            b = tape[head]
            if (q, b) == beep_tr:
                beeps += 1
            if q in refl_states:
                g_vis += 1
            if q == beep_state:
                bstate_hits.append(st)
            wr, mv, nq = tbl_tm[q][b]
            tape[head] = wr
            head += mv
            q = nq
            if head < 0 or head >= len(tape):
                assert ("left" if head < 0 else "right") == w["out"]
                assert q == end_q and "".join(str(x) for x in tape) == wbits
                if is_refl:
                    assert st == 15 and beeps == 1 and bstate_hits == [10, 12], (st, beeps, bstate_hits)
                    refl_ok += 1
                else:
                    assert beeps == 0 and g_vis == 0, f"Core win {wi}: beeps={beeps}, g_vis={g_vis}"
                    core_ok += 1
                break
        else:
            raise AssertionError(f"Q58 window {wi} timeout")
    assert core_ok == 59 and refl_ok == 1

    # Literal blank-tape 0^inf simulation (0-indexed transitions executed!)
    tape: dict[int, int] = {}
    head = 0
    q = 0
    q_s0 = ports["S0:1"]
    q_s1 = ports["S1:1"]
    beeps_0idx = []
    bstate_0idx = []
    r_parity = {}
    launch_r1 = launch_r2 = None
    turns_r2 = 0
    prev_word = None
    prev_fuel = None
    for t in range(100000):
        b = tape.get(head, 0)
        if q in refl_states and not beeps_0idx:
            raise AssertionError(f"Pre-BEEP1 visit to reflector state {q} at t={t}")
        if q == beep_state:
            bstate_0idx.append(t)
        if (q, b) == beep_tr:
            ones = sorted(tape.keys())
            assert ones and ones[-1] - ones[0] + 1 == len(ones) and len(ones) % 2 == 0
            K = len(ones) // 2
            assert ones[0] - head == 4
            bn = len(beeps_0idx) + 1
            beeps_0idx.append((bn, t, K))
            r_parity[bn] = ones[0] % 2
        wr, mv, nq = tbl_tm[q][b]
        if wr == 0:
            tape.pop(head, None)
        else:
            tape[head] = 1
        head += mv
        q = nq
        t_after = t + 1
        bn = len(beeps_0idx)
        if bn in (1, 2) and q == q_s0 and (head % 2 == 1 - r_parity[bn]):
            cur_cell = B2S[f"{tape.get(head - 1, 0)}{tape.get(head, 0)}"]
            if tape.get(head + 1, 0) == 1 and tape.get(head + 2, 0) == 1:
                p0 = r_parity[bn]
                lo = min(tape) - ((min(tape) - p0) % 2)
                hi = max(tape) + (1 - ((max(tape) - p0) % 2))
                cells = [B2S[f"{tape.get(x,0)}{tape.get(x+1,0)}"] for x in range(lo, hi + 1, 2)]
                h_cell = (head - 1 - lo) // 2
                raw_w = "".join(cells[:h_cell + 1]).lstrip(".")
                ext_marks = "".join(cells[h_cell + 1:]).rstrip(".")
                assert ext_marks and set(ext_marks) == {"#"}, (raw_w, ext_marks)
                w_core = raw_w.rstrip("C")
                fuel = len(ext_marks) + (len(raw_w) - len(w_core))
                body = w_core.replace("#", "O")
                seq, _ = decode_true(body)
                if bn == 1 and launch_r1 is None:
                    launch_r1 = (t_after, seq, fuel)
                elif bn == 2 and launch_r2 is None:
                    launch_r2 = (t_after, seq, fuel)
                    prev_word, prev_fuel = body, fuel
                elif bn == 2 and turns_r2 < 50 and cur_cell in ("O", "#"):
                    if (body, fuel) != (prev_word, prev_fuel):
                        exp_w, exp_f = phi_ubh_true(prev_word, prev_fuel)
                        exp_seq, exp_e = decode_true(exp_w)
                        assert seq == exp_seq and fuel == exp_f + exp_e, (
                            f"R2 turn {turns_r2}: got ({seq},{fuel}), exp ({exp_seq},{exp_f + exp_e})"
                        )
                        prev_word, prev_fuel = body, fuel
                        turns_r2 += 1
                        if turns_r2 == 50:
                            break
    assert beeps_0idx == [(1, 7, 1), (2, 203, 8)], beeps_0idx
    assert launch_r1 == (26, [(0, 0), (1, 0)], 2), launch_r1
    assert launch_r2 == (444, [(0, 0), (1, "w"), (2, "w")], 3), launch_r2
    assert bstate_0idx == [15, 17, 211, 213], bstate_0idx
    assert turns_r2 == 50

    # All-K reflection K = 1..66, 97, 129
    for K in REFL_KS:
        tape = {x: 1 for x in range(2, 2 + 2 * K)}
        head = -1
        q = q_s1
        beeps = 0
        bst = []
        for st in range(1, 50000):
            b = tape.get(head, 0)
            if (q, b) == beep_tr:
                beeps += 1
            if q == beep_state:
                bst.append(st)
            wr, mv, nq = tbl_tm[q][b]
            if wr == 0:
                tape.pop(head, None)
            else:
                tape[head] = 1
            head += mv
            q = nq
            if q == q_s0 and beeps >= 1 and (head % 2 == 1) and tape.get(head + 1, 0) == 1 and tape.get(head + 2, 0) == 1:
                lo = min(tape) - (min(tape) % 2)
                hi = max(tape) + (1 - (max(tape) % 2))
                s = "".join(B2S[f"{tape.get(x,0)}{tape.get(x+1,0)}"] for x in range(lo, hi + 1, 2)).strip(".")
                i = len(s) - 1
                while i >= 0 and s[i] in ("#", "C"):
                    i -= 1
                body = s[:i + 1].replace("#", "O")
                seq, _ = decode_true(body)
                wc = sum(1 for _, lab in seq if lab == "w")
                exp_wc = 0 if K == 1 else ((K - 2) // 5 + 1)
                assert wc == exp_wc and beeps == 1 and bst == [10, 12]
                break
        else:
            raise AssertionError(f"Q58 reflection timeout at K={K}")

    # Arbitrary dormant-# mask & exterior-fuel literal bit-level window-composition tests
    wins_by_port: dict[str, list[tuple]] = {}
    for wi, w in enumerate(bwins):
        tp_s = "".join(D2S[c] for c in w["tape"])
        wr_s = "".join(D2S[c] for c in w["writes"])
        wins_by_port.setdefault(w["start"], []).append(
            (wi, w["entry"], tp_s, w["head"], wr_s, w["out"], w["end"], w["within"])
        )

    def run_q58_masked_turn(wt: str, fuel: int, mask_set: set[int]) -> None:
        exp = phi_ubh_true(wt, fuel)
        tape_b: dict[int, int] = {}
        for ci, ch in enumerate(wt):
            sym = "#" if ci in mask_set else ch
            b0, b1 = S2B[sym]
            if b0 == "1":
                tape_b[2 * ci] = 1
            if b1 == "1":
                tape_b[2 * ci + 1] = 1
        for j in range(fuel):
            ci = len(wt) + j
            tape_b[2 * ci] = 1
            tape_b[2 * ci + 1] = 1

        port = "S0:1"
        h_cell = len(wt) - 1
        head_b = 2 * h_cell + 1
        q_b = ports[port]
        left_s0 = False
        for _ in range(50000):
            # Locate unique matching F15+reflector window at current cell boundary
            matched = None
            for win in wins_by_port[port]:
                wi, entry, tp_s, wh, wr_s, out, end, within = win
                c_lo = h_cell - wh
                ok = True
                for off, ch in enumerate(tp_s):
                    cpos = c_lo + off
                    if B2S[f"{tape_b.get(2*cpos, 0)}{tape_b.get(2*cpos + 1, 0)}"] != ch:
                        ok = False
                        break
                if ok:
                    assert matched is None, f"Ambiguous Q58 window at {port}, {h_cell}"
                    matched = win
            assert matched is not None, f"No Q58 window matched at {port}, {h_cell} on {wt} #{fuel}"
            wi, entry, tp_s, wh, wr_s, out, end, within = matched
            c_lo = h_cell - wh
            b_lo = 2 * c_lo
            b_hi = 2 * (c_lo + len(tp_s)) - 1
            assert head_b == (2 * h_cell + (1 if entry == "right" else 0)) and q_b == ports[port]
            if wi == 3:
                assert exp[0] == "HALT" and h_cell == -1
                ones = sorted(tape_b.keys())
                assert ones == list(range(2, 2 + 2 * exp[1]))
                return
            if port == "S1:1":
                left_s0 = True
            # Execute literal bit transitions on tbl_tm until leaving [b_lo, b_hi]
            for _st in range(within):
                bit = tape_b.get(head_b, 0)
                assert (q_b, bit) != beep_tr, f"Premature Q58 beep in core win {wi}"
                assert q_b not in refl_states, f"Core win {wi} visited reflector state {q_b}"
                wr_b, mv_b, nq_b = tbl_tm[q_b][bit]
                if wr_b == 0:
                    tape_b.pop(head_b, None)
                else:
                    tape_b[head_b] = 1
                head_b += mv_b
                q_b = nq_b
                if head_b < b_lo or head_b > b_hi:
                    break
            else:
                raise AssertionError(f"Q58 bit window {wi} exceeded within={within}")
            assert ("left" if head_b < b_lo else "right") == out and q_b == ports[end]
            for off, ch in enumerate(wr_s):
                cpos = c_lo + off
                assert B2S[f"{tape_b.get(2*cpos, 0)}{tape_b.get(2*cpos + 1, 0)}"] == ch
            port = end
            h_cell = (c_lo - 1) if out == "left" else (c_lo + len(tp_s))
            if left_s0 and port == "S0:1":
                lo_c = min(tape_b) // 2
                hi_c = max(tape_b) // 2
                assert lo_c == 0 and h_cell < hi_c
                raw_w = "".join(B2S[f"{tape_b.get(2*c,0)}{tape_b.get(2*c+1,0)}"] for c in range(0, h_cell + 1))
                ext_s = "".join(B2S[f"{tape_b.get(2*c,0)}{tape_b.get(2*c+1,0)}"] for c in range(h_cell + 1, hi_c + 1))
                assert "." not in raw_w and set(ext_s) == {"#"}
                norm_w = raw_w.replace("#", "O")
                assert norm_w == exp[0] and len(ext_s) == exp[1]
                assert all(exp[0][idx] == "O" for idx, ch in enumerate(raw_w) if ch == "#")
                return
        raise AssertionError(f"Q58 masked turn timeout on {wt} #{fuel}")

    rng = random.Random(20261208)
    masked_n4 = 0
    for seq in seqs_n4:
        w = enc_true(seq)
        o_pos = [i for i, ch in enumerate(w) if ch == "O"]
        for tc in ("", "C"):
            run_q58_masked_turn(w + tc, 2, set(o_pos))
            masked_n4 += 1
        rmask = {i for i in o_pos if rng.random() < 0.5}
        run_q58_masked_turn(w, 1, rmask)
        masked_n4 += 1
    assert masked_n4 == 1380

    masked_ext = 0
    for seq in MASK_STRESS_SEQS:
        w = enc_true(seq)
        o_pos = [i for i, ch in enumerate(w) if ch == "O"]
        for fuel in range(1, 16):
            rmask = {i for i in o_pos if (i + fuel) % 2 == 0}
            run_q58_masked_turn(w, fuel, rmask)
            masked_ext += 1
        for tc_len in range(0, 6):
            run_q58_masked_turn(w + "C" * tc_len, 1 + (tc_len % 3), set(o_pos))
            masked_ext += 1

    print(
        f"[PASS] bin_pi11cabi_true_Q58 (58x2, 116/116, static-BFS 1RB-TNF, 60/60 windows, "
        f"0-idx BEEP1=7/R1=26/BEEP2=203/R2=444, state56=[15,17,211,213] (2x/rd), 50 R2 turns, "
        f"{masked_n4} masked N<=4 + {masked_ext} ext(#1..15/C0..5) bit-verified turns, K=1..66,97,129 exact)\n"
        f"       sha256(.tm)={sha256_file(tm_p)} | sha256(.json)={sha256_file(js_p)}"
    )


def verify_bin_q59() -> None:
    tm_p = CHAMP / "bin_pi11cabi_true_Q59.tm"
    js_p = CHAMP / "bin_pi11cabi_true_Q59.json"
    meta = json.loads(js_p.read_text())
    tbl_tm = parse_std_binary_tm(tm_p.read_text())
    assert tbl_tm == meta["table_rows"]
    Q = len(tbl_tm)
    assert Q == 59 and tbl_tm[0][0] == [1, 1, 1]
    assert len(check_reachability(tbl_tm, 0)) == Q

    beep_tr = tuple(meta["beep_transition"])
    q_s0 = meta["ports"]["S0:1"]
    q_s1 = meta["ports"]["S1:1"]
    mirrored = bool(meta.get("mirrored_for_1RB_TNF", False))
    assert beep_tr == (47, 0) and mirrored

    # Blank tape 0^inf trace (mirrored orientation: logical x -> physical -x)
    tape: dict[int, int] = {}
    head = 0
    q = 0
    beeps_0idx = []
    r2_parity = 0
    launch_r2 = None
    for t in range(2000):
        b = tape.get(head, 0)
        if (q, b) == beep_tr:
            ones = sorted(tape.keys())
            assert ones and ones[-1] - ones[0] + 1 == len(ones) and len(ones) % 2 == 0
            K = len(ones) // 2
            gap = (head - ones[-1]) if mirrored else (ones[0] - head)
            assert gap == 4
            bn = len(beeps_0idx) + 1
            beeps_0idx.append((bn, t, K))
            if bn == 2:
                r2_parity = (-ones[-1] if mirrored else ones[0]) % 2
        wr, mv, nq = tbl_tm[q][b]
        if wr == 0:
            tape.pop(head, None)
        else:
            tape[head] = 1
        head += mv
        q = nq
        if len(beeps_0idx) == 2 and q == q_s0:
            raw_h = -head if mirrored else head
            if raw_h % 2 == 1 - r2_parity:
                nb1 = tape.get(-(raw_h + 1) if mirrored else (raw_h + 1), 0)
                nb2 = tape.get(-(raw_h + 2) if mirrored else (raw_h + 2), 0)
                if nb1 == 1 and nb2 == 1:
                    raw_ones = [(-k if mirrored else k) for k in tape.keys()]
                    lo = min(raw_ones) - ((min(raw_ones) - r2_parity) % 2)
                    hi = max(raw_ones) + (1 - ((max(raw_ones) - r2_parity) % 2))
                    s = "".join(
                        B2S[f"{tape.get(-x if mirrored else x,0)}{tape.get(-(x+1) if mirrored else (x+1),0)}"]
                        for x in range(lo, hi + 1, 2)
                    ).strip(".")
                    i = len(s) - 1
                    while i >= 0 and s[i] in ("#", "C"):
                        i -= 1
                    body = s[:i + 1].replace("#", "O")
                    seq, _ = decode_true(body)
                    launch_r2 = (t + 1, seq, len(s) - i - 1)
                    break
    assert beeps_0idx == [(1, 17, 2), (2, 213, 8)], beeps_0idx
    assert launch_r2 == (450, [(0, 0), (1, "w"), (2, "w")], 3), launch_r2

    # All-K reflection K = 2..60 (mirrored coords)
    for K in range(2, 61):
        tape = {(-x if mirrored else x): 1 for x in range(2, 2 + 2 * K)}
        head = 1 if mirrored else -1
        q = q_s1
        beeps = 0
        for st in range(1, 50000):
            b = tape.get(head, 0)
            if (q, b) == beep_tr:
                beeps += 1
            wr, mv, nq = tbl_tm[q][b]
            if wr == 0:
                tape.pop(head, None)
            else:
                tape[head] = 1
            head += mv
            q = nq
            if q == q_s0 and beeps >= 1:
                raw_h = -head if mirrored else head
                if raw_h % 2 == 1:
                    nb1 = tape.get(-(raw_h + 1) if mirrored else (raw_h + 1), 0)
                    nb2 = tape.get(-(raw_h + 2) if mirrored else (raw_h + 2), 0)
                    if nb1 == 1 and nb2 == 1:
                        raw_ones = [(-k if mirrored else k) for k in tape.keys()]
                        lo = min(raw_ones) - (min(raw_ones) % 2)
                        hi = max(raw_ones) + (1 - (max(raw_ones) % 2))
                        s = "".join(
                            B2S[f"{tape.get(-x if mirrored else x,0)}{tape.get(-(x+1) if mirrored else (x+1),0)}"]
                            for x in range(lo, hi + 1, 2)
                        ).strip(".")
                        i = len(s) - 1
                        while i >= 0 and s[i] in ("#", "C"):
                            i -= 1
                        body = s[:i + 1].replace("#", "O")
                        seq, _ = decode_true(body)
                        wc = sum(1 for _, lab in seq if lab == "w")
                        exp_wc = 0 if K == 2 else ((K - 3) // 5 + 1)
                        assert wc == exp_wc and beeps == 1, (K, wc, exp_wc, beeps)
                        break
        else:
            raise AssertionError(f"Q59 reflection timeout at K={K}")

    print(
        f"[PASS] bin_pi11cabi_true_Q59 (59x2 archived backup, 118/118, 0-idx BEEP1=17/BEEP2=213/R2=450, K=2..60 exact)\n"
        f"       sha256(.tm)={sha256_file(tm_p)} | sha256(.json)={sha256_file(js_p)}"
    )


def verify_ms_22x5(seqs_n4) -> None:
    tm_p = CHAMP / "ms_pi11cabi_true_22x5_75arm.tbl"
    js_p = CHAMP / "ms_pi11cabi_true_22x5_75arm.json"
    meta = json.loads(js_p.read_text())
    syms = meta["symbol_alphabet"]
    s2i = {s: i for i, s in enumerate(syms)}
    table, beep_tr = parse_ms_tm(tm_p.read_text(), len(syms))
    assert table == meta["table"] and list(beep_tr) == meta["beep_transition"]
    Q, S = len(table), len(syms)
    arms = sum(1 for row in table for act in row if act is not None)
    assert Q == 22 and S == 5 and arms == 75 and len(check_reachability(table, 0)) == Q
    beep_q, beep_s = beep_tr
    s0_q = meta["S0_state"]

    # 1. Blank-tape 0^inf boot
    tp: dict[int, int] = {}
    h = 0
    q = 0
    beeps = []
    launch = None
    for t in range(500):
        s = tp.get(h, 0)
        if q == beep_q and s == beep_s:
            lo, hi = min(tp), max(tp)
            beeps.append((t, h - lo, "".join(syms[tp.get(k, 0)] for k in range(lo, hi + 1))))
        wr, mv, nq = table[q][s]
        if wr == 0:
            tp.pop(h, None)
        else:
            tp[h] = wr
        h += mv
        q = nq
        if t + 1 > 100 and q == s0_q:
            lo, hi = min(tp), max(tp)
            ts = "".join(syms[tp.get(k, 0)] for k in range(lo, hi + 1))
            i = h - lo
            marks = hi - h
            while i >= 0 and ts[i] == "C":
                marks += 1
                i -= 1
            launch = (t + 1, decode_true(ts[:i + 1])[0], marks)
            break
    assert beeps == [(97, -1, "X" + "#" * 9)], beeps
    assert launch == (293, [(0, 0), (1, "w"), (2, "w"), (3, "w")], 3), launch

    # 2. Exhaustive 1,840 N <= 4 clean turns (0 premature beeps, 0 dormant #, 0 debris)
    tested = 0
    for seq in seqs_n4:
        w = enc_true(seq)
        for tc in ("", "C"):
            wt = w + tc
            for fuel in (1, 2):
                exp = phi_ubh_true(wt, fuel)
                tp = {i: s2i[ch] for i, ch in enumerate(wt + "#" * fuel)}
                h = len(wt) - 1
                q = s0_q
                for _ in range(100000):
                    s = tp.get(h, 0)
                    if q == beep_q and s == beep_s:
                        assert exp[0] == "HALT" and len(tp) - 1 == exp[1]
                        assert tp.get(0) == s2i["X"] and all(tp.get(k) == s2i["#"] for k in range(1, len(tp)))
                        break
                    act = table[q][s]
                    assert act is not None, f"Undefined arm ({q},{s})"
                    wr, mv, nq = act
                    if wr == 0:
                        tp.pop(h, None)
                    else:
                        tp[h] = wr
                    prev_q = q
                    h += mv
                    q = nq
                    if q == s0_q and prev_q != s0_q:
                        lo, hi = min(tp), max(tp)
                        out_w = "".join(syms[tp.get(k, 0)] for k in range(0, h + 1))
                        assert lo == 0 and h < hi and all(tp.get(k, 0) == s2i["#"] for k in range(h + 1, hi + 1))
                        assert out_w == exp[0] and hi - h == exp[1]
                        break
                else:
                    raise AssertionError(f"22x5 timeout on {wt} #{fuel}")
                tested += 1
    assert tested == 1840

    # 2b. Varied exterior fuel lengths #^{1..15} and trailing-C lengths C^{0..5}
    ext_tested = 0
    for seq in MASK_STRESS_SEQS:
        w = enc_true(seq)
        for fuel in range(1, 16):
            exp = phi_ubh_true(w, fuel)
            tp = {i: s2i[ch] for i, ch in enumerate(w + "#" * fuel)}
            h, q = len(w) - 1, s0_q
            for _ in range(200000):
                s = tp.get(h, 0)
                if q == beep_q and s == beep_s:
                    assert exp[0] == "HALT" and len(tp) - 1 == exp[1]
                    assert tp.get(0) == s2i["X"] and all(tp.get(k) == s2i["#"] for k in range(1, len(tp)))
                    break
                act = table[q][s]
                assert act is not None
                wr, mv, nq = act
                if wr == 0:
                    tp.pop(h, None)
                else:
                    tp[h] = wr
                prev_q = q
                h += mv
                q = nq
                if q == s0_q and prev_q != s0_q:
                    lo, hi = min(tp), max(tp)
                    out_w = "".join(syms[tp.get(k, 0)] for k in range(0, h + 1))
                    assert lo == 0 and h < hi and all(tp.get(k, 0) == s2i["#"] for k in range(h + 1, hi + 1))
                    assert out_w == exp[0] and hi - h == exp[1]
                    break
            else:
                raise AssertionError(f"22x5 ext timeout on {w} #{fuel}")
            ext_tested += 1
        for tc_len in range(0, 6):
            wt = w + "C" * tc_len
            fuel = 1 + (tc_len % 3)
            exp = phi_ubh_true(wt, fuel)
            tp = {i: s2i[ch] for i, ch in enumerate(wt + "#" * fuel)}
            h, q = len(wt) - 1, s0_q
            for _ in range(200000):
                s = tp.get(h, 0)
                if q == beep_q and s == beep_s:
                    assert exp[0] == "HALT" and len(tp) - 1 == exp[1]
                    break
                act = table[q][s]
                assert act is not None
                wr, mv, nq = act
                if wr == 0:
                    tp.pop(h, None)
                else:
                    tp[h] = wr
                prev_q = q
                h += mv
                q = nq
                if q == s0_q and prev_q != s0_q:
                    lo, hi = min(tp), max(tp)
                    out_w = "".join(syms[tp.get(k, 0)] for k in range(0, h + 1))
                    assert lo == 0 and h < hi and out_w == exp[0] and hi - h == exp[1]
                    break
            else:
                raise AssertionError(f"22x5 tc timeout on {wt} #{fuel}")
            ext_tested += 1

    # 3. All-K reflection K = 1..66, 97, 129 (m = floor((K+1)/5), U_m = 0(w^{m+1}))
    for K in REFL_KS:
        tp = {0: s2i["X"]}
        for i in range(1, K + 1):
            tp[i] = s2i["#"]
        h = -1
        q = beep_q
        beeps_k = 0
        for st in range(1, 50000):
            s = tp.get(h, 0)
            if q == beep_q and s == beep_s:
                beeps_k += 1
            act = table[q][s]
            assert act is not None
            wr, mv, nq = act
            if wr == 0:
                tp.pop(h, None)
            else:
                tp[h] = wr
            h += mv
            q = nq
            if q == s0_q and st > 10:
                break
        else:
            raise AssertionError(f"22x5 reflection timeout K={K}")
        assert beeps_k == 1
        lo, hi = min(tp), max(tp)
        s_all = "".join(syms[tp.get(k, 0)] for k in range(lo, hi + 1))
        assert "#" not in s_all[:h - lo + 1] and "." not in s_all and "X" not in s_all
        i = h - lo
        marks = hi - h
        while i >= 0 and s_all[i] == "C":
            marks += 1
            i -= 1
        dec = decode_true(s_all[:i + 1])[0]
        m = (K + 1) // 5
        if (K + 1) % 5 in (0, 1, 2):
            assert dec == [(0, 0)] + [(j, "w") for j in range(1, m + 2)] and marks == 3
        else:
            assert dec == [(0, 0)] + [(j, "w") for j in range(1, m + 2)] + [(m + 2, 0)] and marks == 2

    print(
        f"[PASS] ms_pi11cabi_true_22x5_75arm (22x5, 75 arms, 0-idx BEEP1=97/R1=293, "
        f"1,840/1,840 N<=4 + {ext_tested} ext(#1..15/C0..5) clean turns, K=1..66,97,129 exact U_m w/ m=floor((K+1)/5))\n"
        f"       sha256(.tm)={sha256_file(tm_p)} | sha256(.json)={sha256_file(js_p)}"
    )


def verify_ms_22x4(seqs_n4) -> None:
    tm_p = CHAMP / "ms_pi11cabi_true_22x4_80arm.tbl"
    js_p = CHAMP / "ms_pi11cabi_true_22x4_80arm.json"
    meta = json.loads(js_p.read_text())
    syms = meta["symbol_alphabet"]
    s2i = {s: i for i, s in enumerate(syms)}
    table, beep_tr = parse_ms_tm(tm_p.read_text(), len(syms))
    assert table == meta["table"] and list(beep_tr) == meta["beep_transition"]
    Q, S = len(table), len(syms)
    arms = sum(1 for row in table for act in row if act is not None)
    assert Q == 22 and S == 4 and arms == 80 and len(check_reachability(table, 0)) == Q
    beep_q, beep_s = beep_tr
    s0_q = meta["S0_state"]

    # 1. Blank-tape 0^inf boot (0-idx BEEP #1 t=3, Round 1 launch t=47)
    tp: dict[int, int] = {}
    h = 0
    q = 0
    beeps = []
    launch = None
    for t in range(200):
        s = tp.get(h, 0)
        if q == beep_q and s == beep_s:
            lo, hi = min(tp), max(tp)
            beeps.append((t, h - lo, "".join(syms[tp.get(k, 0)] for k in range(lo, hi + 1))))
        act = table[q][s]
        assert act is not None
        wr, mv, nq = act
        if wr == 0:
            tp.pop(h, None)
        else:
            tp[h] = wr
        h += mv
        q = nq
        if len(beeps) == 1 and q == s0_q and t + 1 > 15:
            lo, hi = min(tp), max(tp)
            ts = "".join(syms[tp.get(k, 0)] for k in range(lo, hi + 1))
            i = h - lo
            marks = hi - h
            while i >= 0 and ts[i] == "C":
                marks += 1
                i -= 1
            launch = (t + 1, decode_true(ts[:i + 1].replace("#", "O"))[0], marks)
            break
    assert beeps == [(3, -2, "#")], beeps
    assert launch == (47, [(0, 0), (1, "w")], 3), launch

    # 2. Exhaustive 1,840 N <= 4 turns (0 premature beeps, 0 undefined arms, dormant-# strictly at O-positions)
    tested = 0
    for seq in seqs_n4:
        w = enc_true(seq)
        for tc in ("", "C"):
            wt = w + tc
            for fuel in (1, 2):
                exp = phi_ubh_true(wt, fuel)
                tp = {i: s2i[ch] for i, ch in enumerate(wt + "#" * fuel)}
                h = len(wt) - 1
                q = s0_q
                for _ in range(100000):
                    s = tp.get(h, 0)
                    if q == beep_q and s == beep_s:
                        assert exp[0] == "HALT"
                        lo, hi = min(tp), max(tp)
                        assert h == -1 and lo == 1 and hi == exp[1]
                        assert all(tp.get(k) == s2i["#"] for k in range(1, exp[1] + 1))
                        break
                    act = table[q][s]
                    assert act is not None, f"22x4 undefined arm ({q},{s}) on {wt} #{fuel}"
                    wr, mv, nq = act
                    if wr == 0:
                        tp.pop(h, None)
                    else:
                        tp[h] = wr
                    prev_q = q
                    h += mv
                    q = nq
                    if q == s0_q and prev_q != s0_q:
                        lo, hi = min(tp), max(tp)
                        raw_w = "".join(syms[tp.get(k, 0)] for k in range(0, h + 1))
                        norm_w = raw_w.replace("#", "O")
                        assert lo == 0 and h < hi and "." not in raw_w
                        assert all(tp.get(k, 0) == s2i["#"] for k in range(h + 1, hi + 1))
                        assert norm_w == exp[0] and hi - h == exp[1]
                        # Verify every dormant '#' sits strictly at an 'O' position of exp[0]!
                        assert all(exp[0][idx] == "O" for idx, ch in enumerate(raw_w) if ch == "#")
                        break
                else:
                    raise AssertionError(f"22x4 timeout on {wt} #{fuel}")
                tested += 1
    assert tested == 1840

    # 2b. Arbitrary dormant-# mask tests (1,380 N <= 4 masked turns + exterior #^{1..15}/C^{0..5} masked stress)
    def run_22x4_masked(wt: str, fuel: int, mask_set: set[int]) -> None:
        exp = phi_ubh_true(wt, fuel)
        tp = {i: s2i["#" if i in mask_set else ch] for i, ch in enumerate(wt)}
        for j in range(fuel):
            tp[len(wt) + j] = s2i["#"]
        h = len(wt) - 1
        q = s0_q
        for _ in range(200000):
            s = tp.get(h, 0)
            if q == beep_q and s == beep_s:
                assert exp[0] == "HALT"
                lo, hi = min(tp), max(tp)
                assert h == -1 and lo == 1 and hi == exp[1]
                assert all(tp.get(k) == s2i["#"] for k in range(1, exp[1] + 1))
                return
            act = table[q][s]
            assert act is not None, f"22x4 masked undefined arm ({q},{s}) on {wt} #{fuel}"
            wr, mv, nq = act
            if wr == 0:
                tp.pop(h, None)
            else:
                tp[h] = wr
            prev_q = q
            h += mv
            q = nq
            if q == s0_q and prev_q != s0_q:
                lo, hi = min(tp), max(tp)
                raw_w = "".join(syms[tp.get(k, 0)] for k in range(0, h + 1))
                norm_w = raw_w.replace("#", "O")
                assert lo == 0 and h < hi and "." not in raw_w
                assert all(tp.get(k, 0) == s2i["#"] for k in range(h + 1, hi + 1))
                assert norm_w == exp[0] and hi - h == exp[1]
                assert all(exp[0][idx] == "O" for idx, ch in enumerate(raw_w) if ch == "#")
                return
        raise AssertionError(f"22x4 masked timeout on {wt} #{fuel}")

    rng4 = random.Random(20261208)
    masked_n4 = 0
    for seq in seqs_n4:
        w = enc_true(seq)
        o_pos = [i for i, ch in enumerate(w) if ch == "O"]
        for tc in ("", "C"):
            run_22x4_masked(w + tc, 2, set(o_pos))
            masked_n4 += 1
        rmask = {i for i in o_pos if rng4.random() < 0.5}
        run_22x4_masked(w, 1, rmask)
        masked_n4 += 1
    assert masked_n4 == 1380

    masked_ext = 0
    for seq in MASK_STRESS_SEQS:
        w = enc_true(seq)
        o_pos = [i for i, ch in enumerate(w) if ch == "O"]
        for fuel in range(1, 16):
            rmask = {i for i in o_pos if (i + fuel) % 2 == 0}
            run_22x4_masked(w, fuel, rmask)
            masked_ext += 1
        for tc_len in range(0, 6):
            run_22x4_masked(w + "C" * tc_len, 1 + (tc_len % 3), set(o_pos))
            masked_ext += 1

    # 3. All-K reflection K = 1..66, 97, 129 (q = floor((K-1)/5), U_q = 0(w^{q+1}))
    for K in REFL_KS:
        tp = {i: s2i["#"] for i in range(1, K + 1)}
        h = -1
        q = beep_q
        beeps_k = 0
        for st in range(1, 50000):
            s = tp.get(h, 0)
            if q == beep_q and s == beep_s:
                beeps_k += 1
            act = table[q][s]
            assert act is not None
            wr, mv, nq = act
            if wr == 0:
                tp.pop(h, None)
            else:
                tp[h] = wr
            h += mv
            q = nq
            if q == s0_q and st > 10:
                break
        else:
            raise AssertionError(f"22x4 reflection timeout K={K}")
        assert beeps_k == 1
        lo, hi = min(tp), max(tp)
        s_all = "".join(syms[tp.get(k, 0)] for k in range(lo, hi + 1))
        assert "." not in s_all
        i = h - lo
        marks = hi - h
        while i >= 0 and s_all[i] == "C":
            marks += 1
            i -= 1
        raw_body = s_all[:i + 1]
        norm_body = raw_body.replace("#", "O")
        assert all(norm_body[idx] == "O" for idx, ch in enumerate(raw_body) if ch == "#")
        dec = decode_true(norm_body)[0]
        qv = (K - 1) // 5
        if (K - 1) % 5 in (0, 1, 2):
            assert dec == [(0, 0)] + [(j, "w") for j in range(1, qv + 2)] and marks == 3
        else:
            assert dec == [(0, 0)] + [(j, "w") for j in range(1, qv + 2)] + [(qv + 2, 0)] and marks == 2

    print(
        f"[PASS] ms_pi11cabi_true_22x4_80arm (22x4, Q*S=88, 80 arms, 0-idx BEEP1=3/R1=47, "
        f"1,840 unmasked + {masked_n4} masked N<=4 + {masked_ext} ext(#1..15/C0..5) turns, K=1..66,97,129 exact U_q w/ q=floor((K-1)/5))\n"
        f"       sha256(.tm)={sha256_file(tm_p)} | sha256(.json)={sha256_file(js_p)}"
    )


def main() -> None:
    t0 = time.time()
    before = {p.name: (p.stat().st_mtime_ns, sha256_file(p)) for p in sorted(CHAMP.iterdir()) if p.is_file()}
    assert enc_true([(0, 0), (1, 0), (1, 0)]) == "OCCOCCCO"
    assert phi_ubh_true("OCCO", 4) == ("OCCCOCCC", 1)
    seqs_n4 = enumerate_n4_forests()
    assert len(seqs_n4) == 460

    verify_bin_q58(seqs_n4)
    verify_ms_22x5(seqs_n4)
    verify_ms_22x4(seqs_n4)
    verify_bin_q59()

    after = {p.name: (p.stat().st_mtime_ns, sha256_file(p)) for p in sorted(CHAMP.iterdir()) if p.is_file()}
    assert before == after, "Read-only check failed: champions/ was modified!"
    print(f"\n[ALL 4 UBH_OMEGA_TRUE CHAMPIONS VERIFIED 100% READ-ONLY] ({time.time() - t0:.2f}s, champions/ untouched)")


if __name__ == "__main__":
    main()
