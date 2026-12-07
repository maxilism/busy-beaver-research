#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone pure-stdlib verifier for TON_OMEGA_15B machines:
  - BB43_TON_OMEGA_TNF        (43 states, 0 extra boot states)
  - BB44_TON_OMEGA_TNF        (44 states, 1 extra boot state)
  - BB47_TON_OMEGA_STAGE3_TNF (47 states, 1 extra boot state + 3-state cascading reloader)

Zero external dependencies (Python 3 stdlib only). Exits with status 0 iff all checks pass.
"""
from __future__ import annotations

import argparse
import random
import re
from pathlib import Path
from typing import Dict, List, Set, Tuple

HALT = -1
LABELS = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefghijklmnopqrstuvwxyz"

CHAMPIONS = {
    "BB43": {
        "states": 43,
        "mirrored": True,
        "tnf_table": (
            "1RB0RB_0RC1RC_1RD1RB_0RE1Rg_0LF1RV_0LG0LF_1RZ1LH_0LI1LI_0LJ1LH_"
            "1RK1RS_0RL0Lb_1RM0Rf_1RN0RL_0RO0RA_0RP1Lr_0LQ1RQ_1LR0Rj_0LS1Lm_"
            "1RX0LT_0LU1LU_0LN1LT_1RW1Rh_1LF0RV_0RY1RY_1La1RX_0LK1LK_0Lc1LI_"
            "1Le1Ld_0Lc1Lc_0RY0RY_0RD0RD_1RD1RD_1Ri1Ri_0LS1Rh_0Rk1Rk_0Ll1Rj_"
            "0RA1Lm_1Ll0Ln_0Lo1LO_1Lp1Lq_0RY1Lo_0Lo1Lo_0LO1LO"
        ),
        "codes": {"0": "00", "1": "11", "2": "01", "3": "10"},
        "ports": {
            "S0:1": "L", "S_L:1": "D", "M:1": "V", "M_O:1": "i", "F:0": "U",
            "F_CP:0": "c", "B:1": "B", "CMP_L:1": "j", "CMP_V:0": "m",
            "CMP_R:0": "O", "CMP_F:1": "P", "HEAL_LEAF:0": "o", "G:0": "K",
            "P:0": "I", "R:1": "X",
        },
        "boot_slots": [[5, 1], [12, 0], [22, 0]],
        "halt_slot": [6, 0],
        "name": "BB43_TON_OMEGA_TNF",
        "core_kind": "TON_OMEGA_15B",
        "boot_exit_step": 642,
        "turn0_step": 1180,
        "turn0_tree": "0(11,0)",
        "turn300_len": 427,
        "turn300_roots": 6,
        "turn300_root0": "0(10(10(7(5(6(6(0),0(9(0),1)),0),0(7)),0),0(5)))",
    },
    "BB44": {
        "states": 44,
        "mirrored": True,
        "tnf_table": (
            "1RB1RN_0RC1RX_0LD1RY_0LE0Lb_1RZ1LF_0LG1LG_0LH1LF_1RI1RO_0RJ0LS_"
            "1RK0RW_1RL0RJ_0RM1Li_1RN0RN_0RA1RA_1RP0Lp_0RQ1RQ_1LR1RP_0LI1LI_"
            "0LT1LG_1LV1LU_0LT1LT_0RQ0RQ_0RB0RB_1RB1RB_1Ra1Rn_1LD0RY_0Rc0Lk_"
            "0Rd0RM_0Rf1Le_0Ld1Ld_0Lg1Rg_1Lh0Rr_0LO1Li_1LL0Lj_0Lk1Ld_1Lm1Ll_"
            "0Lk1Lk_0RQ1Lk_1Ro1Ro_0LO1Rn_0Lq1Lq_0Lc1Lp_0Rs1Rs_0LL1Rr"
        ),
        "codes": {"0": "00", "1": "11", "2": "01", "3": "10"},
        "ports": {
            "S0:1": "J", "S_L:1": "B", "M:1": "Y", "M_O:1": "o", "F:0": "q",
            "F_CP:0": "T", "B:1": "N", "CMP_L:1": "r", "CMP_V:0": "i",
            "CMP_R:0": "d", "CMP_F:1": "f", "HEAL_LEAF:0": "k", "G:0": "I",
            "P:0": "G", "R:1": "P",
        },
        "boot_slots": [[3, 1], [10, 0], [25, 0], [26, 0], [26, 1]],
        "halt_slot": [4, 0],
        "name": "BB44_TON_OMEGA_TNF",
        "core_kind": "TON_OMEGA_15B",
        "boot_exit_step": 1051,
        "turn0_step": 1174,
        "turn0_tree": "0(16)",
        "turn300_len": 453,
        "turn300_roots": 7,
        "turn300_root0": "0(15(2(4(4(0),0(7)),0),1(0),0(0),0,0),0(3(3(0),0(3(1))),0))",
    },
    "BB47": {
        "states": 47,
        "mirrored": False,
        "tnf_table": (
            "1RB0LA_0LC1LC_0RD1LB_0LE1Rt_1LF0LF_0LG1LG_1LH1LF_0LI1Ls_0RJ1Lh_"
            "0RK0RQ_1RS1RL_0RM1RM_0RN1RL_1LO1Lk_0LP0Rc_1LQ0Lg_0RR0LP_1LU1RI_"
            "1LT0Lh_0LR1LT_1LZ1RV_1RX1RW_0RV1RV_0LY1RV_1Rb1La_0LY1LY_0RO1RO_"
            "0Rd1RM_1Rf1Re_0Rd1Rd_0LY0LY_0LH0LH_1LS1Li_1Lj1Lj_0Rk1Li_1La0Rl_"
            "0Rm1Rm_0Rn1Rl_0Lo0LE_0Lp1Rv_0Rq1Lq_1Rr0LB_0Rk1Rt_1LH1LH_1RD0Ru_"
            "0RV1Ro_0Ro1Ro"
        ),
        "codes": {"0": "00", "1": "11", "2": "10", "3": "01"},
        "ports": {
            "S0:1": "P", "S_L:1": "H", "M:1": "h", "M_O:1": "j", "F:0": "m",
            "F_CP:0": "d", "B:1": "F", "CMP_L:1": "B", "CMP_V:0": "t",
            "CMP_R:0": "o", "CMP_F:1": "p", "HEAL_LEAF:0": "V", "G:0": "O",
            "P:0": "M", "R:1": "a", "Q_RELOAD:0": "K", "B3_RELOAD:1": "U",
        },
        "boot_slots": [[0, 0], [0, 1], [9, 1], [16, 0], [17, 1]],
        "halt_slot": [20, 0],
        "name": "BB47_TON_OMEGA_STAGE3_TNF",
        "core_kind": "TON_OMEGA_15B_STAGE3",
        "boot_exit_step": 38,
        "reload_q_step": 40,
        "stage1_turn0_step": 85,
        "stage2_reload_step": 202,
        "stage2_turn0_step": 301,
        "turn300_len": 482,
        "turn300_roots": 7,
        "turn300_root0": "0(5(0(4(0),1)))",
    },
}

EXPECTED_LEAN_THEOREMS = [
    "bb43_windows_avoid_boot",
    "bb43_boot_to_turn0",
    "bb44_windows_avoid_boot",
    "bb44_boot_to_turn0",
    "bb47_windows_avoid_boot",
    "bb47_reload_halt_avoid_boot",
    "bb47_reload_next_avoid_boot",
    "bb47_boot_to_q40",
    "bb47_boot_to_stage1_turn0",
    "bb47_boot_to_stage2_turn0",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def label_to_idx(ch: str) -> int:
    if ch == "Z":
        return HALT
    idx = LABELS.find(ch)
    if idx < 0:
        raise ValueError(f"Unknown state label: {ch!r}")
    return idx


def idx_to_label(i: int) -> str:
    return "Z" if i == HALT else LABELS[i]


def parse_tnf(table_str: str) -> List[List[Tuple[int, int, int]]]:
    rows_raw = table_str.strip().split("_")
    Q = len(rows_raw)
    tbl = []
    for q, r in enumerate(rows_raw):
        assert len(r) == 6, f"Bad row {q}: {r!r}"
        row = []
        for s in (0, 1):
            tok = r[3 * s: 3 * s + 3]
            assert tok != "---"
            w = int(tok[0])
            assert w in (0, 1)
            d = 1 if tok[1] == "R" else (-1 if tok[1] == "L" else 0)
            assert d in (-1, 1)
            nq = label_to_idx(tok[2])
            assert nq == HALT or 0 <= nq < Q
            row.append((w, d, nq))
        tbl.append(row)
    return tbl


def encode_nbuchholz(seq: List[Tuple[int, int]]) -> str:
    assert seq and seq[0] == (0, 0)
    out = ["O"]
    for i in range(1, len(seq)):
        a, b = seq[i]
        ap, _ = seq[i - 1]
        assert 0 <= a <= ap + 1 and b >= 0 and (a > 0 or b == 0)
        out.append("C" * (ap + 2 - a) + "O" * (b + 1))
    return "".join(out)


def decode_nbuchholz(w: str) -> List[Tuple[int, int]]:
    w = w.rstrip("C")
    assert w and w[0] == "O"
    assert len(w) == 1 or w[1] == "C"
    seq = [(0, 0)]
    i, n = 1, len(w)
    while i < n:
        c0 = i
        while i < n and w[i] == "C":
            i += 1
        c_cnt = i - c0
        assert c_cnt >= 1 and i < n and w[i] == "O"
        o0 = i
        while i < n and w[i] == "O":
            i += 1
        o_cnt = i - o0
        assert o_cnt >= 1
        a = seq[-1][0] + 2 - c_cnt
        b = o_cnt - 1
        assert a >= 0 and (a > 0 or b == 0)
        seq.append((a, b))
    return seq


def seq_to_forest(seq: List[Tuple[int, int]]):
    roots, stack = [], []
    for a, b in seq:
        node = (b, [])
        while stack and stack[-1][0] >= a:
            stack.pop()
        if not stack:
            assert a == 0 and b == 0
            roots.append(node)
        else:
            assert stack[-1][0] == a - 1
            stack[-1][1][1].append(node)
        stack.append((a, node))
    return roots


def forest_to_str(forest) -> str:
    def fmt(node):
        b, ch = node
        return str(b) if not ch else f"{b}(" + ",".join(fmt(c) for c in ch) + ")"
    return "+".join(fmt(r) for r in forest)


def ord_add(terms):
    flat = []
    for t in terms:
        if t[0] == "Z":
            continue
        elif t[0] == "S":
            flat.extend(t[1])
        else:
            flat.append(t)
    if not flat:
        return ("Z",)
    return flat[0] if len(flat) == 1 else ("S", tuple(flat))


def ord_tup(t):
    return () if t[0] == "Z" else (t[1] if t[0] == "S" else (t,))


def ord_lt(a, b) -> bool:
    if a == b:
        return False
    if a[0] == "Z":
        return True
    if b[0] == "Z":
        return False
    if a[0] == "P" and b[0] == "P":
        return a[1] < b[1] if a[1] != b[1] else ord_lt(a[2], b[2])
    ta, tb = ord_tup(a), ord_tup(b)
    for x, y in zip(ta, tb):
        if x != y:
            return ord_lt(x, y)
    return len(ta) < len(tb)


def buchholz_G(u: int, t) -> list:
    if t[0] == "Z":
        return []
    if t[0] == "S":
        out = []
        for x in t[1]:
            out.extend(buchholz_G(u, x))
        return out
    _, v, arg = t
    return [] if v < u else [arg] + buchholz_G(u, arg)


def is_buchholz_ot(t) -> bool:
    if t[0] == "Z":
        return True
    if t[0] == "S":
        xs = t[1]
        if len(xs) < 2:
            return False
        for i, x in enumerate(xs):
            if x[0] != "P" or not is_buchholz_ot(x):
                return False
            if i > 0 and ord_lt(xs[i - 1], x):
                return False
        return True
    _, u, arg = t
    return is_buchholz_ot(arg) and all(ord_lt(g, arg) for g in buchholz_G(u, arg))


def forest_to_ord(forest):
    def f(node):
        b, ch = node
        return ("P", b, ord_add([f(c) for c in ch]))
    return ord_add([f(r) for r in forest])


def phi_omega(w: str, n: int):
    w_core = w.rstrip("C")
    e = len(w) - len(w_core)
    k = n + e
    seq = decode_nbuchholz(w_core)
    if len(seq) == 1:
        return "HALT", None, k
    starts, ends = [0], [0]
    idx = 1
    for _ in range(1, len(seq)):
        while idx < len(w_core) and w_core[idx] == "C":
            idx += 1
        starts.append(idx)
        while idx < len(w_core) and w_core[idx] == "O":
            idx += 1
        ends.append(idx - 1)
    assert idx == len(w_core)
    r = len(seq) - 1
    a_r, b_r = seq[r]
    if a_r == 0:
        return "TURN", w_core[:-1], k + 1
    if b_r == 0:
        assert k >= 1
        p = max(i for i in range(r) if seq[i][0] == a_r - 1)
        v = starts[p]
        A0, P = w_core[:v], w_core[v:-1] + "C"
        M, m_copy = len(P), k - 1
        s = m_copy + 1
        while P[s % M] != "O":
            s += 1
        return "TURN", A0 + "".join(P[i % M] for i in range(s + M)), 1
    cur_d, q = a_r, None
    for i in range(r - 1, -1, -1):
        if seq[i][0] == cur_d - 1:
            cur_d = seq[i][0]
            if seq[i][1] < b_r:
                q = i
                break
    assert q is not None
    v_after = ends[q] + 1
    A0, P = w_core[:v_after], w_core[v_after:-1]
    M, m_copy = len(P), k
    s = m_copy + 1
    while P[s % M] != "O":
        s += 1
    return "TURN", A0 + "".join(P[i % M] for i in range(s + M)), 1


TON15B_WINDOWS = [
    ("S0:1", 1, "C", 0, "#", "L", "S0:1", 2),
    ("S0:1", 1, "O", 0, ".", "L", "S_L:1", 2),
    ("S0:1", 1, "#", 0, ".", "L", "S_L:1", 2),
    ("S_L:1", 1, "..", 0, None, "Z", None, 4),
    ("S_L:1", 1, ".O", 0, ".O", "R", "P:0", 6),
    ("S_L:1", 1, "C", 0, "C", "L", "M:1", 2),
    ("S_L:1", 1, "O", 0, "O", "L", "S_L:1", 2),
    ("S_L:1", 1, "#", 0, "O", "L", "S_L:1", 2),
    ("M:1", 1, "C", 0, "#", "L", "M:1", 2),
    ("M:1", 1, "O", 0, "O", "L", "M_O:1", 2),
    ("M:1", 1, "#", 0, "O", "L", "M_O:1", 2),
    ("M_O:1", 1, "O", 0, "O", "L", "M_O:1", 2),
    ("M_O:1", 1, "#", 0, "O", "L", "M_O:1", 2),
    ("M_O:1", 1, "CO", 0, "C#", "R", "F:0", 5),
    ("M_O:1", 1, ".O", 0, ".#", "R", "F:0", 5),
    ("B:1", 1, "O", 0, "O", "L", "B:1", 2),
    ("B:1", 1, "C", 0, "C", "L", "B:1", 2),
    ("B:1", 1, "#", 0, "O", "L", "S_L:1", 2),
    ("CMP_L:1", 1, "O", 0, "O", "L", "CMP_L:1", 2),
    ("CMP_L:1", 1, "C", 0, "C", "L", "CMP_L:1", 2),
    ("CMP_L:1", 1, "#", 0, "#", "R", "CMP_V:0", 5),
    ("CMP_F:1", 1, "O", 0, "#", "L", "CMP_L:1", 2),
    ("CMP_F:1", 1, "C#", 0, "CO", "R", "CMP_V:0", 5),
    ("CMP_F:1", 1, "C.#", 0, "CCO", "L", "R:1", 10),
    ("R:1", 1, ".", 0, "C", "R", "G:0", 5),
    ("R:1", 1, "O", 0, "O", "L", "R:1", 2),
    ("R:1", 1, "C", 0, "C", "L", "R:1", 2),
    ("R:1", 1, "#", 0, "O", "R", "G:0", 5),
    ("F:0", 0, "O", 0, "O", "R", "F:0", 2),
    ("F:0", 0, "C", 0, "C", "R", "F:0", 2),
    ("F:0", 0, "#", 0, "C", "L", "B:1", 5),
    ("F:0", 0, ".", 0, ".", "L", "CMP_F:1", 5),
    ("F_CP:0", 0, "O", 0, "O", "R", "F_CP:0", 2),
    ("F_CP:0", 0, "C", 0, "C", "R", "F_CP:0", 2),
    ("F_CP:0", 0, "#", 0, "C", "L", "R:1", 5),
    ("F_CP:0", 0, ".", 0, "C", "L", "R:1", 5),
    ("CMP_V:0", 0, "O", 0, "#", "R", "CMP_R:0", 2),
    ("CMP_V:0", 0, "C", 0, ".", "R", "HEAL_LEAF:0", 2),
    ("CMP_V:0", 0, "#", 0, "O", "R", "CMP_V:0", 2),
    ("CMP_V:0", 0, ".", 0, ".", "L", "B:1", 5),
    ("CMP_R:0", 0, "O", 0, "O", "R", "CMP_R:0", 2),
    ("CMP_R:0", 0, "C", 0, "C", "R", "CMP_R:0", 2),
    ("CMP_R:0", 0, "#", 0, "#", "L", "CMP_F:1", 5),
    ("HEAL_LEAF:0", 0, "O", 0, "O", "R", "HEAL_LEAF:0", 2),
    ("HEAL_LEAF:0", 0, "C", 0, "C", "R", "HEAL_LEAF:0", 2),
    ("HEAL_LEAF:0", 0, "#", 0, "O", "R", "HEAL_LEAF:0", 2),
    ("HEAL_LEAF:0", 0, ".", 0, "C", "L", "R:1", 5),
    ("G:0", 0, "O", 0, "#", "R", "P:0", 2),
    ("G:0", 0, "C", 0, ".", "R", "F_CP:0", 2),
    ("P:0", 0, ".", 0, "#", "L", "S0:1", 5),
    ("P:0", 0, "O", 0, "O", "R", "P:0", 2),
    ("P:0", 0, "C", 0, "C", "R", "P:0", 2),
    ("P:0", 0, "#", 0, "O", "L", "R:1", 5),
]
assert len(TON15B_WINDOWS) == 53


def verify_windows_and_dead_slot_isolation(champ: dict, tbl: list) -> Tuple[int, Set[Tuple[int, int]]]:
    mir = champ["mirrored"]
    codes = champ["codes"]
    code_by_sym = {".": codes["0"], "O": codes["1"], "C": codes["2"], "#": codes["3"]}
    ports = {k: label_to_idx(v) for k, v in champ["ports"].items()}
    boot_slots = {tuple(x) for x in champ["boot_slots"]}
    is_stage3 = champ["core_kind"] == "TON_OMEGA_15B_STAGE3"

    visited_core: Set[Tuple[int, int]] = set()
    checked = 0

    for win in TON15B_WINDOWS:
        sp, side, syms, h_blk, wrs, out_d, ep, lim = win
        if is_stage3 and sp == "S_L:1" and syms == "..":
            continue

        L = len(syms)
        phys_syms = syms[::-1] if mir else syms
        bits = [int(b) for c in phys_syms for b in code_by_sym[c]]
        if not mir:
            h = 2 * h_blk + side
            want_out_pos = -1 if out_d == "L" else (2 * L if out_d == "R" else None)
        else:
            pb = L - 1 - h_blk
            h = 2 * pb + (1 - side)
            want_out_pos = 2 * L if out_d == "L" else (-1 if out_d == "R" else None)

        q = ports[sp]
        halted = False
        exited = False
        for _ in range(lim):
            assert 0 <= h < 2 * L
            b = bits[h]
            assert (q, b) not in boot_slots
            visited_core.add((q, b))
            w, d, nq = tbl[q][b]
            bits[h] = w
            h += d
            if nq == HALT:
                assert out_d == "Z"
                halted = True
                break
            q = nq
            if h < 0 or h >= 2 * L:
                assert out_d != "Z" and h == want_out_pos and q == ports[ep]
                exited = True
                break
        if out_d == "Z":
            assert halted
        else:
            assert exited
            want_phys_wrs = wrs[::-1] if mir else wrs
            want_bits = [int(b) for c in want_phys_wrs for b in code_by_sym[c]]
            assert bits == want_bits
        checked += 1

    if is_stage3:
        assert not mir
        bits = [0] * 6
        q, h = ports["S_L:1"], 3
        halted = False
        for _ in range(20):
            assert 0 <= h < 6
            b = bits[h]
            assert (q, b) not in boot_slots
            visited_core.add((q, b))
            w, d, nq = tbl[q][b]
            bits[h] = w
            h += d
            if nq == HALT:
                halted = True
                break
            q = nq
        assert halted
        checked += 1

        bits = [int(b) for c in "#.." for b in code_by_sym[c]]
        q, h = ports["S_L:1"], 3
        landed = False
        for _ in range(20):
            assert 0 <= h < 6
            b = bits[h]
            assert (q, b) not in boot_slots
            visited_core.add((q, b))
            w, d, nq = tbl[q][b]
            bits[h] = w
            h += d
            q = nq
            if q == ports["HEAL_LEAF:0"] and h == 2:
                want = [int(b) for c in "#CO" for b in code_by_sym[c]]
                assert bits == want
                landed = True
                break
        assert landed
        checked += 1

    assert visited_core.isdisjoint(boot_slots)
    return checked, visited_core


def run_binary_one_turn(champ: dict, tbl: list, w: str, n: int, dm: Set[int], max_steps: int = 500000):
    mir = champ["mirrored"]
    codes = champ["codes"]
    code_by_sym = {".": codes["0"], "O": codes["1"], "C": codes["2"], "#": codes["3"]}
    sym_by_code = {v: k for k, v in code_by_sym.items()}
    ports = {k: label_to_idx(v) for k, v in champ["ports"].items()}
    boot_slots = {tuple(x) for x in champ["boot_slots"]}

    word_m = "".join("#" if i in dm else ch for i, ch in enumerate(w)) + "#" * n
    if not mir:
        bits = "".join(code_by_sym[c] for c in word_m)
        tp = {i: int(b) for i, b in enumerate(bits) if b == "1"}
        h = 2 * len(w) - 1
    else:
        bits = "".join(code_by_sym[c] for c in word_m[::-1])
        tp = {i: int(b) for i, b in enumerate(bits) if b == "1"}
        h = 2 * n

    q = ports["S0:1"]
    q_s0, q_p = ports["S0:1"], ports["P:0"]
    seen_p = False
    for step in range(1, max_steps + 1):
        if q == q_p:
            seen_p = True
        b = tp.get(h, 0)
        assert (q, b) not in boot_slots
        wr, d, nq = tbl[q][b]
        if wr:
            tp[h] = 1
        else:
            tp.pop(h, None)
        h += d
        if nq == HALT:
            return "HALT", None, len(tp), step
        q = nq
        if seen_p and q == q_s0 and ((h & 1) == (0 if mir else 1)):
            lo_b = min(tp) // 2
            hi_b = max(tp) // 2
            phys_syms = [sym_by_code[f"{tp.get(2 * i, 0)}{tp.get(2 * i + 1, 0)}"] for i in range(lo_b, hi_b + 1)]
            assert "." not in phys_syms
            if not mir:
                blk_h = (h - 1) // 2
                w_raw = "".join(phys_syms[: blk_h - lo_b + 1])
                fuel = phys_syms[blk_h - lo_b + 1:]
            else:
                blk_h = h // 2
                macro_syms = phys_syms[::-1]
                m_h = hi_b - blk_h
                w_raw = "".join(macro_syms[: m_h + 1])
                fuel = macro_syms[m_h + 1:]
            assert fuel and all(c == "#" for c in fuel)
            return "TURN", w_raw.replace("#", "O"), len(fuel), step
    raise RuntimeError("Turn step limit exceeded")


def decode_macro_tape_from_binary(tp: Dict[int, int], h: int, mir: bool, codes: dict, q_is_s0: bool = True):
    sym_by_code = {codes["0"]: ".", codes["1"]: "O", codes["2"]: "C", codes["3"]: "#"}
    if q_is_s0:
        par = (h & 1) if mir else ((h - 1) & 1)
    else:
        par = ((h - 1) & 1) if mir else (h & 1)
    lo_b = (min(tp) - par) // 2
    hi_b = (max(tp) - par) // 2
    phys = [sym_by_code[f"{tp.get(2 * i + par, 0)}{tp.get(2 * i + par + 1, 0)}"] for i in range(lo_b, hi_b + 1)]
    blk_h = (h - par) // 2
    if not mir:
        return phys, blk_h - lo_b
    return phys[::-1], hi_b - blk_h


def verify_champion_end_to_end(champ: dict):
    print(f"\nVerifying {champ['name']} ({champ['states']} states, mirrored={champ['mirrored']})")
    tbl = parse_tnf(champ["tnf_table"])
    assert len(tbl) == champ["states"]
    assert tbl[0][0] == (1, 1, 1)
    halts = [(q, b) for q, r in enumerate(tbl) for b, tr in enumerate(r) if tr[2] == HALT]
    assert len(halts) == 1 and list(halts[0]) == champ["halt_slot"]
    print(f"  [1/6] Canonical 1RB-TNF table valid ({len(tbl)} states, unique halt {idx_to_label(halts[0][0])}{halts[0][1]}).")

    n_win, v_core = verify_windows_and_dead_slot_isolation(champ, tbl)
    print(f"  [2/6] Fused-window bisimulation and boot-slot avoidance verified ({n_win}/{n_win} windows, {len(v_core)} core slots).")

    rng = random.Random(20261207 + champ["states"])
    for _ in range(300):
        seq = [(0, 0)]
        for _ in range(rng.randint(0, 10)):
            ap = seq[-1][0]
            a = rng.randint(0, ap + 1)
            b = 0 if a == 0 else rng.randint(0, 6)
            seq.append((a, b))
        w = encode_nbuchholz(seq) + "C" * rng.randint(0, 2)
        n = rng.randint(1, 4)
        o_pos = [i for i, ch in enumerate(w) if ch == "O"]
        dm = set(rng.sample(o_pos, rng.randint(0, len(o_pos)))) if o_pos else set()
        ref = phi_omega(w, n)
        got = run_binary_one_turn(champ, tbl, w, n, dm)
        if ref[0] == "HALT":
            extra_ones = 4 if champ["core_kind"] == "TON_OMEGA_15B_STAGE3" else 1
            assert got[0] == "HALT" and got[2] == ref[2] + extra_ones
        else:
            assert (got[0], got[1], got[2]) == ref
    print("  [3/6] Randomized binary-to-macro turn checks passed (300/300).")

    for w_fin, n_fin, want_k in [("O", 1, 1), ("OCO", 1, 6), ("OCOCCO", 1, 9), ("OCOCO", 1, 18)]:
        mir = champ["mirrored"]
        codes = champ["codes"]
        code_by_sym = {".": codes["0"], "O": codes["1"], "C": codes["2"], "#": codes["3"]}
        word_m = w_fin + "#" * n_fin
        bits = "".join(code_by_sym[c] for c in (word_m[::-1] if mir else word_m))
        tp = {i: int(b) for i, b in enumerate(bits) if b == "1"}
        q = label_to_idx(champ["ports"]["S0:1"])
        h = (2 * n_fin) if mir else (2 * len(w_fin) - 1)
        boot_slots = {tuple(x) for x in champ["boot_slots"]}
        halted = False
        for _ in range(500000):
            b = tp.get(h, 0)
            assert (q, b) not in boot_slots
            wr, d, nq = tbl[q][b]
            if wr:
                tp[h] = 1
            else:
                tp.pop(h, None)
            h += d
            if nq == HALT:
                halted = True
                break
            q = nq
        extra_ones = 4 if champ["core_kind"] == "TON_OMEGA_15B_STAGE3" else 1
        assert halted and len(tp) == want_k + extra_ones
    print("  [4/6] Finite end-to-end binary halts verified (O->1, OCO->6, OCOCCO->9, OCOCO->18).")

    tp = {}
    q, h = 0, 0
    mir = champ["mirrored"]
    codes = champ["codes"]
    ports = {k: label_to_idx(v) for k, v in champ["ports"].items()}
    boot_slots = {tuple(x) for x in champ["boot_slots"]}
    q_s0, q_p = ports["S0:1"], ports["P:0"]

    if champ["core_kind"] != "TON_OMEGA_15B_STAGE3":
        last_boot = 0
        seen_p = False
        turn_idx = 0
        expected_w, expected_n = None, None
        for step in range(1, 100000):
            if q == q_p:
                seen_p = True
            b = tp.get(h, 0)
            if (q, b) in boot_slots:
                last_boot = step
                assert expected_w is None
            wr, d, nq = tbl[q][b]
            if wr:
                tp[h] = 1
            else:
                tp.pop(h, None)
            h += d
            q = nq
            if seen_p and q == q_s0 and step >= champ["turn0_step"]:
                syms, m_h = decode_macro_tape_from_binary(tp, h, mir, codes, q_is_s0=True)
                if "." not in syms and 0 <= m_h < len(syms) - 1:
                    w_raw = "".join(syms[: m_h + 1])
                    fuel = syms[m_h + 1:]
                    if all(c == "#" for c in fuel):
                        seen_p = False
                        w_clean = w_raw.replace("#", "O")
                        seq = decode_nbuchholz(w_clean)
                        assert is_buchholz_ot(forest_to_ord(seq_to_forest(seq)))
                        if turn_idx == 0:
                            assert step == champ["turn0_step"]
                            assert last_boot == champ["boot_exit_step"]
                            assert forest_to_str(seq_to_forest(seq)) == champ["turn0_tree"]
                            expected_w, expected_n = w_clean, len(fuel)
                        else:
                            ref_st, ref_w, ref_n = phi_omega(expected_w, expected_n)
                            assert ref_st == "TURN" and w_clean == ref_w and len(fuel) == ref_n
                            expected_w, expected_n = ref_w, ref_n
                        turn_idx += 1
                        if turn_idx >= 16:
                            break
        assert turn_idx == 16
        w_m, n_m = expected_w, expected_n
        for _ in range(16, 301):
            ref_st, w_m, n_m = phi_omega(w_m, n_m)
            assert ref_st == "TURN"
        f300 = seq_to_forest(decode_nbuchholz(w_m))
        assert is_buchholz_ot(forest_to_ord(f300))
        assert len(w_m) == champ["turn300_len"] and len(f300) == champ["turn300_roots"]
        assert forest_to_str([f300[0]]) == champ["turn300_root0"]
        print(f"  [5/6] Blank-tape boot (last_boot={last_boot}, Turn 0 @{champ['turn0_step']}: {champ['turn0_tree']}) and 16 binary lockstep turns verified.")
        print(f"  [6/6] Macro Turn 300 checkpoint verified (len={len(w_m)}, roots={len(f300)}, OT=True).")
    else:
        q_qrel = ports["Q_RELOAD:0"]
        q_b3 = ports["B3_RELOAD:1"]
        last_boot = 0
        seen_p = False
        reloads = 0
        s2_turns = 0
        exp_w, exp_n = None, None
        for step in range(1, 100000):
            if q == q_p:
                seen_p = True
            b = tp.get(h, 0)
            if (q, b) in boot_slots:
                last_boot = step
                assert reloads == 0
            wr, d, nq = tbl[q][b]
            if wr:
                tp[h] = 1
            else:
                tp.pop(h, None)
            if q == q_b3 and b == 1:
                reloads += 1
                if reloads == 1:
                    assert last_boot == champ["boot_exit_step"]
                elif reloads == 2:
                    assert step == champ["stage2_reload_step"]
            h += d
            q = nq
            if step == champ["reload_q_step"]:
                assert q == q_qrel and tp.get(h, 0) == 0
                syms, m_h = decode_macro_tape_from_binary(tp, h, False, codes, q_is_s0=False)
                assert "".join(syms) == "#.#.#" and m_h == 6
            if seen_p and q == q_s0 and reloads >= 1:
                syms, m_h = decode_macro_tape_from_binary(tp, h, False, codes, q_is_s0=True)
                s_all = "".join(syms)
                if reloads == 1 and step == champ["stage1_turn0_step"]:
                    assert s_all == "#.#.OC#CC#" and m_h == 8
                    seen_p = False
                elif reloads == 2 and step >= champ["stage2_turn0_step"]:
                    assert s_all.startswith("#.")
                    active = s_all[2:]
                    assert "." not in active
                    a_h = m_h - 2
                    w_raw = active[: a_h + 1]
                    fuel = active[a_h + 1:]
                    assert fuel and all(c == "#" for c in fuel)
                    seen_p = False
                    w_clean = w_raw.replace("#", "O")
                    seq = decode_nbuchholz(w_clean)
                    assert is_buchholz_ot(forest_to_ord(seq_to_forest(seq)))
                    if s2_turns == 0:
                        assert step == champ["stage2_turn0_step"]
                        assert forest_to_str(seq_to_forest(seq)) == "0(6)"
                        exp_w, exp_n = w_clean, len(fuel)
                    else:
                        ref_st, ref_w, ref_n = phi_omega(exp_w, exp_n)
                        assert ref_st == "TURN" and w_clean == ref_w and len(fuel) == ref_n
                        exp_w, exp_n = ref_w, ref_n
                    s2_turns += 1
                    if s2_turns >= 16:
                        break
        assert s2_turns == 16
        w_m, n_m = exp_w, exp_n
        for _ in range(16, 301):
            ref_st, w_m, n_m = phi_omega(w_m, n_m)
            assert ref_st == "TURN"
        f300 = seq_to_forest(decode_nbuchholz(w_m))
        assert is_buchholz_ot(forest_to_ord(f300))
        assert len(w_m) == champ["turn300_len"] and len(f300) == champ["turn300_roots"]
        assert forest_to_str([f300[0]]) == champ["turn300_root0"]
        print(f"  [5/6] Blank-tape 3-stage boot (last_boot={last_boot}, Q@40, S1@85, S2@301 '#.0(6)') and 16 Stage-2 binary turns verified.")
        print(f"  [6/6] Stage-2 Macro Turn 300 checkpoint verified (len={len(w_m)}, roots={len(f300)}, OT=True).")


def audit_lean_axioms(path: Path):
    txt = path.read_text()
    found = {}
    for line in txt.splitlines():
        line = line.strip()
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m0:
            found[m0.group(1)] = set()
            continue
        m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if m1:
            axs = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            found[m1.group(1)] = axs
    for thm in EXPECTED_LEAN_THEOREMS:
        assert thm in found, f"Missing Lean theorem in axiom output: {thm}"
        bad = found[thm] - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms in {thm}: {bad}"
    print(f"\n[PASS] Lean 4.36.0 axiom audit passed ({len(EXPECTED_LEAN_THEOREMS)}/{len(EXPECTED_LEAN_THEOREMS)} theorems, standard axioms only).")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--audit-lean-stdout", type=Path, default=None)
    args = ap.parse_args()

    for key in ("BB43", "BB44", "BB47"):
        verify_champion_end_to_end(CHAMPIONS[key])
    if args.audit_lean_stdout is not None:
        audit_lean_axioms(args.audit_lean_stdout)
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
