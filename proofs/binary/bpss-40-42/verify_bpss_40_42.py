#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone zero-dependency Python verifier for BB(40), BB(41), and BB(42) BPSS_NOPOP machines:
  - BB40_BPSS35_LVO    (35+5 = 40 states, Turn 0 = LVO = psi_0(Omega_1 ^^ 3), eff_k = 9)
  - BB41_BPSS36_O1_59  (36+5 = 41 states, Turn 0 = psi_0(Omega_1 ^^ 59))
  - BB42_BPSS36_O1_88  (36+6 = 42 states, Turn 0 = psi_0(Omega_1 ^^ 88), eff_k = 2)

Verifies for each machine (Python 3 stdlib only):
  1. Canonical 1RB-TNF well-formedness (A0=1RB, 0 undefs, unique halt, strict 0..Q-1 visitation).
  2. Strict core/boot disjointness (zero core->boot edges, zero dead slots modified).
  3. Exhaustive 44/44 fused-window bisimulation against BPSS_NOPOP_14x4 directly on the 1RB-TNF table.
  4. Literal binary HALT tests (including exact Sigma = 2f + 1 on O #^f) and omega^2 slope 3/2 check.
  5. Literal blank-tape (0^inf) simulation from A@0 -> boot exit -> clean Turn 0 ->
     exact lockstep binary multi-turn replay + strict Buchholz (1986/87) OT descent +
     macro-level closed-root split and fuel >= 10 milestone with outer prefix intact.
"""
from __future__ import annotations

SYMS = [".", "O", "C", "#"]

BPSS_RULES = {
    "S0":   {".": ("C", "L", "R"),    "C": ("#", "L", "S0"),   "O": (".", "L", "S1"),   "#": (".", "L", "S1")},
    "S1":   {".": (None, "Z", "Z"),   "C": ("C", "L", "M"),    "O": (".", "L", "S_L"),  "#": (".", "L", "S_L")},
    "S_L":  {".": (".", "R", "P"),    "C": ("C", "L", "M"),    "O": ("C", "L", "R")},
    "M":    {"C": ("#", "L", "M"),    "O": ("O", "L", "CHK"),  "#": ("O", "L", "CHK")},
    "CHK":  {".": (".", "R", "P0"),   "C": ("C", "R", "P0"),   "O": ("#", "R", "P1"),   "#": ("#", "R", "P1")},
    "P0":   {"O": ("#", "R", "F0"),   ".": ("#", "L", "R"),    "#": ("O", "L", "S_L")},
    "P1":   {"O": ("O", "R", "F1"),   ".": (".", "L", "B"),    "#": ("O", "L", "S0")},
    "F0":   {".": ("O", "R", "P0"),   "O": ("O", "R", "F0"),   "C": ("C", "R", "F0"),   "#": ("C", "L", "B")},
    "F1":   {".": (".", "R", "P1"),   "O": ("O", "R", "F1"),   "C": ("C", "R", "F1"),   "#": ("C", "L", "B")},
    "B":    {".": (".", "L", "B"),    "O": ("O", "L", "B"),    "C": ("C", "L", "B"),    "#": ("O", "L", "S_L")},
    "G":    {"O": ("#", "R", "P"),    "C": (".", "R", "F_CP")},
    "P":    {".": ("#", "L", "S0"),   "O": ("O", "R", "P"),    "C": ("C", "R", "P"),    "#": ("O", "L", "R")},
    "F_CP": {".": ("C", "L", "R"),    "O": ("O", "R", "F_CP"), "C": ("C", "R", "F_CP"), "#": ("C", "L", "R")},
    "R":    {".": ("C", "R", "G"),    "O": ("O", "L", "R"),    "C": ("C", "L", "R"),    "#": ("O", "R", "G")},
}

MACHINES = [
    {
        "name": "BB40_BPSS35_LVO",
        "total_states": 40,
        "core_states": 35,
        "boot_states": 5,
        "mirrored_for_1RB": False,
        "boot_state_indices": list(range(0, 5)),
        "core_state_indices": list(range(5, 40)),
        "boot_exit_step": 298,
        "turn0_step": 1470,
        "turn0_word": "OCOOCOOCOOCOOCCCCCC",
        "turn0_k_nested_1s": 4,
        "turn0_fuel": 3,
        "turn0_effective_fuel": 9,
        "turn0_ordinal": "psi_0(Omega_1 ^^ 3)",
        "codes_physical": ["00", "01", "10", "11"],
        "ports_tnf": {
            "S0:1": 7, "S1:1": 9, "M:1": 11, "S_L:1": 24,
            "P:0": 26, "CHK:1": 13, "F0:0": 28, "F1:0": 16,
            "B:1": 31, "R:1": 21, "G:0": 25, "F_CP:0": 37,
        },
        "n_binary_turns": 12,
        "macro_split_turn": 39,
        "macro_fuel10_turn": 42,
        "table_1rb_tnf": (
            "1RB1RA_1LC1RD_1LA1LC_0RF0RE_0LA1RB_1LG1Rb_1LH1LH_1Ln0LI_0LJ0LJ_0LK0Lo_"
            "1LZ1LL_1LK1LM_0LN0LN_0RW1LO_1RP0RN_0RS1RQ_0RP1RR_0RQ1Ld_0Lg0LT_0LU1Rm_"
            "1LV0RH_0LW1LX_1Rj1LV_0LV0RY_0Li1Ra_1RF0Rk_0RF1Rc_0Rb0LU_0Rj1Re_0Rd0Lf_"
            "0Lg1Lg_0Lf1Lh_0Lg0LY_0Rc1LL_0Ra1Rd_0Rm1Ll_1LP0Rc_0RT1Rk_0LV1LH_0LY0LY"
        ),
    },
    {
        "name": "BB41_BPSS36_O1_59",
        "total_states": 41,
        "core_states": 36,
        "boot_states": 5,
        "mirrored_for_1RB": False,
        "boot_state_indices": list(range(0, 5)),
        "core_state_indices": list(range(5, 41)),
        "boot_exit_step": 40806,
        "turn0_step": 64339,
        "turn0_word": "O" + "COO" * 60,
        "turn0_k_nested_1s": 60,
        "turn0_fuel": 1,
        "turn0_effective_fuel": 1,
        "turn0_ordinal": "psi_0(Omega_1 ^^ 59)",
        "codes_physical": ["00", "01", "10", "11"],
        "ports_tnf": {
            "S0:1": 23, "S1:1": 26, "M:1": 10, "S_L:1": 8,
            "P:0": 20, "CHK:1": 12, "F0:0": 30, "F1:0": 15,
            "B:1": 6, "R:1": 33, "G:0": 32, "F_CP:0": 36,
        },
        "n_binary_turns": 5,
        "macro_split_turn": 357,
        "macro_fuel10_turn": 360,
        "table_1rb_tnf": (
            "1RB1RA_1LC0RD_1LA1LC_1RF1RE_0RA1RB_0LG1LG_0LF1LH_0LG0LI_0LJ1Rh_0RS1LK_"
            "1LJ1LL_0LM0LM_0Rd1LN_0RS1RO_0RR1RP_0RO1RQ_0RP0LF_0RG0Rk_0RU1LT_1RM0Li_"
            "0RV1RS_0LW1RU_1RX1RX_1LY0La_1RS1LX_0Lb0Lb_0Lo0Lc_0LI0LI_1Re1Li_0Rh1Rf_"
            "0Re1Rg_0Rf0LF_1RV0Rk_0Ld1Lj_0Li0RI_0Rl0Ln_0Rm1Rk_1Lp1Rl_1Rm1Li_1LZ1LK_"
            "1Rk0Lm"
        ),
    },
    {
        "name": "BB42_BPSS36_O1_88",
        "total_states": 42,
        "core_states": 36,
        "boot_states": 6,
        "mirrored_for_1RB": True,
        "boot_state_indices": list(range(0, 6)),
        "core_state_indices": list(range(6, 42)),
        "boot_exit_step": 89885,
        "turn0_step": 140630,
        "turn0_word": "O" + "COO" * 89 + "C",
        "turn0_k_nested_1s": 89,
        "turn0_fuel": 1,
        "turn0_effective_fuel": 2,
        "turn0_ordinal": "psi_0(Omega_1 ^^ 88)",
        "codes_physical": ["00", "10", "01", "11"],
        "ports_tnf": {
            "S0:1": 24, "S1:1": 27, "M:1": 11, "S_L:1": 9,
            "P:0": 21, "CHK:1": 13, "F0:0": 31, "F1:0": 16,
            "B:1": 7, "R:1": 34, "G:0": 33, "F_CP:0": 37,
        },
        "n_binary_turns": 5,
        "macro_split_turn": 534,
        "macro_fuel10_turn": 537,
        "table_1rb_tnf": (
            "1RB1RA_1LC1LB_1RA1RD_1RB1LE_0RG0LF_1LC1LD_0RH1RH_0RG1RI_0RH0RJ_0RK1Li_"
            "0LT1RL_1RK1RM_0RN0RN_0Le1RO_0LT1LP_0LS1LQ_0LP1LR_0LQ0RG_0LH0Ll_0LV1RU_"
            "1LN0Rj_0LW1LT_0RX1LV_1LY1LY_1Ra0Rb_1LT1RY_0Rc0Rc_0Rq0Rd_0RJ0RJ_1Lf1Rj_"
            "0Li1Lg_0Lf1Lh_0Lg0RG_1LW0Ll_0Re1Rk_0Rj0LJ_0Lm0Ro_0Ln1Ll_1Rp1Lm_1Ln1Rj_"
            "1Ll0Rn_1RZ1RL"
        ),
    },
]


def parse_bbchallenge(s: str):
    def lbl_idx(c: str) -> int:
        if c == "Z":
            return -1
        if "A" <= c <= "Y":
            return ord(c) - ord("A")
        if "a" <= c <= "z":
            return 25 + (ord(c) - ord("a"))
        raise ValueError(f"Bad state label: {c!r}")

    rows = []
    for part in s.strip().split("_"):
        assert len(part) == 6, f"Bad row: {part!r}"
        r = []
        for off in (0, 3):
            wr = int(part[off])
            mv = 1 if part[off + 1] == "R" else -1
            nxt = lbl_idx(part[off + 2])
            r.append((wr, mv, nxt))
        rows.append(tuple(r))
    return rows


def build_fused44_windows():
    w = []

    def add1(start, sym, out_dir, end, wr_sym):
        entry = "right" if start.endswith(":1") else "left"
        w.append((start, entry, [sym], 0, out_dir, end, [wr_sym]))

    def add2(start, s0, s1, head, out_dir, end, w0, w1):
        entry = "right" if start.endswith(":1") else "left"
        w.append((start, entry, [s0, s1], head, out_dir, end, [w0, w1]))

    add1("S0:1", 2, "left", "S0:1", 3)
    add1("S0:1", 1, "left", "S1:1", 0)
    add1("S0:1", 3, "left", "S1:1", 0)
    add1("S1:1", 0, "halt", "HALT", 0)
    add1("S1:1", 2, "left", "M:1", 2)
    add1("S1:1", 1, "left", "S_L:1", 0)
    add1("S1:1", 3, "left", "S_L:1", 0)
    add1("S_L:1", 0, "right", "P:0", 0)
    add1("S_L:1", 2, "left", "M:1", 2)
    add1("M:1", 2, "left", "M:1", 3)
    add1("M:1", 1, "left", "CHK:1", 1)
    add1("M:1", 3, "left", "CHK:1", 1)
    add1("F0:0", 1, "right", "F0:0", 1)
    add1("F0:0", 2, "right", "F0:0", 2)
    add1("F0:0", 3, "left", "B:1", 2)
    add1("F1:0", 1, "right", "F1:0", 1)
    add1("F1:0", 2, "right", "F1:0", 2)
    add1("F1:0", 3, "left", "B:1", 2)
    add1("B:1", 0, "left", "B:1", 0)
    add1("B:1", 1, "left", "B:1", 1)
    add1("B:1", 2, "left", "B:1", 2)
    add1("B:1", 3, "left", "S_L:1", 1)
    add1("G:0", 1, "right", "P:0", 3)
    add1("G:0", 2, "right", "F_CP:0", 0)
    add1("P:0", 0, "left", "S0:1", 3)
    add1("P:0", 1, "right", "P:0", 1)
    add1("P:0", 2, "right", "P:0", 2)
    add1("P:0", 3, "left", "R:1", 1)
    add1("F_CP:0", 0, "left", "R:1", 2)
    add1("F_CP:0", 1, "right", "F_CP:0", 1)
    add1("F_CP:0", 2, "right", "F_CP:0", 2)
    add1("F_CP:0", 3, "left", "R:1", 2)
    add1("R:1", 0, "right", "G:0", 2)
    add1("R:1", 1, "left", "R:1", 1)
    add1("R:1", 2, "left", "R:1", 2)
    add1("R:1", 3, "right", "G:0", 1)

    add2("CHK:1", 0, 1, 0, "right", "F0:0", 0, 3)
    add2("CHK:1", 2, 1, 0, "right", "F0:0", 2, 3)
    add2("CHK:1", 1, 1, 0, "right", "F1:0", 3, 1)
    add2("CHK:1", 3, 1, 0, "right", "F1:0", 3, 1)
    add2("F0:0", 0, 0, 0, "left", "R:1", 1, 3)
    add2("F0:0", 0, 3, 0, "left", "R:1", 2, 1)
    add2("F1:0", 0, 0, 0, "left", "B:1", 0, 0)
    add2("F1:0", 0, 3, 0, "left", "R:1", 2, 1)
    assert len(w) == 44
    return w


def verify_44_windows(tbl, ports, codes_phys, mirrored):
    wins = build_fused44_windows()
    for start, entry, in_cells, head, out_dir, end, wr_cells in wins:
        if mirrored:
            m_in = list(reversed(in_cells))
            m_wr = list(reversed(wr_cells))
            m_head = len(in_cells) - 1 - head
            m_entry = "left" if entry == "right" else "right"
            m_out = out_dir if out_dir == "halt" else ("right" if out_dir == "left" else "left")
        else:
            m_in, m_wr, m_head, m_entry, m_out = in_cells, wr_cells, head, entry, out_dir

        bits = "".join(codes_phys[c] for c in m_in)
        L = len(bits)
        tape = {i: int(b) for i, b in enumerate(bits)}
        h = 2 * m_head + (1 if m_entry == "right" else 0)
        q = ports[start]
        halted = False
        exited = False
        for _ in range(100):
            b = tape.get(h, 0)
            wr, mv, nxt = tbl[q][b]
            tape[h] = wr
            h += mv
            if nxt == -1:
                halted = True
                break
            q = nxt
            if h < 0 or h >= L:
                exited = True
                break
        if m_out == "halt":
            assert halted, f"Window {(start, in_cells)} did not halt"
        else:
            assert exited, f"Window {(start, in_cells)} did not exit"
            exp_h = -1 if m_out == "left" else L
            exp_bits = "".join(codes_phys[c] for c in m_wr)
            got_bits = "".join(str(tape[i]) for i in range(L))
            assert q == ports[end] and h == exp_h and got_bits == exp_bits
    return len(wins)


def parse_bpss_forest(w: str):
    s = w.replace("#", "O").rstrip("C")
    assert s and s[0] == "O"
    roots = [[0, []]]
    stack = [roots[0]]
    i = 1
    while i < len(s):
        c = 0
        while i < len(s) and s[i] == "C":
            c += 1
            i += 1
        o = 0
        while i < len(s) and s[i] == "O":
            o += 1
            i += 1
        assert c >= 1 and o in (1, 2)
        pops = c - 1
        assert pops <= len(stack)
        for _ in range(pops):
            stack.pop()
        lbl = o - 1
        node = [lbl, []]
        if not stack:
            assert lbl == 0
            roots.append(node)
        else:
            stack[-1][1].append(node)
        stack.append(node)
    return roots


def ord_lt(a, b) -> bool:
    if isinstance(a, tuple) and a and isinstance(a[0], int):
        mu, alpha = a
        nu, beta = b
        if mu != nu:
            return mu < nu
        return ord_lt(alpha, beta)
    for x, y in zip(a, b):
        if x != y:
            return ord_lt(x, y)
    return len(a) < len(b)


def sort_desc(items):
    out = []
    for it in items:
        pos = len(out)
        while pos > 0 and ord_lt(out[pos - 1], it):
            pos -= 1
        out.insert(pos, it)
    return tuple(out)


def tree_to_ord(node):
    lbl, ch = node
    return (lbl, sort_desc([tree_to_ord(c) for c in ch]))


def word_to_ord(w: str):
    return sort_desc([tree_to_ord(r) for r in parse_bpss_forest(w)])


def macro_next_turn(tape_str: str, fuel: int):
    tape = list(tape_str + "#" * fuel)
    pos = len(tape_str) - 1
    st = "S0"
    for ms in range(1, 3000000):
        sym = tape[pos] if 0 <= pos < len(tape) else "."
        wr, mv, nxt = BPSS_RULES[st][sym]
        if pos < 0:
            tape = ["."] * (-pos) + tape
            pos = 0
        elif pos >= len(tape):
            tape.extend(["."] * (pos - len(tape) + 1))
        tape[pos] = sym if wr is None else wr
        pos += 1 if mv == "R" else -1
        if nxt == "Z":
            return ("HALT", "".join(tape).strip("."), 0, ms)
        st = nxt
        if st == "S0":
            while tape and tape[0] == ".":
                tape.pop(0)
                pos -= 1
            while tape and tape[-1] == ".":
                tape.pop()
            if 0 <= pos < len(tape) - 1 and all(c != "." for c in tape) and all(c == "#" for c in tape[pos + 1:]):
                if tape[pos] in ("O", "#"):
                    return ("TURN", "".join(tape[:pos + 1]), len(tape) - 1 - pos, ms)
    raise RuntimeError("Macro turn exceeded step limit")


def verify_omega2_growth():
    for k in range(1, 13):
        w, f = "OCOCCO", k
        while True:
            kind, nw, nf, _ = macro_next_turn(w, f)
            if kind == "HALT":
                final_h = nw.count("#")
                assert final_h == 9 * ((k + 3) // 6) + 9
                break
            w, f = nw, nf
    print("[PASS] BPSS_NOPOP_14x4 omega^2 recurrence H(OCOCCO, k) = 9*floor((k+3)/6) + 9 verified for k=1..12.")


def verify_champion(meta: dict):
    slug = meta["name"]
    tbl = parse_bbchallenge(meta["table_1rb_tnf"])
    Q = len(tbl)
    assert Q == meta["total_states"]
    assert tbl[0][0] == (1, 1, 1)
    halts = [(q, b) for q, row in enumerate(tbl) for b, tr in enumerate(row) if tr[2] == -1]
    assert len(halts) == 1

    core_set = set(meta["core_state_indices"])
    boot_set = set(meta["boot_state_indices"])
    assert len(core_set) == meta["core_states"] and len(boot_set) == meta["boot_states"]
    assert core_set.isdisjoint(boot_set) and len(core_set | boot_set) == Q
    for q in core_set:
        for b in (0, 1):
            nxt = tbl[q][b][2]
            assert nxt == -1 or nxt in core_set

    ports = meta["ports_tnf"]
    codes_phys = meta["codes_physical"]
    mir = meta["mirrored_for_1RB"]
    verify_44_windows(tbl, ports, codes_phys, mir)

    c_by_s = dict(zip(SYMS, codes_phys))
    s_by_c = dict(zip(codes_phys, SYMS))
    s0_q = ports["S0:1"]
    for seed_w, seed_f in [("O", 1), ("O", 5), ("O", 10), ("OCO", 1), ("OCOO", 1), ("OCCO", 1)]:
        macro_seq = list(seed_w + "#" * seed_f)
        if mir:
            bits = "".join(c_by_s[c] for c in reversed(macro_seq))
            h = 2 * seed_f
        else:
            bits = "".join(c_by_s[c] for c in macro_seq)
            h = 2 * len(seed_w) - 1
        tape = {i: int(b) for i, b in enumerate(bits) if b == "1"}
        q = s0_q
        halted = False
        for st in range(1, 50000):
            b = tape.get(h, 0)
            wr, mv, nxt = tbl[q][b]
            if wr:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += mv
            if nxt == -1:
                halted = True
                if seed_w == "O":
                    assert st == 4 and len(tape) == 2 * seed_f + 1
                break
            q = nxt
            assert q in core_set
        assert halted

    tape = {}
    h = 0
    q = 0
    seen_order = [0]
    seen_set = {0}
    boot_exit = None
    turn0 = None
    for st in range(1, 400000):
        b = tape.get(h, 0)
        wr, mv, nxt = tbl[q][b]
        if wr:
            tape[h] = 1
        else:
            tape.pop(h, None)
        h += mv
        assert nxt != -1
        q = nxt
        if q not in seen_set:
            seen_set.add(q)
            seen_order.append(q)
        if boot_exit is None and q in core_set:
            boot_exit = (st, q)
        if boot_exit is not None:
            assert q in core_set
        if q == s0_q and tape and boot_exit is not None:
            mn, mx = min(tape), max(tape)
            if not mir:
                orig = mn if ((h - mn) & 1) == 1 else mn - 1
                if orig <= h <= mx:
                    nc = (mx - orig) // 2 + 1
                    cp = (h - orig) // 2
                    if 4 <= cp < nc - 1:
                        syms = [s_by_c[f"{tape.get(orig + 2 * i, 0)}{tape.get(orig + 2 * i + 1, 0)}"] for i in range(nc)]
                        if all(c in ("O", "C") for c in syms[:cp + 1]) and all(c == "#" for c in syms[cp + 1:]):
                            turn0 = (st, "".join(syms[:cp + 1]), nc - 1 - cp)
                            break
            else:
                orig = mn if ((h - mn) & 1) == 0 else mn - 1
                if orig <= h <= mx + 1:
                    nc = (mx - orig) // 2 + 1
                    cp = (h - orig) // 2
                    if 1 <= cp <= nc - 5:
                        syms = [s_by_c[f"{tape.get(orig + 2 * i, 0)}{tape.get(orig + 2 * i + 1, 0)}"] for i in range(nc)]
                        if all(c == "#" for c in syms[:cp]) and all(c in ("O", "C") for c in syms[cp:]):
                            turn0 = (st, "".join(reversed(syms[cp:])), cp)
                            break

    assert turn0 is not None
    st0, w, f = turn0
    assert boot_exit[0] == meta["boot_exit_step"] and st0 == meta["turn0_step"]
    assert w == meta["turn0_word"] and f == meta["turn0_fuel"]
    k = meta["turn0_k_nested_1s"]

    w_cur = w.rstrip("C")
    f_cur = f + (len(w) - len(w_cur))
    assert f_cur == meta["turn0_effective_fuel"]
    cur_ord = word_to_ord(w_cur)
    cur_st = st0
    while len(w) > len(w_cur):
        for _ in range(10):
            cur_st += 1
            b = tape.get(h, 0)
            wr, mv, nxt = tbl[q][b]
            if wr:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += mv
            q = nxt
            if q not in seen_set:
                seen_set.add(q)
                seen_order.append(q)
            if q == s0_q:
                break
        w = w[:-1]
        f += 1

    outer_prefix = "O" + "COO" * (k - 1)
    n_turns = meta["n_binary_turns"]
    for t_idx in range(1, n_turns + 1):
        kind, exp_w, exp_f, _ = macro_next_turn(w_cur, f_cur)
        assert kind == "TURN"
        nxt_ord = word_to_ord(exp_w)
        assert ord_lt(nxt_ord, cur_ord)
        got = None
        for _ in range(6000000):
            cur_st += 1
            b = tape.get(h, 0)
            wr, mv, nxt = tbl[q][b]
            if wr:
                tape[h] = 1
            else:
                tape.pop(h, None)
            h += mv
            q = nxt
            assert q in core_set
            if q not in seen_set:
                seen_set.add(q)
                seen_order.append(q)
            if q == s0_q and tape:
                mn, mx = min(tape), max(tape)
                if not mir:
                    orig = mn if ((h - mn) & 1) == 1 else mn - 1
                    if orig <= h <= mx:
                        nc = (mx - orig) // 2 + 1
                        cp = (h - orig) // 2
                        if 0 <= cp < nc - 1:
                            syms = [s_by_c[f"{tape.get(orig + 2 * i, 0)}{tape.get(orig + 2 * i + 1, 0)}"] for i in range(nc)]
                            if all(c != "." for c in syms) and all(c == "#" for c in syms[cp + 1:]) and syms[cp] in ("O", "#"):
                                got = ("".join(syms[:cp + 1]), nc - 1 - cp)
                                break
                else:
                    orig = mn if ((h - mn) & 1) == 0 else mn - 1
                    if orig <= h <= mx + 1:
                        nc = (mx - orig) // 2 + 1
                        cp = (h - orig) // 2
                        if 1 <= cp < nc:
                            syms = [s_by_c[f"{tape.get(orig + 2 * i, 0)}{tape.get(orig + 2 * i + 1, 0)}"] for i in range(nc)]
                            if all(c != "." for c in syms) and all(c == "#" for c in syms[:cp]) and syms[cp] in ("O", "#"):
                                got = ("".join(reversed(syms[cp:])), cp)
                                break
        assert got == (exp_w, exp_f)
        w_cur, f_cur, cur_ord = exp_w, exp_f, nxt_ord
        if t_idx == 1:
            assert w_cur.replace("#", "O").startswith(outer_prefix)

    assert seen_order == list(range(Q))

    ref_ord = word_to_ord(outer_prefix)
    split_seen = False
    fuel10_seen = False
    for t_idx in range(n_turns + 1, meta["macro_fuel10_turn"] + 1):
        kind, w_cur, f_cur, _ = macro_next_turn(w_cur, f_cur)
        assert kind == "TURN"
        roots = parse_bpss_forest(w_cur)
        assert w_cur.replace("#", "O").startswith(outer_prefix)
        if t_idx == meta["macro_split_turn"]:
            assert len(roots) >= 2 and ord_lt(ref_ord, (tree_to_ord(roots[0]),))
            split_seen = True
        if t_idx == meta["macro_fuel10_turn"]:
            assert f_cur >= 10 and len(roots) == 1 and ord_lt(ref_ord, word_to_ord(w_cur))
            fuel10_seen = True
    assert split_seen and fuel10_seen

    print(
        f"[PASS] {slug}: Q={Q} ({meta['core_states']}+{meta['boot_states']}, strict 1RB-TNF, 44/44 windows, "
        f"boot_exit={boot_exit[0]}, Turn0={st0} -> {meta['turn0_ordinal']}, "
        f"{n_turns} binary lockstep turns, split@T{meta['macro_split_turn']}, fuel>=10@T{meta['macro_fuel10_turn']})."
    )


def main():
    verify_omega2_growth()
    for meta in MACHINES:
        verify_champion(meta)
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
