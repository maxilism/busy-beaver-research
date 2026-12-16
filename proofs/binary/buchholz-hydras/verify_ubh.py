#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone pure-stdlib verifier for UBH65_OMEGA_INT, UBH66_IDW, UBH80_W2, and UBH104_W2SQ.

Verifies five independent pillars (Python 3 stdlib only, zero external imports):
  1. Total canonical 1RB-TNF well-formedness and exhaustive fused-window core bisimulation.
  2. Global left-wall invariance (min_bit >= -2 across all boundary windows) and dead-slot unreachability.
  3. Exhaustive multi-pass reflection and clean-halt law across all 2^b * 25 pairs (ctr, K) for K = 1..25.
  4. Literal blank-tape execution from A@0 on 0^inf through warm-up halts into the limit pass.
  5. Buchholz tree-ordinal descent and cyclic-prefix monotonicity across OT(omega^2) and OT(omega+1).
"""
from __future__ import annotations

import json
from functools import cmp_to_key
from pathlib import Path

HERE = Path(__file__).resolve().parent


def state_label(idx: int) -> str:
    if 0 <= idx < 25:
        return chr(ord("A") + idx)
    if 25 <= idx < 51:
        return chr(ord("a") + (idx - 25))
    return f"[{idx}]"


def state_index(lbl: str) -> int:
    if len(lbl) == 1 and "A" <= lbl <= "Y":
        return ord(lbl) - ord("A")
    if len(lbl) == 1 and "a" <= lbl <= "z":
        return 25 + ord(lbl) - ord("a")
    if lbl.startswith("[") and lbl.endswith("]"):
        return int(lbl[1:-1])
    raise ValueError(f"Bad state label: {lbl!r}")


def parse_table_str(s: str):
    rows = []
    for part in s.strip().split("_"):
        i = 0
        row = []
        for _ in range(2):
            assert part[i:i + 3] != "---", f"Undefined transition in total table: {part!r}"
            w = int(part[i])
            d = 1 if part[i + 1] == "R" else -1
            i += 2
            if part[i] == "[":
                j = part.index("]", i)
                nq = int(part[i + 1:j])
                i = j + 1
            elif part[i] == "Z":
                nq = None
                i += 1
            else:
                nq = state_index(part[i])
                i += 1
            row.append((w, d, nq))
        assert i == len(part)
        rows.append(row)
    return rows


def check_canonical_1rb_tnf(rows):
    Q = len(rows)
    assert rows[0][0] == (1, 1, 1)
    halts = [(q, s) for q in range(Q) for s in (0, 1) if rows[q][s][2] is None]
    assert len(halts) == 1
    perm = [0]
    seen = {0}
    idx = 0
    while idx < len(perm):
        u = perm[idx]
        idx += 1
        for s in (0, 1):
            nq = rows[u][s][2]
            if nq is not None and nq not in seen:
                seen.add(nq)
                perm.append(nq)
    for q in range(Q):
        if q not in seen:
            perm.append(q)
    assert perm == list(range(Q))
    return halts[0]


def verify_core_windows_and_left_wall(rows, ports, codes, windows, dead_slots):
    checked = 0
    boundary_ports = {"S1:1", "M_O:1", "SKIP_O:1"}
    min_left_wall = 0

    for w in windows:
        start_p = w["start"]
        entry = w["entry"]
        sym_tape = w["tape"]
        head_blk = w["head"]
        within = w["within"]
        out_dir = w["out"]
        writes_syms = w.get("writes")
        end_p = w.get("end")

        bits = "".join(codes[c] for c in sym_tape)
        exp_bits = "".join(codes[c] for c in writes_syms) if writes_syms is not None else None
        h = 2 * head_blk + (0 if entry == "left" else 1)
        q = state_index(ports[start_p])
        tape = {i: int(ch) for i, ch in enumerate(bits)}
        lo = h
        L = len(bits)

        exited = None
        for _ in range(within + 10):
            b = tape.get(h, 0)
            assert (q, b) not in dead_slots, f"Dead slot {(q, b)} executed in window {w}"
            wr, d, nq = rows[q][b]
            tape[h] = wr
            if out_dir == "halt":
                if nq is None or (h + d < 0):
                    assert h == 0 and d == -1
                    exited = "halt"
                    break
            h += d
            lo = min(lo, h)
            q = nq
            if h < 0:
                exited = "left"
                break
            if h >= L:
                exited = "right"
                break

        assert exited == out_dir
        if out_dir != "halt":
            if end_p is not None:
                assert q == state_index(ports[end_p])
            if exp_bits is not None:
                got_bits = "".join(str(tape.get(i, 0)) for i in range(L))
                assert got_bits == exp_bits
            if start_p in boundary_ports and bits.startswith("00"):
                min_left_wall = min(min_left_wall, -2 + lo)
        checked += 1

    assert min_left_wall >= -2
    return checked, min_left_wall


def verify_reflection_all_K(rows, ports, codes, counter_bits, kind, dead_slots, K_max=25):
    s1_idx = state_index(ports["S1:1"])
    s0_idx = state_index(ports["S0:1"])
    b2s = {codes[str(i)]: s for i, s in enumerate([".", "O", "C", "#"])}
    n_passes = 1 << counter_bits
    total = 0

    for K in range(1, K_max + 1):
        for ctr in range(n_passes):
            tape = {}
            for bi in range(counter_bits):
                if (ctr >> bi) & 1:
                    tape[-3 - bi] = 1
            for blk in range(1, K + 1):
                tape[2 * blk] = 1
                tape[2 * blk + 1] = 1
            q = s1_idx
            h = -1
            halted = False
            for _ in range(40 * K + 200):
                b = tape.get(h, 0)
                assert (q, b) not in dead_slots, f"Dead slot {(q, b)} executed in reflection"
                w, d, nq = rows[q][b]
                tape[h] = w
                if nq is None:
                    halted = True
                    break
                h += d
                q = nq
                if q == s0_idx:
                    break
            if ctr == n_passes - 1:
                assert halted
                for bi in range(counter_bits):
                    assert tape.get(-3 - bi, 0) == 0
                assert sum(tape.values()) == 2 * K
            else:
                assert not halted and q == s0_idx
                nxt_ctr = ctr + 1
                for bi in range(counter_bits):
                    assert tape.get(-3 - bi, 0) == ((nxt_ctr >> bi) & 1)
                if kind == "omega_int":
                    exp_m = K // 2
                    exp = ("O" + "CO" * exp_m + "#") if K % 2 == 0 else ("O" + "CO" * exp_m + "C#")
                    exp_h = 2 * (K + 1) - 1
                elif kind == "w2":
                    exp = ("OCCOC" + "O" * max(0, K - 4))[: K + 1] + "#"
                    exp_h = 2 * (K + 1) - 1
                elif kind == "2tier":
                    if K == 1:
                        exp = "OC#"
                        exp_h = 3
                    else:
                        exp = "OCC" + "O" * (K - 2) + "CO#"
                        exp_h = 2 * (K + 3) - 1
                else:
                    raise ValueError(kind)
                got = "".join(b2s[f"{tape.get(2 * b, 0)}{tape.get(2 * b + 1, 0)}"] for b in range(len(exp)))
                assert got == exp and h == exp_h
            total += 1
    return total


def verify_blank_tape_e2e(rows, ports, codes, counter_bits, kind, dead_slots):
    origin = -1
    b2s = {codes[str(i)]: s for i, s in enumerate([".", "O", "C", "#"])}
    s0_idx = state_index(ports["S0:1"])
    s1_idx = state_index(ports["S1:1"])
    tape = {}
    q = 0
    h = 0
    halts = []
    target_pass = 5 if kind == "w2" else 4
    launch_word = None

    for st in range(15000):
        if q == s1_idx and h == origin - 1 and tape.get(origin - 1, 0) == 0 and tape.get(origin - 2, 0) == 0:
            ones_r = sum(v for p, v in tape.items() if v == 1 and p >= origin)
            ctr_val = sum((1 << bi) for bi in range(counter_bits) if tape.get(origin - 3 - bi, 0) == 1)
            if ones_r % 2 == 0 and ones_r > 0:
                halts.append((st, ctr_val, ones_r // 2))
        if q == s0_idx and (h - origin) % 2 == 1 and len(halts) == target_pass - 1 and launch_word is None:
            ones = [p for p, v in tape.items() if v == 1 and p >= origin]
            blk_hi = (max(ones) - origin) // 2
            cur_blk = (h - origin) // 2
            if blk_hi == cur_blk + 1 and b2s.get(f"{tape.get(origin + 2 * blk_hi, 0)}{tape.get(origin + 2 * blk_hi + 1, 0)}") == "#":
                launch_word = (
                    st,
                    "".join(b2s[f"{tape.get(origin + 2 * b, 0)}{tape.get(origin + 2 * b + 1, 0)}"] for b in range(cur_blk + 1)) + "#",
                )
        b = tape.get(h, 0)
        assert (q, b) not in dead_slots, f"Dead slot {(q, b)} executed during blank-tape run at step {st}"
        w, d, nq = rows[q][b]
        tape[h] = w
        assert nq is not None
        h += d
        q = nq

    exp_K = [1, 2, 8] if kind == "omega_int" else ([1, 2, 3, 8] if kind == "w2" else [1, 2, 5])
    exp_launch = "OCOCOCOCO#" if kind == "omega_int" else ("OCCOCOOOO#" if kind == "w2" else "OCCOOOCO#")
    assert [x[2] for x in halts] == exp_K
    assert launch_word is not None and launch_word[1] == exp_launch
    return halts, launch_word


# ---------------------------------------------------------------------------
# Buchholz OT(omega^2) and OT(omega+1) descent & cyclic-prefix verification
# ---------------------------------------------------------------------------

def enc_lab(c: int, b: int) -> str:
    return ("O" * (b + 1)) if c == 0 else ("O" * c + "C" + "O" * (b + 1))


def enc_2tier(seq: list[tuple[int, int, int]]) -> str:
    out = ["O"]
    for i in range(1, len(seq)):
        a_prev = seq[i - 1][0]
        a, c, b = seq[i]
        u = a_prev + 1 - a
        out.append("C" * (u + 2))
        out.append(enc_lab(c, b))
    return "".join(out)


def decode_2tier(w: str):
    assert w and w[0] == "O"
    e = 0
    while w.endswith("C"):
        w = w[:-1]
        e += 1
    seq = [(0, 0, 0)]
    i, n = 1, len(w)
    while i < n:
        c_cnt = 0
        while i < n and w[i] == "C":
            c_cnt += 1
            i += 1
        assert c_cnt >= 2
        o1 = 0
        while i < n and w[i] == "O":
            o1 += 1
            i += 1
        assert o1 >= 1
        if i + 1 < n and w[i] == "C" and w[i + 1] == "O":
            i += 1
            o2 = 0
            while i < n and w[i] == "O":
                o2 += 1
                i += 1
            c_lab, b_lab = o1, o2 - 1
        else:
            c_lab, b_lab = 0, o1 - 1
        a = seq[-1][0] + 1 - (c_cnt - 2)
        assert a >= 0 and (a > 0 or (c_lab == 0 and b_lab == 0))
        seq.append((a, c_lab, b_lab))
    return seq, e


def node_positions_2tier(seq):
    pos = [(0, 1)]
    idx = 1
    for i in range(1, len(seq)):
        u = seq[i - 1][0] + 1 - seq[i][0]
        idx += u + 2
        L = len(enc_lab(seq[i][1], seq[i][2]))
        pos.append((idx, idx + L))
        idx += L
    return pos


def phi_2tier_ref(w: str, n: int):
    seq, e = decode_2tier(w)
    k = n + e
    w_core = w[:-e] if e else w
    r = len(seq) - 1
    if r == 0:
        return ("HALT", k)
    a_r, c_r, b_r = seq[r]
    pos = node_positions_2tier(seq)
    if a_r == 0:
        return (w_core[:-1], k + 1)
    if c_r == 0 and b_r == 0:
        p = max(i for i in range(r) if seq[i][0] == a_r - 1)
        v = pos[p][0]
        A0, P = w_core[:v], w_core[v:-1] + "C"
        M = len(P)
        s_star = k
        while P[s_star % M] != "O":
            s_star += 1
        return (A0 + "".join(P[j % M] for j in range(s_star + M)), 1)
    if c_r >= 1 and b_r == 0:
        prefix = w_core[: pos[r][0]]
        if c_r == 1:
            return (prefix + "O" * (k + 3), 1)
        return (prefix + "O" * (c_r - 1) + "C" + "O" * (k + 2), 1)
    cur = r
    while True:
        p = max(i for i in range(cur) if seq[i][0] == seq[cur][0] - 1)
        if (seq[p][1], seq[p][2]) < (c_r, b_r):
            q = p
            break
        cur = p
    v_body = pos[q][1]
    A0_ext = w_core[:v_body]
    B = w_core[v_body: pos[r][0]]
    P = B + enc_lab(c_r, b_r - 1)
    M = len(P)
    s_star = k + 1
    while P[s_star % M] != "O":
        s_star += 1
    return (A0_ext + "".join(P[j % M] for j in range(s_star + M)), 1)


def enc_omega_int(seq):
    out = ["O"]
    for i in range(1, len(seq)):
        a_prev, _ = seq[i - 1]
        a, b = seq[i]
        if b == "w":
            assert a == a_prev + 1
            out.append("CO")
        else:
            u = a_prev + 1 - a
            out.append("C" * (u + 2))
            out.append("O" * (b + 1))
    return "".join(out)


def decode_ubh_omega(w: str):
    assert w and w[0] == "O"
    e = 0
    while w.endswith("C"):
        w = w[:-1]
        e += 1
    seq = [(0, 0)]
    i, n = 1, len(w)
    while i < n:
        c_cnt = 0
        while i < n and w[i] == "C":
            c_cnt += 1
            i += 1
        assert c_cnt >= 1
        o_cnt = 0
        while i < n and w[i] == "O":
            o_cnt += 1
            i += 1
        assert o_cnt >= 1
        a_prev = seq[-1][0]
        if c_cnt == 1:
            assert o_cnt == 1
            seq.append((a_prev + 1, "w"))
        else:
            a = a_prev + 1 - (c_cnt - 2)
            b = o_cnt - 1
            assert a >= 0 and (a > 0 or b == 0)
            seq.append((a, b))
    return seq, e


def node_positions_omega(seq):
    pos = [(0, 1)]
    idx = 1
    for i in range(1, len(seq)):
        a_prev = seq[i - 1][0]
        a, b = seq[i]
        if b == "w":
            idx += 1
            pos.append((idx, idx + 1))
            idx += 1
        else:
            idx += (a_prev + 1 - a) + 2
            pos.append((idx, idx + b + 1))
            idx += b + 1
    return pos


def phi_omega_int_ref(w: str, n: int):
    seq, e = decode_ubh_omega(w)
    k = n + e
    w_core = w[:-e] if e else w
    r = len(seq) - 1
    if r == 0:
        return ("HALT", k)
    a_r, b_r = seq[r]
    pos = node_positions_omega(seq)
    if a_r == 0:
        return (w_core[:-1], k + 1)
    if b_r == "w":
        return (w_core[:-2] + "CC" + "O" * (k + 1), 1)
    if b_r == 0:
        p = max(i for i in range(r) if seq[i][0] == a_r - 1)
        v = pos[p][0]
        A0, P = w_core[:v], w_core[v:-1] + "C"
        M = len(P)
        s_star = k
        while P[s_star % M] != "O":
            s_star += 1
        return (A0 + "".join(P[j % M] for j in range(s_star + M)), 1)
    cur = r
    while True:
        p = max(i for i in range(cur) if seq[i][0] == seq[cur][0] - 1)
        bp = seq[p][1]
        if bp != "w" and bp < b_r:
            q = p
            break
        cur = p
    v_body = pos[q][1]
    A0_ext = w_core[:v_body]
    B = w_core[v_body: pos[r][0]]
    P = B + "O" * b_r
    M = len(P)
    s_star = k + 1
    while P[s_star % M] != "O":
        s_star += 1
    return (A0_ext + "".join(P[j % M] for j in range(s_star + M)), 1)


def cmp_term(t1: tuple, t2: tuple) -> int:
    for a, b in zip(t1, t2):
        c = cmp_d(a, b)
        if c != 0:
            return c
    return (len(t1) > len(t2)) - (len(t1) < len(t2))


def cmp_d(d1: tuple, d2: tuple) -> int:
    u1, a1 = d1
    u2, a2 = d2
    if u1 != u2:
        return -1 if u1 < u2 else 1
    return cmp_term(a1, a2)


def sort_sum(terms: list[tuple]) -> tuple:
    return tuple(sorted(terms, key=cmp_to_key(cmp_d), reverse=True))


def seq_to_ot_2tier(seq) -> tuple:
    nodes = [[(c, b), []] for _, c, b in seq]
    roots, stack = [], []
    for idx, (a, c, b) in enumerate(seq):
        while len(stack) > a:
            stack.pop()
        if not stack:
            roots.append(idx)
        else:
            nodes[stack[-1]][1].append(idx)
        stack.append(idx)

    def build(i: int) -> tuple:
        u, ch = nodes[i]
        return (u, sort_sum([build(c) for c in ch]))

    return sort_sum([build(r) for r in roots])


def seq_to_ot_omega(seq) -> tuple:
    return seq_to_ot_2tier([(a, 1, 0) if b == "w" else (a, 0, int(b)) for a, b in seq])


def verify_all_cyclic_prefixes_2tier(seq):
    w = enc_2tier(seq)
    ot_before = seq_to_ot_2tier(seq)
    r = len(seq) - 1
    if r == 0:
        return 0
    a_r, c_r, b_r = seq[r]
    pos = node_positions_2tier(seq)
    checked = 0
    if a_r >= 1 and c_r == 0 and b_r == 0:
        p = max(i for i in range(r) if seq[i][0] == a_r - 1)
        v = pos[p][0]
        A0, P = w[:v], w[v:-1] + "C"
        for j, ch in enumerate(P):
            if ch != "O":
                continue
            seq_new, e_new = decode_2tier(A0 + P + P[: j + 1])
            assert e_new == 0 and cmp_term(seq_to_ot_2tier(seq_new), ot_before) < 0
            checked += 1
    elif a_r >= 1 and b_r >= 1:
        cur = r
        while True:
            p = max(i for i in range(cur) if seq[i][0] == seq[cur][0] - 1)
            if (seq[p][1], seq[p][2]) < (c_r, b_r):
                q = p
                break
            cur = p
        v_body = pos[q][1]
        A0_ext = w[:v_body]
        B = w[v_body: pos[r][0]]
        P = B + enc_lab(c_r, b_r - 1)
        for j, ch in enumerate(P):
            if ch != "O":
                continue
            seq_new, e_new = decode_2tier(A0_ext + P + P[: j + 1])
            assert e_new == 0 and cmp_term(seq_to_ot_2tier(seq_new), ot_before) < 0
            checked += 1
    return checked


def verify_ordinal_descents():
    seqs2 = []

    def dfs2(seq):
        seqs2.append(list(seq))
        if len(seq) == 3:
            return
        ap = seq[-1][0]
        for a in range(0, ap + 2):
            if a == 0:
                seq.append((0, 0, 0))
                dfs2(seq)
                seq.pop()
            else:
                for c in (0, 1, 2):
                    for b in (0, 1, 2):
                        seq.append((a, c, b))
                        dfs2(seq)
                        seq.pop()

    dfs2([(0, 0, 0)])
    adv2 = [
        [(0, 0, 0), (1, 0, 5), (2, 2, 1)],
        [(0, 0, 0), (1, 1, 0), (2, 0, 3)],
        [(0, 0, 0), (1, 2, 0), (2, 1, 1)],
        [(0, 0, 0), (1, 1, 5), (2, 2, 1)],
        [(0, 0, 0), (1, 1, 0), (2, 1, 0), (3, 1, 1)],
        [(0, 0, 0), (1, 3, 0), (2, 2, 1), (3, 1, 2)],
    ]
    desc2 = 0
    pref2 = 0
    for seq in seqs2 + adv2:
        w = enc_2tier(seq)
        ot0 = seq_to_ot_2tier(seq)
        for n in (1, 2, 5):
            res = phi_2tier_ref(w, n)
            if res[0] != "HALT":
                s1, _ = decode_2tier(res[0])
                assert cmp_term(seq_to_ot_2tier(s1), ot0) < 0
                desc2 += 1
        pref2 += verify_all_cyclic_prefixes_2tier(seq)

    seqsw = []

    def dfsw(seq):
        seqsw.append(list(seq))
        if len(seq) == 4:
            return
        ap = seq[-1][0]
        for a in range(0, ap + 2):
            if a == 0:
                seq.append((0, 0))
                dfsw(seq)
                seq.pop()
            else:
                for b in (0, 1, 2):
                    seq.append((a, b))
                    dfsw(seq)
                    seq.pop()
                if a == ap + 1:
                    seq.append((a, "w"))
                    dfsw(seq)
                    seq.pop()

    dfsw([(0, 0)])
    descw = 0
    for seq in seqsw:
        w = enc_omega_int(seq)
        ot0 = seq_to_ot_omega(seq)
        for n in (1, 3):
            res = phi_omega_int_ref(w, n)
            if res[0] != "HALT":
                s1, _ = decode_ubh_omega(res[0])
                assert cmp_term(seq_to_ot_omega(s1), ot0) < 0
                descw += 1

    print(f"[PASS] Buchholz OT(omega^2): {desc2} strict descents + {pref2} cyclic-prefix checks passed.")
    print(f"[PASS] Buchholz OT(omega+1): {descw} strict descents (all N<=4 with internal w) passed.")


def main():
    data = json.loads((HERE / "ubh_data.json").read_text())
    fused_map = data["fused_windows"]

    for c in data["champions"]:
        rows = parse_table_str(c["table"])
        assert len(rows) == c["Q"]
        hq, hs = check_canonical_1rb_tnf(rows)
        dead_slots = {tuple(x) for x in c["dead_slots_filled_0LA"]}
        wins = fused_map[c["kind"]]
        n_win, min_lw = verify_core_windows_and_left_wall(rows, c["ports"], c["codes"], wins, dead_slots)
        n_ref = verify_reflection_all_K(rows, c["ports"], c["codes"], c["counter_bits"], c["kind"], dead_slots, K_max=25)
        halts, launch = verify_blank_tape_e2e(rows, c["ports"], c["codes"], c["counter_bits"], c["kind"], dead_slots)
        print(
            f"[PASS] {c['name']} (Q={c['Q']}, total 1RB-TNF, halt={state_label(hq)}{hs}, "
            f"{n_win}/{n_win} windows, min_bit={min_lw}, {n_ref}/{n_ref} (ctr,K), "
            f"halts={[x[2] for x in halts]}, launch={launch[1]}@{launch[0]})."
        )

    verify_ordinal_descents()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
